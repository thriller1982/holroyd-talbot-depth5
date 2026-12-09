# SPDX-License-Identifier: MIT
[CmdletBinding()]
param(
    [string] $LeanBootstrap,
    [switch] $KeepBuild
)
$ErrorActionPreference = 'Stop'
if ($PSVersionTable.PSVersion.Major -lt 7 -or !$IsWindows) {
    throw 'PowerShell 7 or later on Windows is required.'
}

if (!$LeanBootstrap) {
    $LeanBootstrap = @('../Enter-Lean.ps1', '../../math/Enter-Lean.ps1') |
        ForEach-Object { Join-Path $PSScriptRoot $_ } |
        Where-Object { Test-Path -LiteralPath $_ -PathType Leaf } |
        Select-Object -First 1
}
if (!$LeanBootstrap) { throw 'Supply the path to Enter-Lean.ps1 via -LeanBootstrap.' }
$bootstrap = (Resolve-Path -LiteralPath $LeanBootstrap).Path

if (!('DepthFiveVerification.ProcessLimit' -as [type])) {
    Add-Type -TypeDefinition @'
using System;
using System.ComponentModel;
using System.Diagnostics;
using System.Runtime.InteropServices;
using System.Threading.Tasks;

namespace DepthFiveVerification {
    public sealed class RunResult {
        public int ExitCode;
        public string Output;
        public string Error;
        public ulong PeakMiB;
    }

    public static class ProcessLimit {
        [StructLayout(LayoutKind.Sequential)] struct MemoryStatus {
            public uint Length, Load;
            public ulong TotalPhysical, AvailablePhysical, TotalPageFile, AvailablePageFile;
            public ulong TotalVirtual, AvailableVirtual, AvailableExtendedVirtual;
        }
        [StructLayout(LayoutKind.Sequential)] struct BasicLimits {
            public long ProcessTime, JobTime;
            public uint Flags;
            public UIntPtr MinWorkingSet, MaxWorkingSet;
            public uint ActiveProcesses;
            public UIntPtr Affinity;
            public uint PriorityClass, SchedulingClass;
        }
        [StructLayout(LayoutKind.Sequential)] struct ExtendedLimits {
            public BasicLimits Basic;
            public ulong ReadOperations, WriteOperations, OtherOperations, ReadBytes, WriteBytes, OtherBytes;
            public UIntPtr ProcessLimit, JobLimit, PeakProcess, PeakJob;
        }
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool GlobalMemoryStatusEx(ref MemoryStatus status);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern IntPtr CreateJobObject(IntPtr attributes, string name);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool SetInformationJobObject(IntPtr job, int type, ref ExtendedLimits limits, uint size);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool QueryInformationJobObject(IntPtr job, int type, ref ExtendedLimits limits,
            uint size, IntPtr returnedLength);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool AssignProcessToJobObject(IntPtr job, IntPtr process);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool TerminateJobObject(IntPtr job, uint exitCode);
        [DllImport("kernel32.dll")]
        static extern bool CloseHandle(IntPtr resource);

        public static ulong AvailableMiB() {
            var status = new MemoryStatus();
            status.Length = (uint)Marshal.SizeOf<MemoryStatus>();
            if (!GlobalMemoryStatusEx(ref status)) throw new Win32Exception();
            return status.AvailablePhysical >> 20;
        }

        public static RunResult Run(string executable, string[] arguments, string directory,
            int limitMiB, int timeoutSeconds) {
            const int extendedClass = 9;
            const uint jobLimitFlags = 0x00002000 | 0x00000200 | 0x00000100 | 0x00000008;
            uint size = (uint)Marshal.SizeOf<ExtendedLimits>();
            var limits = new ExtendedLimits();
            limits.Basic.Flags = jobLimitFlags; // Kill on close, memory caps, one process.
            limits.Basic.ActiveProcesses = 1;
            limits.ProcessLimit = new UIntPtr((ulong)limitMiB << 20);
            limits.JobLimit = limits.ProcessLimit;
            IntPtr job = CreateJobObject(IntPtr.Zero, null);
            if (job == IntPtr.Zero) throw new Win32Exception();
            try {
                if (!SetInformationJobObject(job, extendedClass, ref limits, size))
                    throw new Win32Exception();
                var setup = new ProcessStartInfo(executable) {
                    WorkingDirectory = directory, UseShellExecute = false, CreateNoWindow = true,
                    RedirectStandardOutput = true, RedirectStandardError = true
                };
                foreach (var argument in arguments) setup.ArgumentList.Add(argument);
                using (var process = Process.Start(setup)) {
                    if (process == null) throw new InvalidOperationException("Failed to start.");
                    if (!AssignProcessToJobObject(job, process.Handle)) {
                        int error = Marshal.GetLastWin32Error();
                        if (!process.HasExited) {
                            process.Kill();
                            process.WaitForExit();
                            throw new Win32Exception(error, "Could not impose the memory limit.");
                        }
                    }
                    Task<string> output = process.StandardOutput.ReadToEndAsync();
                    Task<string> errorTask = process.StandardError.ReadToEndAsync();
                    bool finished = process.WaitForExit(1000 * timeoutSeconds);
                    if (!finished) {
                        if (!TerminateJobObject(job, 124) && !process.HasExited) process.Kill();
                        process.WaitForExit();
                    }
                    if (!QueryInformationJobObject(job, extendedClass, ref limits, size, IntPtr.Zero))
                        throw new Win32Exception();
                    return new RunResult {
                        ExitCode = finished ? process.ExitCode : 124,
                        Output = output.GetAwaiter().GetResult(), Error = errorTask.GetAwaiter().GetResult(),
                        PeakMiB = (limits.PeakJob.ToUInt64() + (1UL << 20) - 1) >> 20
                    };
                }
            } finally {
                CloseHandle(job);
            }
        }
    }
}
'@
}

function Invoke-Limited([string] $Program, [string[]] $Argv, [int] $Limit, [int] $Seconds) {
    $available = [DepthFiveVerification.ProcessLimit]::AvailableMiB()
    if ($available -lt 700) { throw "At least 700 MiB free RAM is required; found $available MiB." }
    [DepthFiveVerification.ProcessLimit]::Run($Program, $Argv, $PSScriptRoot, $Limit, $Seconds)
}

$mutex = [Threading.Mutex]::new($false, 'Global\Depth5LeanBuild')
$lock = $false
$priorLeanPath = $env:LEAN_PATH
$priorPath = $env:Path
$buildName = '.verify-' + [Guid]::NewGuid().ToString('N')
$build = Join-Path $PSScriptRoot $buildName
$created = $false
try {
    try { $lock = $mutex.WaitOne([TimeSpan]::FromMinutes(10)) }
    catch [Threading.AbandonedMutexException] { $lock = $true }
    if (!$lock) { throw 'No serial Lean build slot became available.' }

    . $bootstrap
    $lean = (Get-Command lean.exe -CommandType Application | Select-Object -First 1).Source
    $version = Invoke-Limited $lean @('--version') 448 20
    if ($version.ExitCode -ne 0 -or $version.Output -notmatch '\ALean \(version 4\.14\.0(?:,|\))') {
        throw 'Lean 4.14.0 is required.'
    }
    Write-Output $version.Output.Trim()
    Write-Output "Available physical memory at start: $([DepthFiveVerification.ProcessLimit]::AvailableMiB()) MiB."

    $sources = [Collections.Generic.Dictionary[string,string]]::new([StringComparer]::Ordinal)
    foreach ($group in @('Paired', 'Spider', 'DepthFive')) {
        $base = Join-Path $PSScriptRoot $group
        foreach ($file in (Get-ChildItem -LiteralPath $base -Recurse -File -Filter '*.lean' | Sort-Object Name)) {
            if ($file.DirectoryName -ne $base -or $file.BaseName -cnotmatch '^[A-Za-z][A-Za-z0-9]*$') {
                throw "Unexpected source layout: $group/$($file.Name)."
            }
            $sources.Add("$group.$($file.BaseName)", "$group/$($file.Name)")
        }
    }
    $top = @(Get-ChildItem -LiteralPath $PSScriptRoot -File -Filter '*.lean')
    if ($top.Count -ne 1 -or $top[0].Name -cne 'Audit.lean') {
        throw 'Audit.lean must be the only top-level Lean file.'
    }
    $sources.Add('Audit', 'Audit.lean')

    $banned = '\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by)\b'
    $dependencies = [Collections.Generic.Dictionary[string,string[]]]::new([StringComparer]::Ordinal)
    foreach ($module in $sources.Keys) {
        $source = Join-Path $PSScriptRoot $sources[$module]
        $sourceText = Get-Content -Raw -Encoding utf8 -LiteralPath $source
        if ($sourceText -cmatch $banned) { throw "Forbidden token '$($Matches[1])' in $module." }
        $importSet = [Collections.Generic.List[string]]::new()
        foreach ($line in ($sourceText -split '\r?\n')) {
            if ($line -cmatch '^\s*import(?:\s+)(.+)$') {
                foreach ($dependency in ($Matches[1].Trim() -split '\s+')) {
                    if ($dependency -ceq 'Init') { continue }
                    if ($dependency -ceq 'Audit' -or !$sources.ContainsKey($dependency)) {
                        throw "Unexpected import '$dependency' in $module."
                    }
                    $importSet.Add($dependency)
                }
            }
        }
        $dependencies.Add($module, $importSet.ToArray())
    }

    $auditText = Get-Content -Raw -Encoding utf8 -LiteralPath $top[0].FullName
    $auditNames = @([regex]::Matches($auditText, '(?m)^#print axioms ([A-Za-z0-9_.]+)\s*$') |
        ForEach-Object { $_.Groups[1].Value })
    $mandatory = @(
        'Spider.graph_holroydTalbot',
        'Spider.graph_leaf_star_attains',
        'Spider.graph_minimum_maximal_independent_rank',
        'DepthFive.normalize_projection',
        'DepthFive.normalize_centre',
        'DepthFive.stable_centre_erases',
        'DepthFive.erase_meets_of_maximum',
        'PairSeat.full_paired_bound',
        'DepthFive.complete_false_exact',
        'DepthFive.complete_true_exact'
    )
    foreach ($name in $mandatory) {
        if ($name -cnotin $auditNames) { throw "Missing required audit of $name." }
    }
    if ($auditNames.Count -ne @($auditNames | Sort-Object -Unique).Count) { throw 'Duplicate audit declarations.' }

    $null = New-Item -ItemType Directory -Path $build
    $created = $true
    $env:LEAN_PATH = $build
    $timer = [Diagnostics.Stopwatch]::StartNew()
    $seen = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $built = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $visiting = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $measurements = [Collections.Generic.List[ulong]]::new()
    $standard = @('propext', 'Classical.choice', 'Quot.sound')
    function Build-Module([string] $Module) {
        if ($built.Contains($Module)) { return }
        if (!$visiting.Add($Module)) { throw "Cyclic imports at $Module." }
        foreach ($dependency in $dependencies[$Module]) { Build-Module $dependency }
        $source = $sources[$Module]
        $olean = Join-Path $build ([IO.Path]::ChangeExtension($source, '.olean'))
        $null = [IO.Directory]::CreateDirectory((Split-Path -Parent $olean))
        $result = Invoke-Limited $lean @('--trust=0', '-j1', '-M256', '-o', $olean, $source) 448 240
        $measurements.Add($result.PeakMiB)
        $log = $result.Output + [Environment]::NewLine + $result.Error
        if ($result.ExitCode -ne 0 -or $log -match '(?im)\bwarning:') {
            throw "$source failed the clean build (exit $($result.ExitCode)). $log"
        }
        Write-Output "$source OK"
        if ($Module -ceq 'Audit') {
            foreach ($line in ($log -split '\r?\n')) {
                if ($line -cmatch "^'([^']+)' depends on axioms: \[(.*)\]$") {
                    $name = $Matches[1]
                    foreach ($axiomName in ($Matches[2] -split ',\s*')) {
                        if ($axiomName -cnotin $standard) { throw "Unexpected axiom: $axiomName." }
                    }
                } elseif ($line -cmatch "^'([^']+)' does not depend on any axioms$") {
                    $name = $Matches[1]
                } else {
                    if ($line.Trim()) { throw "Unexpected audit output: $line." }
                    continue
                }
                if (!$seen.Add($name)) { throw "Duplicated audit output for $name." }
                Write-Output $line
            }
        }
        $null = $built.Add($Module)
        $null = $visiting.Remove($Module)
    }
    foreach ($module in ($sources.Keys | Where-Object { $_ -cne 'Audit' } | Sort-Object)) {
        Build-Module $module
    }
    Build-Module 'Audit'
    if (Compare-Object -CaseSensitive ($seen | Sort-Object) ($auditNames | Sort-Object)) {
        throw 'Lean output does not match the declared axiom audit inventory.'
    }

    & (Join-Path $PSScriptRoot 'verify-controls.ps1') -OutputDirectory $build -RunLean {
        param([string] $File)
        Invoke-Limited $lean @('--trust=0', '-j1', '-M256', $File) 448 60
    }
    $node = (Get-Command node.exe -CommandType Application | Select-Object -First 1).Source
    $enumeration = Invoke-Limited $node @('--max-old-space-size=96', 'verify-enumeration.mjs') 256 30
    if ($enumeration.ExitCode -ne 0) { throw "Independent enumeration failed. $($enumeration.Error)" }
    Write-Output $enumeration.Output.Trim()
    $peak = ($measurements | Measure-Object -Maximum).Maximum
    Write-Output ("PASS: {0} Lean files, {1} axiom reports, serial module-build peak {2} MiB, clean verification {3:N1} s." -f
        $built.Count, $seen.Count, $peak, $timer.Elapsed.TotalSeconds)
    if ($KeepBuild) { Write-Output "Output retained in $buildName." }
} finally {
    $env:LEAN_PATH = $priorLeanPath
    $env:Path = $priorPath
    if (!$KeepBuild -and $created -and (Test-Path -LiteralPath $build -PathType Container)) {
        $resolvedBuild = (Resolve-Path -LiteralPath $build).Path
        $resolvedRoot = (Resolve-Path -LiteralPath $PSScriptRoot).Path.TrimEnd('\')
        $cacheItem = Get-Item -LiteralPath $resolvedBuild -Force
        if ([IO.Path]::GetDirectoryName($resolvedBuild) -eq $resolvedRoot -and
            [IO.Path]::GetFileName($resolvedBuild) -cmatch '^\.verify-[a-f0-9]{32}$' -and
            !($cacheItem.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            Remove-Item -LiteralPath $resolvedBuild -Recurse -Force
        }
    }
    if ($lock) { $mutex.ReleaseMutex() }
    $mutex.Dispose()
}
