# SPDX-License-Identifier: MIT
[CmdletBinding()]
param(
    [Parameter(Mandatory)] [scriptblock] $RunLean,
    [Parameter(Mandatory)] [string] $OutputDirectory
)
$ErrorActionPreference = 'Stop'
if (!(Test-Path -LiteralPath $OutputDirectory -PathType Container)) {
    throw 'The verification build directory does not exist.'
}
$template = @'
import Spider.Theorem
open Spider
example (F : List (VertexSet @M@)) (h : F.Nodup)
    (hi : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = @RANK@)
    (hm : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) :
    F.length ≤ (vertexStar @RANK@ (.leaf (@LEAF@ : Fin @M@))).length :=
  graph_holroydTalbot
    (by decide)
    (by decide)
    (show @RANK@ ≤ @M@ by decide)
    F h hi hm (@LEAF@ : Fin @M@)
'@
$lines = $template -split '\r?\n'
$boundLine = 1 + [Array]::IndexOf($lines, '    (show @RANK@ ≤ @M@ by decide)')
if ($boundLine -lt 2) { throw 'Negative-control rank obligation is missing.' }
foreach ($case in @(
    @{Name='OneArmRankOne'; M=1; Rank=1; Leaf=0; ShouldPass=$true},
    @{Name='ThreeArmRankOne'; M=3; Rank=1; Leaf=2; ShouldPass=$true},
    @{Name='TwoArmCritical'; M=2; Rank=2; Leaf=1; ShouldPass=$true},
    @{Name='ThreeArmCritical'; M=3; Rank=3; Leaf=2; ShouldPass=$true},
    @{Name='FourArmIntermediate'; M=4; Rank=3; Leaf=1; ShouldPass=$true},
    @{Name='FiveArmCritical'; M=5; Rank=5; Leaf=4; ShouldPass=$true},
    @{Name='BeyondBound'; M=3; Rank=4; Leaf=2; ShouldPass=$false}
)) {
    $file = Join-Path $OutputDirectory ($case.Name + '.lean')
    $program = $template.Replace('@M@', [string]$case.M).
        Replace('@RANK@', [string]$case.Rank).Replace('@LEAF@', [string]$case.Leaf)
    [IO.File]::WriteAllText($file, $program + [Environment]::NewLine, [Text.UTF8Encoding]::new($false))
    $result = & $RunLean $file
    $log = $result.Output + [Environment]::NewLine + $result.Error
    if ($case.ShouldPass) {
        if ($result.ExitCode -ne 0 -or $log -match '(?im)\bwarning:') {
            throw "Positive control $($case.Name) failed: $log"
        }
        Write-Output "Positive control accepted (m=$($case.M), r=$($case.Rank), leaf index=$($case.Leaf))."
    } else {
        $errors = [regex]::Matches($log, '(?im):\d+:\d+: error:')
        $expectedRank = "$($case.Rank) ≤ $($case.M)"
        if ($result.ExitCode -ne 1 -or $errors.Count -ne 1 -or
            $log -notmatch "(?m):$($boundLine):\d+: error:" -or
            $log -notmatch '(?s)decide.+is false' -or
            $log -notmatch [regex]::Escape($expectedRank) -or $log -match '(?im)\bwarning:') {
            throw "Negative control did not reject exactly the false rank proof: $log"
        }
        Write-Output "Negative Lean control rejected (m=$($case.M), r=$($case.Rank)): the required rank hypothesis is false. This is a typechecking control, not a combinatorial counterexample."
    }
}
