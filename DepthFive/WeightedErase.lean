module

public import Paired.Enumeration

@[expose] public section

namespace DepthFive

open PairSeat

/-- Admissibility for a finite nonnegative weighted intersection problem. -/
def WeightedGood {α : Type} (inter : α → α → Prop) (valid : α → Prop)
    (w : α → Nat) (F : List α) : Prop :=
  F.Nodup ∧ (∀ a ∈ F, valid a ∧ 0 < w a) ∧ (∀ a ∈ F, ∀ b ∈ F, inter a b)

private theorem attain_bounded_nat (p : Nat → Prop) (hzero : p 0) (N : Nat)
    (hb : ∀ n, p n → n ≤ N) : ∃ n, p n ∧ ∀ k, p k → k ≤ n := by
  induction N with
  | zero => exact ⟨0, hzero, hb⟩
  | succ N ih =>
    classical
    by_cases h : p (N + 1)
    · exact ⟨N + 1, h, hb⟩
    · apply ih
      intro k hk
      have hle := hb k hk
      have hne : k ≠ N + 1 := fun e => h (e ▸ hk)
      omega

private theorem le_total_of_mem {xs : List α} {a : α} (ha : a ∈ xs) (w : α → Nat) :
    w a ≤ total xs w := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ha with e | h
    · rw [e]; omega
    · have h' := ih h
      omega

/-- Finite admissible families have a maximum total integer weight. -/
theorem weighted_maximum {α : Type} (U : Listing α) (inter : α → α → Prop)
    (valid : α → Prop) (w : α → Nat) :
    ∃ F, WeightedGood inter valid w F ∧
      ∀ F', WeightedGood inter valid w F' → total F' w ≤ total F w := by
  let p := fun n => ∃ F, WeightedGood inter valid w F ∧ total F w = n
  have hzero : p 0 := ⟨[], by simp [WeightedGood], rfl⟩
  have hb (n : Nat) (hn : p n) : n ≤ U.items.length * total U.items w := by
    obtain ⟨F, hF, rfl⟩ := hn
    have hc := length_le_of_subset hF.1 (fun a _ => U.full a)
    have hw : total F w ≤ total F (fun _ => total U.items w) :=
      total_mono fun a _ => le_total_of_mem (U.full a) w
    rw [total_const] at hw
    exact Nat.le_trans hw (Nat.mul_le_mul_right _ hc)
  obtain ⟨n, ⟨F, hF, rfl⟩, h⟩ := attain_bounded_nat p hzero _ hb
  exact ⟨F, hF, fun G hG => h _ ⟨G, hG, rfl⟩⟩

/-- Partition the total mass of a list into a selected part and its complement. -/
private theorem total_partition (F : List α) (p : α → Prop) (w : α → Nat) :
    total (select F p) w + total (select F (fun a => ¬ p a)) w = total F w := by
  classical
  rw [total_select, total_select, ← total_add]
  apply total_congr_on
  intro a _
  by_cases h : p a <;> simp [indicator, h]

private theorem same_other_bool {a b c : Bool} (hb : a ≠ b) (hc : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Every maximum admissible family already has intersecting erasures if conflicts
are bichromatic and deletion strictly increases weight. The union of the heavier
side of all nonisolated conflict vertices and its erasures replaces the lighter side. -/
theorem erase_meets_of_maximum {α : Type} (F : List α) (w : α → Nat)
    (inter : α → α → Prop) (has : α → Prop) (erase : α → α)
    (side : α → Bool) (valid : α → Prop)
    (hF : WeightedGood inter valid w F)
    (hsym : ∀ a b, inter a b → inter b a)
    (hnot : ∀ a, ¬ has (erase a))
    (hfixed : ∀ a, ¬ has a → erase a = a)
    (hreduce : ∀ a b, ¬ has b → inter a b → inter (erase a) b)
    (hmon : ∀ a b, inter a (erase b) → inter a b)
    (hinj : ∀ a b, has a → has b → erase a = erase b → a = b)
    (hervalid : ∀ a ∈ F, has a → valid (erase a))
    (hbichrom : ∀ a ∈ F, ∀ b ∈ F, ¬ inter (erase a) (erase b) → side a ≠ side b)
    (hstrict : ∀ a ∈ F, has a → w a < w (erase a))
    (hmax : ∀ F', WeightedGood inter valid w F' → total F' w ≤ total F w) :
    ∀ a ∈ F, ∀ b ∈ F, inter (erase a) (erase b) := by
  classical
  intro a ha b hb
  apply Classical.byContradiction
  intro hab
  let incident := fun x => ∃ y ∈ F, ¬ inter (erase x) (erase y)
  let bucket := fun s : Bool => select F (fun x => incident x ∧ side x = s)
  have hside := hbichrom a ha b hb hab
  have hinA : incident a := ⟨b, hb, hab⟩
  have hinB : incident b := ⟨a, ha, fun hh => hab (hsym _ _ hh)⟩
  have mem_bucket {s : Bool} {x : α} : x ∈ bucket s ↔ x ∈ F ∧ incident x ∧ side x = s :=
    mem_select
  have live {x : α} (hx : x ∈ F) (hi : incident x) : has x := by
    apply Classical.byContradiction
    intro hh
    obtain ⟨y, hy, he⟩ := hi
    have H := hreduce y x hh (hF.2.2 y hy x hx)
    apply he
    rw [hfixed x hh]
    exact hsym _ _ H
  have no_old {x : α} (hi : incident x) : erase x ∉ F := by
    intro hx
    obtain ⟨y, hy, he⟩ := hi
    exact he (hsym _ _ (hreduce y (erase x) (hnot x) (hF.2.2 y hy _ hx)))
  have nonempty (s : Bool) : ∃ x, x ∈ bucket s := by
    by_cases h : side a = s
    · exact ⟨a, mem_bucket.mpr ⟨ha, hinA, h⟩⟩
    · have hb' : side b = s := same_other_bool hside h
      exact ⟨b, mem_bucket.mpr ⟨hb, hinB, hb'⟩⟩
  have exchange (s t : Bool) (hst : s ≠ t) (hheavy : total (bucket t) w ≤ total (bucket s) w) :
      False := by
    let X := bucket s
    let Y := bucket t
    let K := select F (fun x => ¬ (incident x ∧ side x = t))
    let J := X.map erase ++ K
    have hx {x : α} (h : x ∈ X) := mem_bucket.mp h
    have hk {x : α} : x ∈ K ↔ x ∈ F ∧ ¬ (incident x ∧ side x = t) := mem_select
    have hXn : X.Nodup := nodup_select hF.1 _
    have hKn : K.Nodup := nodup_select hF.1 _
    have hN : J.Nodup := by
      apply List.pairwise_append.mpr
      refine ⟨nodup_map_on erase hXn ?_, hKn, ?_⟩
      · intro x hₓ y hᵧ e
        exact hinj x y (live (hx hₓ).1 (hx hₓ).2.1) (live (hx hᵧ).1 (hx hᵧ).2.1) e
      · intro x hx' y hy e
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx'
        exact no_old (hx hz).2.1 (e ▸ (hk.mp hy).1)
    have hnew {x : α} (hx' : x ∈ X) : valid (erase x) ∧ 0 < w (erase x) := by
      obtain ⟨hxF, hxi, _⟩ := hx hx'
      have hl := live hxF hxi
      exact ⟨hervalid x hxF hl, Nat.zero_lt_of_lt (hstrict x hxF hl)⟩
    have cross {x y : α} (hx' : x ∈ X) (hy' : y ∈ K) : inter (erase x) y := by
      obtain ⟨hxf, _, hxs⟩ := hx hx'
      obtain ⟨hyf, hyk⟩ := hk.mp hy'
      apply Classical.byContradiction
      intro H
      have H' : ¬ inter (erase x) (erase y) := fun h => H (hmon _ _ h)
      have hyi : incident y := ⟨x, hxf, fun h => H' (hsym _ _ h)⟩
      have hxy := hbichrom x hxf y hyf H'
      have hyt : side y = t := same_other_bool (hxs ▸ hxy) hst
      exact hyk ⟨hyi, hyt⟩
    have hJ : WeightedGood inter valid w J := by
      refine ⟨hN, ?_, ?_⟩
      · intro x hx'
        rcases List.mem_append.mp hx' with h | h
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
          exact hnew hz
        · exact hF.2.1 _ (hk.mp h).1
      · intro x hx' y hy'
        rcases List.mem_append.mp hx' with h | h
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
          rcases List.mem_append.mp hy' with h' | h'
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h'
            apply Classical.byContradiction
            intro H
            exact hbichrom z (hx hz).1 u (hx hu).1 H ((hx hz).2.2.trans (hx hu).2.2.symm)
          · exact cross hz h'
        · rcases List.mem_append.mp hy' with h' | h'
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h'
            exact hsym _ _ (cross hu h)
          · exact hF.2.2 x (hk.mp h).1 y (hk.mp h').1
    have hgain : total X w < total (X.map erase) w := by
      rw [total_map]
      have hgt (x : α) (h : x ∈ X) := hstrict x (hx h).1 (live (hx h).1 (hx h).2.1)
      obtain ⟨x, hx'⟩ := nonempty s
      exact total_lt (fun x h => Nat.le_of_lt (hgt x h)) ⟨x, hx', hgt x hx'⟩
    have hpart : total Y w + total K w = total F w := total_partition F _ w
    have hJw := hmax J hJ
    change total (X.map erase ++ K) w ≤ total F w at hJw
    rw [total_append] at hJw
    change total Y w ≤ total X w at hheavy
    omega
  by_cases H : total (bucket false) w ≤ total (bucket true) w
  · exact exchange true false (by decide) H
  · exact exchange false true (by decide) (by omega)

/-- Restricting to a duplicate-free subcollection cannot increase Nat weight. -/
theorem total_le_of_subset {α : Type} {xs ys : List α} (hd : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) (w : α → Nat) : total xs w ≤ total ys w := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have hm := hsub a (.head xs)
    have hnd := List.nodup_cons.mp hd
    have hh := ih hnd.2 (ys := ys.erase a) (fun b hb => by
      have hne : b ≠ a := fun e => hnd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (.tail a hb)))
    rw [total_perm (List.perm_cons_erase hm) w, total_cons, total_cons]
    exact Nat.add_le_add_left hh _

/-- Decompose exact integer weight into disjoint fibres over an image enumeration. -/
theorem total_split_weighted_fibres {α β : Type} {F : List α} {O : List β}
    (ho : O.Nodup) (f : α → β) (hf : ∀ a ∈ F, f a ∈ O) (w : α → Nat) :
    total F w = total O (fun b => total (select F (fun a => b = f a)) w) := by
  symm
  calc
    _ = total O (fun b => total F (fun a => indicator (b = f a) * w a)) :=
      total_congr_on (fun b _ => total_select F (fun a => b = f a) w)
    _ = total F (fun a => total O (fun b => indicator (b = f a) * w a)) :=
      total_comm O F _
    _ = total F w := by
      apply total_congr_on
      intro a ha
      rw [total_scale]
      change count O (fun b => b = f a) * w a = w a
      rw [count_once ho (hf a ha)]
      simp

/-- Bound projected mass by all possible fibres in a finite universe. -/
theorem total_projected_mass_le {α β : Type} (U : Listing α)
    {F : List α} {O : List β} (hF : F.Nodup) (ho : O.Nodup)
    (f : α → β) (hf : ∀ a ∈ F, f a ∈ O) (w : α → Nat) :
    total F w ≤ total O (fun b => total (select U.items (fun a => b = f a)) w) := by
  rw [total_split_weighted_fibres ho f hf w]
  apply total_mono
  intro b _
  exact total_le_of_subset (nodup_select hF _) (fun a ha =>
    mem_select.mpr ⟨U.full a, (mem_select.mp ha).2⟩) w

/-- Drop zero contributions without changing mass or admissibility conditions. -/
theorem weighted_positive_filter {α : Type} (inter : α → α → Prop) (valid : α → Prop)
    (w : α → Nat) (F : List α) (hF : F.Nodup)
    (hv : ∀ a ∈ F, valid a) (hi : ∀ a ∈ F, ∀ b ∈ F, inter a b) :
    WeightedGood inter valid w (select F (fun a => 0 < w a)) ∧
      total (select F (fun a => 0 < w a)) w = total F w := by
  classical
  constructor
  · exact ⟨nodup_select hF _, (fun a h => ⟨hv a (mem_select.mp h).1,(mem_select.mp h).2⟩),
      fun a ha b hb => hi a (mem_select.mp ha).1 b (mem_select.mp hb).1⟩
  · rw [total_select]
    apply total_congr_on
    intro a _
    by_cases h : 0 < w a
    · simp [indicator,h]
    · have hzero : w a = 0 := by omega
      simp [indicator,hzero]
end DepthFive
