module

public import DepthFive.EndpointCompletion

@[expose] public section

namespace DepthFive
open PairSeat

/-- Count a fixed leaf star by complete endpoint fibres in one centre state. -/
theorem endpoint_star_mass (root : Bool) (r : Nat) (j : Fin m) :
    total (select (PairSeat.Config.listing m).items (fun Q => Q.Has (.leaf j)))
      (fun Q => (endpointComplete root r Q).length) =
    (select (Spider.star r (.leaf j)) (fun A => A.centre = root)).length := by
  let G := select (Spider.rankSets m r) (fun A => A.centre = root)
  let O := (PairSeat.Config.listing m).items
  let f := fun A : Spider.Config m => endProject (project A)
  have hc : count G (fun A => (f A).Has (.leaf j)) =
      (select (Spider.star r (.leaf j)) (fun A => A.centre = root)).length := by
    rw [count_length]
    apply List.Perm.length_eq
    apply perm_of_mem_iff (nodup_select (nodup_select (Spider.rankSets_nodup _ _) _) _)
      (nodup_select (Spider.star_nodup _ _) _)
    intro A
    have hl : (f A).Has (.leaf j) ↔ A.Has (.leaf j) := by
      change (endProject (project A)).Has (.leaf j) ↔ _
      rw [endProject_leaf_iff]
      change decide (A.arm j).hasLeaf = true ↔ (A.arm j).hasLeaf
      exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
    change A ∈ select (select (Spider.rankSets m r) _) _ ↔ A ∈ _
    rw [mem_select, mem_select, Spider.rankSets_mem, mem_select, Spider.star_mem, hl]
    constructor
    · exact fun ⟨⟨⟨hi,hr⟩,hc⟩,hl⟩ => ⟨⟨hi,hr,hl⟩,hc⟩
    · exact fun ⟨⟨hi,hr,hl⟩,hc⟩ => ⟨⟨⟨hi,hr⟩,hc⟩,hl⟩
  have hs := count_split_fibres (O := O) (G := G) (PairSeat.Config.listing m).nodup f
    (fun A _ => (PairSeat.Config.listing m).full (f A)) (fun Q => Q.Has (.leaf j))
  rw [← hc, hs]
  apply total_congr_on
  intro Q _
  rw [count_length]
  apply List.Perm.length_eq
  apply perm_of_mem_iff (endpointComplete_nodup _ _ _)
    (nodup_select (nodup_select (Spider.rankSets_nodup _ _) _) _)
  intro A
  change _ ↔ A ∈ select (select (Spider.rankSets m r) _) _
  rw [endpointComplete_mem, mem_select, mem_select, Spider.rankSets_mem]
  constructor
  · exact fun ⟨hc,hi,hr,hf⟩ => ⟨⟨⟨hi,hr⟩,hc⟩,hf⟩
  · exact fun ⟨⟨⟨hi,hr⟩,hc⟩,hf⟩ => ⟨hc,hi,hr,hf⟩

theorem leaf_star_split (r : Nat) (j : Fin m) :
    (Spider.star r (.leaf j)).length =
      (select (Spider.star r (.leaf j)) (fun A => A.centre = false)).length +
      (select (Spider.star r (.leaf j)) (fun A => A.centre = true)).length := by
  rw [← count_length, ← count_length, count, count, ← total_add, ← total_one (Spider.star r (.leaf j))]
  apply total_congr_on
  intro A _
  cases h : A.centre <;> simp [h, indicator]

/-- The repeated-degree representation of the path polynomial P_n.
Deleting a path endpoint, or choosing it and deleting its neighbour,
gives the recurrence P_{n+2}=P_{n+1}+xP_n. -/
def pathDegrees : Nat → List Nat
  | 0 => [0]
  | 1 => [0,1]
  | n+2 => pathDegrees (n+1) ++ (pathDegrees n).map Nat.succ

def leafChoices : Bool → Bool → List Spider.Arm
  | false, false => [.empty,.b,.c,.d,.bd,.leaf,.bl,.cl,.a,.ac,.ad,.al,.acl]
  | false, true => [.leaf,.bl,.cl,.al,.acl]
  | true, false => [.empty,.b,.c,.d,.bd,.leaf,.bl,.cl]
  | true, true => [.leaf,.bl,.cl]

theorem leafChoices_mem (root mark : Bool) (A : Spider.Arm) :
    A ∈ leafChoices root mark ↔
      (root = true → ¬ A.hasA) ∧ (mark = true → A.hasLeaf) := by
  cases root <;> cases mark <;> cases A <;> decide

theorem leafChoices_nodup (root mark : Bool) : (leafChoices root mark).Nodup := by
  cases root <;> cases mark <;> decide

theorem leafChoices_free_degrees (root : Bool) :
    (leafChoices root false).map Spider.Arm.size = pathDegrees (if root then 4 else 5) := by
  cases root <;> rfl

theorem leafChoices_fixed_degrees (root : Bool) :
    (leafChoices root true).map Spider.Arm.size =
      (pathDegrees (if root then 2 else 3)).map Nat.succ := by
  cases root <;> rfl

def leafLifts (root : Bool) (j : Fin m) : List (Spider.Config m) :=
  (choiceVectors (leafChoices root) m (fun i => decide (i = j))).map (fun a => ⟨root,a⟩)

theorem leafLifts_nodup (root : Bool) (j : Fin m) : (leafLifts root j).Nodup := by
  apply nodup_map_on _ (choiceVectors_nodup _ (leafChoices_nodup root) _)
  intro a _ b _ he
  exact congrArg Spider.Config.arm he

theorem leafLifts_mem {root : Bool} {j : Fin m} {A : Spider.Config m} :
    A ∈ leafLifts root j ↔ A.centre = root ∧ A.Independent ∧ A.Has (.leaf j) := by
  constructor
  · intro hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    have h (i : Fin m) := (leafChoices_mem root (decide (i = j)) (a i)).mp
      ((choiceVectors_mem _ _ _).mp ha i)
    exact ⟨rfl, (fun hc i => (h i).1 hc), (h j).2 (decide_eq_true rfl)⟩
  · intro ⟨hc,hi,hl⟩
    cases A with
    | mk b a =>
      subst root
      refine List.mem_map.mpr ⟨a, (choiceVectors_mem _ _ _).mpr (fun i => ?_), rfl⟩
      apply (leafChoices_mem b (decide (i = j)) (a i)).mpr
      refine ⟨(fun hc => hi hc i),fun h => ?_⟩
      have hh : i = j := of_decide_eq_true h
      subst i
      exact hl

theorem leafLifts_slice (root : Bool) (r : Nat) (j : Fin m) :
    (select (Spider.star r (.leaf j)) (fun A => A.centre = root)).length =
      (select (leafLifts root j) (fun A => A.rank = r)).length := by
  apply List.Perm.length_eq
  apply perm_of_mem_iff (nodup_select (Spider.star_nodup _ _) _) (nodup_select (leafLifts_nodup _ _) _)
  intro A
  rw [mem_select, Spider.star_mem, mem_select, leafLifts_mem]
  constructor
  · exact fun ⟨⟨hi,hr,hl⟩,hc⟩ => ⟨⟨hc,hi,hl⟩,hr⟩
  · exact fun ⟨⟨hc,hi,hl⟩,hr⟩ => ⟨⟨hi,hr,hl⟩,hc⟩

private theorem degrees_leaf_perm (root : Bool) (j : Fin m) :
    ((indices m).map (fun i => (leafChoices root (decide (i = j))).map Spider.Arm.size)).Perm
      ((leafChoices root true).map Spider.Arm.size ::
       List.replicate (m-1) ((leafChoices root false).map Spider.Arm.size)) := by
  let R := select (indices m) (fun i => i ≠ j)
  have hn : (j :: R).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h => (mem_select.mp h).2 rfl,nodup_select (nodup_indices _) _⟩
  have hp : (indices m).Perm (j :: R) := by
    apply perm_of_mem_iff (nodup_indices _) hn
    intro i
    constructor
    · intro hi
      by_cases h : i = j
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons.mpr (.inr (mem_select.mpr ⟨hi,h⟩))
    · exact fun _ => mem_indices i
  have hl := hp.length_eq
  rw [length_indices, List.length_cons] at hl
  have hl' : R.length = m-1 := by omega
  have hi := hp.map (fun i => (leafChoices root (decide (i = j))).map Spider.Arm.size)
  rw [List.map_cons, decide_eq_true rfl] at hi
  have hh : R.map (fun i => (leafChoices root (decide (i = j))).map Spider.Arm.size) =
      List.replicate (m-1) ((leafChoices root false).map Spider.Arm.size) := by
    rw [← hl', ← List.map_const']
    apply List.map_congr_left
    intro i h
    simp [(mem_select.mp h).2]
  rw [hh] at hi
  exact hi

private theorem degreeStep_succ (ds : List Nat) (f : Int → Nat) (z : Int) :
    degreeStep (ds.map Nat.succ) f z = degreeStep ds f (z-1) := by
  rw [degreeStep, total_map, degreeStep]
  apply total_congr_on
  intro d _
  congr 1
  omega

/-- Signed coefficient of the selected leaf slice. -/
def spiderSliceCoefficient (root : Bool) (m r : Nat) : Nat :=
  degreeProduct
    (pathDegrees (if root then 2 else 3) :: List.replicate (m-1) (pathDegrees (if root then 4 else 5)))
    (fun z => if z = 0 then 1 else 0) ((r : Int) - 1 - (root.toNat : Int))

theorem leaf_star_slice_coefficient (root : Bool) (r : Nat) (j : Fin m) :
    (select (Spider.star r (.leaf j)) (fun A => A.centre = root)).length =
      spiderSliceCoefficient root m r := by
  rw [leafLifts_slice, ← count_length, count, leafLifts, total_map, spiderSliceCoefficient]
  let f : Int → Nat := fun z => if z = 0 then 1 else 0
  have hcount :
      total (choiceVectors (leafChoices root) m (fun i => decide (i = j)))
        (fun a => indicator ((⟨root,a⟩ : Spider.Config m).rank = r)) =
      total (choiceVectors (leafChoices root) m (fun i => decide (i = j)))
        (fun a => f ((r : Int) - (root.toNat : Int) - (vectorSize Spider.Arm.size a : Int))) := by
    apply total_congr_on
    intro a _
    classical
    unfold f indicator
    have he : (⟨root,a⟩ : Spider.Config m).rank = r ↔
        (r : Int) - (root.toNat : Int) - (vectorSize Spider.Arm.size a : Int) = 0 := by
      change root.toNat + vectorSize Spider.Arm.size a = r ↔ _
      omega
    simp [he]
  rw [hcount, choiceVectors_degrees]
  have hperm := degreeProduct_perm (degrees_leaf_perm root j) f
  rw [hperm, leafChoices_fixed_degrees, leafChoices_free_degrees, degreeProduct, degreeProduct,
    degreeStep_succ]
  congr 1
  omega

/-- Exact leaf star formula: [x^(r-1)] P3 P5^(m-1) plus
[x^(r-2)] P2 P4^(m-1). The degree extraction treats negative indices as zero. -/
theorem leaf_star_coefficient (r : Nat) (j : Fin m) :
    (Spider.star r (.leaf j)).length =
      degreeProduct (pathDegrees 3 :: List.replicate (m-1) (pathDegrees 5))
        (fun z => if z = 0 then 1 else 0) ((r : Int)-1) +
      degreeProduct (pathDegrees 2 :: List.replicate (m-1) (pathDegrees 4))
        (fun z => if z = 0 then 1 else 0) ((r : Int)-2) := by
  rw [leaf_star_split]
  rw [leaf_star_slice_coefficient false r j, leaf_star_slice_coefficient true r j]
  have h : (r : Int) - 1 - 1 = (r : Int) - 2 := by omega
  simp [spiderSliceCoefficient, h]

end DepthFive
