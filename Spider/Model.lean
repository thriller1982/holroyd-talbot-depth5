module

public import Paired.Enumeration

@[expose] public section

namespace Spider
open PairSeat

inductive Arm where
  | empty | a | b | c | d | leaf | ac | ad | al | bd | bl | cl | acl
  deriving DecidableEq, Repr

inductive Vertex (m : Nat) where
  | centre
  | a (i : Fin m)
  | b (i : Fin m)
  | c (i : Fin m)
  | d (i : Fin m)
  | leaf (i : Fin m)
  deriving DecidableEq, Repr

def Edge : Vertex m → Vertex m → Prop
  | .centre, .a _ => True
  | .a _, .centre => True
  | .a i, .b j => i = j
  | .b i, .a j => i = j
  | .b i, .c j => i = j
  | .c i, .b j => i = j
  | .c i, .d j => i = j
  | .d i, .c j => i = j
  | .d i, .leaf j => i = j
  | .leaf i, .d j => i = j
  | _, _ => False

def Arm.hasA : Arm → Prop
  | .a | .ac | .ad | .al | .acl => True
  | _ => False

def Arm.hasB : Arm → Prop
  | .b | .bd | .bl => True
  | _ => False

def Arm.hasC : Arm → Prop
  | .c | .ac | .cl | .acl => True
  | _ => False

def Arm.hasD : Arm → Prop
  | .d | .ad | .bd => True
  | _ => False

def Arm.hasLeaf : Arm → Prop
  | .leaf | .al | .bl | .cl | .acl => True
  | _ => False

instance (s : Arm) : Decidable s.hasA := by cases s <;> unfold Arm.hasA <;> infer_instance
instance (s : Arm) : Decidable s.hasB := by cases s <;> unfold Arm.hasB <;> infer_instance
instance (s : Arm) : Decidable s.hasC := by cases s <;> unfold Arm.hasC <;> infer_instance
instance (s : Arm) : Decidable s.hasD := by cases s <;> unfold Arm.hasD <;> infer_instance
instance (s : Arm) : Decidable s.hasLeaf := by cases s <;> unfold Arm.hasLeaf <;> infer_instance

def Arm.size : Arm → Nat
  | .empty => 0
  | .ac | .ad | .al | .bd | .bl | .cl => 2
  | .acl => 3
  | _ => 1

def Arm.leafCount : Arm → Nat
  | .leaf | .al | .bl | .cl | .acl => 1
  | _ => 0

def Arm.listing : Listing Arm where
  items := [.empty, .a, .b, .c, .d, .leaf, .ac, .ad, .al, .bd, .bl, .cl, .acl]
  nodup := by decide
  full := by intro x; cases x <;> decide

structure Config (m : Nat) where
  centre : Bool
  arm : Fin m → Arm

namespace Config

def Has (A : Config m) : Vertex m → Prop
  | .centre => A.centre = true
  | .a i => (A.arm i).hasA
  | .b i => (A.arm i).hasB
  | .c i => (A.arm i).hasC
  | .d i => (A.arm i).hasD
  | .leaf i => (A.arm i).hasLeaf

def Independent (A : Config m) : Prop :=
  A.centre = true → ∀ i, ¬ (A.arm i).hasA

def rank (A : Config m) : Nat :=
  A.centre.toNat + total (indices m) (fun i => (A.arm i).size)

def leaves (A : Config m) : Nat :=
  total (indices m) (fun i => (A.arm i).leafCount)

def Meets (A B : Config m) : Prop := ∃ v, A.Has v ∧ B.Has v

theorem independent_iff_edge (A : Config m) :
    A.Independent ↔ ∀ u v, A.Has u → A.Has v → ¬ Edge u v := by
  constructor
  · intro h u v hu hv he
    cases u <;> cases v <;> simp only [Edge] at he
    · exact h hu _ hv
    · exact h hv _ hu
    all_goals
      subst_vars
      simp only [Has] at hu hv
      rename_i i
      cases hstate : A.arm i <;>
        simp_all [Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasD, Arm.hasLeaf]
  · intro h hc i ha
    exact h .centre (.a i) hc ha trivial

def update (A : Config m) (i : Fin m) (s : Arm) : Config m :=
  ⟨A.centre, fun j => if j = i then s else A.arm j⟩

@[simp] theorem update_at (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).arm i = s := by simp [update]

@[simp] theorem update_other (A : Config m) (i j : Fin m) (s : Arm) (h : j ≠ i) :
    (A.update i s).arm j = A.arm j := by simp [update, h]

theorem update_rank (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).rank + (A.arm i).size = A.rank + s.size := by
  have h := total_replace (f := fun j => (A.update i s |>.arm j).size)
    (g := fun j => (A.arm j).size) (nodup_indices m) (mem_indices i)
    (fun j hj => congrArg Arm.size (A.update_other i j s hj))
  simp only [update_at] at h
  unfold rank
  change A.centre.toNat + _ + _ = A.centre.toNat + _ + _
  omega

theorem update_leaves (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).leaves + (A.arm i).leafCount = A.leaves + s.leafCount := by
  simpa only [leaves, update_at] using
    (total_replace (f := fun j => (A.update i s |>.arm j).leafCount)
      (g := fun j => (A.arm j).leafCount) (nodup_indices m) (mem_indices i)
      (fun j hj => congrArg Arm.leafCount (A.update_other i j s hj)))

theorem eq_of_centre_arm {A B : Config m} (hc : A.centre = B.centre)
    (ha : ∀ i, A.arm i = B.arm i) : A = B := by
  cases A; cases B
  cases hc; cases funext ha
  rfl

def listing (m : Nat) : Listing (Config m) :=
  (Listing.bool.prod (Arm.listing.functions m)).image
    (fun p => ⟨p.1,p.2⟩) (fun a => (a.centre,a.arm)) (fun _ => rfl) (fun _ => rfl)

def ofSet (S : Vertex m → Prop) [DecidablePred S] : Config m :=
  ⟨decide (S .centre), fun i =>
    if S (.a i) then
      if S (.c i) then
        if S (.leaf i) then .acl else .ac
      else if S (.d i) then .ad else if S (.leaf i) then .al else .a
    else if S (.b i) then
      if S (.d i) then .bd else if S (.leaf i) then .bl else .b
    else if S (.c i) then
      if S (.leaf i) then .cl else .c
    else if S (.d i) then .d else if S (.leaf i) then .leaf else .empty⟩

private theorem arm_ofSet (S : Vertex m → Prop) [DecidablePred S]
    (hs : ∀ u v, S u → S v → ¬ Edge u v) (i : Fin m) :
    (((ofSet S).arm i).hasA ↔ S (.a i)) ∧
    (((ofSet S).arm i).hasB ↔ S (.b i)) ∧
    (((ofSet S).arm i).hasC ↔ S (.c i)) ∧
    (((ofSet S).arm i).hasD ↔ S (.d i)) ∧
    (((ofSet S).arm i).hasLeaf ↔ S (.leaf i)) := by
  have hab (ha : S (.a i)) (hb : S (.b i)) : False := hs _ _ ha hb rfl
  have hbc (hb : S (.b i)) (hc : S (.c i)) : False := hs _ _ hb hc rfl
  have hcd (hc : S (.c i)) (hd : S (.d i)) : False := hs _ _ hc hd rfl
  have hdl (hd : S (.d i)) (hl : S (.leaf i)) : False := hs _ _ hd hl rfl
  by_cases ha : S (.a i) <;> by_cases hb : S (.b i) <;>
    by_cases hc : S (.c i) <;> by_cases hd : S (.d i) <;> by_cases hl : S (.leaf i) <;>
    simp_all [ofSet, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasD, Arm.hasLeaf]

theorem has_ofSet (S : Vertex m → Prop) [DecidablePred S]
    (hS : ∀ u v, S u → S v → ¬ Edge u v) (v : Vertex m) :
    (ofSet S).Has v ↔ S v := by
  cases v with
  | centre => simp [Has, ofSet]
  | a i => exact (arm_ofSet S hS i).1
  | b i => exact (arm_ofSet S hS i).2.1
  | c i => exact (arm_ofSet S hS i).2.2.1
  | d i => exact (arm_ofSet S hS i).2.2.2.1
  | leaf i => exact (arm_ofSet S hS i).2.2.2.2

theorem positive_rank_has_vertex {A : Config m} (hr : 0 < A.rank) : ∃ v, A.Has v := by
  classical
  apply Classical.byContradiction
  intro hn
  have hc : A.centre = false := Bool.eq_false_iff.mpr (fun h => hn ⟨.centre, h⟩)
  have ha (i : Fin m) : A.arm i = .empty := by
    have h₁ := fun h : A.Has (.a i) => hn ⟨.a i, h⟩
    have h₂ := fun h : A.Has (.b i) => hn ⟨.b i, h⟩
    have h₃ := fun h : A.Has (.c i) => hn ⟨.c i, h⟩
    have h₄ := fun h : A.Has (.d i) => hn ⟨.d i, h⟩
    have h₅ := fun h : A.Has (.leaf i) => hn ⟨.leaf i, h⟩
    cases h : A.arm i <;> simp_all [Has, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasD, Arm.hasLeaf]
  simp [rank, hc, Bool.toNat, ha, Arm.size, total_const] at hr

end Config

abbrev Family (m : Nat) := List (Config m)

noncomputable def rankSets (m r : Nat) : Family m :=
  select (Config.listing m).items (fun A => A.Independent ∧ A.rank = r)

noncomputable def star (r : Nat) (v : Vertex m) : Family m :=
  select (rankSets m r) (fun A => A.Has v)

theorem rankSets_mem {A : Config m} : A ∈ rankSets m r ↔ A.Independent ∧ A.rank = r := by
  rw [rankSets, mem_select]
  exact ⟨And.right, fun h => ⟨(Config.listing m).full A, h⟩⟩

theorem star_mem {A : Config m} {v : Vertex m} : A ∈ star r v ↔
    A.Independent ∧ A.rank = r ∧ A.Has v := by
  rw [star, mem_select, rankSets_mem, and_assoc]

theorem star_nodup (r : Nat) (v : Vertex m) : (star r v).Nodup :=
  nodup_select (nodup_select (Config.listing m).nodup _) _

theorem rankSets_nodup (m r : Nat) : (rankSets m r).Nodup :=
  nodup_select (Config.listing m).nodup _

end Spider
