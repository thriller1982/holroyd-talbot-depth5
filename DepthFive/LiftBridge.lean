module

public import DepthFive.Unrooted
public import DepthFive.EndpointCompletion
public import DepthFive.EndModel

@[expose] public section

namespace DepthFive
open PairSeat

def MiddleFibre (J : List (Fin m)) (P Q : Trace m) : Prop :=
  (∀ i, (P i).left = (Q i).left ∧ (P i).right = (Q i).right) ∧
    ∀ i, i ∉ J → (P i).middle = (Q i).middle

theorem middleFibre_nil (P Q : Trace m) : MiddleFibre [] P Q ↔ P = Q := by
  constructor
  · intro h
    funext i
    obtain ⟨hl,hr⟩ := h.1 i
    have hm := h.2 i (by simp)
    rcases hp : P i with ⟨a,c,l⟩
    rcases hq : Q i with ⟨u,v,w⟩
    simp only [hp,hq] at hl hr hm
    subst u; subst v; subst w; rfl
  · intro h
    subst Q
    exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl⟩

theorem middleFibre_cons {i : Fin m} {J : List (Fin m)} (hi : i ∉ J) (P Q : Trace m) (b : Bool) :
    MiddleFibre J (setMid P i b) Q ↔ MiddleFibre (i::J) P Q ∧ (Q i).middle = b := by
  have ends (k : Fin m) : ((setMid P i b k).left = (P k).left) ∧
      ((setMid P i b k).right = (P k).right) := by
    by_cases h : k = i
    · subst k; simp [setMid,midArm]
    · simp [setMid,h]
  constructor
  · intro h
    refine ⟨⟨fun k => ⟨(ends k).1.symm.trans (h.1 k).1,
      (ends k).2.symm.trans (h.1 k).2⟩,?_⟩,?_⟩
    · intro k hk
      have hki : k ≠ i := fun he => hk (he ▸ List.Mem.head J)
      have hkj : k ∉ J := fun hj => hk (.tail i hj)
      simpa [setMid,hki] using h.2 k hkj
    · have hq := h.2 i hi
      rw [mid_pos_set] at hq
      exact hq.symm
  · intro ⟨h,hq⟩
    refine ⟨fun k => ⟨(ends k).1.trans (h.1 k).1,
      (ends k).2.trans (h.1 k).2⟩,?_⟩
    intro k hk
    by_cases hh : k = i
    · subst k; rw [mid_pos_set,hq]
    · have hn : k ∉ i :: J := fun he => (List.mem_cons.mp he).elim hh hk
      simpa [setMid,hh] using h.2 k hn

theorem liftWeight_exact (r : Nat) (J : List (Fin m)) (hJ : J.Nodup) (P : Trace m) :
    liftWeight r J P =
      total (select (traceListing m).items (MiddleFibre J P)) (w0 r) := by
  classical
  induction J generalizing P with
  | nil =>
    change w0 r P = _
    have hperm : (select (traceListing m).items (MiddleFibre [] P)).Perm [P] := by
      apply perm_of_mem_iff (nodup_select (traceListing m).nodup _) (by simp)
      intro Q
      simp only [mem_select, List.mem_singleton, middleFibre_nil]
      exact ⟨fun h => h.2.symm,fun h => ⟨(traceListing m).full Q,h.symm⟩⟩
    rw [total_perm hperm]
    simp
  | cons i J ih =>
    have hN := List.nodup_cons.mp hJ
    rw [liftWeight,ih hN.2,ih hN.2]
    simp only [total_select]
    rw [← total_add]
    apply total_congr_on
    intro Q _
    rw [show indicator (MiddleFibre J (setMid P i false) Q) =
      indicator (MiddleFibre (i::J) P Q ∧ (Q i).middle = false) from
      congrArg indicator (propext (middleFibre_cons hN.1 P Q false))]
    rw [show indicator (MiddleFibre J (setMid P i true) Q) =
      indicator (MiddleFibre (i::J) P Q ∧ (Q i).middle = true) from
      congrArg indicator (propext (middleFibre_cons hN.1 P Q true))]
    by_cases hh : MiddleFibre (i::J) P Q <;> cases he : (Q i).middle <;> simp [indicator,hh,he]

theorem liftWeight_full (r : Nat) (P : Trace m) :
    liftWeight r (indices m) P = (endpointComplete false r (endProject P)).length := by
  rw [liftWeight_exact r _ (nodup_indices m), endpointComplete_split]
  have hpred (Q : Trace m) : MiddleFibre (indices m) P Q ↔ endProject Q = endProject P := by
    rw [eq_comm, endProject_eq_iff]
    exact ⟨And.left,fun h => ⟨h,fun i hi => False.elim (hi (mem_indices i))⟩⟩
  have he : MiddleFibre (indices m) P = (fun Q => endProject Q = endProject P) := by
    funext Q
    exact propext (hpred Q)
  simp only [he,Bool.false_eq_true,if_false]

end DepthFive
