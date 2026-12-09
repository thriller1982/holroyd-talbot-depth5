module

public import DepthFive.EndpointCompletion

@[expose] public section

namespace DepthFive
open PairSeat

private theorem endArm_shape_ne_middle (p : TraceArm) :
    (endArm p).shape ≠ .middle := by
  rcases p with ⟨a,c,l⟩
  cases a <;> cases c <;> cases l <;> decide

private theorem endArm_size (p : TraceArm) : (endArm p).size = p.endRank := by
  rcases p with ⟨a,c,l⟩
  cases a <;> cases l <;> rfl

theorem endProject_pure (P : Trace m) : PairSeat.Pure (endProject P) := by
  refine ⟨rfl, ?_⟩
  apply PairSeat.count_zero
  intro i _
  exact endArm_shape_ne_middle (P i)

theorem endProject_seats_le_traceRank (P : Trace m) :
    PairSeat.seats (endProject P) ≤ traceRank P := by
  rw [← PairSeat.pure_rank (endProject_pure P)]
  change 0 + total (indices m) (fun i => (endArm (P i)).size) ≤ _
  rw [Nat.zero_add]
  apply total_mono
  intro i _
  rw [endArm_size]
  unfold TraceArm.endRank TraceArm.rank
  omega

theorem endProject_seats_le_rank (A : Spider.Config m) :
    PairSeat.seats (endProject (project A)) ≤ A.rank := by
  apply Nat.le_trans (endProject_seats_le_traceRank (project A))
  unfold traceRank Spider.Config.rank
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply total_mono
  intro i _
  rcases A with ⟨b,f⟩
  cases b <;> cases h : f i <;> simp only [project, h] <;> decide

theorem endProject_left_iff (P : Trace m) (j : Fin m) :
    (endProject P).Has (.a j) ↔ (P j).left = true := by
  change (endArm (P j)).hasA ↔ _
  rcases h : P j with ⟨a,c,l⟩
  cases a <;> cases l <;> simp [endArm, PairSeat.Arm.hasA]

theorem endProject_intersects {P Q : Trace m}
    (h : ∃ i : Fin m, ((P i).left = true ∧ (Q i).left = true) ∨
      ((P i).right = true ∧ (Q i).right = true)) :
    (endProject P).EndpointMeets (endProject Q) := by
  obtain ⟨i, hleft | hright⟩ := h
  · exact ⟨.a i, (endProject_left_iff P i).mpr hleft.1,
      (endProject_left_iff Q i).mpr hleft.2⟩
  · exact ⟨.leaf i, (endProject_leaf_iff P i).mpr hright.1,
      (endProject_leaf_iff Q i).mpr hright.2⟩

theorem endProject_eq_iff {P Q : Trace m} :
    endProject P = endProject Q ↔
      ∀ i, (P i).left = (Q i).left ∧ (P i).right = (Q i).right := by
  constructor
  · intro h i
    have hl : (endProject P).Has (.a i) ↔ (endProject Q).Has (.a i) := by rw [h]
    have hr : (endProject P).Has (.leaf i) ↔ (endProject Q).Has (.leaf i) := by rw [h]
    have el := (endProject_left_iff P i).symm.trans (hl.trans (endProject_left_iff Q i))
    have er := (endProject_leaf_iff P i).symm.trans (hr.trans (endProject_leaf_iff Q i))
    exact ⟨Bool.eq_iff_iff.mpr el, Bool.eq_iff_iff.mpr er⟩
  · intro h
    refine PairSeat.Config.eq_of_centre_arm (A := endProject P) (B := endProject Q) rfl ?_
    intro i
    change endArm (P i) = endArm (Q i)
    unfold endArm
    rw [(h i).1, (h i).2]

end DepthFive
