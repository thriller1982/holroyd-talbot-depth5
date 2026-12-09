module

public import DepthFive.GraphShift
public import DepthFive.Trace

@[expose] public section

namespace DepthFive
open Spider
open Spider.Config

namespace CrossCentre

def armBA : Arm → Arm
  | .b => .a
  | .bd => .ad
  | .bl => .al
  | s => s

def armAB : Arm → Arm
  | .a => .b
  | .ad => .bd
  | .al => .bl
  | s => s

def eligible (i : Fin m) (A : Config m) : Prop :=
  A.centre = false ∧ A.Has (.b i)

def swap (i : Fin m) (A : Config m) : Config m :=
  A.update i (armBA (A.arm i))

theorem a_absent {A : Config m} {i : Fin m} (h : A.Has (.b i)) : ¬ A.Has (.a i) := by
  cases hs : A.arm i <;> simp [Has,hs,Arm.hasA,Arm.hasB] at h ⊢

theorem swap_has_a {A : Config m} {i : Fin m} (h : A.Has (.b i)) :
    (swap i A).Has (.a i) := by
  cases hs : A.arm i <;>
    simp [Has,swap,hs,armBA,Arm.hasA,Arm.hasB] at h ⊢

theorem swap_no_b (A : Config m) (i : Fin m) : ¬ (swap i A).Has (.b i) := by
  cases hs : A.arm i <;> simp [Has,swap,hs,armBA,Arm.hasB]

theorem swap_inj {A B : Config m} {i : Fin m} (ha : eligible i A) (hb : eligible i B)
    (h : swap i A = swap i B) : A = B := by
  have inv (s : Arm) : s.hasB → armAB (armBA s) = s := by
    cases s <;> simp [armBA,armAB,Arm.hasB]
  apply eq_of_centre_arm (ha.1.trans hb.1.symm)
  intro j
  have hj := congrArg (fun C : Config m => C.arm j) h
  by_cases he : j = i
  · subst j
    have hh : armBA (A.arm i) = armBA (B.arm i) := by simpa [swap] using hj
    exact (inv _ ha.2).symm.trans ((congrArg armAB hh).trans (inv _ hb.2))
  · simpa [swap,Spider.Config.update_other _ _ _ _ he] using hj

theorem swap_valid {A : Config m} {i : Fin m} (ha : eligible i A) :
    (swap i A).Independent ∧ (swap i A).rank = A.rank := by
  constructor
  · intro h
    change A.centre = true at h
    simp [ha.1] at h
  · have hs : (armBA (A.arm i)).size = (A.arm i).size := by
      cases A.arm i <;> rfl
    have h := update_rank A i (armBA (A.arm i))
    rw [hs] at h
    exact Nat.add_right_cancel h

/-- At stage k only the first k arms have replaced or removed their b label.
Outer labels, including the center, remain; d labels are always absent. -/
def seen (k : Nat) (A : Config m) : Vertex m → Prop
  | .centre => A.Has .centre
  | .a i => A.Has (.a i) ∨ (i.val < k ∧ A.centre = true ∧ A.Has (.b i))
  | .b i => k ≤ i.val ∧ A.Has (.b i)
  | .c i => A.Has (.c i)
  | .d _ => False
  | .leaf i => A.Has (.leaf i)

def Intersects (k : Nat) (F : Family m) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∃ v, seen k A v ∧ seen k B v

theorem seen_a_old (A : Config m) (i : Fin m) :
    seen i.val A (.a i) ↔ A.Has (.a i) := by simp [seen]

theorem seen_b_old (A : Config m) (i : Fin m) :
    seen i.val A (.b i) ↔ A.Has (.b i) := by simp [seen]

theorem seen_a_new (A : Config m) (i : Fin m) :
    seen (i.val+1) A (.a i) ↔ A.Has (.a i) ∨ (A.centre = true ∧ A.Has (.b i)) := by
  simp [seen]

theorem seen_b_new (A : Config m) (i : Fin m) :
    ¬ seen (i.val+1) A (.b i) := by
  intro h
  change i.val + 1 ≤ i.val ∧ A.Has (.b i) at h
  omega

theorem seen_step_away (A : Config m) (i : Fin m) (v : Vertex m)
    (ha : v ≠ .a i) (hb : v ≠ .b i) :
    seen (i.val+1) A v ↔ seen i.val A v := by
  cases v with
  | centre => rfl
  | a j =>
    have hj : j.val ≠ i.val := fun h => ha (congrArg Vertex.a (Fin.ext h))
    have ht : (j.val < i.val+1) = (j.val < i.val) := propext (by omega)
    simp only [seen, ht]
  | b j =>
    have hj : j.val ≠ i.val := fun h => hb (congrArg Vertex.b (Fin.ext h))
    have ht : (i.val+1 ≤ j.val) = (i.val ≤ j.val) := propext (by omega)
    simp only [seen, ht]
  | c _ => rfl
  | d _ => rfl
  | leaf _ => rfl

theorem seen_swap_away (A : Config m) (i : Fin m) (v : Vertex m)
    (ha : v ≠ .a i) (hb : v ≠ .b i) (k : Nat) :
    seen k (swap i A) v ↔ seen k A v := by
  cases v with
  | centre => rfl
  | a j =>
    have he : j ≠ i := fun h => ha (congrArg Vertex.a h)
    simp [seen,Has,swap,Spider.Config.update,he]
  | b j =>
    have he : j ≠ i := fun h => hb (congrArg Vertex.b h)
    simp [seen,Has,swap,Spider.Config.update,he]
  | c j =>
    by_cases he : j = i
    · subst j
      cases hs : A.arm i <;> simp [seen,Has,swap,hs,armBA,Arm.hasC]
    · simp [seen,Has,swap,he]
  | d _ => rfl
  | leaf j =>
    by_cases he : j = i
    · subst j
      cases hs : A.arm i <;> simp [seen,Has,swap,hs,armBA,Arm.hasLeaf]
    · simp [seen,Has,swap,he]

/-- Every old label other than the processed b remains visible. -/
theorem lift_label (F : Family m) (i : Fin m) (A : Config m)
    (v : Vertex m) (hb : v ≠ .b i) (hv : seen i.val A v) :
    seen (i.val+1) (moved F (eligible i) (swap i) A) v := by
  classical
  by_cases ha : v = .a i
  · subst v
    have hA := (seen_a_old A i).mp hv
    have hn : ¬ (eligible i A ∧ swap i A ∉ F) := fun h => a_absent h.1.2 hA
    rw [moved, if_neg hn, seen_a_new]
    exact .inl hA
  · unfold moved
    split
    · exact (seen_step_away _ i v ha hb).mpr ((seen_swap_away A i v ha hb _).mpr hv)
    · exact (seen_step_away A i v ha hb).mpr hv

/-- If a source has the processed b label but its output lacks the new
a label, it is an unrooted retained source whose alternate is already present. -/
theorem missing_a_has_clone (F : Family m) (i : Fin m) (A : Config m)
    (hb : A.Has (.b i))
    (hna : ¬ seen (i.val+1) (moved F (eligible i) (swap i) A) (.a i)) :
    swap i A ∈ F := by
  classical
  have hc : A.centre = false := by
    cases h : A.centre
    · rfl
    · have hnot : ¬ (eligible i A ∧ swap i A ∉ F) := fun hh => by
        have hbad : A.centre = false := hh.1.1
        rw [h] at hbad
        cases hbad
      rw [moved, if_neg hnot, seen_a_new] at hna
      exact False.elim (hna (.inr ⟨h,hb⟩))
  apply Classical.byContradiction
  intro hn
  rw [moved, if_pos (show eligible i A ∧ swap i A ∉ F from ⟨⟨hc,hb⟩,hn⟩), seen_a_new] at hna
  exact hna (.inl (swap_has_a hb))

theorem step_intersects {F : Family m} (i : Fin m) (hf : Intersects i.val F) :
    Intersects (i.val+1) (shrink F (eligible i) (swap i)) := by
  classical
  have recover {A B : Config m} (hB : B ∈ F)
      (ha : A.Has (.b i)) (hb : B.Has (.b i))
      (hna : ¬ seen (i.val+1) (moved F (eligible i) (swap i) A) (.a i)) :
      ∃ v, seen (i.val+1) (moved F (eligible i) (swap i) A) v ∧
        seen (i.val+1) (moved F (eligible i) (swap i) B) v := by
    obtain ⟨v,hvA,hvB⟩ := hf (swap i A) (missing_a_has_clone F i A ha hna) B hB
    have hneA : v ≠ .a i := by
      intro he
      subst v
      exact a_absent hb ((seen_a_old B i).mp hvB)
    have hneB : v ≠ .b i := by
      intro he
      subst v
      exact swap_no_b A i ((seen_b_old _ i).mp hvA)
    exact ⟨v,lift_label F i A v hneB ((seen_swap_away A i v hneA hneB _).mp hvA),
      lift_label F i B v hneB hvB⟩
  intro C hC D hD
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hC
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hD
  obtain ⟨v,hvA,hvB⟩ := hf A hA B hB
  by_cases he : v = .b i
  · subst v
    have hBA := (seen_b_old A i).mp hvA
    have hBB := (seen_b_old B i).mp hvB
    by_cases hAN : seen (i.val+1) (moved F (eligible i) (swap i) A) (.a i)
    · by_cases hBN : seen (i.val+1) (moved F (eligible i) (swap i) B) (.a i)
      · exact ⟨.a i,hAN,hBN⟩
      · obtain ⟨v,hvB,hvA⟩ := recover hA hBB hBA hBN
        exact ⟨v,hvA,hvB⟩
    · exact recover hB hBA hBB hAN
  · exact ⟨v,lift_label F i A v he hvA,lift_label F i B v he hvB⟩

theorem from_dFree (F : Family m) (hD : DStable F)
    (hRel : ∀ A∈F, ∀ B∈F, A.Meets B) : Intersects 0 F := by
  intro A hA B hB
  obtain ⟨v,hv,hvA,hvB⟩ := dFree_meets hD hRel hA hB
  refine ⟨v,?_⟩
  cases v with
  | centre => exact ⟨hvA,hvB⟩
  | a i => exact ⟨.inl hvA,.inl hvB⟩
  | b i => exact ⟨⟨Nat.zero_le _,hvA⟩,⟨Nat.zero_le _,hvB⟩⟩
  | c i => exact ⟨hvA,hvB⟩
  | d i => exact False.elim (hv i rfl)
  | leaf i => exact ⟨hvA,hvB⟩

theorem terminal_left (A : Config m) (hA : A.Independent) (i : Fin m)
    (h : seen m A (.a i)) : (project A i).left = true := by
  change A.Has (.a i) ∨ (i.val < m ∧ A.centre=true ∧ A.Has (.b i)) at h
  cases hc : A.centre
  · have ha : (A.arm i).hasA := by simpa [Has,hc] using h
    simp [project,hc,ha]
  · have hb : (A.arm i).hasB := by simpa [Has,hc,hA hc i,i.isLt] using h
    simp [project,hc,hb]

theorem finish {A B : Config m} (hiA : A.Independent) (hiB : B.Independent)
    (h : ∃ v, seen m A v ∧ seen m B v) :
    (A.centre = true ∧ B.centre = true) ∨ traceMeets (project A) (project B) := by
  obtain ⟨v,hvA,hvB⟩ := h
  cases v with
  | centre => exact .inl ⟨hvA,hvB⟩
  | a i => exact .inr ⟨.left i,terminal_left A hiA i hvA,terminal_left B hiB i hvB⟩
  | b i =>
    have hc : m ≤ i.val := hvA.1
    exact False.elim ((Nat.not_le_of_lt i.isLt) hc)
  | c i =>
    exact .inr ⟨.middle i,by simpa [onTrace,project,seen,Has] using hvA,by simpa [onTrace,project,seen,Has] using hvB⟩
  | d i => exact False.elim hvA
  | leaf i =>
    exact .inr ⟨.right i,by simpa [onTrace,project,seen,Has] using hvA,by simpa [onTrace,project,seen,Has] using hvB⟩

end CrossCentre

/-- The two raw centre states are projected to the same three labels per arm.
The shifted representatives remain distinct independent sets at rank r;
their intersection invariant is on the projected labels. -/
theorem normalize_projection {F : Spider.Family m} {r : Nat} (hg : Spider.Good F r) :
    ∃ G : Spider.Family m, G.Nodup ∧ (∀ A∈G, A.Independent ∧ A.rank=r) ∧
      G.length = F.length ∧
      (∀ A∈G, ∀ B∈G, (A.centre=true ∧ B.centre=true) ∨ traceMeets (project A) (project B)) := by
  obtain ⟨G0,hg0,hl0,hD⟩ := Spider.normalizeD hg
  have stages (k : Nat) (hk : k ≤ m) :
      ∃ G : Family m, G.Nodup ∧ (∀ A∈G, A.Independent ∧ A.rank=r) ∧
        G.length = F.length ∧ CrossCentre.Intersects k G := by
    induction k with
    | zero => exact ⟨G0,hg0.1,hg0.2.1,hl0,CrossCentre.from_dFree G0 hD hg0.2.2⟩
    | succ k ih =>
      have hkm : k < m := Nat.lt_of_succ_le hk
      let i : Fin m := ⟨k,hkm⟩
      obtain ⟨G,hn,hv,hl,hI⟩ := ih (Nat.le_of_lt hkm)
      have hw := Spider.shrink_wellformed hn hv
        (fun ha hb he => CrossCentre.swap_inj (i := i) ha hb he)
        (fun A _ ha => CrossCentre.swap_valid (i := i) (A := A) ha)
      exact ⟨_,hw.1,hw.2,(Spider.shrink_length G _ _).trans hl,
        CrossCentre.step_intersects i hI⟩
  obtain ⟨G,hn,hv,hl,hI⟩ := stages m (Nat.le_refl _)
  exact ⟨G,hn,hv,hl,fun A hA B hB => CrossCentre.finish (hv A hA).1 (hv B hB).1 (hI A hA B hB)⟩

end DepthFive
