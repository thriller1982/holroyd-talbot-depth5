module

public import DepthFive.Trace
public import DepthFive.Binomial
public import DepthFive.Shift
public import DepthFive.WeightedErase

@[expose] public section

namespace DepthFive

open PairSeat

def unrootedWeight (r : Nat) (P : Trace m) : Nat :=
  binom (B P + D P) ((r : Int) - traceRank P)

def tweakArm (P : Trace m) (i : Fin m) (f : TraceArm → TraceArm) : Trace m :=
  update P i (f (P i))

@[simp] theorem tweak_at (P : Trace m) (i : Fin m) (f : TraceArm → TraceArm) :
    tweakArm P i f i = f (P i) := update_at P i _

@[simp] theorem tweak_other (P : Trace m) (i j : Fin m) (f : TraceArm → TraceArm) (h : j ≠ i) :
    tweakArm P i f j = P j := update_other P i j _ h

theorem tweak_comm {i j : Fin m} (h : j ≠ i) (P : Trace m) (f g : TraceArm → TraceArm) :
    tweakArm (tweakArm P j g) i f = tweakArm (tweakArm P i f) j g := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [Ne.symm h]
  · by_cases hj : k = j
    · subst k
      simp [h]
    · simp [hi, hj]

def midArm (b : Bool) (x : TraceArm) : TraceArm := { x with middle := b }

def setMid (P : Trace m) (i : Fin m) (b : Bool) : Trace m :=
  tweakArm P i (midArm b)

def endLabel (i : Fin m) (b : Bool) : Label m := if b then .right i else .left i

def swapMidArm (b : Bool) (x : TraceArm) : TraceArm :=
  ⟨if b then x.left else true, false, if b then true else x.right⟩

def swapMid (i : Fin m) (b : Bool) (P : Trace m) : Trace m :=
  tweakArm P i (swapMidArm b)

def eligibleMid (i : Fin m) (b : Bool) (P : Trace m) : Prop :=
  onTrace P (.middle i) ∧ ¬ onTrace P (endLabel i b)

def MidClean (J : List (Fin m)) (P : Trace m) : Prop :=
  ∀ i ∈ J, (P i).middle = false

/-- Summing over the missing middle labels, one Bernoulli branch per label. -/
def liftWeight (r : Nat) : List (Fin m) → Trace m → Nat
  | [], P => unrootedWeight r P
  | i :: J, P => liftWeight r J (setMid P i false) + liftWeight r J (setMid P i true)

theorem mid_pos_set (P : Trace m) (i : Fin m) (b : Bool) :
    (setMid P i b i).middle = b := by simp [setMid, midArm]

theorem mid_set_same (P : Trace m) (i : Fin m) {b : Bool} (h : (P i).middle = b) :
    setMid P i b = P := by
  funext j
  by_cases hij : j = i
  · subst j
    simp only [setMid, tweak_at]
    rcases he : P i with ⟨a,c,l⟩
    have hh : c = b := by simpa [he] using h
    simp [midArm, hh]
  · exact tweak_other P i j _ hij

theorem mid_set_twice (P : Trace m) (i : Fin m) (b c : Bool) :
    setMid (setMid P i b) i c = setMid P i c := by
  funext j
  by_cases hij : j = i
  · subst j; simp [setMid, midArm]
  · simp [setMid, hij]

theorem mid_erase_has (P : Trace m) (i : Fin m) (v : Label m) :
    onTrace (setMid P i false) v ↔ v ≠ .middle i ∧ onTrace P v := by
  cases v with
  | left j =>
    by_cases h : j = i
    · subst j; simp [onTrace, setMid, midArm]
    · simp [onTrace, setMid, h]
  | right j =>
    by_cases h : j = i
    · subst j; simp [onTrace, setMid, midArm]
    · simp [onTrace, setMid, h]
  | middle j =>
    by_cases h : j = i
    · subst j; simp [onTrace, setMid, midArm]
    · simp [onTrace, setMid, h]

theorem swap_mid_has (P : Trace m) (i : Fin m) (s : Bool)
    (v : Label m) :
    onTrace (swapMid i s P) v ↔ v = endLabel i s ∨ (v ≠ .middle i ∧ onTrace P v) := by
  cases s <;> cases v with
  | left j =>
    by_cases h : j = i
    · subst j; simp [onTrace, endLabel, swapMid, swapMidArm]
    · simp [onTrace, endLabel, swapMid, h]
  | right j =>
    by_cases h : j = i
    · subst j; simp [onTrace, endLabel, swapMid, swapMidArm]
    · simp [onTrace, endLabel, swapMid, h]
  | middle j =>
    by_cases h : j = i
    · subst j; simp [onTrace, endLabel, swapMid, swapMidArm]
    · simp [onTrace, endLabel, swapMid, h]

private theorem bool_false_of_not_true (b : Bool) (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

private theorem arm_ext {A B : TraceArm} (hl : A.left = B.left) (hm : A.middle = B.middle)
    (hr : A.right = B.right) : A = B := by
  cases A
  cases B
  cases hl
  cases hm
  cases hr
  rfl

theorem swap_mid_inj {i : Fin m} {s : Bool} {P Q : Trace m}
    (hp : eligibleMid i s P) (hq : eligibleMid i s Q)
    (he : swapMid i s P = swapMid i s Q) : P = Q := by
  funext j
  have H := congrFun he j
  by_cases hj : j = i
  · subst j
    apply arm_ext
    · cases s
      · have hlP : (P i).left = false := bool_false_of_not_true _ hp.2
        have hlQ : (Q i).left = false := bool_false_of_not_true _ hq.2
        exact hlP.trans hlQ.symm
      · simpa [swapMid, swapMidArm] using (congrArg TraceArm.left H)
    · exact hp.1.trans hq.1.symm
    · cases s
      · simpa [swapMid, swapMidArm] using (congrArg TraceArm.right H)
      · have hrP : (P i).right = false := bool_false_of_not_true _ hp.2
        have hrQ : (Q i).right = false := bool_false_of_not_true _ hq.2
        exact hrP.trans hrQ.symm
  · simpa only [swapMid, tweak_other _ _ _ _ hj] using H

private def cellBudget (x : TraceArm) : Nat := x.freeB + x.freeD + 2*x.rank

private theorem cell_budget_ge_two (x : TraceArm) : 2 ≤ cellBudget x := by
  rcases x with ⟨a,c,l⟩
  cases a <;> cases c <;> cases l <;> decide

private theorem total_cell_budget (P : Trace m) :
    total (indices m) (fun i => cellBudget (P i)) =
      B P + D P + 2*traceRank P := by
  simp only [cellBudget, total_add]
  rw [show (fun i : Fin m => 2 * (P i).rank) = (fun i => (P i).rank * 2)
    from funext (fun i => Nat.mul_comm _ _), total_scale]
  change B P + D P + traceRank P * 2 = _
  rw [Nat.mul_comm (traceRank P) 2]

private theorem cell_bonus (P : Trace m) (i : Fin m) :
    2*m + cellBudget (P i) ≤ B P + D P + 2*traceRank P + 2 := by
  let f := fun j : Fin m => if j = i then cellBudget (P i) else 2
  have t := total_replace (f := f) (g := fun _ => 2) (nodup_indices m) (mem_indices i)
    (fun j hj => by simp [f,hj])
  have hm := total_mono (xs := indices m) (f := f) (g := fun j => cellBudget (P j)) (fun j _ => by
    by_cases hj : j = i
    · subst j; simp [f]
    · simpa [f,hj] using cell_budget_ge_two (P j))
  have tt : total (indices m) f + 2 = m*2 + cellBudget (P i) := by
    simpa only [f, if_pos rfl, total_const, length_indices] using t
  rw [total_cell_budget] at hm
  omega

private theorem local_swap (x : TraceArm) (s : Bool) (hm : x.middle = true)
    (he : (if s then x.right else x.left) = false) :
    (swapMidArm s x).rank = x.rank ∧
      (swapMidArm s x).freeB + (swapMidArm s x).freeD ≥ x.freeB + x.freeD := by
  rcases x with ⟨a,c,l⟩
  cases a <;> cases c <;> cases l <;> cases s <;>
    simp_all [swapMidArm, TraceArm.rank, TraceArm.freeB, TraceArm.freeD, Bool.toNat]

theorem swap_mid_w0_mono (r : Nat) (P : Trace m) (i : Fin m) (s : Bool)
    (he : eligibleMid i s P) : unrootedWeight r P ≤ unrootedWeight r (swapMid i s P) := by
  have he' : (if s then (P i).right else (P i).left) = false := by
    cases s <;> exact bool_false_of_not_true _ he.2
  let a := swapMidArm s (P i)
  have hl := local_swap (P i) s he.1 he'
  have ht := update_traceRank P i a
  have hb := update_B P i a
  have hd := update_D P i a
  have hrank : traceRank (swapMid i s P) = traceRank P := by
    change traceRank (update P i a) = traceRank P
    have H := hl.1
    change a.rank = (P i).rank at H
    omega
  have hfree : B P + D P ≤ B (swapMid i s P) + D (swapMid i s P) := by
    change B P + D P ≤ B (update P i a) + D (update P i a)
    exact (by have h := hl.2; change (P i).freeB + (P i).freeD ≤ a.freeB + a.freeD at h; omega)
  unfold unrootedWeight
  rw [hrank]
  exact binom_mono hfree _

private theorem local_clear (x : TraceArm) (hm : x.middle = true) :
    (midArm false x).rank + 1 = x.rank ∧
      (midArm false x).freeB + (midArm false x).freeD =
        x.freeB + x.freeD + (2 - x.endRank) ∧
      cellBudget x = 2 + 2*x.endRank := by
  rcases x with ⟨a,c,l⟩
  cases a <;> cases c <;> cases l <;>
    simp_all [midArm, TraceArm.rank, TraceArm.freeB, TraceArm.freeD, TraceArm.endRank,
      cellBudget, Bool.toNat]

theorem clear_mid_w0_strict {r m : Nat} (hr : r ≤ m) (P : Trace m) (i : Fin m)
    (hm : (P i).middle = true) (hp : 0 < unrootedWeight r P) :
    unrootedWeight r P < unrootedWeight r (setMid P i false) := by
  let a := midArm false (P i)
  have hl := local_clear (P i) hm
  obtain ⟨hL1,hL2,hL3⟩ := hl
  change a.rank + 1 = (P i).rank at hL1
  change a.freeB + a.freeD = (P i).freeB + (P i).freeD + (2 - (P i).endRank) at hL2
  have ht := update_traceRank P i a
  have hb := update_B P i a
  have hd := update_D P i a
  have hc := cell_bonus P i
  rw [hL3] at hc
  change traceRank (setMid P i false) + (P i).rank = traceRank P + a.rank at ht
  change B (setMid P i false) + (P i).freeB = B P + a.freeB at hb
  change D (setMid P i false) + (P i).freeD = D P + a.freeD at hd
  let e := (P i).endRank
  let h := B P + D P
  let z := (r : Int) - traceRank P
  change 0 < binom h z at hp
  have hz := (binom_pos_iff h z).mp hp
  have hs : 2*(z : Int) + 2*(e : Int) ≤ (h : Int) := by
    dsimp [h,z,e]
    omega
  have hchange : B (setMid P i false) + D (setMid P i false) = h + (2-e) := by
    dsimp [h,e]
    omega
  have hrank : (r : Int) - traceRank (setMid P i false) = z+1 := by
    dsimp [z]
    omega
  unfold unrootedWeight
  rw [hchange,hrank]
  change binom h z < binom (h+(2-e)) (z+1)
  have he : e ≤ 2 := by
    dsimp [e, TraceArm.endRank]
    cases (P i).left <;> cases (P i).right <;> decide
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases hcases with he0 | he1 | he2
  · have hh : h+(2-e) = h+2 := by omega
    rw [hh]
    have hn := binom_double_lower h z
    omega
  · have hh : h+(2-e) = h+1 := by omega
    rw [hh, binom_pascal, show z+1-1 = z by omega]
    have hh' : 0 < binom h (z+1) := binom_pos _ (by omega) (by omega)
    omega
  · have hh : h+(2-e) = h := by omega
    rw [hh]
    exact binom_step_strict _ hz.1 (by omega)

/-- Local monotonicity survives the sum over all erased labels at other indices. -/
private theorem lift_compare {m r : Nat} (i : Fin m) (f : TraceArm → TraceArm)
    (allowed : TraceArm → Prop)
    (weak : ∀ P : Trace m, allowed (P i) → unrootedWeight r P ≤ unrootedWeight r (tweakArm P i f))
    (strict : ∀ P : Trace m, allowed (P i) → 0 < unrootedWeight r P →
      unrootedWeight r P < unrootedWeight r (tweakArm P i f))
    (J : List (Fin m)) (hi : i ∉ J) (P : Trace m) (ha : allowed (P i)) :
    liftWeight r J P ≤ liftWeight r J (tweakArm P i f) ∧
      (0 < liftWeight r J P → liftWeight r J P < liftWeight r J (tweakArm P i f)) := by
  induction J generalizing P with
  | nil => exact ⟨weak P ha, strict P ha⟩
  | cons j J ih =>
    have hji : j ≠ i := fun e => hi (e ▸ List.Mem.head J)
    have ht : i ∉ J := fun h => hi (.tail j h)
    have hyp (b : Bool) :=
      ih ht (setMid P j b) (by simpa only [setMid,tweak_other _ _ _ _ (Ne.symm hji)] using ha)
    have he (b : Bool) : setMid (tweakArm P i f) j b =
        tweakArm (setMid P j b) i f := (tweak_comm hji P f (midArm b)).symm
    rw [liftWeight, liftWeight, he false, he true]
    have hL := hyp false
    have hR := hyp true
    constructor
    · exact Nat.add_le_add hL.1 hR.1
    · intro hpos
      by_cases h : 0 < liftWeight r J (setMid P j false)
      · have hb := hL.2 h
        have hc := hR.1
        omega
      · have hh : 0 < liftWeight r J (setMid P j true) := by omega
        have hb := hR.2 hh
        have hc := hL.1
        omega

private theorem lift_mono {m r : Nat} (i : Fin m) (f : TraceArm → TraceArm)
    (allowed : TraceArm → Prop)
    (weak : ∀ P : Trace m, allowed (P i) → unrootedWeight r P ≤ unrootedWeight r (tweakArm P i f))
    (J : List (Fin m)) (hi : i ∉ J) (P : Trace m) (ha : allowed (P i)) :
    liftWeight r J P ≤ liftWeight r J (tweakArm P i f) := by
  induction J generalizing P with
  | nil => exact weak P ha
  | cons j J ih =>
    have hji : j ≠ i := fun e => hi (e ▸ List.Mem.head J)
    have ht : i ∉ J := fun h => hi (.tail j h)
    have hyp (b : Bool) :=
      ih ht (setMid P j b) (by simpa only [setMid,tweak_other _ _ _ _ (Ne.symm hji)] using ha)
    have he (b : Bool) : setMid (tweakArm P i f) j b =
        tweakArm (setMid P j b) i f := (tweak_comm hji P f (midArm b)).symm
    rw [liftWeight, liftWeight, he false, he true]
    exact Nat.add_le_add (hyp false) (hyp true)

theorem swap_mid_lift_mono {r : Nat} (J : List (Fin m)) (i : Fin m) (ni : i ∉ J)
    (s : Bool) (P : Trace m) (he : eligibleMid i s P) :
    liftWeight r J P ≤ liftWeight r J (swapMid i s P) := by
  let allowed (c : TraceArm) := c.middle = true ∧ ¬(if s then c.right else c.left) = true
  have ha (Q : Trace m) : allowed (Q i) ↔ eligibleMid i s Q := by cases s <;> rfl
  exact lift_mono i (swapMidArm s) allowed
    (fun Q h => swap_mid_w0_mono r Q i s ((ha Q).mp h)) J ni P ((ha P).mpr he)

theorem clear_mid_lift_strict {r m : Nat} (hr : r ≤ m) (J : List (Fin m)) (i : Fin m)
    (ni : i ∉ J) (P : Trace m) (hm : (P i).middle = true) (hp : 0 < liftWeight r J P) :
    liftWeight r J P < liftWeight r J (setMid P i false) := by
  have weak (Q : Trace m) (h : (Q i).middle = true) :
      unrootedWeight r Q ≤ unrootedWeight r (setMid Q i false) := by
    by_cases hq : 0 < unrootedWeight r Q
    · exact Nat.le_of_lt (clear_mid_w0_strict hr Q i h hq)
    · omega
  exact (lift_compare i (midArm false) (fun c => c.middle = true) weak
    (fun Q h H => clear_mid_w0_strict hr Q i h H) J ni P hm).2 hp

private theorem clean_after_tweak {J : List (Fin m)} {i : Fin m} (ni : i ∉ J)
    {P : Trace m} (hc : MidClean J P) (f : TraceArm → TraceArm) :
    MidClean J (tweakArm P i f) := by
  intro j hj
  have h : j ≠ i := fun e => ni (e ▸ hj)
  rw [tweak_other P i j f h]
  exact hc j hj

private def StableMid (F : List (Trace m)) (i : Fin m) : Prop :=
  ∀ s : Bool, Stable F (eligibleMid i s) (swapMid i s)

private theorem stabilize_mid (r : Nat) (J : List (Fin m)) (i : Fin m) (ni : i ∉ J)
    (F : List (Trace m)) (hF : WeightedGood traceMeets (MidClean J) (liftWeight r J) F) :
    ∃ G, WeightedGood traceMeets (MidClean J) (liftWeight r J) G ∧ StableMid G i ∧
      total F (liftWeight r J) ≤ total G (liftWeight r J) := by
  classical
  apply stabilize (good := WeightedGood traceMeets (MidClean J) (liftWeight r J))
    (closed := fun G => StableMid G i) (liftWeight r J) (fun P => (P i).middle.toNat) _ hF
  intro G hG hnot
  have hh : ∃ s, ¬ Stable G (eligibleMid i s) (swapMid i s) := by
    apply Classical.byContradiction
    intro hn
    apply hnot
    intro s
    exact Classical.byContradiction (fun h => hn ⟨s,h⟩)
  obtain ⟨s,hs⟩ := hh
  let H := shift G (eligibleMid i s) (swapMid i s)
  have hlo P (_ : P ∈ G) (hp : eligibleMid i s P) := swap_mid_lift_mono (r := r) J i ni s P hp
  have hpot P (_ : P ∈ G) (hp : eligibleMid i s P) :
      (swapMid i s P i).middle.toNat < (P i).middle.toNat := by
    have hem : (P i).middle = true := hp.1
    simp [swapMid,swapMidArm,hem,Bool.toNat]
  refine ⟨H, ⟨shift_nodup hG.1 (fun _ _ => swap_mid_inj), ?_, ?_⟩, shift_mass _ hlo,
      shift_potential _ hs hpot⟩
  · exact shift_valid hG.2.1 (fun P hP he =>
      ⟨clean_after_tweak ni (hG.2.1 P hP).1 _, Nat.lt_of_lt_of_le (hG.2.1 P hP).2 (hlo P hP he)⟩)
  · exact shift_intersects (.middle i) (endLabel i s) hG.2.2 (fun _ _ => Iff.rfl)
      (fun P _ _ v => swap_mid_has P i s v)

private theorem eq_of_erase_with_mid {P Q : Trace m} (i : Fin m)
    (hm : (P i).middle = (Q i).middle) (h : setMid P i false = setMid Q i false) :
    P = Q := by
  funext j
  have he := congrFun h j
  by_cases hj : j = i
  · subst j
    apply arm_ext
    · simpa [setMid,midArm] using (congrArg TraceArm.left he)
    · exact hm
    · simpa [setMid,midArm] using (congrArg TraceArm.right he)
  · simpa [setMid,hj] using he

private theorem erased_trace_monotone (i : Fin m) (P Q : Trace m)
    (h : traceMeets P (setMid Q i false)) : traceMeets P Q := by
  obtain ⟨v,hv,hq⟩ := h
  exact ⟨v,hv,((mid_erase_has Q i v).mp hq).2⟩

private theorem erase_when_other_clear (i : Fin m) (P Q : Trace m)
    (hclear : ¬ onTrace Q (.middle i)) (h : traceMeets P Q) :
    traceMeets (setMid P i false) Q := by
  obtain ⟨v,hp,hq⟩ := h
  exact ⟨v,(mid_erase_has P i v).mpr ⟨fun e => hclear (e ▸ hq),hp⟩,hq⟩

private theorem bad_bichrom {F : List (Trace m)} (i : Fin m) (hc : StableMid F i)
    (hf : ∀ P ∈ F, ∀ Q ∈ F, traceMeets P Q)
    (P : Trace m) (hP : P ∈ F) (Q : Trace m) (hQ : Q ∈ F)
    (hno : ¬ traceMeets (setMid P i false) (setMid Q i false)) :
    (P i).right ≠ (Q i).right := by
  intro eq
  have hpMid : onTrace P (.middle i) := by
    obtain ⟨v,hp,hq⟩ := hf P hP Q hQ
    by_cases he : v = .middle i
    · exact he ▸ hp
    · exact False.elim (hno ⟨v,(mid_erase_has P i v).mpr ⟨he,hp⟩,
          (mid_erase_has Q i v).mpr ⟨he,hq⟩⟩)
  by_cases hp : (P i).right = true
  · apply hno
    have hn' : (Q i).right = true := eq ▸ hp
    exact ⟨.right i, (mid_erase_has P i _).mpr ⟨(by intro h; cases h),hp⟩,
      (mid_erase_has Q i _).mpr ⟨(by intro h; cases h),hn'⟩⟩
  · have hq : ¬ (Q i).right = true := fun h => hp (eq.symm ▸ h)
    have hP' : swapMid i true P ∈ F := hc true P hP ⟨hpMid,hp⟩
    obtain ⟨v,hp',hq'⟩ := hf _ hP' Q hQ
    rcases (swap_mid_has P i true v).mp hp' with hv | hv
    · change v = Label.right i at hv
      have hqR : onTrace Q (.right i) := hv ▸ hq'
      exact hq hqR
    · exact hno ⟨v, (mid_erase_has P i v).mpr hv, (mid_erase_has Q i v).mpr ⟨hv.1,hq'⟩⟩

private theorem erase_preimage {P Q : Trace m} (i : Fin m) (he : Q = setMid P i false) :
    P = Q ∨ P = setMid Q i true := by
  cases hP : (P i).middle
  · exact Or.inl ((mid_set_same P i hP).symm.trans he.symm)
  · apply Or.inr
    apply eq_of_erase_with_mid i (hP.trans (mid_pos_set Q i true).symm)
    rw [mid_set_twice]
    have hQ : (Q i).middle = false := by rw [he]; exact mid_pos_set P i false
    rw [mid_set_same Q i hQ]
    exact he.symm

/-- Adding one middle arm to the set of summed-over labels cannot lower
the best achievable weight of an intersecting family. -/
theorem erase_mid_step {r m : Nat} (hr : r ≤ m) (J : List (Fin m)) (i : Fin m)
    (ni : i ∉ J) {F : List (Trace m)}
    (hF : WeightedGood traceMeets (MidClean J) (liftWeight r J) F) :
    ∃ G, WeightedGood traceMeets (MidClean (i :: J)) (liftWeight r (i :: J)) G ∧
      total F (liftWeight r J) ≤ total G (liftWeight r (i :: J)) := by
  classical
  let w := liftWeight r J
  let e := fun P : Trace m => setMid P i false
  let U := traceListing m
  obtain ⟨K,hK,hKm⟩ := weighted_maximum U traceMeets (MidClean J) w
  obtain ⟨L,hL,hLs,hKl⟩ := stabilize_mid r J i ni K hK
  have hLm (L' : List (Trace m)) (hh : WeightedGood traceMeets (MidClean J) w L') :
      total L' w ≤ total L w := Nat.le_trans (hKm L' hh) hKl
  have hErased : ∀ A ∈ L, ∀ C ∈ L, traceMeets (e A) (e C) := by
    refine erase_meets_of_maximum L w traceMeets (fun P => onTrace P (.middle i))
      e (fun P => (P i).right) (MidClean J) hL (fun _ _ => traceMeets_symm)
      ?_ ?_ (erase_when_other_clear i) (erased_trace_monotone i) ?_ ?_
      (bad_bichrom i hLs hL.2.2) ?_ hLm
    · intro P
      change ¬ (setMid P i false i).middle = true
      rw [mid_pos_set]
      intro h
      cases h
    · intro P hp
      exact mid_set_same P i (bool_false_of_not_true _ hp)
    · intro A C ha hc hh
      have ha' : (A i).middle = true := ha
      have hc' : (C i).middle = true := hc
      exact eq_of_erase_with_mid i (ha'.trans hc'.symm) hh
    · intro P hP _
      exact clean_after_tweak ni (hL.2.1 P hP).1 _
    · intro P hP hm
      exact clear_mid_lift_strict hr J i ni P hm (hL.2.1 P hP).2
  let O := select U.items (fun Q => ∃ A ∈ L, Q = e A)
  have memO {Q : Trace m} : Q ∈ O ↔ ∃ A ∈ L, Q = e A :=
    ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨U.full _,h⟩⟩
  have hOn : O.Nodup := nodup_select U.nodup _
  have compare (Q : Trace m) (hQ : Q ∈ O) :
      total (select L (fun A => Q = e A)) w ≤ liftWeight r (i::J) Q := by
    obtain ⟨P,hP,hEQ⟩ := memO.mp hQ
    have hc : (Q i).middle = false := by
      rw [hEQ]
      exact mid_pos_set P i false
    have bound := total_le_of_subset (nodup_select hL.1 (fun A => Q = e A))
      (ys := [Q, setMid Q i true]) (fun A hA => by
        rcases erase_preimage i (mem_select.mp hA).2 with e' | e'
        · exact List.mem_cons.mpr (.inl e')
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl e')))) w
    rw [liftWeight,mid_set_same Q i hc]
    simpa only [total_cons,total_nil,Nat.add_zero,w] using bound
  refine ⟨O,⟨hOn,?_,?_⟩,?_⟩
  · intro Q hQ
    obtain ⟨P,hP,he⟩ := memO.mp hQ
    refine ⟨?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with eq | hj
      · subst j
        rw [he]
        exact mid_pos_set P i false
      · rw [he]
        exact clean_after_tweak ni (hL.2.1 P hP).1 (midArm false) _ hj
    · have hMem : P ∈ select L (fun A => Q = e A) := mem_select.mpr ⟨hP,he⟩
      have hWeight := total_le_of_subset (xs := [P]) (List.nodup_cons.mpr ⟨by simp,by simp⟩)
        (fun A hA => by
          have hh : A = P := by simpa using hA
          exact hh.symm ▸ hMem : ∀ A ∈ [P], A ∈ select L (fun A => Q = e A)) w
      have hP' : 0 < w P := (hL.2.1 P hP).2
      have hI : w P ≤ total (select L (fun A => Q = e A)) w := by simpa only [total_cons,total_nil,Nat.add_zero] using hWeight
      exact Nat.lt_of_lt_of_le hP' (Nat.le_trans hI (compare Q hQ))
  · intro A hA B hB
    obtain ⟨P,hP,rfl⟩ := memO.mp hA
    obtain ⟨Q,hQ,rfl⟩ := memO.mp hB
    exact hErased P hP Q hQ
  · exact Nat.le_trans (hLm F hF) (by
      rw [total_split_weighted_fibres hOn e (fun A hA => memO.mpr ⟨A,hA,rfl⟩) w]
      exact total_mono compare)

/-- Sum out every requested middle label while preserving the weighted bound. -/
theorem unrooted_eliminate_list {r m : Nat} (hr : r ≤ m) (J : List (Fin m))
    (hJ : J.Nodup) {F : List (Trace m)}
    (hF : WeightedGood traceMeets (MidClean []) (unrootedWeight r) F) :
    ∃ G, WeightedGood traceMeets (MidClean J) (liftWeight r J) G ∧
      total F (unrootedWeight r) ≤ total G (liftWeight r J) := by
  induction J with
  | nil => exact ⟨F,hF,Nat.le_refl _⟩
  | cons i J ih =>
    obtain ⟨hi,hj⟩ := List.nodup_cons.mp hJ
    obtain ⟨G,hG,hFG⟩ := ih hj
    obtain ⟨H,hH,hGH⟩ := erase_mid_step hr J i hi hG
    exact ⟨H,hH,Nat.le_trans hFG hGH⟩

theorem unrooted_eliminate {r m : Nat} (hr : r ≤ m) {F : List (Trace m)}
    (hF : WeightedGood traceMeets (MidClean []) (unrootedWeight r) F) :
    ∃ G, WeightedGood traceMeets (MidClean (indices m)) (liftWeight r (indices m)) G ∧
      total F (unrootedWeight r) ≤ total G (liftWeight r (indices m)) :=
  unrooted_eliminate_list hr (indices m) (nodup_indices m) hF

end DepthFive
