module

public import DepthFive.Completion
public import DepthFive.Shift

@[expose] public section

namespace DepthFive
open PairSeat

/-- Two traces share at least one endpoint label. -/
def rootedEndMeets (P Q : Trace m) : Prop :=
  ∃ i : Fin m, ((P i).left = true ∧ (Q i).left = true) ∨
    ((P i).right = true ∧ (Q i).right = true)

def rootedEligible (i : Fin m) (P : Trace m) : Prop :=
  (P i).middle = true ∧ (P i).left = false

def rootedMove (i : Fin m) (P : Trace m) : Trace m :=
  update P i (P i).middleOut.leftIn

def rootedMiddles (P : Trace m) : Nat :=
  total (indices m) (fun i => (P i).middle.toNat)

theorem rooted_w1_ok {r : Nat} {P : Trace m} (hp : 0 < w1 r P) : rootOK P := by
  classical
  apply Classical.byContradiction
  intro hn
  simp [w1,hn] at hp

theorem rootedMove_rank (i : Fin m) (P : Trace m) (h : rootedEligible i P) :
    traceRank (rootedMove i P) = traceRank P := by
  have he := update_traceRank P i (P i).middleOut.leftIn
  have hs : (P i).middleOut.leftIn.rank = (P i).rank := by
    rcases hx : P i with ⟨l,c,z⟩
    cases l <;> cases c <;> cases z <;>
      simp_all [rootedEligible, TraceArm.middleOut, TraceArm.leftIn,TraceArm.rank]
  change traceRank (rootedMove i P) + (P i).rank = _ at he
  rw [hs] at he
  exact Nat.add_right_cancel he

theorem rootedMove_D (i : Fin m) (P : Trace m) (h : rootedEligible i P) :
    D P ≤ D (rootedMove i P) := by
  have he := update_D P i (P i).middleOut.leftIn
  have hs : (P i).freeD = 0 := by simp [TraceArm.freeD,h.1]
  change D (rootedMove i P) + (P i).freeD = _ at he
  omega

theorem rootedMove_ok {i : Fin m} {P : Trace m} (h : rootOK P) : rootOK (rootedMove i P) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simp [rootedMove,TraceArm.middleOut,TraceArm.leftIn]
  · have hh : rootedMove i P j = P j := update_other _ _ _ _ he
    rw [hh] at hj ⊢
    exact h j hj

theorem rootedMove_w1 {i : Fin m} {P : Trace m} (h : rootedEligible i P) (r : Nat) :
    w1 r P ≤ w1 r (rootedMove i P) := by
  classical
  by_cases ho : rootOK P
  · simpa only [w1,ho,rootedMove_ok ho,if_true,rootedMove_rank i P h] using
      binom_mono (rootedMove_D i P h) ((r : Int)-1-traceRank P)
  · simp [w1,ho]

theorem rootedMove_decreases (i : Fin m) (P : Trace m) (h : rootedEligible i P) :
    rootedMiddles (rootedMove i P) < rootedMiddles P := by
  have he := update_total P i (P i).middleOut.leftIn (fun A => A.middle.toNat)
  have he' : rootedMiddles (rootedMove i P) + 1 = rootedMiddles P := by
    simpa [rootedMiddles,rootedMove,h.1,TraceArm.middleOut,TraceArm.leftIn] using he
  omega

theorem rootedMove_inj {i : Fin m} {P Q : Trace m}
    (hP : rootedEligible i P) (hQ : rootedEligible i Q) (h : rootedMove i P = rootedMove i Q) :
    P = Q := by
  funext j
  by_cases he : j = i
  · subst j
    have hh := congrArg (fun U : Trace m => (U i).right) h
    have hr : (P i).right = (Q i).right := by
      simpa [rootedMove,TraceArm.middleOut,TraceArm.leftIn] using hh
    rcases hp : P i with ⟨a,b,c⟩
    rcases hq : Q i with ⟨d,e,f⟩
    simp [rootedEligible,hp,hq] at hP hQ
    simp [hp,hq] at hr
    rcases hP with ⟨rfl,rfl⟩
    rcases hQ with ⟨rfl,rfl⟩
    subst f
    rfl
  · simpa [rootedMove,update_other,he] using congrFun h j

theorem rootedMove_has (i : Fin m) (P : Trace m) (v : Label m) :
    onTrace (rootedMove i P) v ↔ v = .left i ∨ (v ≠ .middle i ∧ onTrace P v) := by
  cases v with
  | left j =>
    by_cases h : j = i
    · subst j
      simp [rootedMove,onTrace,TraceArm.middleOut,TraceArm.leftIn]
    · simp [rootedMove,onTrace,update_other,h]
  | middle j =>
    by_cases h : j = i
    · subst j
      simp [rootedMove,onTrace,TraceArm.middleOut,TraceArm.leftIn]
    · simp [rootedMove,onTrace,update_other,h]
  | right j =>
    by_cases h : j = i
    · subst j
      simp [rootedMove,onTrace,TraceArm.middleOut,TraceArm.leftIn]
    · simp [rootedMove,onTrace,update_other,h]

theorem rootedEligible_iff (i : Fin m) (P : Trace m) :
    rootedEligible i P ↔ onTrace P (.middle i) ∧ ¬ onTrace P (.left i) := by
  change (P i).middle = true ∧ (P i).left = false ↔
    (P i).middle = true ∧ ¬ (P i).left = true
  cases (P i).left <;> simp

def rootedGood (r : Nat) (F : List (Trace m)) : Prop :=
  F.Nodup ∧ (∀ P ∈ F, 0 < w1 r P) ∧ (∀ P ∈ F, ∀ Q ∈ F, traceMeets P Q)

def rootedClosed (F : List (Trace m)) : Prop :=
  ∀ i, Stable F (rootedEligible i) (rootedMove i)

theorem rooted_stabilize {r : Nat} {F : List (Trace m)} (hF : rootedGood r F) :
    ∃ G : List (Trace m), rootedGood r G ∧ rootedClosed G ∧ total F (w1 r) ≤ total G (w1 r) := by
  apply stabilize (w1 r) rootedMiddles _ hF
  intro H hH hn
  have hfail : ∃ i : Fin m, ¬ Stable H (rootedEligible i) (rootedMove i) := by
    apply Classical.byContradiction
    intro hl
    apply hn
    intro i
    exact Classical.byContradiction (fun h => hl ⟨i,h⟩)
  obtain ⟨i,hi⟩ := hfail
  let G := shift H (rootedEligible i) (rootedMove i)
  have hd : G.Nodup := shift_nodup hH.1 (fun _ _ hp hq he => rootedMove_inj hp hq he)
  have hp : ∀ P ∈ G, 0 < w1 r P :=
    shift_valid hH.2.1 (fun P hP he => Nat.lt_of_lt_of_le (hH.2.1 P hP) (rootedMove_w1 he r))
  have hs : ∀ P ∈ G, ∀ Q ∈ G, traceMeets P Q :=
    shift_intersects (.middle i) (.left i) hH.2.2 (fun P _ => rootedEligible_iff i P)
      (fun P _ _ v => rootedMove_has i P v)
  exact ⟨G,⟨hd,hp,hs⟩,shift_mass (w1 r) (fun _ _ he => rootedMove_w1 he r),
    shift_potential rootedMiddles hi (fun P _ he => rootedMove_decreases i P he)⟩

/-- If two traces in the stable family shared only middle labels, replace one
shared middle with its left endpoint and decrease the middle count. The other
trace cannot already contain this endpoint because it has positive rooted weight. -/
theorem rooted_closed_ends {r : Nat} {G : List (Trace m)}
    (hG : rootedGood r G) (hc : rootedClosed G) :
    ∀ P ∈ G, ∀ Q ∈ G, rootedEndMeets P Q := by
  intro P hp Q hq
  have all (n : Nat) : ∀ A ∈ G, rootedMiddles A = n → rootedEndMeets A Q := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro A ha hn
      obtain ⟨v,hvA,hvQ⟩ := hG.2.2 A ha Q hq
      cases v with
      | left i => exact ⟨i,.inl ⟨hvA,hvQ⟩⟩
      | right i => exact ⟨i,.inr ⟨hvA,hvQ⟩⟩
      | middle i =>
        have leftMissing {B : Trace m} (hb : B ∈ G) (hm : (B i).middle = true) : (B i).left = false := by
          have h := rooted_w1_ok (hG.2.1 B hb) i
          cases he : (B i).left
          · rfl
          · have hh := h he
            simp [hm] at hh
        have hAi : rootedEligible i A := ⟨hvA,leftMissing ha hvA⟩
        have hQi : (Q i).left = false := leftMissing hq hvQ
        have hnew := hc i A ha hAi
        have hlt : rootedMiddles (rootedMove i A) < n := hn ▸ rootedMove_decreases i A hAi
        obtain ⟨j,hj⟩ := ih _ hlt (rootedMove i A) hnew rfl
        rcases hj with ⟨hjA,hjQ⟩ | ⟨hjA,hjQ⟩
        · have hjne : j ≠ i := by
            intro he
            subst j
            simp [hQi] at hjQ
          have hh : rootedMove i A j = A j := update_other _ _ _ _ hjne
          rw [hh] at hjA
          exact ⟨j,.inl ⟨hjA,hjQ⟩⟩
        · have hh : (rootedMove i A j).right = (A j).right := by
            by_cases h : j = i
            · subst j
              simp [rootedMove,TraceArm.middleOut,TraceArm.leftIn]
            · simp [rootedMove,update_other,h]
          rw [hh] at hjA
          exact ⟨j,.inr ⟨hjA,hjQ⟩⟩
  exact all (rootedMiddles P) P hp rfl

theorem rooted_eliminate {r : Nat} {F : List (Trace m)} (hF : F.Nodup)
    (hpos : ∀ P ∈ F, 0 < w1 r P) (hI : ∀ P ∈ F, ∀ Q ∈ F, traceMeets P Q) :
    ∃ G : List (Trace m), G.Nodup ∧ (∀ P ∈ G, 0 < w1 r P) ∧
      (∀ P ∈ G, ∀ Q ∈ G, rootedEndMeets P Q) ∧ total F (w1 r) ≤ total G (w1 r) := by
  obtain ⟨G,hG,hC,hw⟩ := rooted_stabilize ⟨hF,hpos,hI⟩
  exact ⟨G,hG.1,hG.2.1,rooted_closed_ends hG hC,hw⟩

/-- The zero-weight traces can be removed before stabilization. -/
theorem rooted_eliminate_all {r : Nat} {F : List (Trace m)} (hF : F.Nodup)
    (hI : ∀ P ∈ F, ∀ Q ∈ F, traceMeets P Q) :
    ∃ G : List (Trace m), G.Nodup ∧ (∀ P ∈ G, 0 < w1 r P) ∧
      (∀ P ∈ G, ∀ Q ∈ G, rootedEndMeets P Q) ∧ total F (w1 r) ≤ total G (w1 r) := by
  let H := select F (fun P => 0 < w1 r P)
  have hEq : total H (w1 r) = total F (w1 r) := by
    change total (select F (fun P => 0 < w1 r P)) (w1 r) = _
    rw [total_select]
    apply total_congr_on
    intro P _
    classical
    by_cases hp : 0 < w1 r P
    · simp [indicator,hp]
    · have hzero : w1 r P = 0 := by omega
      simp [hzero]
  obtain ⟨G,hG,hpos,hend,hw⟩ := rooted_eliminate (nodup_select hF _)
    (fun P hP => (mem_select.mp hP).2)
    (fun P hP Q hQ => hI P (mem_select.mp hP).1 Q (mem_select.mp hQ).1)
  exact ⟨G,hG,hpos,hend,hEq ▸ hw⟩

end DepthFive
