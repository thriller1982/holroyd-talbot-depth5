module

public import DepthFive.Completion
public import DepthFive.Shift

@[expose] public section

namespace DepthFive
open PairSeat

abbrev Endpoint (m : Nat) := Fin m × Bool

def endpointLabel (v : Endpoint m) : Label m := if v.2 then .right v.1 else .left v.1

def insertEnd (P : Trace m) (v : Endpoint m) : Trace m :=
  update P v.1 (if v.2 then (P v.1).rightIn else (P v.1).leftIn)

theorem insertEnd_has (P : Trace m) (e : Endpoint m) (v : Label m) :
    onTrace (insertEnd P e) v ↔ v = endpointLabel e ∨ onTrace P v := by
  obtain ⟨i,s⟩ := e
  cases s <;> cases v <;> rename_i j <;> by_cases h : j = i
  all_goals
    first
    | subst j
      simp [insertEnd, endpointLabel, onTrace, TraceArm.leftIn, TraceArm.rightIn]
    | simp [insertEnd, endpointLabel, onTrace, update, h, TraceArm.leftIn, TraceArm.rightIn]

theorem insertEnd_rank (P : Trace m) (e : Endpoint m) (h : ¬ onTrace P (endpointLabel e)) :
    traceRank (insertEnd P e) = traceRank P + 1 := by
  rcases e with ⟨i,s⟩
  have H := update_traceRank P i (if s then (P i).rightIn else (P i).leftIn)
  rcases hh : P i with ⟨a,c,l⟩
  change traceRank (update P i (if s then (P i).rightIn else (P i).leftIn)) = traceRank P + 1
  cases s <;> cases a <;> cases c <;> cases l <;>
    simp_all [endpointLabel, onTrace, TraceArm.leftIn, TraceArm.rightIn, TraceArm.rank, Bool.toNat] <;> omega

theorem insertEnd_bd (P : Trace m) (e : Endpoint m) (h : 0 < B P) :
    D P ≤ B (insertEnd P e) + D (insertEnd P e) := by
  rcases e with ⟨i,s⟩
  have HB := update_B P i (if s then (P i).rightIn else (P i).leftIn)
  have HD := update_D P i (if s then (P i).rightIn else (P i).leftIn)
  change D P ≤ B (update P i (if s then (P i).rightIn else (P i).leftIn)) +
    D (update P i (if s then (P i).rightIn else (P i).leftIn))
  rcases hh : P i with ⟨a,c,l⟩
  cases s <;> cases a <;> cases c <;> cases l <;>
    simp_all [TraceArm.leftIn, TraceArm.rightIn, TraceArm.freeB, TraceArm.freeD, Bool.toNat] <;> omega

theorem eq_of_onTrace {P Q : Trace m} (h : ∀ v, onTrace P v ↔ onTrace Q v) :
    P = Q := by
  funext i
  have hl := h (.left i)
  have hc := h (.middle i)
  have hr := h (.right i)
  rcases hp : P i with ⟨a,c,l⟩
  rcases hq : Q i with ⟨u,v,w⟩
  cases a <;> cases c <;> cases l <;> cases u <;> cases v <;> cases w <;> simp_all [onTrace]

abbrev Tagged (m : Nat) := Bool × Trace m

def taggedHas (X : Tagged m) : Option (Label m) → Prop
  | none => X.1 = true
  | some v => onTrace X.2 v

def TaggedGood (_r : Nat) (w : Tagged m → Nat) (F : List (Tagged m)) : Prop :=
  F.Nodup ∧ (∀ X ∈ F, 0 < w X) ∧ (∀ X ∈ F, ∀ Y ∈ F, Related taggedHas X Y)

noncomputable def taggedWeight (r : Nat) (X : Tagged m) : Nat := by
  classical
  exact if X.1 then w1 r X.2 else w0 r X.2

def centreMove (e : Endpoint m) (X : Tagged m) : Tagged m := ⟨false,insertEnd X.2 e⟩

def centreEligible (e : Endpoint m) (X : Tagged m) : Prop :=
  X.1 = true ∧ ¬ onTrace X.2 (endpointLabel e)

theorem centreMove_mem (e : Endpoint m) (X : Tagged m) (v : Option (Label m)) :
    taggedHas (centreMove e X) v ↔
      v = some (endpointLabel e) ∨ (v ≠ none ∧ taggedHas X v) := by
  cases v with
  | none => simp [taggedHas, centreMove]
  | some v => simpa [taggedHas, centreMove] using insertEnd_has X.2 e v

theorem centreMove_inj (e : Endpoint m) (X Y : Tagged m)
    (hx : centreEligible e X) (hy : centreEligible e Y) (he : centreMove e X = centreMove e Y) : X = Y := by
  have hf : X.1 = Y.1 := hx.1.trans hy.1.symm
  have hs : X.2 = Y.2 := by
    apply eq_of_onTrace
    intro v
    have H : insertEnd X.2 e = insertEnd Y.2 e := congrArg Prod.snd he
    by_cases h : v = endpointLabel e
    · subst v; exact iff_of_false hx.2 hy.2
    · have h1 := insertEnd_has X.2 e v
      have h2 := insertEnd_has Y.2 e v
      rw [H] at h1
      simpa [h] using h1.symm.trans h2
  exact Prod.ext hf hs

theorem rooted_support (r : Nat) (P : Trace m) (h : 0 < w1 r P) :
    traceRank P + 1 ≤ r := by
  classical
  by_cases hk : rootOK P
  · have hh : 0 < binom (D P) ((r : Int)-1-traceRank P) := by simpa [w1,hk] using h
    have hp := (binom_pos_iff _ _).mp hh
    omega
  · simp [w1,hk] at h

theorem centre_weight_mono {r : Nat} (hr : r ≤ m) (e : Endpoint m) (X : Tagged m)
    (hp : 0 < taggedWeight r X) (he : centreEligible e X) :
    taggedWeight r X ≤ taggedWeight r (centreMove e X) := by
  classical
  have hp0 : 0 < w1 r X.2 := by simpa [taggedWeight,he.1] using hp
  have hs := rooted_support r X.2 hp0
  have hi := insertEnd_rank X.2 e he.2
  have hd := insertEnd_bd X.2 e (B_pos_of_rank_lt X.2 (by omega))
  by_cases hk : rootOK X.2
  · have hoff : (r : Int) - traceRank (insertEnd X.2 e) = (r : Int)-1-traceRank X.2 := by omega
    simpa [taggedWeight,he.1,w0,w1,hk,centreMove,hoff] using
      (binom_mono hd ((r : Int)-1-traceRank X.2))
  · simp [w1,hk] at hp0

def CentreStable (F : List (Tagged m)) : Prop :=
  ∀ e : Endpoint m, Stable F (centreEligible e) (centreMove e)

theorem normalize_centre {r : Nat} {F : List (Tagged m)} (hr : r ≤ m)
    (hg : TaggedGood r (taggedWeight r) F) :
    ∃ G : List (Tagged m), TaggedGood r (taggedWeight r) G ∧ CentreStable G ∧
      total F (taggedWeight r) ≤ total G (taggedWeight r) := by
  classical
  refine stabilize (good := TaggedGood r (taggedWeight r)) (closed := CentreStable)
    (taggedWeight r) (fun X : Tagged m => X.1.toNat) ?_ hg
  intro H hH hn
  have hbad : ∃ e : Endpoint m, ¬ Stable H (centreEligible e) (centreMove e) := by
    apply Classical.byContradiction
    intro hb
    apply hn
    intro e
    exact Classical.byContradiction (fun h => hb ⟨e,h⟩)
  obtain ⟨e,he⟩ := hbad
  have hm X (hX : X ∈ H) (hE : centreEligible e X) :=
    centre_weight_mono hr e X (hH.2.1 X hX) hE
  refine ⟨shift H (centreEligible e) (centreMove e),⟨shift_nodup hH.1 (centreMove_inj e),?_,?_⟩,
    shift_mass (taggedWeight r) hm,shift_potential (fun X => X.1.toNat) he ?_⟩
  · exact shift_valid hH.2.1 (fun X hX hE => Nat.lt_of_lt_of_le (hH.2.1 X hX) (hm X hX hE))
  · exact shift_intersects none (some (endpointLabel e)) hH.2.2 (fun _ _ => Iff.rfl)
      (fun X _ _ => centreMove_mem e X)
  · intro X _ hX
    simp [centreMove, hX.1]

theorem stable_centre_erases {r : Nat} {F : List (Tagged m)} (hr : r ≤ m)
    (hg : TaggedGood r (taggedWeight r) F) (hs : CentreStable F) :
    ∀ A ∈ F, ∀ B ∈ F, traceMeets A.2 B.2 := by
  classical
  intro A hA B hB
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,hxA,hxB⟩ := hg.2.2 A hA B hB
  cases x with
  | some v => exact hn ⟨v,hxA,hxB⟩
  | none =>
    have hpa : 0 < w1 r A.2 := by
      have h := hg.2.1 A hA
      simpa [taggedWeight,show A.1 = true from hxA] using h
    have hpb : 0 < w1 r B.2 := by
      have h := hg.2.1 B hB
      simpa [taggedWeight,show B.1 = true from hxB] using h
    have hra := rooted_support _ _ hpa
    have hrb := rooted_support _ _ hpb
    obtain ⟨i,hfree⟩ := exists_common_missing_endpoint A.2 B.2 (by omega)
    have hmissing : ∃ e : Endpoint m, ¬ onTrace A.2 (endpointLabel e) ∧ ¬ onTrace B.2 (endpointLabel e) := by
      rcases hfree with hh | hh
      · exact ⟨(i,false), by simp [endpointLabel,onTrace,hh.1,hh.2]⟩
      · exact ⟨(i,true), by simp [endpointLabel,onTrace,hh.1,hh.2]⟩
    obtain ⟨e,heA,heB⟩ := hmissing
    have hm := hs e A hA ⟨hxA,heA⟩
    obtain ⟨v,hvA,hvB⟩ := hg.2.2 (centreMove e A) hm B hB
    rcases (centreMove_mem e A v).mp hvA with h | h
    · subst v; exact heB hvB
    · cases v with
      | none => exact h.1 rfl
      | some v => exact hn ⟨v,h.2,hvB⟩

end DepthFive
