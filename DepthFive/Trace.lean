module

public import Spider.Model

@[expose] public section

namespace DepthFive
open PairSeat

structure TraceArm where
  left : Bool
  middle : Bool
  right : Bool
  deriving DecidableEq, Repr

namespace TraceArm

def rank (A : TraceArm) : Nat := A.left.toNat + A.middle.toNat + A.right.toNat

def freeB (A : TraceArm) : Nat := (!(A.left || A.middle)).toNat

def freeD (A : TraceArm) : Nat := (!(A.middle || A.right)).toNat

def endRank (A : TraceArm) : Nat := A.left.toNat + A.right.toNat

def leftIn (A : TraceArm) : TraceArm := { A with left := true }
def rightIn (A : TraceArm) : TraceArm := { A with right := true }
def middleOut (A : TraceArm) : TraceArm := { A with middle := false }

def listing : PairSeat.Listing TraceArm where
  items := [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
    ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]
  nodup := by decide
  full := by intro ⟨a,c,l⟩; cases a <;> cases c <;> cases l <;> decide

end TraceArm

abbrev Trace (m : Nat) := Fin m → TraceArm

def traceListing (m : Nat) : Listing (Trace m) := Listing.functions TraceArm.listing m

def project (A : Spider.Config m) : Trace m := fun i =>
  ⟨if A.centre then decide (A.arm i).hasB else decide (A.arm i).hasA,
    decide (A.arm i).hasC, decide (A.arm i).hasLeaf⟩

def traceRank (P : Trace m) : Nat := total (indices m) fun i => (P i).rank

def B (P : Trace m) : Nat := total (indices m) fun i => (P i).freeB

def D (P : Trace m) : Nat := total (indices m) fun i => (P i).freeD

def rootOK (P : Trace m) : Prop := ∀ i, (P i).left = true → (P i).middle = false

inductive Label (m : Nat) where
  | left (i : Fin m)
  | middle (i : Fin m)
  | right (i : Fin m)
  deriving DecidableEq, Repr

def onTrace (P : Trace m) : Label m → Prop
  | .left i => (P i).left = true
  | .middle i => (P i).middle = true
  | .right i => (P i).right = true

def traceMeets (P Q : Trace m) : Prop := ∃ v, onTrace P v ∧ onTrace Q v

theorem traceMeets_symm {P Q : Trace m} (h : traceMeets P Q) : traceMeets Q P := by
  obtain ⟨v,hP,hQ⟩ := h
  exact ⟨v,hQ,hP⟩

def update (P : Trace m) (i : Fin m) (a : TraceArm) : Trace m :=
  fun j => if j = i then a else P j

@[simp] theorem update_at (P : Trace m) (i : Fin m) (a : TraceArm) :
    update P i a i = a := by simp [update]

@[simp] theorem update_other (P : Trace m) (i j : Fin m) (a : TraceArm) (h : j ≠ i) :
    update P i a j = P j := by simp [update, h]

theorem update_total (P : Trace m) (i : Fin m) (a : TraceArm) (f : TraceArm → Nat) :
    total (indices m) (fun j => f (update P i a j)) + f (P i) =
      total (indices m) (fun j => f (P j)) + f a := by
  simpa only [update_at] using
    (total_replace (f := fun j => f (update P i a j)) (g := fun j => f (P j))
      (nodup_indices m) (mem_indices i) (fun j hj => congrArg f (update_other P i j a hj)))

theorem update_traceRank (P : Trace m) (i : Fin m) (a : TraceArm) :
    traceRank (update P i a) + (P i).rank = traceRank P + a.rank :=
  update_total P i a TraceArm.rank

theorem update_B (P : Trace m) (i : Fin m) (a : TraceArm) :
    B (update P i a) + (P i).freeB = B P + a.freeB :=
  update_total P i a TraceArm.freeB

theorem update_D (P : Trace m) (i : Fin m) (a : TraceArm) :
    D (update P i a) + (P i).freeD = D P + a.freeD :=
  update_total P i a TraceArm.freeD

theorem B_pos_of_rank_lt (P : Trace m) (h : traceRank P < m) : 0 < B P := by
  have H (i : Fin m) : 1 ≤ (P i).freeB + (P i).rank := by
    rcases he : P i with ⟨a,c,l⟩
    cases a <;> cases c <;> cases l <;> decide
  have htotal := total_mono (xs := indices m) (f := fun _ => 1)
    (g := fun i => (P i).freeB + (P i).rank) (fun i _ => H i)
  rw [total_add] at htotal
  simp only [total_const, Nat.mul_one, length_indices] at htotal
  change m ≤ B P + traceRank P at htotal
  omega

/-- Two projections whose total rank is smaller than the endpoint ground set
omit a common endpoint, even if they jointly use every arm. -/
theorem exists_common_missing_endpoint (P Q : Trace m)
    (h : traceRank P + traceRank Q < 2*m) :
    ∃ i : Fin m, ((P i).left = false ∧ (Q i).left = false) ∨
      ((P i).right = false ∧ (Q i).right = false) := by
  classical
  apply Classical.byContradiction
  intro hn
  have H (i : Fin m) : 2 ≤ (P i).rank + (Q i).rank := by
    have hh := fun hmem => hn ⟨i,hmem⟩
    rcases hx : P i with ⟨a,c,l⟩
    rcases hy : Q i with ⟨b,d,s⟩
    cases a <;> cases c <;> cases l <;> cases b <;> cases d <;> cases s <;>
      simp_all [TraceArm.rank, Bool.toNat]
  have htotal := total_mono (xs := indices m) (f := fun _ => 2)
    (g := fun i => (P i).rank + (Q i).rank) (fun i _ => H i)
  rw [total_add] at htotal
  simp only [total_const, length_indices, Nat.mul_comm m 2] at htotal
  change 2*m ≤ traceRank P + traceRank Q at htotal
  omega

/-- Each endpoint consumes at most one optional slot; the middle
label consumes at most two. This is the aggregate slack behind (7). -/
theorem slot_slack (P : Trace m) :
    2*m + total (indices m) (fun i => (P i).endRank) ≤ B P + D P + 2*traceRank P := by
  have HH (i : Fin m) : 2 + (P i).endRank ≤ (P i).freeB + (P i).freeD + 2*(P i).rank := by
    rcases he : P i with ⟨a,c,l⟩
    cases a <;> cases c <;> cases l <;> decide
  have H := total_mono (xs := indices m) (f := fun i => 2 + (P i).endRank)
    (g := fun i => (P i).freeB + (P i).freeD + 2*(P i).rank) (fun i _ => HH i)
  simp only [total_add, total_const, length_indices] at H
  rw [show (fun i : Fin m => 2*(P i).rank) = (fun i => (P i).rank*2) by
      funext i; exact Nat.mul_comm _ _, total_scale, Nat.mul_comm m 2] at H
  change 2*m + _ ≤ B P + D P + traceRank P * 2 at H
  omega

end DepthFive
