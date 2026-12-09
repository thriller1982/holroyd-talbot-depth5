module

public import Init

@[expose] public section

/-!
Signed binomial coefficients. This includes the support and strict monotonicity
facts needed for the depth-five central-label erasure argument.
-/


namespace DepthFive

/-- Iterate the optional-slot operator at a signed degree. -/
def chooseSum : Nat → (Int → Nat) → Int → Nat
  | 0, f, z => f z
  | e+1, f, z => chooseSum e f z + chooseSum e f (z-1)

def binom (e : Nat) (z : Int) : Nat :=
  chooseSum e (fun z => if z = 0 then 1 else 0) z

theorem binom_pascal (e : Nat) (z : Int) :
    binom (e+1) z = binom e z + binom e (z-1) := rfl

theorem chooseSum_add (a b : Nat) (f : Int → Nat) (z : Int) :
    chooseSum a (chooseSum b f) z = chooseSum (a+b) f z := by
  induction a generalizing z with
  | zero => simp [chooseSum]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    simp only [chooseSum, ih]

theorem binom_negative (e : Nat) {z : Int} (hz : z < 0) : binom e z = 0 := by
  induction e generalizing z with
  | zero => simp [binom, chooseSum, show z ≠ 0 by omega]
  | succ e ih =>
    rw [binom_pascal, ih hz, ih (by omega)]

theorem binom_zero (e : Nat) : binom e 0 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [binom_pascal, ih, binom_negative e (by omega)]

theorem binom_one (e : Nat) : binom e 1 = e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [binom_pascal, show (1:Int)-1 = 0 by decide, binom_zero, ih]

theorem binom_mono {a b : Nat} (h : a ≤ b) (z : Int) : binom a z ≤ binom b z := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  subst b
  induction d with
  | zero => simp
  | succ d ih =>
    change binom a z ≤ binom (a+d) z + binom (a+d) (z-1)
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem binom_symm (n : Nat) (z : Int) :
    binom n z = binom n ((n : Int) - z) := by
  induction n generalizing z with
  | zero =>
    by_cases hz : z = 0
    · simp [binom, chooseSum, hz]
    · simp [binom, chooseSum, hz, show 0 - z ≠ 0 by omega]
  | succ n ih =>
    rw [binom_pascal, binom_pascal]
    rw [ih z, ih (z-1)]
    rw [show (n : Int) - (z - 1) = ((n+1 : Nat) : Int) - z by omega]
    rw [show ((n+1 : Nat) : Int) - z - 1 = (n : Int) - z by omega]
    exact Nat.add_comm _ _

theorem binom_upper (n : Nat) {z : Int} (hz : (n : Int) < z) : binom n z = 0 := by
  rw [binom_symm]
  exact binom_negative n (by omega)

theorem binom_pos (n : Nat) {z : Int} (h0 : 0 ≤ z) (hn : z ≤ (n : Int)) :
    0 < binom n z := by
  induction n generalizing z with
  | zero =>
    have hz : z = 0 := by omega
    rw [hz, binom_zero]
    decide
  | succ n ih =>
    rw [binom_pascal]
    by_cases hz : z ≤ (n : Int)
    · exact Nat.lt_of_lt_of_le (ih h0 hz) (Nat.le_add_right _ _)
    · have hp : 0 < binom n (z-1) := ih (by omega) (by omega)
      omega

theorem binom_pos_iff (n : Nat) (z : Int) :
    0 < binom n z ↔ 0 ≤ z ∧ z ≤ (n : Int) := by
  constructor
  · intro h
    constructor
    · by_cases hp : 0 ≤ z
      · exact hp
      · have hh := binom_negative n (z := z) (by omega)
        omega
    · by_cases hp : z ≤ (n : Int)
      · exact hp
      · have hh := binom_upper n (z := z) (by omega)
        omega
  · exact fun ⟨h0, hn⟩ => binom_pos n h0 hn

/-- Strict increase strictly before the middle. -/
theorem binom_step_strict (n : Nat) {z : Int} (h0 : 0 ≤ z)
    (hn : 2*z+2 ≤ (n : Int)) : binom n z < binom n (z+1) := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    by_cases hz : z = 0
    · rw [hz, binom_zero, show (0:Int)+1 = 1 by decide, binom_one]
      omega
    · have hfirst : binom n z ≤ binom n (z+1) := by
        by_cases he : (n : Int) = 2*z+1
        · have hs := binom_symm n z
          rw [show (n : Int)-z = z+1 by omega] at hs
          exact Nat.le_of_eq hs
        · exact Nat.le_of_lt (ih h0 (by omega))
      have hnext : binom n (z-1) < binom n z := by
        simpa only [Int.sub_add_cancel] using ih (z := z-1) (by omega) (by omega)
      rw [binom_pascal, binom_pascal, show z+1-1 = z by omega]
      omega

/-- Two newly available positions give at least twice as many completions
after raising the number of chosen positions by one. -/
theorem binom_double_lower (n : Nat) (z : Int) :
    2 * binom n z ≤ binom (n+2) (z+1) := by
  rw [show n+2 = (n+1)+1 by omega, binom_pascal, binom_pascal,
    show z+1-1 = z by omega, binom_pascal]
  omega

end DepthFive
