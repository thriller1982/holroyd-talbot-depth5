module

public import DepthFive.Trace
public import DepthFive.Binomial

@[expose] public section

namespace DepthFive
open PairSeat


/- Vector enumeration adapted from the MIT mixed 3/4 spider project. -/
/-- Enumerate coordinatewise allowed functions. No completeness witness
or equality test on functions is required. -/
def choiceVectors (allow : α → List β) :
    (n : Nat) → (Fin n → α) → List (Fin n → β)
  | 0, _ => [fun i => Fin.elim0 i]
  | n+1, p =>
    (CountingPair (allow (p 0)) (choiceVectors allow n (fun i => p i.succ))).map
      (fun af => Fin.cases af.1 af.2)

theorem choiceVectors_mem (allow : α → List β) (p : Fin n → α) (f : Fin n → β) :
    f ∈ choiceVectors allow n p ↔ ∀ i, f i ∈ allow (p i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      have hf : (fun i : Fin 0 => Fin.elim0 i) = f := funext (fun i => Fin.elim0 i)
      rw [← hf]
      exact .head _
  | succ n ih =>
    rw [choiceVectors]
    constructor
    · intro h
      obtain ⟨⟨u,g⟩, hmem, rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hg⟩ := mem_countingPair.mp hmem
      refine Fin.cases ?_ (fun i => ?_)
      · simpa using ha
      · simpa using (ih _ _).mp hg i
    · intro h
      refine List.mem_map.mpr ⟨(f 0, fun i => f i.succ), ?_, ?_⟩
      · exact mem_countingPair.mpr ⟨h 0, (ih _ _).mpr (fun i => h i.succ)⟩
      · exact funext (Fin.cases (by simp) (fun _ => by simp))

theorem choiceVectors_nodup (allow : α → List β) (hn : ∀ a, (allow a).Nodup)
    (p : Fin n → α) : (choiceVectors allow n p).Nodup := by
  induction n with
  | zero => simp [choiceVectors]
  | succ n ih =>
    rw [choiceVectors]
    apply nodup_map_on _ (nodup_countingPair (hn _) (ih _))
    intro ⟨u,f⟩ _ ⟨v,g⟩ _ h
    apply Prod.ext
    · simpa using congrArg (fun (u : Fin (n+1) → β) => u 0) h
    · funext i
      simpa using congrArg (fun (u : Fin (n+1) → β) => u i.succ) h

def vectorSize (size : β → Nat) (f : Fin n → β) : Nat :=
  total (indices n) (fun i => size (f i))

theorem vectorSize_cons (size : β → Nat) (u : β) (f : Fin n → β) :
    vectorSize size (Fin.cases u f) = size u + vectorSize size f := by
  simp [vectorSize, indices, total_map]


/-- Projection of a single arm in either centre state. -/
def projectCoordinate (root : Bool) (x : Spider.Arm) : TraceArm :=
  ⟨if root then decide x.hasB else decide x.hasA, decide x.hasC, decide x.hasLeaf⟩

theorem project_coordinate (A : Spider.Config m) (i : Fin m) :
    project A i = projectCoordinate A.centre (A.arm i) := rfl

def armChoices (root : Bool) : TraceArm → List Spider.Arm
  | ⟨false,false,false⟩ => if root then [.empty,.d] else [.empty,.b,.d,.bd]
  | ⟨false,false,true⟩ => if root then [.leaf] else [.leaf,.bl]
  | ⟨false,true,false⟩ => [.c]
  | ⟨false,true,true⟩ => [.cl]
  | ⟨true,false,false⟩ => if root then [.b,.bd] else [.a,.ad]
  | ⟨true,false,true⟩ => if root then [.bl] else [.al]
  | ⟨true,true,false⟩ => if root then [] else [.ac]
  | ⟨true,true,true⟩ => if root then [] else [.acl]

theorem armChoices_mem (root : Bool) (p : TraceArm) (x : Spider.Arm) :
    x ∈ armChoices root p ↔ (root = true → ¬ x.hasA) ∧ projectCoordinate root x = p := by
  rcases p with ⟨l,c,z⟩
  cases root <;> cases l <;> cases c <;> cases z <;> cases x <;> decide

theorem armChoices_nodup (root : Bool) (p : TraceArm) :
    (armChoices root p).Nodup := by
  rcases p with ⟨l,c,z⟩
  cases root <;> cases l <;> cases c <;> cases z <;> decide

def lifts (root : Bool) (P : Trace m) : List (Spider.Config m) :=
  (choiceVectors (armChoices root) m P).map (fun p => ⟨root,p⟩)

theorem lifts_nodup (root : Bool) (P : Trace m) : (lifts root P).Nodup := by
  apply nodup_map_on _ (choiceVectors_nodup _ (armChoices_nodup root) _)
  intro x _ y _ h
  exact congrArg Spider.Config.arm h

theorem lifts_mem {root : Bool} {P : Trace m} {A : Spider.Config m} :
    A ∈ lifts root P ↔ A.centre = root ∧ A.Independent ∧ project A = P := by
  constructor
  · intro hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    have hh (i : Fin m) := (armChoices_mem root (P i) (v i)).mp
      ((choiceVectors_mem _ _ _).mp hv i)
    refine ⟨rfl, (fun hc i => (hh i).1 hc), funext (fun i => ?_)⟩
    exact (hh i).2
  · intro ⟨hroot,hind,hproj⟩
    cases A with
    | mk b f =>
      subst root
      refine List.mem_map.mpr ⟨f, (choiceVectors_mem _ _ _).mpr (fun i => ?_), rfl⟩
      exact (armChoices_mem b (P i) (f i)).mpr ⟨fun hb => hind hb i,
        congrFun hproj i⟩

noncomputable def complete (root : Bool) (r : Nat) (P : Trace m) : List (Spider.Config m) :=
  select (lifts root P) (fun A => A.rank = r)

theorem complete_nodup (root : Bool) (r : Nat) (P : Trace m) :
    (complete root r P).Nodup := nodup_select (lifts_nodup root P) _

theorem complete_mem {root : Bool} {r : Nat} {P : Trace m} {A : Spider.Config m} :
    A ∈ complete root r P ↔ A.centre = root ∧ A.Independent ∧ A.rank = r ∧ project A = P := by
  rw [complete, mem_select, lifts_mem]
  constructor
  · exact fun ⟨⟨hc,hi,hp⟩,hr⟩ => ⟨hc,hi,hr,hp⟩
  · exact fun ⟨hc,hi,hr,hp⟩ => ⟨⟨hc,hi,hp⟩,hr⟩

theorem complete_leaf_iff {root : Bool} {r : Nat} {P : Trace m} {A : Spider.Config m}
    (h : A ∈ complete root r P) (j : Fin m) :
    A.Has (.leaf j) ↔ (P j).right = true := by
  have hh := congrArg TraceArm.right (congrFun (complete_mem.mp h).2.2.2 j)
  change decide (A.arm j).hasLeaf = (P j).right at hh
  change (A.arm j).hasLeaf ↔ (P j).right = true
  rw [← hh]
  exact ⟨fun hp => decide_eq_true hp, fun hp => of_decide_eq_true hp⟩

def localFree (root : Bool) (p : TraceArm) : Nat :=
  (if root then 0 else p.freeB) + p.freeD

def localValid (root : Bool) (p : TraceArm) : Prop :=
  root = true → p.left = true → p.middle = false

theorem local_arm_count (root : Bool) (p : TraceArm) (h : localValid root p)
    (f : Int → Nat) (z : Int) :
    total (armChoices root p) (fun A => f (z - (A.size : Int))) =
      chooseSum (localFree root p) f (z - (p.rank : Int)) := by
  rcases p with ⟨l,c,s⟩
  cases root <;> cases l <;> cases c <;> cases s <;>
    simp [localValid, armChoices, localFree, TraceArm.freeB, TraceArm.freeD,
      TraceArm.rank, Spider.Arm.size, chooseSum, total_cons, total_nil, Nat.add_assoc,
      show z - 1 - 1 = z - 2 by omega] at *

theorem chooseSum_shift (n : Nat) (f : Int → Nat) (u z : Int) :
    chooseSum n (fun v => f (v-u)) z = chooseSum n f (z-u) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [chooseSum, ih]
    rw [show z-1-u = z-u-1 by omega]

/-- Count a vector of local choices with any continuation. -/
theorem choiceVectors_count_slots (allow : α → List β) (sz : β → Nat)
    (base free : α → Nat) (valid : α → Prop)
    (hl : ∀ x, valid x → ∀ (f : Int → Nat) (z : Int),
        total (allow x) (fun y => f (z - (sz y : Int))) =
          chooseSum (free x) f (z - (base x : Int)))
    (p : Fin n → α) (hp : ∀ i, valid (p i)) (f : Int → Nat) (z : Int) :
    total (choiceVectors allow n p) (fun a => f (z - (vectorSize sz a : Int))) =
      chooseSum (vectorSize free p) f (z - (vectorSize base p : Int)) := by
  induction n generalizing z with
  | zero => simp [choiceVectors, vectorSize, indices, chooseSum]
  | succ n ih =>
    let q : Fin n → α := fun i => p i.succ
    have hsplit :
        total (choiceVectors allow (n+1) p) (fun a => f (z - (vectorSize sz a : Int))) =
        total (allow (p 0)) (fun u =>
          total (choiceVectors allow n q) (fun a => f ((z - (sz u : Int)) - (vectorSize sz a : Int)))) := by
      rw [choiceVectors, total_map, total_countingPair]
      apply total_congr_on
      intro u _
      apply total_congr_on
      intro a _
      rw [vectorSize_cons]
      dsimp only
      congr 1
      omega
    rw [hsplit]
    have hn :
        total (allow (p 0)) (fun u =>
          total (choiceVectors allow n q) (fun a => f ((z - (sz u : Int)) - (vectorSize sz a : Int)))) =
        total (allow (p 0)) (fun u =>
          chooseSum (vectorSize free q) f ((z - (sz u : Int)) - (vectorSize base q : Int))) := by
      apply total_congr_on
      intro u _
      exact ih q (fun i => hp i.succ) _
    rw [hn]
    let g : Int → Nat := fun t => chooseSum (vectorSize free q) f (t - (vectorSize base q : Int))
    change total (allow (p 0)) (fun u => g (z - (sz u : Int))) = _
    rw [hl _ (hp 0) g, show g = _ from rfl, chooseSum_shift, chooseSum_add]
    have hb' : vectorSize base p = base (p 0) + vectorSize base q := by
      simp only [vectorSize, indices, total_cons, total_map, q] <;> rfl
    have hf' : vectorSize free p = free (p 0) + vectorSize free q := by
      simp only [vectorSize, indices, total_cons, total_map, q] <;> rfl
    rw [hb', hf']
    simp only [Int.natCast_add]
    congr 1
    omega

def w0 (r : Nat) (P : Trace m) : Nat :=
  binom (B P + D P) ((r : Int) - traceRank P)

noncomputable def w1 (r : Nat) (P : Trace m) : Nat := by
  classical
  exact if rootOK P then binom (D P) ((r : Int) - 1 - traceRank P) else 0

def localAllowed (root : Bool) (P : Trace m) : Prop := ∀ i, localValid root (P i)

theorem localAllowed_false (P : Trace m) : localAllowed false P := by
  intro i h
  cases h

theorem localAllowed_true_iff (P : Trace m) : localAllowed true P ↔ rootOK P := by
  constructor
  · exact fun h i => h i rfl
  · exact fun h i _ => h i

theorem lifts_allowed {root : Bool} {P : Trace m} {A : Spider.Config m}
    (h : A ∈ lifts root P) : localAllowed root P := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  have hh := (choiceVectors_mem _ _ _).mp hb
  intro i
  have hi := hh i
  generalize he : P i = tr at hi ⊢
  rcases tr with ⟨l,c,z⟩
  cases root <;> cases l <;> cases c <;> cases z <;>
    simp [localValid, armChoices] at *

theorem vector_free_eq (root : Bool) (P : Trace m) :
    vectorSize (localFree root) P = (if root then 0 else B P) + D P := by
  cases root <;> simp only [vectorSize, localFree, Bool.false_eq_true, if_false, if_true,
    B, D, Nat.zero_add, total_add]

theorem complete_count_valid (r : Nat) (root : Bool) (P : Trace m) (h : localAllowed root P) :
    (complete root r P).length =
      binom ((if root then 0 else B P) + D P) ((r : Int) - (root.toNat : Int) - traceRank P) := by
  rw [complete, ← count_length, count, lifts, total_map]
  let f : Int → Nat := fun z => if z = 0 then 1 else 0
  have hcount :
      total (choiceVectors (armChoices root) m P)
        (fun a => indicator ((⟨root,a⟩ : Spider.Config m).rank = r)) =
      total (choiceVectors (armChoices root) m P)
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
  rw [hcount, choiceVectors_count_slots _ _ TraceArm.rank (localFree root) (localValid root)
    (local_arm_count root) P h, vector_free_eq]
  rfl

theorem complete_false_exact (r : Nat) (P : Trace m) :
    (complete false r P).length = w0 r P := by
  simpa only [w0, Bool.false_eq_true, if_false, Bool.toNat_false, Int.natCast_zero,
    Int.sub_zero] using complete_count_valid r false P (localAllowed_false P)

theorem complete_true_exact (r : Nat) (P : Trace m) :
    (complete true r P).length = w1 r P := by
  classical
  by_cases h : rootOK P
  · simpa only [w1, h, if_pos, if_true, Nat.zero_add, Bool.toNat_true,
      Int.natCast_one] using complete_count_valid r true P ((localAllowed_true_iff P).mpr h)
  · have hh : complete true r P = [] := by
      cases he : complete true r P with
      | nil => rfl
      | cons a xs =>
        have ha : a ∈ complete true r P := by rw [he]; exact List.Mem.head xs
        exact False.elim (h ((localAllowed_true_iff P).mp
          (lifts_allowed ((mem_select.mp (show a ∈ select (lifts true P) _ from ha)).1))))
    simp [hh, w1, h]

theorem fibre_exact (r : Nat) (root : Bool) (P : Trace m) :
    (complete root r P).length = if root then w1 r P else w0 r P := by
  cases root
  · exact complete_false_exact r P
  · exact complete_true_exact r P

end DepthFive
