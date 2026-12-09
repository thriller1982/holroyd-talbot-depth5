module

public import DepthFive.Completion
public import Paired.Bound

@[expose] public section

namespace DepthFive
open PairSeat

/-- Forget the middle position of one trace. -/
def endArm (p : TraceArm) : PairSeat.Arm :=
  match p.left, p.right with
  | false, false => .empty
  | true, false => .a
  | false, true => .leaf
  | true, true => .ends

def endProject (P : Trace m) : PairSeat.Config m := ⟨false, fun i => endArm (P i)⟩

theorem endProject_leaf_iff (P : Trace m) (j : Fin m) :
    (endProject P).Has (.leaf j) ↔ (P j).right = true := by
  change (endArm (P j)).hasLeaf ↔ (P j).right = true
  rcases h : P j with ⟨a,c,l⟩
  cases a <;> cases l <;> simp [endArm, PairSeat.Arm.hasLeaf]

def endpointChoices (root : Bool) : PairSeat.Arm → List Spider.Arm
  | .empty => if root then [.empty,.c,.d] else [.empty,.b,.c,.d,.bd]
  | .a => if root then [.b,.bd] else [.a,.ac,.ad]
  | .leaf => if root then [.leaf,.cl] else [.leaf,.bl,.cl]
  | .ends => if root then [.bl] else [.al,.acl]
  | .b => []

theorem endpointChoices_mem (root : Bool) (x : PairSeat.Arm) (A : Spider.Arm) :
    A ∈ endpointChoices root x ↔ (root = true → ¬ A.hasA) ∧ endArm (projectCoordinate root A) = x := by
  cases root <;> cases x <;> cases A <;> decide

theorem endpointChoices_nodup (root : Bool) (x : PairSeat.Arm) :
    (endpointChoices root x).Nodup := by
  cases root <;> cases x <;> decide

def endpointLifts (root : Bool) (Q : PairSeat.Config m) : List (Spider.Config m) :=
  if Q.centre then [] else (choiceVectors (endpointChoices root) m Q.arm).map (fun p => ⟨root,p⟩)

theorem endpointLifts_mem {root : Bool} {Q : PairSeat.Config m} {A : Spider.Config m} :
    A ∈ endpointLifts root Q ↔ A.centre = root ∧ A.Independent ∧ endProject (project A) = Q := by
  cases hc : Q.centre with
  | true =>
    have hn : endProject (project A) ≠ Q := by
      intro he
      have hh := congrArg PairSeat.Config.centre he
      change false = Q.centre at hh
      simp [hc] at hh
    simp [endpointLifts, hc, hn]
  | false =>
    simp only [endpointLifts, hc, Bool.false_eq_true, if_false]
    constructor
    · intro hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      have hh (i : Fin m) := (endpointChoices_mem root (Q.arm i) (v i)).mp
        ((choiceVectors_mem _ _ _).mp hv i)
      exact ⟨rfl,(fun h i => (hh i).1 h),PairSeat.Config.eq_of_centre_arm hc.symm
        (fun i => (hh i).2)⟩
    · intro ⟨hroot,hind,hproj⟩
      cases A with
      | mk b f =>
        subst root
        refine List.mem_map.mpr ⟨f, (choiceVectors_mem _ _ _).mpr (fun i => ?_), rfl⟩
        exact (endpointChoices_mem b (Q.arm i) (f i)).mpr ⟨fun hb => hind hb i,
          congrArg (fun A : PairSeat.Config m => A.arm i) hproj⟩

theorem endpointLifts_nodup (root : Bool) (Q : PairSeat.Config m) :
    (endpointLifts root Q).Nodup := by
  cases hc : Q.centre <;> rw [endpointLifts, hc]
  · simp only [Bool.false_eq_true, if_false]
    apply nodup_map_on _ (choiceVectors_nodup _ (endpointChoices_nodup root) _)
    intro x _ y _ h
    exact congrArg Spider.Config.arm h
  · simp

noncomputable def endpointComplete (root : Bool) (r : Nat) (Q : PairSeat.Config m) :
    List (Spider.Config m) := select (endpointLifts root Q) (fun A => A.rank = r)

theorem endpointComplete_mem {root : Bool} {r : Nat} {Q : PairSeat.Config m} {A : Spider.Config m} :
    A ∈ endpointComplete root r Q ↔
      A.centre = root ∧ A.Independent ∧ A.rank = r ∧ endProject (project A) = Q := by
  rw [endpointComplete, mem_select, endpointLifts_mem]
  constructor
  · exact fun ⟨⟨hc,hi,hp⟩,hr⟩ => ⟨hc,hi,hr,hp⟩
  · exact fun ⟨hc,hi,hr,hp⟩ => ⟨⟨hc,hi,hp⟩,hr⟩

theorem endpointComplete_nodup (root : Bool) (r : Nat) (Q : PairSeat.Config m) :
    (endpointComplete root r Q).Nodup := nodup_select (endpointLifts_nodup root Q) _

theorem endpointComplete_leaf_iff {root : Bool} {r : Nat} {Q : PairSeat.Config m}
    {A : Spider.Config m} (h : A ∈ endpointComplete root r Q) (j : Fin m) :
    A.Has (.leaf j) ↔ Q.Has (.leaf j) := by
  rw [← (endpointComplete_mem.mp h).2.2.2, endProject_leaf_iff]
  change (A.arm j).hasLeaf ↔ decide (A.arm j).hasLeaf = true
  exact ⟨fun hp => decide_eq_true hp, fun hp => of_decide_eq_true hp⟩

theorem endpointComplete_split (root : Bool) (r : Nat) (Q : PairSeat.Config m) :
    (endpointComplete root r Q).length =
      total (select (traceListing m).items (fun P => endProject P = Q))
        (fun P => if root then w1 r P else w0 r P) := by
  let G := endpointComplete root r Q
  have hc : count G (fun A => endProject (project A) = Q) = G.length := by
    change total G (fun A => indicator (endProject (project A) = Q)) = G.length
    rw [← total_one G]
    exact total_congr_on (fun A hA => by simp [indicator, (endpointComplete_mem.mp hA).2.2.2])
  have hs := count_split_fibres (G := G) (traceListing m).nodup project
    (fun A _ => (traceListing m).full (project A)) (fun P => endProject P = Q)
  change G.length = _
  rw [← hc, hs]
  apply total_congr_on
  intro P hP
  rw [count_length, ← fibre_exact]
  have hQ := (mem_select.mp hP).2
  apply List.Perm.length_eq
  apply perm_of_mem_iff (nodup_select (endpointComplete_nodup _ _ _) _) (complete_nodup _ _ _)
  intro A
  rw [mem_select, endpointComplete_mem, complete_mem]
  constructor
  · exact fun ⟨⟨hc,hi,hr,_⟩,hp⟩ => ⟨hc,hi,hr,hp⟩
  · exact fun ⟨hc,hi,hr,hp⟩ => ⟨⟨hc,hi,hr,(congrArg endProject hp).trans hQ⟩,hp⟩

/-- Each occurrence of degree d contributes one copy of x to that power.
Repeating a degree records its multiplicity in the polynomial. -/
def degreeStep (choices : List Nat) (f : Int → Nat) (z : Int) : Nat :=
  total choices (fun d => f (z - (d : Int)))

/-- Iterated convolution of local degree lists. -/
def degreeProduct : List (List Nat) → (Int → Nat) → Int → Nat
  | [], f => f
  | choices :: rest, f => degreeStep choices (degreeProduct rest f)

theorem degreeStep_comm (a b : List Nat) (f : Int → Nat) :
    degreeStep a (degreeStep b f) = degreeStep b (degreeStep a f) := by
  funext z
  unfold degreeStep
  rw [total_comm]
  apply total_congr_on
  intro u _
  apply total_congr_on
  intro v _
  congr 1
  omega

theorem degreeProduct_perm {a b : List (List Nat)} (h : a.Perm b) (f : Int → Nat) :
    degreeProduct a f = degreeProduct b f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [degreeProduct, ih]
  | swap a b t => exact degreeStep_comm b a (degreeProduct t f)
  | trans _ _ i j => exact i.trans j

theorem choiceVectors_degrees (allow : α → List β) (sz : β → Nat)
    (p : Fin n → α) (f : Int → Nat) (z : Int) :
    total (choiceVectors allow n p) (fun a => f (z - (vectorSize sz a : Int))) =
      degreeProduct ((indices n).map (fun i => (allow (p i)).map sz)) f z := by
  induction n generalizing z with
  | zero => simp [choiceVectors, vectorSize, indices, degreeProduct]
  | succ n ih =>
    let q : Fin n → α := fun i => p i.succ
    rw [choiceVectors, total_map, total_countingPair]
    have hsplit :
        total (allow (p 0)) (fun u =>
          total (choiceVectors allow n q) (fun a => f (z - (vectorSize sz (Fin.cases u a) : Int)))) =
        total (allow (p 0)) (fun u =>
          degreeProduct ((indices n).map (fun i => (allow (q i)).map sz)) f
            (z - (sz u : Int))) := by
      apply total_congr_on
      intro u _
      rw [← ih q (z - (sz u : Int))]
      apply total_congr_on
      intro a _
      rw [vectorSize_cons]
      congr 1
      omega
    rw [hsplit]
    simp only [indices, List.map_cons, List.map_map, degreeProduct, degreeStep, total_map, q]
    rfl

def extraDegrees (root : Bool) : PairSeat.Shape → List Nat
  | .empty => if root then [0,1,1] else [0,1,1,1,2]
  | .single => if root then [0,1] else [0,1,1]
  | .double => if root then [0] else [0,1]
  | .middle => []

def shapeRank : PairSeat.Shape → Nat
  | .empty | .middle => 0
  | .single => 1
  | .double => 2

theorem endpointDegrees (root : Bool) (x : PairSeat.Arm) :
    (endpointChoices root x).map Spider.Arm.size =
      (extraDegrees root x.shape).map (fun d => shapeRank x.shape + d) := by
  cases root <;> cases x <;> rfl

theorem degreeStep_shift (l : List Nat) (f : Int → Nat) (u z : Int) :
    degreeStep l (fun t => f (t-u)) z = degreeStep l f (z-u) := by
  unfold degreeStep
  apply total_congr_on
  intro a _
  dsimp only
  congr 1
  omega

theorem degreeProduct_shifted (root : Bool) (sh : List PairSeat.Shape) (f : Int → Nat) (z : Int) :
    degreeProduct (sh.map (fun x => (extraDegrees root x).map (fun d => shapeRank x + d))) f z =
      degreeProduct (sh.map (extraDegrees root)) f (z - (total sh shapeRank : Int)) := by
  induction sh generalizing z with
  | nil => simp [degreeProduct]
  | cons s sh ih =>
    simp only [List.map_cons, degreeProduct, degreeStep, total_map, total_cons]
    apply total_congr_on
    intro w _
    rw [ih]
    congr 1
    omega

theorem shape_list_count (Q : PairSeat.Config m) (s : PairSeat.Shape) :
    ((indices m).map (fun i => (Q.arm i).shape)).count s = Profile Q s := by
  unfold Profile
  generalize indices m = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons, List.count_cons, count, total_cons]
    classical
    by_cases h : (Q.arm i).shape = s
    · simp [h, indicator, Nat.add_comm] at *
      exact ih
    · simp [h, indicator] at *
      exact ih

noncomputable def endpointShapeList (Q : PairSeat.Config m) : List PairSeat.Shape :=
  List.replicate (Profile Q .empty) .empty ++ List.replicate (Profile Q .middle) .middle ++
  List.replicate (Profile Q .single) .single ++ List.replicate (Profile Q .double) .double

theorem endpointShapeList_perm (Q : PairSeat.Config m) :
    ((indices m).map (fun i => (Q.arm i).shape)).Perm (endpointShapeList Q) := by
  apply List.perm_iff_count.mpr
  intro s
  rw [shape_list_count]
  cases s <;> simp [endpointShapeList, List.count_replicate]

/-- On a genuine paired layer, these are the coefficients of
(1+2x)^e(1+x)^s (centre present), or P_3^e P_2^s P_1^d (centre absent). -/
def endpointCoefficient (root : Bool) (e s d : Nat) (z : Int) : Nat :=
  degreeProduct (((List.replicate e PairSeat.Shape.empty ++ List.replicate s PairSeat.Shape.single) ++
    List.replicate d PairSeat.Shape.double).map (extraDegrees root))
    (fun i => if i = 0 then 1 else 0) z

theorem endpoint_weight_layer (root : Bool) (r : Nat) (Q : PairSeat.Config m)
    (hp : PairSeat.Pure Q) :
    (endpointComplete root r Q).length =
      endpointCoefficient root (Profile Q .empty) (Profile Q .single) (Profile Q .double)
        ((r : Int) - (root.toNat : Int) - (PairSeat.seats Q : Int)) := by
  simp only [endpointComplete, ← count_length, count, endpointLifts, hp.1, Bool.false_eq_true, if_false, total_map]
  let f : Int → Nat := fun z => if z = 0 then 1 else 0
  have hcount :
      total (choiceVectors (endpointChoices root) m Q.arm)
        (fun a => indicator ((⟨root,a⟩ : Spider.Config m).rank = r)) =
      total (choiceVectors (endpointChoices root) m Q.arm)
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
  rw [hcount, choiceVectors_degrees]
  have hd :
      ((indices m).map (fun i => (endpointChoices root (Q.arm i)).map Spider.Arm.size)) =
      (((indices m).map (fun i => (Q.arm i).shape)).map
        (fun s => (extraDegrees root s).map (fun d => shapeRank s + d))) := by
    simp only [List.map_map, Function.comp_def, endpointDegrees]
  rw [hd, degreeProduct_shifted]
  have hsz : total ((indices m).map (fun i => (Q.arm i).shape)) shapeRank = PairSeat.seats Q := by
    rw [total_map]
    have hshape (x : PairSeat.Arm) : shapeRank x.shape = x.endSize := by cases x <;> rfl
    simp only [hshape]
    rw [endsize_profile]
    simp only [PairSeat.seats, Nat.mul_comm]
  rw [hsz]
  have hperm := (endpointShapeList_perm Q).map (extraDegrees root)
  have he := degreeProduct_perm hperm f
  rw [he]
  simp [endpointShapeList, hp.2, endpointCoefficient, f]

theorem endpoint_weight_orbit (root : Bool) (r : Nat) {Q T : PairSeat.Config m}
    (hp : PairSeat.Pure Q) (hT : T ∈ orbit Q) :
    (endpointComplete root r T).length = (endpointComplete root r Q).length := by
  have hh := layer_data (orbit_mem.mp hT).2
  have hT' : PairSeat.Pure T := ⟨hh.1.trans hp.1, (hh.2 .middle).trans hp.2⟩
  rw [endpoint_weight_layer root r T hT', endpoint_weight_layer root r Q hp,
    hh.2 .empty, hh.2 .single, hh.2 .double]
  simp [PairSeat.seats, hh.2 .single, hh.2 .double]

end DepthFive
