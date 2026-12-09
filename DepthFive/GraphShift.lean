module

/- Adapted in part from holroyd-talbot-depth4 (thriller1982, MIT). -/
public import Spider.Model

@[expose] public section

namespace Spider
open Config PairSeat

theorem meets_symm {A B : Config m} (h : A.Meets B) : B.Meets A := by
  obtain ⟨v, hA, hB⟩ := h
  exact ⟨v, hB, hA⟩

def Arm.dToLeaf : Arm → Arm
  | .d => .leaf
  | .ad => .al
  | .bd => .bl
  | s => s

def DMove (i : Fin m) (A : Config m) : Config m := A.update i (A.arm i).dToLeaf

def DEligible (i : Fin m) (A : Config m) : Prop := (A.arm i).hasD

@[simp] theorem DMove_centre (i : Fin m) (A : Config m) :
    (DMove i A).centre = A.centre := rfl

@[simp] theorem DMove_self (i : Fin m) (A : Config m) :
    (DMove i A).arm i = (A.arm i).dToLeaf := by simp [DMove]

@[simp] theorem DMove_other (i j : Fin m) (A : Config m) (h : j ≠ i) :
    (DMove i A).arm j = A.arm j := by simp [DMove, h]

theorem DMove_inj {i : Fin m} {A B : Config m} (ha : DEligible i A)
    (hb : DEligible i B) (he : DMove i A = DMove i B) : A = B := by
  have hc := congrArg Config.centre he
  refine eq_of_centre_arm hc fun j => ?_
  have h := congrArg (fun C => C.arm j) he
  by_cases hj : j = i
  · subst j
    cases hA : A.arm i <;> cases hB : B.arm i <;>
      simp [DEligible, hA, hB, Arm.hasD, Arm.dToLeaf] at ha hb h ⊢
  · simpa [hj] using h

theorem DMove_has {i : Fin m} {A : Config m} (ha : DEligible i A) (v : Vertex m) :
    (DMove i A).Has v ↔ v = .leaf i ∨ (v ≠ .d i ∧ A.Has v) := by
  cases v with
  | centre => simp [Has]
  | a j | b j | c j | d j | leaf j =>
    by_cases hj : j = i
    · subst j
      cases hA : A.arm i <;>
        simp [DEligible, Has, hA, Arm.dToLeaf, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasD, Arm.hasLeaf] at ha ⊢
    · simp [Has, hj]

theorem DMove_fresh {i : Fin m} {A : Config m} (h : DEligible i A) : ¬ A.Has (.leaf i) := by
  cases hA : A.arm i <;> simp [DEligible, Has, hA, Arm.hasD, Arm.hasLeaf] at h ⊢

theorem DMove_data {i : Fin m} {A : Config m} (ha : DEligible i A) (hi : A.Independent) :
    (DMove i A).Independent ∧ (DMove i A).rank = A.rank ∧
      (DMove i A).leaves = A.leaves + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hc j
    by_cases h : j = i
    · subst j
      have hh := hi hc i
      cases hA : A.arm i <;> simp [DEligible, hA, Arm.hasD, Arm.dToLeaf, Arm.hasA] at ha hh ⊢
    · simpa [h] using hi hc j
  · have hh := A.update_rank i (A.arm i).dToLeaf
    change (DMove i A).rank + (A.arm i).size = A.rank + (A.arm i).dToLeaf.size at hh
    cases hA : A.arm i <;> simp [DEligible, hA, Arm.hasD, Arm.dToLeaf, Arm.size] at ha hh <;> omega
  · have hh := A.update_leaves i (A.arm i).dToLeaf
    change (DMove i A).leaves + (A.arm i).leafCount = A.leaves + (A.arm i).dToLeaf.leafCount at hh
    cases hA : A.arm i <;>
      simp [DEligible, hA, Arm.hasD, Arm.dToLeaf, Arm.leafCount] at ha hh <;> omega

def Good (F : Family m) (r : Nat) : Prop :=
  F.Nodup ∧ (∀ A ∈ F, A.Independent ∧ A.rank = r) ∧
  (∀ A ∈ F, ∀ B ∈ F, A.Meets B)

def Closed (F : Family m) (eligible : Config m → Prop) (move : Config m → Config m) : Prop :=
  ∀ A ∈ F, eligible A → move A ∈ F

noncomputable def moved (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) (A : Config m) : Config m := by
  classical
  exact if eligible A ∧ move A ∉ F then move A else A

noncomputable def shrink (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) : Family m := F.map (moved F eligible move)

theorem shrink_wellformed {F : Family m} {r : Nat} {eligible : Config m → Prop}
    {move : Config m → Config m} (hn : F.Nodup)
    (hvalid : ∀ A ∈ F, A.Independent ∧ A.rank = r)
    (hinj : ∀ {A B}, eligible A → eligible B → move A = move B → A = B)
    (hproperties : ∀ A ∈ F, eligible A → (move A).Independent ∧ (move A).rank = A.rank) :
    (shrink F eligible move).Nodup ∧
      (∀ A ∈ shrink F eligible move, A.Independent ∧ A.rank = r) := by
  classical
  refine ⟨nodup_map_on _ hn ?_, ?_⟩
  · intro A hA B hB he
    simp only [moved] at he
    split at he <;> rename_i ha <;> split at he <;> rename_i hb
    · exact hinj ha.1 hb.1 he
    · exact False.elim (ha.2 (he ▸ hB))
    · exact False.elim (hb.2 (he.symm ▸ hA))
    · exact he
  · intro C hC
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    unfold moved
    split
    · rename_i h
      have hh := hproperties A hA h.1
      exact ⟨hh.1, hh.2.trans (hvalid A hA).2⟩
    · exact hvalid A hA

theorem shrink_good {F : Family m} {r : Nat} {eligible : Config m → Prop}
    {move : Config m → Config m} (hg : Good F r)
    (hinj : ∀ {A B}, eligible A → eligible B → move A = move B → A = B)
    (hproperties : ∀ A ∈ F, eligible A → (move A).Independent ∧ (move A).rank = A.rank)
    (hboth : ∀ A ∈ F, ∀ B ∈ F, eligible A → eligible B → (move A).Meets (move B))
    (hone : ∀ A ∈ F, ∀ B ∈ F, eligible A → (eligible B → move B ∈ F) → (move A).Meets B) :
    Good (shrink F eligible move) r := by
  classical
  have hw := shrink_wellformed hg.1 hg.2.1 hinj hproperties
  refine ⟨hw.1, hw.2, ?_⟩

  · intro C hC D hD
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
    simp only [moved]
    split <;> rename_i ha <;> split <;> rename_i hb
    · exact hboth A hA B hB ha.1 hb.1
    · exact hone A hA B hB ha.1 (fun h => Classical.byContradiction fun hn => hb ⟨h, hn⟩)
    · exact meets_symm (hone B hB A hA hb.1 (fun h => Classical.byContradiction fun hn => ha ⟨h, hn⟩))
    · exact hg.2.2 A hA B hB

theorem shrink_length (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) : (shrink F eligible move).length = F.length := by
  simp [shrink]

theorem shrink_progress {F : Family m} {eligible : Config m → Prop}
    {move : Config m → Config m} (hn : ¬ Closed F eligible move)
    (w : Config m → Nat) (h : ∀ A ∈ F, eligible A → w A < w (move A)) :
    total F w < total (shrink F eligible move) w := by
  classical
  rw [shrink, total_map]
  apply total_lt
  · intro A hA
    unfold moved
    split
    · rename_i ht; exact Nat.le_of_lt (h A hA ht.1)
    · exact Nat.le_refl _
  · have hh : ∃ A ∈ F, eligible A ∧ move A ∉ F := by
      apply Classical.byContradiction
      intro he
      apply hn
      intro A hA hE
      exact Classical.byContradiction (fun h => he ⟨A, hA, hE, h⟩)
    obtain ⟨A, hA, he, hm⟩ := hh
    exact ⟨A, hA, by simpa [moved, he, hm] using h A hA he⟩


/-- The two ordinary arm compressions are instances of moving a single vertex. -/
theorem replacement_shrink_good {F : Family m} {r : Nat} {eligible : Config m → Prop}
    {move : Config m → Config m} (hg : Good F r) (src dst : Vertex m)
    (hinj : ∀ {A B}, eligible A → eligible B → move A = move B → A = B)
    (hproperties : ∀ A ∈ F, eligible A → (move A).Independent ∧ (move A).rank = A.rank)
    (hsrc : ∀ A, eligible A ↔ A.Has src)
    (hfresh : ∀ A, eligible A → ¬ A.Has dst)
    (hmem : ∀ A, eligible A → ∀ v, (move A).Has v ↔ v = dst ∨ (v ≠ src ∧ A.Has v)) :
    Good (shrink F eligible move) r := by
  apply shrink_good hg hinj hproperties
  · intro A _ B _ ha hb
    exact ⟨dst, (hmem A ha dst).mpr (.inl rfl), (hmem B hb dst).mpr (.inl rfl)⟩
  · intro A hA B hB ha hstay
    by_cases hb : eligible B
    · obtain ⟨v, hAv, hmv⟩ := hg.2.2 A hA (move B) (hstay hb)
      rcases (hmem B hb v).mp hmv with he | hv
      · subst v; exact False.elim (hfresh A ha hAv)
      · exact ⟨v, (hmem A ha v).mpr (.inr ⟨hv.1, hAv⟩), hv.2⟩
    · obtain ⟨v, hAv, hBv⟩ := hg.2.2 A hA B hB
      exact ⟨v, (hmem A ha v).mpr (.inr ⟨fun h => hb ((hsrc B).mpr (h ▸ hBv)), hAv⟩), hBv⟩

theorem leaves_le_rank (A : Config m) : A.leaves ≤ A.rank := by
  have h : total (indices m) (fun i => (A.arm i).leafCount) ≤
      total (indices m) (fun i => (A.arm i).size) := by
    apply total_mono
    intro i _
    cases A.arm i <;> decide
  unfold leaves rank
  omega

/-- Bounded increasing integer weights imply existence of a final stable family. -/
private theorem normalize_weight
    (w : Config m → Nat) (hw : ∀ A, w A ≤ A.rank) (P stable : Family m → Prop)
    (step : ∀ F, Good F r → P F → stable F ∨
      ∃ G, Good G r ∧ P G ∧ G.length = F.length ∧ total F w < total G w)
    {F : Family m} (hg : Good F r) (hp : P F) :
    ∃ G : Family m, Good G r ∧ G.length = F.length ∧ P G ∧ stable G := by
  have bound (K : Family m) (hK : Good K r) : total K w ≤ K.length * r := by
    simpa only [total_const] using (total_mono (xs := K) (f := w) (g := fun _ => r)
      (fun A hA => (hK.2.1 A hA).2 ▸ hw A))
  suffices h : ∀ n (F : Family m), F.length * r - total F w = n →
      Good F r → P F → ∃ G : Family m, Good G r ∧ G.length = F.length ∧ P G ∧ stable G from
    h _ F rfl hg hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F he hg hp
    rcases step F hg hp with hs | ⟨G, hG, hGP, hlen, hi⟩
    · exact ⟨F, hg, rfl, hp, hs⟩
    · have hlt : G.length * r - total G w < n := by
        have hGbound := bound G hG
        have hFbound := bound F hg
        rw [hlen] at hGbound ⊢
        omega
      obtain ⟨K, hK, hkl, hkp, hks⟩ := ih _ hlt _ rfl hG hGP
      exact ⟨K, hK, hkl.trans hlen, hkp, hks⟩


theorem D_shrink_good {F : Family m} (hg : Good F r) (i : Fin m) :
    Good (shrink F (DEligible i) (DMove i)) r := by
  refine replacement_shrink_good hg (.d i) (.leaf i) (fun ha hb he => DMove_inj ha hb he)
    (fun A hA ha => ?_) (fun _ => Iff.rfl) (fun _ => DMove_fresh) (fun _ => DMove_has)
  have h := DMove_data ha (hg.2.1 A hA).1
  exact ⟨h.1, h.2.1⟩

def DStable (F : Family m) : Prop := ∀ i, Closed F (DEligible i) (DMove i)

theorem normalizeD {F : Family m} (hg : Good F r) :
    ∃ G : Family m, Good G r ∧ G.length = F.length ∧ DStable G := by
  classical
  have step (F : Family m) (hF : Good F r) (_ : True) : DStable F ∨
      ∃ G : Family m, Good G r ∧ True ∧ G.length = F.length ∧ total F Config.leaves < total G Config.leaves := by
    by_cases hd : DStable F
    · exact .inl hd
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hd
      exact .inr ⟨_, D_shrink_good hF i, trivial, shrink_length _ _ _,
        shrink_progress hi _ (fun A hA ha => by rw [(DMove_data ha (hF.2.1 A hA).1).2.2]; omega)⟩
  obtain ⟨G, hG, hl, _, hs⟩ :=
    normalize_weight Config.leaves leaves_le_rank (fun _ => True) DStable step hg trivial
  exact ⟨G, hG, hl, hs⟩

/-- Labels surviving the initial erasure of fourth vertices. -/
def DKeep (v : Vertex m) : Prop := ∀ i, v ≠ .d i

theorem dFree_meets {F : Family m} (stable : DStable F)
    (pairwise : ∀ A ∈ F, ∀ B ∈ F, A.Meets B) {A B : Config m} (ha : A ∈ F) (hb : B ∈ F) :
    ∃ v, DKeep v ∧ A.Has v ∧ B.Has v := by
  classical
  apply Classical.byContradiction
  intro hno
  let Avoid (C : Config m) : Prop := ∀ v, DKeep v → C.Has v → B.Has v → False
  have hA : Avoid A := fun v hk hv hw => hno ⟨v, hk, hv, hw⟩
  have clear (xs : List (Fin m)) :
      ∀ C ∈ F, Avoid C →
      ∃ C' ∈ F, Avoid C' ∧ ∀ i ∈ xs, C'.Has (.d i) → B.Has (.d i) → False := by
    induction xs with
    | nil =>
      intro C hc hcavoid
      exact ⟨C, hc, hcavoid, fun _ hi => by cases hi⟩
    | cons i xs ih =>
      intro C hc hcavoid
      obtain ⟨C', hc', havoid, hd⟩ := ih C hc hcavoid
      by_cases hshare : C'.Has (.d i) ∧ B.Has (.d i)
      · have he : DEligible i C' := hshare.1
        refine ⟨DMove i C', stable i C' hc' he, ?_, ?_⟩
        · intro v hk hv hw
          rcases (DMove_has he v).mp hv with hh | hh
          · subst v; exact DMove_fresh (A := B) hshare.2 hw
          · exact havoid v hk hh.2 hw
        · intro j hj hv hw
          have hOld := (DMove_has he (.d j)).mp hv
          rcases hOld with hNew | ⟨hne, before⟩
          · cases hNew
          · rcases List.mem_cons.mp hj with heq | hx
            · subst j; exact hne rfl
            · exact hd j hx before hw
      · refine ⟨C', hc', havoid, ?_⟩
        intro j hj hv hw
        rcases List.mem_cons.mp hj with heq | hx
        · subst j; exact hshare ⟨hv, hw⟩
        · exact hd j hx hv hw
  obtain ⟨A', ha', havoid, hd⟩ := clear (indices m) A ha hA
  obtain ⟨v, hv, hw⟩ := pairwise A' ha' B hb
  by_cases hk : DKeep v
  · exact havoid v hk hv hw
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp hk
    have hvi : v = .d i := Classical.byContradiction hi
    subst v
    exact hd i (mem_indices i) hv hw

end Spider
