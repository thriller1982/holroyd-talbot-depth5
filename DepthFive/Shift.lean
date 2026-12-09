module

public import Paired.Counting

@[expose] public section

namespace DepthFive
open PairSeat

def Related (has : α → ν → Prop) (A B : α) : Prop := ∃ v, has A v ∧ has B v

def Stable (F : List α) (eligible : α → Prop) (move : α → α) : Prop :=
  ∀ A ∈ F, eligible A → move A ∈ F

noncomputable def imageAt (F : List α) (eligible : α → Prop) (move : α → α) (A : α) : α := by
  classical
  exact if eligible A ∧ move A ∉ F then move A else A

noncomputable def shift (F : List α) (eligible : α → Prop) (move : α → α) : List α :=
  F.map (imageAt F eligible move)

theorem shift_nodup {F : List α} {eligible : α → Prop} {move : α → α}
    (hF : F.Nodup) (hinj : ∀ A B, eligible A → eligible B → move A = move B → A = B) :
    (shift F eligible move).Nodup := by
  classical
  apply nodup_map_on _ hF
  intro A hA B hB he
  simp only [imageAt] at he
  split at he <;> rename_i ha <;> split at he <;> rename_i hb
  · exact hinj A B ha.1 hb.1 he
  · exact False.elim (ha.2 (he ▸ hB))
  · exact False.elim (hb.2 (he.symm ▸ hA))
  · exact he

theorem shift_valid {F : List α} {valid eligible : α → Prop} {move : α → α}
    (hv : ∀ A ∈ F, valid A) (hm : ∀ A ∈ F, eligible A → valid (move A)) :
    ∀ A ∈ shift F eligible move, valid A := by
  intro B hB
  rcases List.mem_map.mp hB with ⟨A,hA,rfl⟩
  unfold imageAt
  split
  · rename_i h; exact hm A hA h.1
  · exact hv A hA

theorem shift_mass {F : List α} {eligible : α → Prop} {move : α → α} (w : α → Nat)
    (hm : ∀ A ∈ F, eligible A → w A ≤ w (move A)) :
    total F w ≤ total (shift F eligible move) w := by
  rw [shift, total_map]
  apply total_mono
  intro A hA
  unfold imageAt
  split
  · rename_i h; exact hm A hA h.1
  · exact Nat.le_refl _

theorem shift_potential {F : List α} {eligible : α → Prop} {move : α → α} (bad : α → Nat)
    (hn : ¬ Stable F eligible move)
    (hm : ∀ A ∈ F, eligible A → bad (move A) < bad A) :
    total (shift F eligible move) bad < total F bad := by
  classical
  rw [shift, total_map]
  apply total_lt
  · intro A hA
    unfold imageAt
    split
    · rename_i h; exact Nat.le_of_lt (hm A hA h.1)
    · exact Nat.le_refl _
  · have hh : ∃ A ∈ F, eligible A ∧ move A ∉ F := by
      apply Classical.byContradiction
      intro hl
      apply hn
      intro A hA he
      apply Classical.byContradiction
      intro hno
      exact hl ⟨A,hA,he,hno⟩
    obtain ⟨A,hA,he,hnm⟩ := hh
    exact ⟨A,hA,by simpa [imageAt, he, hnm] using hm A hA he⟩

theorem shift_intersects {has : α → ν → Prop} {F : List α}
    {eligible : α → Prop} {move : α → α} (src dst : ν)
    (hF : ∀ A ∈ F, ∀ B ∈ F, Related has A B)
    (hE : ∀ A ∈ F, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v)) :
    ∀ A ∈ shift F eligible move, ∀ B ∈ shift F eligible move, Related has A B := by
  classical
  have one {A B : α} (hA : A ∈ F) (hB : B ∈ F) (he : eligible A)
      (hs : eligible B → move B ∈ F) : Related has (move A) B := by
    by_cases hdst : has B dst
    · exact ⟨dst,(hmove A hA he dst).mpr (.inl rfl),hdst⟩
    by_cases hsrc : has B src
    · have hBE := (hE B hB).mpr ⟨hsrc, hdst⟩
      obtain ⟨v,hvA,hvB⟩ := hF A hA (move B) (hs hBE)
      rcases (hmove B hB hBE v).mp hvB with h | h
      · exact False.elim ((hE A hA).mp he |>.2 (h ▸ hvA))
      · exact ⟨v,(hmove A hA he v).mpr (.inr ⟨h.1,hvA⟩),h.2⟩
    · obtain ⟨v,hvA,hvB⟩ := hF A hA B hB
      exact ⟨v,(hmove A hA he v).mpr (.inr ⟨fun h => hsrc (h ▸ hvB),hvA⟩),hvB⟩
  intro F1 hF1 F2 hF2
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hF1
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hF2
  simp only [imageAt]
  split <;> rename_i ha <;> split <;> rename_i hb
  · exact ⟨dst,(hmove A hA ha.1 dst).mpr (.inl rfl),(hmove B hB hb.1 dst).mpr (.inl rfl)⟩
  · exact one hA hB ha.1 (fun h => Classical.byContradiction fun hn => hb ⟨h,hn⟩)
  · obtain ⟨v,hvB,hvA⟩ := one hB hA hb.1
      (fun h => Classical.byContradiction fun hn => ha ⟨h,hn⟩)
    exact ⟨v,hvA,hvB⟩
  · exact hF A hA B hB

/-- Iterate possibly different shifts while a natural-valued potential decreases. -/
theorem stabilize {good : List α → Prop} {closed : List α → Prop} (w bad : α → Nat)
    (hstep : ∀ F, good F → ¬ closed F →
      ∃ G, good G ∧ total F w ≤ total G w ∧ total G bad < total F bad)
    {F : List α} (hF : good F) :
    ∃ G, good G ∧ closed G ∧ total F w ≤ total G w := by
  let motive : Nat → Prop := fun n => ∀ H, total H bad = n → good H →
    ∃ G, good G ∧ closed G ∧ total H w ≤ total G w
  have all (n : Nat) : motive n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro H hh hg
      by_cases hc : closed H
      · exact ⟨H,hg,hc,Nat.le_refl _⟩
      · obtain ⟨J,hJ,hwt,hdec⟩ := hstep H hg hc
        obtain ⟨G,hG,hC,hW⟩ := ih (total J bad) (hh ▸ hdec) J rfl hJ
        exact ⟨G,hG,hC,Nat.le_trans hwt hW⟩
  exact all (total F bad) F rfl hF

end DepthFive
