module

public import DepthFive.Centre
public import DepthFive.WeightedErase

@[expose] public section

namespace DepthFive
open PairSeat

def graphTag (A : Spider.Config m) : Tagged m := (A.centre, project A)

noncomputable def taggedImage (F : List (Spider.Config m)) : List (Tagged m) :=
  select (Listing.prod Listing.bool (traceListing m)).items (fun X => ∃ A ∈ F, graphTag A = X)

theorem taggedImage_mem {F : List (Spider.Config m)} {X : Tagged m} :
    X ∈ taggedImage F ↔ ∃ A ∈ F, graphTag A = X := by
  rw [taggedImage, mem_select]
  exact ⟨And.right, fun h => ⟨(Listing.prod Listing.bool (traceListing m)).full X,h⟩⟩

theorem taggedImage_nodup (F : List (Spider.Config m)) : (taggedImage F).Nodup :=
  nodup_select (Listing.prod Listing.bool (traceListing m)).nodup _

theorem tag_completion {F : List (Spider.Config m)} {r : Nat}
    (hi : ∀ A ∈ F, A.Independent ∧ A.rank = r) {A : Spider.Config m} (hA : A ∈ F)
    {X : Tagged m} (h : graphTag A = X) :
    A ∈ complete X.1 r X.2 := by
  exact complete_mem.mpr ⟨congrArg Prod.fst h,(hi A hA).1,(hi A hA).2,congrArg Prod.snd h⟩

theorem tag_weight_eq (r : Nat) (X : Tagged m) :
    (complete X.1 r X.2).length = taggedWeight r X :=
  fibre_exact r X.1 X.2

theorem tag_mass {F : List (Spider.Config m)} {r : Nat} (hF : F.Nodup)
    (hi : ∀ A ∈ F, A.Independent ∧ A.rank = r) :
    F.length ≤ total (taggedImage F) (taggedWeight r) := by
  have he := total_split_weighted_fibres (taggedImage_nodup F) graphTag
    (fun A hA => taggedImage_mem.mpr ⟨A,hA,rfl⟩) (fun _ => 1)
  simp only [total_one] at he
  rw [he]
  apply total_mono
  intro X _
  rw [← tag_weight_eq]
  have hsub (A) (hA : A ∈ select F (fun A => X = graphTag A)) : A ∈ complete X.1 r X.2 :=
    tag_completion hi (mem_select.mp hA).1 (mem_select.mp hA).2.symm
  simpa only [total_one] using total_le_of_subset (nodup_select hF _) hsub (fun _ => 1)

theorem taggedImage_good {F : List (Spider.Config m)} {r : Nat} (_hF : F.Nodup)
    (hi : ∀ A ∈ F, A.Independent ∧ A.rank = r)
    (hh : ∀ A ∈ F, ∀ B ∈ F, (A.centre = true ∧ B.centre = true) ∨ traceMeets (project A) (project B)) :
    TaggedGood r (taggedWeight r) (taggedImage F) := by
  refine ⟨taggedImage_nodup F,?_,?_⟩
  · intro X hX
    obtain ⟨A,hA,h⟩ := taggedImage_mem.mp hX
    rw [← tag_weight_eq]
    have hm := tag_completion hi hA h
    cases he : complete X.1 r X.2 with
    | nil => simp [he] at hm
    | cons => simp
  · intro X hX Y hY
    obtain ⟨A,hA,rfl⟩ := taggedImage_mem.mp hX
    obtain ⟨B,hB,rfl⟩ := taggedImage_mem.mp hY
    rcases hh A hA B hB with hm | ⟨v,hvA,hvB⟩
    · exact ⟨none,hm.1,hm.2⟩
    · exact ⟨some v,hvA,hvB⟩

noncomputable def eraseTagged (F : List (Tagged m)) : List (Trace m) :=
  select (traceListing m).items (fun P => ∃ X ∈ F, X.2 = P)

theorem eraseTagged_mem {F : List (Tagged m)} {P : Trace m} :
    P ∈ eraseTagged F ↔ ∃ X ∈ F, X.2 = P := by
  rw [eraseTagged, mem_select]
  exact ⟨And.right,fun h => ⟨(traceListing m).full P,h⟩⟩

theorem eraseTagged_nodup (F : List (Tagged m)) : (eraseTagged F).Nodup :=
  nodup_select (traceListing m).nodup _

theorem eraseTagged_meets {F : List (Tagged m)}
    (hi : ∀ X ∈ F, ∀ Y ∈ F, traceMeets X.2 Y.2) :
    ∀ P ∈ eraseTagged F, ∀ Q ∈ eraseTagged F, traceMeets P Q := by
  intro P hP Q hQ
  obtain ⟨X,hX,rfl⟩ := eraseTagged_mem.mp hP
  obtain ⟨Y,hY,rfl⟩ := eraseTagged_mem.mp hQ
  exact hi X hX Y hY

theorem eraseTagged_mass (r : Nat) {F : List (Tagged m)} (hF : F.Nodup) :
    total F (taggedWeight r) ≤ total (eraseTagged F) (w0 r) + total (eraseTagged F) (w1 r) := by
  rw [← total_add,total_split_weighted_fibres (eraseTagged_nodup F) Prod.snd
    (fun A hA => eraseTagged_mem.mpr ⟨A,hA,rfl⟩) (taggedWeight r)]
  apply total_mono
  intro P _
  have hs (X : Tagged m) (hX : X ∈ select F (fun X => P = X.snd)) :
      X ∈ [(false,P),(true,P)] := by
    obtain ⟨b,Q⟩ := X
    have hPQ : P = Q := (mem_select.mp hX).2
    subst Q
    cases b <;> simp
  have HH := total_le_of_subset (nodup_select hF _) hs (taggedWeight r)
  simpa [taggedWeight] using HH

end DepthFive
