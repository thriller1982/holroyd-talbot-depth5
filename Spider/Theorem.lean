module

public import Spider.Graph
public import DepthFive.CrossCentre
public import DepthFive.TagBridge
public import DepthFive.EndpointBounds
public import DepthFive.StarCoefficient

@[expose] public section

namespace DepthFive

open PairSeat

theorem rooted_leaf_bound {F : List (Trace m)} (hF : F.Nodup) {r : Nat} (hr : r ≤ m)
    (hi : ∀ P ∈ F, ∀ Q ∈ F, traceMeets P Q) (j : Fin m) :
    total F (w1 r) ≤ (select (Spider.star r (.leaf j)) (fun A => A.centre = true)).length := by
  obtain ⟨G,hG,hp,hI,hW⟩ := rooted_eliminate_all (r := r) hF hi
  apply Nat.le_trans hW
  rw [← endpoint_star_mass]
  exact endpointImage_bound hr (w1 r) true hp
    (fun P hP Q hQ => endProject_intersects (hI P hP Q hQ)) (rooted_fibre_le r G hG) j

theorem unrooted_leaf_bound {F : List (Trace m)} (hF : F.Nodup) {r : Nat} (hr : r ≤ m)
    (hi : ∀ P ∈ F, ∀ Q ∈ F, traceMeets P Q) (j : Fin m) :
    total F (w0 r) ≤ (select (Spider.star r (.leaf j)) (fun A => A.centre = false)).length := by
  classical
  let G := select F (fun P => 0 < w0 r P)
  have he : total G (w0 r) = total F (w0 r) := by
    rw [total_select]
    apply total_congr_on
    intro P _
    by_cases h : 0 < w0 r P
    · simp [indicator,h]
    · have h0 : w0 r P = 0 := by omega
      simp [indicator,h0]
  have hg : WeightedGood traceMeets (MidClean []) (unrootedWeight r) G := by
    refine ⟨nodup_select hF _,?_,?_⟩
    · intro P hP
      exact ⟨fun _ h => False.elim (List.not_mem_nil h),(mem_select.mp hP).2⟩
    · intro P hP Q hQ
      exact hi P (mem_select.mp hP).1 Q (mem_select.mp hQ).1
  obtain ⟨H,hH,hW⟩ := unrooted_eliminate hr hg
  rw [← he]
  apply Nat.le_trans hW
  rw [← endpoint_star_mass]
  have hp (P : Trace m) (hP : P ∈ H) : 0 < liftWeight r (indices m) P := (hH.2.1 P hP).2
  have hc (P : Trace m) (hP : P ∈ H) : MidClean (indices m) P := (hH.2.1 P hP).1
  have hin (P : Trace m) (hP : P ∈ H) (Q : Trace m) (hQ : Q ∈ H) :
      (endProject P).EndpointMeets (endProject Q) := by
    obtain ⟨v,hvP,hvQ⟩ := hH.2.2 P hP Q hQ
    apply endProject_intersects
    cases v with
    | left i => exact ⟨i,.inl ⟨hvP,hvQ⟩⟩
    | right i => exact ⟨i,.inr ⟨hvP,hvQ⟩⟩
    | middle i =>
      have h := hc P hP i (mem_indices i)
      have h' : (P i).middle = true := hvP
      rw [h] at h'
      contradiction
  exact endpointImage_bound hr (liftWeight r (indices m)) false hp hin
    (fullLift_fibre_le r H hH.1 hc) j

theorem config_bound {m r : Nat} (hr : r ≤ m)
    (F : Spider.Family m) (hF : F.Nodup) (hi : ∀ A ∈ F, A.Independent ∧ A.rank = r)
    (hm : ∀ A ∈ F, ∀ B ∈ F, A.Meets B) (j : Fin m) :
    F.length ≤ (Spider.star r (.leaf j)).length := by
  obtain ⟨G,hG,hGi,hL,hI⟩ := normalize_projection ⟨hF,hi,hm⟩
  have hmass := tag_mass hG hGi
  have hgood := taggedImage_good hG hGi hI
  obtain ⟨H,hHg,hStable,hmass₂⟩ := normalize_centre hr hgood
  have hmass₃ := eraseTagged_mass r hHg.1
  have hI₃ := eraseTagged_meets (stable_centre_erases hr hHg hStable)
  have hun := unrooted_leaf_bound (eraseTagged_nodup H) hr hI₃ j
  have hro := rooted_leaf_bound (eraseTagged_nodup H) hr hI₃ j
  rw [leaf_star_split]
  exact Nat.le_trans (hL ▸ hmass)
    (Nat.le_trans hmass₂ (Nat.le_trans hmass₃ (Nat.add_le_add hun hro)))

end DepthFive

namespace Spider

/-- In a spider whose arms have five edges, any fixed leaf star attains
the non-strict Holroyd–Talbot bound at every rank from one through m. -/
theorem graph_holroydTalbot {m r : Nat} (_hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ m) (F : List (VertexSet m)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin m) :
    F.length ≤ (vertexStar r (.leaf j)).length :=
  graph_bound_of_config_bound hr j (fun G hG hGi hI => DepthFive.config_bound hbound G hG hGi hI j)
    F hF hind hinter

theorem graph_leaf_star_coefficient {m : Nat} (r : Nat) (j : Fin m) :
    (vertexStar r (.leaf j)).length =
      DepthFive.degreeProduct (DepthFive.pathDegrees 3 :: List.replicate (m-1) (DepthFive.pathDegrees 5))
        (fun z => if z = 0 then 1 else 0) ((r : Int)-1) +
      DepthFive.degreeProduct (DepthFive.pathDegrees 2 :: List.replicate (m-1) (DepthFive.pathDegrees 4))
        (fun z => if z = 0 then 1 else 0) ((r : Int)-2) := by
  simpa only [vertexStar,List.length_map] using DepthFive.leaf_star_coefficient r j

end Spider
