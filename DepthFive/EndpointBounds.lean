module

public import DepthFive.Rooted
public import DepthFive.LiftBridge
public import DepthFive.PairMass

@[expose] public section

namespace DepthFive

open PairSeat

noncomputable def endpointImage (F : List (Trace m)) : List (PairSeat.Config m) :=
  select (PairSeat.Config.listing m).items (fun Q => ∃ P ∈ F, endProject P = Q)

theorem endpointImage_mem {F : List (Trace m)} {Q : PairSeat.Config m} :
    Q ∈ endpointImage F ↔ ∃ P ∈ F, endProject P = Q := by
  rw [endpointImage,mem_select]
  exact ⟨And.right,fun h => ⟨(PairSeat.Config.listing m).full Q,h⟩⟩

theorem endpointImage_nodup (F : List (Trace m)) : (endpointImage F).Nodup :=
  nodup_select (PairSeat.Config.listing m).nodup _

theorem endpointImage_bound {r : Nat} {F : List (Trace m)} (hr : r ≤ m) (W : Trace m → Nat) (root : Bool)
    (hpos : ∀ P ∈ F, 0 < W P)
    (hint : ∀ P ∈ F, ∀ Q ∈ F, (endProject P).EndpointMeets (endProject Q))
    (hfib : ∀ Q : PairSeat.Config m,
      total (select F (fun P => Q = endProject P)) W ≤ (endpointComplete root r Q).length)
    (j : Fin m) :
    total F W ≤ total (select (PairSeat.Config.listing m).items (fun Q => Q.Has (.leaf j)))
      (fun Q => (endpointComplete root r Q).length) := by
  classical
  have mass := total_split_weighted_fibres (endpointImage_nodup F) endProject
    (fun P hP => endpointImage_mem.mpr ⟨P,hP,rfl⟩) W
  rw [mass]
  apply Nat.le_trans (total_mono (fun Q _ => hfib Q))
  have hp : (endpointImage F).Perm
      (select (PairSeat.Config.listing m).items (fun Q => Q ∈ endpointImage F)) := by
    refine perm_of_mem_iff (endpointImage_nodup F) (nodup_select (PairSeat.Config.listing m).nodup _) ?_
    intro Q
    rw [mem_select]
    exact ⟨fun h => ⟨(PairSeat.Config.listing m).full Q,h⟩,And.right⟩
  rw [total_perm hp]
  apply weighted_pair_bound
  · intro P Q hP hQ
    apply endpoint_weight_orbit root r hP
    exact orbit_mem.mpr ⟨pure_independent (pure_of_layer hP hQ),hQ⟩
  · intro Q hQ
    obtain ⟨P,hP,rfl⟩ := endpointImage_mem.mp hQ
    refine ⟨endProject_pure P,?_⟩
    have hm : P ∈ select F (fun U => endProject P = endProject U) := mem_select.mpr ⟨hP,rfl⟩
    have hh := total_le_of_subset (xs := [P]) (ys := select F (fun U => endProject P = endProject U))
      (by simp) (fun U h => by simpa [List.mem_singleton.mp h] using hm) W
    have hlen : 0 < (endpointComplete root r (endProject P)).length := by
      have ht := Nat.le_trans hh (hfib (endProject P))
      simp only [total_cons,total_nil,Nat.add_zero] at ht
      exact Nat.lt_of_lt_of_le (hpos P hP) ht
    generalize he : endpointComplete root r (endProject P) = K at hlen
    cases K with
    | nil => simp at hlen
    | cons A rest =>
      have hA : A ∈ endpointComplete root r (endProject P) := he.symm ▸ List.Mem.head _
      have h := endpointComplete_mem.mp hA
      rw [← h.2.2.2]
      exact Nat.le_trans (endProject_seats_le_rank A) (h.2.2.1 ▸ hr)
  · intro P hP Q hQ
    obtain ⟨P',hP',rfl⟩ := endpointImage_mem.mp hP
    obtain ⟨Q',hQ',rfl⟩ := endpointImage_mem.mp hQ
    exact hint P' hP' Q' hQ'

theorem rooted_fibre_le (r : Nat) (F : List (Trace m)) (hF : F.Nodup) (Q : PairSeat.Config m) :
    total (select F (fun P => Q = endProject P)) (w1 r) ≤ (endpointComplete true r Q).length := by
  rw [endpointComplete_split]
  refine total_le_of_subset (nodup_select hF _) ?_ (w1 r)
  intro P hP
  exact mem_select.mpr ⟨(traceListing m).full P,(mem_select.mp hP).2.symm⟩

theorem fullLift_fibre_le (r : Nat) (F : List (Trace m)) (hF : F.Nodup)
    (hc : ∀ P ∈ F, MidClean (indices m) P) (Q : PairSeat.Config m) :
    total (select F (fun P => Q = endProject P)) (liftWeight r (indices m)) ≤
      (endpointComplete false r Q).length := by
  let G := select F (fun P => Q = endProject P)
  change total G (liftWeight r (indices m)) ≤ _
  cases he : G with
  | nil => simp
  | cons P L =>
    have hp : P ∈ G := he.symm ▸ .head _
    have hpF := (mem_select.mp hp).1
    have hpQ := (mem_select.mp hp).2
    have hsub (U : Trace m) (hU : U ∈ G) : U ∈ [P] := by
      have hu := mem_select.mp hU
      have hq := endProject_eq_iff.mp (hu.2.symm.trans hpQ)
      suffices h : U = P by simp [h]
      funext i
      obtain ⟨hl,hr⟩ := hq i
      have hm := (hc U hu.1 i (mem_indices i)).trans (hc P hpF i (mem_indices i)).symm
      rcases hU' : U i with ⟨a,c,l⟩
      rcases hP' : P i with ⟨b,d,s⟩
      simp only [hU',hP'] at hl hm hr
      subst b; subst d; subst s; rfl
    have hh := total_le_of_subset (nodup_select hF _) hsub (liftWeight r (indices m))
    change total G (liftWeight r (indices m)) ≤ _ at hh
    rw [he] at hh
    simpa only [total_cons,total_nil,Nat.add_zero,liftWeight_full,←hpQ] using hh

end DepthFive
