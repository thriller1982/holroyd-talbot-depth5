module

public import Paired.FullBound

@[expose] public section

namespace DepthFive
open PairSeat

theorem total_group (xs : List α) (keys : Listing β) (tag : α → β) (f : α → Nat) :
    total xs f =
      total keys.items (fun k => total (select xs (fun x => tag x=k)) f) := by
  simp only [total_select]
  rw [total_comm]
  apply total_congr_on
  intro x _
  rw [total_scale]
  change f x = count keys.items (fun k => tag x=k) * f x
  have he : count keys.items (fun k => tag x=k) = count keys.items (fun k => k=tag x) :=
    count_congr (fun _ _ => eq_comm)
  rw [he,count_once keys.nodup (keys.full (tag x)),Nat.one_mul]

theorem pure_of_layer {P Q : PairSeat.Config n} (hp : Pure P) (h : layer Q = layer P) : Pure Q :=
  ⟨(layer_data h).1.trans hp.1, ((layer_data h).2 .middle).trans hp.2⟩

theorem weighted_pair_bound {K : List (PairSeat.Config n)} (w : PairSeat.Config n → Nat)
    (hW : ∀ {P Q : PairSeat.Config n}, Pure P → layer Q = layer P → w Q = w P)
    (hv : ∀ P∈K, Pure P ∧ seats P ≤ n)
    (hm : ∀ P∈K, ∀ Q∈K, P.EndpointMeets Q) (j : Fin n) :
    total (select (PairSeat.Config.listing n).items (fun P => P∈K)) w ≤
      total (select (PairSeat.Config.listing n).items (fun P => P.Has (.leaf j))) w := by
  classical
  rw [total_group _ (layerListing n) layer, total_group _ (layerListing n) layer]
  apply total_mono
  intro k _
  let X := select (select (PairSeat.Config.listing n).items (fun P => P∈K)) (fun P => layer P=k)
  let Y := select (select (PairSeat.Config.listing n).items (fun P => P.Has (.leaf j))) (fun P => layer P=k)
  change total X w ≤ total Y w
  cases he : X with
  | nil => simp
  | cons P L =>
    have hP : P∈X := he.symm ▸ List.Mem.head _
    have hPK : P∈K := (mem_select.mp (mem_select.mp hP).1).2
    have hPL : layer P=k := (mem_select.mp hP).2
    obtain ⟨hPu,hPs⟩ := hv P hPK
    have hPX : X.Perm (select (orbit P) (fun Q => Q∈K)) := by
      apply perm_of_mem_iff (nodup_select (nodup_select (PairSeat.Config.listing n).nodup _) _)
        (nodup_select (orbit_nodup P) _)
      intro Q
      simp only [X, mem_select, orbit_mem]
      exact ⟨fun ⟨⟨_,hk⟩,hl⟩ => ⟨⟨pure_independent (hv Q hk).1,hl.trans hPL.symm⟩,hk⟩,
        fun ⟨⟨_,hl⟩,hk⟩ => ⟨⟨(PairSeat.Config.listing n).full Q,hk⟩,hl.trans hPL⟩⟩
    have hPY : Y.Perm (select (orbit P) (fun Q => Q.Has (.leaf j))) := by
      apply perm_of_mem_iff (nodup_select (nodup_select (PairSeat.Config.listing n).nodup _) _)
        (nodup_select (orbit_nodup P) _)
      intro Q
      simp only [Y, mem_select, orbit_mem]
      exact ⟨fun ⟨⟨_,hk⟩,hl⟩ =>
        ⟨⟨pure_independent (pure_of_layer hPu (hl.trans hPL.symm)),hl.trans hPL.symm⟩,hk⟩,
        fun ⟨⟨_,hl⟩,hk⟩ => ⟨⟨(PairSeat.Config.listing n).full Q,hk⟩,hl.trans hPL⟩⟩
    have hXW : total X w = X.length * w P := by
      rw [← total_const]
      exact total_congr_on (fun Q hQ => hW hPu ((mem_select.mp hQ).2.trans hPL.symm))
    have hYW : total Y w = Y.length * w P := by
      rw [← total_const]
      exact total_congr_on (fun Q hQ => hW hPu ((mem_select.mp hQ).2.trans hPL.symm))
    rw [← he,hXW,hYW,hPX.length_eq,hPY.length_eq,← count_length,← count_length]
    exact Nat.mul_le_mul_right _ (full_paired_bound hPK hPu hPs hm j)


end DepthFive
