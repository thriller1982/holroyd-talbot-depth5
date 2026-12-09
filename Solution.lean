module
public import Spider.Theorem

public section

namespace Spider

/-- For the spider with m arms of five edges, throughout the full non-strict
rank interval 1 ≤ r ≤ m (including r = m), the complete star at any
specified leaf is at least as large as every intersecting rank-r family
of independent sets. The witness lists exactly the leaf star without duplicates. -/
theorem full_leaf_star_bound {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ m) (F : List (VertexSet m)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin m) :
    ∃ S : List (VertexSet m), S.Nodup ∧
      (∀ A : VertexSet m, A ∈ S ↔ IndependentSet A ∧ vertexCard A = r ∧ A (.leaf j)) ∧
      F.length ≤ S.length := by
  exact ⟨vertexStar r (.leaf j), vertexStar_nodup r (.leaf j),
    fun A => vertexStar_mem r (.leaf j) A,
    graph_holroydTalbot hm hr hbound F hF hind hinter j⟩

end Spider
