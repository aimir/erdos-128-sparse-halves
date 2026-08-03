import Erdos128.C4Certificate.Defs
import Erdos128.HighDensity

set_option linter.style.header false

/-!
# Soundness bridge for the `C₄` certificate

This module connects the matrix definition in `ExternalInputs` to explicit
finite adjacency sums.  The certificate proof below uses the same identities;
the fourfold trace expansion is also useful independently for the edge-anchor
argument.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Rational `0`/`1` adjacency indicator of a finite simple graph. -/
def graphAdjQ (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℚ :=
  if G.Adj u v then 1 else 0

/-- Expand the matrix trace defining `c4Hom` as the explicit fourfold
adjacency sum.  The displayed orientation follows matrix multiplication; by
symmetry it is the usual labelled four-cycle homomorphism count. -/
theorem c4Hom_eq_fourfold_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    c4Hom G =
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
        graphAdjQ G a d * graphAdjQ G d c *
          graphAdjQ G c b * graphAdjQ G b a := by
  unfold c4Hom
  simp [Matrix.trace, pow_succ, Matrix.mul_apply, graphAdjQ,
    SimpleGraph.adjMatrix_apply]

/-- The sum of the ordered adjacency indicators is twice the edge count. -/
theorem sum_graphAdjQ_eq_twice_card_edges
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ∑ v : V, graphAdjQ G u v) =
      2 * (G.edgeFinset.card : ℚ) := by
  calc
    (∑ u : V, ∑ v : V, graphAdjQ G u v) =
        ∑ u : V, (G.degree u : ℚ) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← G.card_neighborFinset_eq_degree u]
      simp only [graphAdjQ, Finset.sum_boole]
      norm_num
      congr 1
      ext v
      simp
    _ = ((∑ u : V, G.degree u : ℕ) : ℚ) := by norm_num
    _ = 2 * (G.edgeFinset.card : ℚ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- A weighted sum over unordered edges, counted twice, is the corresponding
sum over the two oriented darts of every edge. -/
lemma twice_edge_sum_eq_dart_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Sym2 V → ℚ) :
    2 * (∑ e ∈ G.edgeFinset, F e) = ∑ d : G.Dart, F d.edge := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to'
    (s := Finset.univ) (t := G.edgeFinset) (g := SimpleGraph.Dart.edge)
    (fun d _ ↦ by simpa only [SimpleGraph.mem_edgeFinset] using d.edge_mem) F]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hc : ((Finset.univ.filter fun d : G.Dart ↦ d.edge = e).card : ℚ) = 2 := by
    exact_mod_cast G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp he)
  rw [← hc]
  simp

/-- Replace a sum over graph darts by a sum over all ordered vertex pairs,
using the rational adjacency indicator to discard the nonedges. -/
lemma dart_sum_eq_adj_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℚ) :
    (∑ d : G.Dart, F d.fst d.snd) =
      ∑ u : V, ∑ v : V, graphAdjQ G u v * F u v := by
  classical
  simp only [graphAdjQ]
  rw [← Fintype.sum_prod_type']
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_bij
    (fun d _ ↦ (d.fst, d.snd))
    (fun d _ ↦ by simp)
    (fun d₁ _ d₂ _ h ↦ SimpleGraph.Dart.ext d₁ d₂ h)
    (fun uv huv ↦ ⟨⟨uv, (Finset.mem_filter.mp huv).2⟩, by simp⟩)
    (fun d _ ↦ by simp)

/-- The edge bilinear form is one half of its ordered adjacency sum. -/
lemma twice_edgeBilin_eq_adj_sum
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℚ) :
    2 * edgeBilin G x y =
      ∑ u : V, ∑ v : V, graphAdjQ G u v * x u * y v := by
  classical
  unfold edgeBilin
  rw [twice_edge_sum_eq_dart_sum G]
  change (∑ d : G.Dart,
    (x d.fst * y d.snd + x d.snd * y d.fst) / 2) = _
  have hswap :
      (∑ u : V, ∑ v : V, graphAdjQ G u v * (x v * y u)) =
        ∑ u : V, ∑ v : V, graphAdjQ G u v * (x u * y v) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    simp only [graphAdjQ]
    rw [if_congr (G.adj_comm v u)] <;> rfl
  rw [dart_sum_eq_adj_sum G
    (fun u v ↦ (x u * y v + x v * y u) / 2)]
  ring_nf
  simp_rw [Finset.sum_add_distrib]
  have hswap' := congrArg (fun z : ℚ ↦ z * (1 / 2)) hswap
  ring_nf at hswap'
  simp_rw [Finset.sum_mul] at hswap'
  rw [hswap']
  have hcomm :
      (∑ u : V, ∑ v : V,
        graphAdjQ G u v * x u * y v * (1 / 2)) =
      ∑ u : V, ∑ v : V,
        x u * graphAdjQ G u v * y v * (1 / 2) := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hcomm]
  rw [← two_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

@[simp]
lemma finsetIndicator_neighborFinset_eq_graphAdjQ
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    finsetIndicator (G.neighborFinset u) v = graphAdjQ G u v := by
  simp [finsetIndicator, graphAdjQ]

/-- An anchored cross term is its explicit three-edge adjacency sum. -/
lemma anchorCrossQ_eq_triple_sum
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    anchorCrossQ G u v =
      ∑ a : V, ∑ b : V,
        graphAdjQ G a b * graphAdjQ G u a * graphAdjQ G v b := by
  unfold anchorCrossQ anchorA anchorC
  rw [twice_edgeBilin_eq_adj_sum]
  simp only [finsetIndicator_neighborFinset_eq_graphAdjQ]

/-- The anchored cross-edge sum is exactly the labelled four-cycle count. -/
theorem anchor_cross_sum_eq_c4Hom
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (∑ e ∈ G.edgeFinset, anchorCrossOnEdge G e) = c4Hom G := by
  classical
  rw [twice_edge_sum_eq_dart_sum G]
  change (∑ d : G.Dart, anchorCrossQ G d.fst d.snd) = c4Hom G
  rw [dart_sum_eq_adj_sum G]
  simp_rw [anchorCrossQ_eq_triple_sum, Finset.mul_sum]
  rw [c4Hom_eq_fourfold_sum]
  calc
    (∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V,
        graphAdjQ G u v *
          (graphAdjQ G a b * graphAdjQ G u a * graphAdjQ G v b)) =
      ∑ u : V, ∑ a : V, ∑ b : V, ∑ v : V,
        graphAdjQ G u v *
          (graphAdjQ G a b * graphAdjQ G u a * graphAdjQ G v b) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
    _ = ∑ u : V, ∑ a : V, ∑ b : V, ∑ v : V,
        graphAdjQ G u v * graphAdjQ G v b *
          graphAdjQ G b a * graphAdjQ G a u := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro v _
        rw [show graphAdjQ G a b = graphAdjQ G b a by
          simp [graphAdjQ, G.adj_comm]]
        rw [show graphAdjQ G u a = graphAdjQ G a u by
          simp [graphAdjQ, G.adj_comm]]
        ring
    _ = _ := rfl

/-- Unconditional high-density profile construction after discharging the
anchor/`C₄` double-count from the trace definition. -/
theorem exists_highDensity_profile
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hc4 : C4FlagCertificate G)
    (hr : (7 / 22 : ℚ) ≤ edgeDensityQ G) :
    ∃ x : V → ℚ, IsFractionalHalf x ∧ normalizedEdgeCost G x < target := by
  exact exists_highDensity_profile_of_cross_sum G htri hc4
    (anchor_cross_sum_eq_c4Hom G) hr

/-- Reading an induced mask recovers adjacency of the sampled vertices. -/
@[simp]
theorem maskAdj_inducedMask (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) (i j : Fin 6) :
    maskAdj (inducedMask G x) i j = decide (G.Adj (x i) (x j)) := by
  fin_cases i <;> fin_cases j <;>
    simp [maskAdj, orderedEdgeIndex, inducedMask, edgeEnds, G.adj_comm] <;>
    exact G.adj_comm _ _

/-- The rational mask indicator agrees with the graph indicator. -/
@[simp]
theorem maskAdjQ_inducedMask (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) (i j : Fin 6) :
    maskAdjQ (inducedMask G x) i j = graphAdjQ G (x i) (x j) := by
  simp [maskAdjQ, graphAdjQ]

/-- A with-replacement sample from a triangle-free graph still gives a
triangle-free graph on its six labelled positions. -/
theorem inducedMask_isTriangleFree (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (x : Fin 6 → V) :
    IsTriangleFreeMask (inducedMask G x) := by
  intro i j k h
  simp only [maskAdj_inducedMask, decide_eq_true_eq] at h
  have hik : G.Adj (x i) (x k) := (G.adj_comm _ _).mp h.2.2
  apply htri {x i, x j, x k}
  rw [SimpleGraph.is3Clique_triple_iff]
  simp [h.1, h.2.1, hik]

end

end Erdos128.C4Certificate
