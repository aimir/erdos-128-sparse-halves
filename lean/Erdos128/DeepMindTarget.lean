import Erdos128.GraphBasics

set_option linter.style.header false

/-!
# The Formal Conjectures formulation of Erdős problem 128

This file isolates the exact proposition used by
`FormalConjectures/ErdosProblems/128.lean`.  The parameters `numerator` and
`denominator` change only the edge threshold: the original conjecture uses
`1 / 50`, while the simplified bound proved in this project uses `131 / 5000`.
-/

namespace Erdos128

noncomputable section

/-- The right-hand side of the Formal Conjectures statement, with a general
rational threshold `numerator / denominator` written without division in
`Nat`.

For `numerator = 1` and `denominator = 50`, this is definitionally the body in
the upstream Erdős 128 declaration. -/
def FormalConjecturesStatement (numerator denominator : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      denominator * (G.induce V').edgeSet.ncard >
        numerator * Fintype.card V ^ 2) →
      ¬ G.CliqueFree 3

/-- The exact Formal Conjectures proposition corresponding to the
`131 / 5000` bound. -/
abbrev FormalConjecturesStatement131_5000 : Prop :=
  FormalConjecturesStatement 131 5000

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The edge count used by `HasSparseHalf` agrees with the upstream
`edgeSet.ncard` of the induced graph on the same finite set. -/
theorem edgeSet_ncard_induce_finset
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard = edgeCountOn G S := by
  classical
  letI : Fintype (S : Set V) := Subtype.fintype _
  calc
    (G.induce (S : Set V)).edgeSet.ncard =
        (G.induce (S : Set V)).edgeFinset.card := by
          calc
            _ = Fintype.card (G.induce (S : Set V)).edgeSet :=
              (Set.fintypeCard_eq_ncard _).symm
            _ = _ := SimpleGraph.card_edgeSet
    _ = ((G.induce (S : Set V)).edgeFinset.map
        (Function.Embedding.subtype (· ∈ (S : Set V))).sym2Map).card := by simp
    _ = (G.edgeFinset ∩ S.sym2).card := by
      have hmap := congrArg Finset.card
        (SimpleGraph.map_edgeFinset_induce
          (s := (S : Set V)) (G := G))
      simpa using hmap
    _ = edgeCountOn G S := by rfl

/-- A sparse-half theorem at the natural-number threshold implies the exact
contrapositive formulation used by Formal Conjectures. -/
theorem formalConjecturesStatement_of_sparseHalf
    (numerator denominator : ℕ)
    (hSparse : ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      ∃ S : Finset V,
        S.card = Fintype.card V / 2 ∧
        denominator * edgeCountOn G S ≤ numerator * Fintype.card V ^ 2) :
    FormalConjecturesStatement numerator denominator := by
  intro W _ G hlarge htri
  classical
  obtain ⟨S, hcard, hcost⟩ := hSparse W G htri
  let U : Set W := S
  have hsize : 2 * U.ncard + 1 ≥ Fintype.card W := by
    dsimp [U]
    simp [hcard]
    omega
  have htooLarge := hlarge U hsize
  have hedges : (G.induce U).edgeSet.ncard = edgeCountOn G S := by
    simpa [U] using edgeSet_ncard_induce_finset G S
  rw [hedges] at htooLarge
  omega

/-- The wrapper shape used for a solved yes/no entry in Formal Conjectures.
Their `answer(True)` elaborator has proposition `True`, so this theorem records
the exact target type without adding that repository as a dependency. -/
theorem formalConjecturesAnswerTrue_iff_131_5000
    (h : FormalConjecturesStatement131_5000) :
    True ↔ FormalConjecturesStatement131_5000 := by
  simp [h]

end

end Erdos128
