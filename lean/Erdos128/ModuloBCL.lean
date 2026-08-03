import Erdos128.C4Certificate.Provider
import Erdos128.BCLCertificate.Bridge

set_option linter.style.header false

/-!
# The `131 / 5000` sparse-half bound, modulo BCL only

This module is the audited endpoint of `sparse_halves_simple.tex`.  It assumes
exactly one external result, and in the form in which its authors state it:
Balogh, Clemen and Lidicky prove their internal-cut bound only *for `n` large
enough* (Theorem 4.1 of the paper, part (a) of the main theorem of the extended
abstract, where it reads `D_2(G) <= n^2 / 23.5 = (2/47) n^2`).

`BCLEventual` below is that statement and nothing more.  The largeness
hypothesis is removed inside Lean by the balanced-blow-up bridge, which is
Lemma 2.2 and Corollary 4.2 of the paper; the `C_4` flag inequality of
Proposition 3.1 is discharged by this package's own checked certificate.  So
the audit in `AxiomAudit.lean` reports only the three standard Lean axioms, and
BCL appears solely as a hypothesis in the theorem types.
-/

namespace Erdos128.ModuloBCL

open Erdos128 Erdos128.C4Certificate Erdos128.BCLCertificate

/-- The Balogh--Clemen--Lidicky internal-cut bound exactly as published: it
holds for all triangle-free graphs of sufficiently large order.  This is the
paper's Theorem 4.1. -/
def BCLEventual : Prop :=
  ∃ N : ℕ,
    ∀ (W : Type) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      N ≤ Fintype.card W → H.CliqueFree 3 → BCLCutCertificate H

/-- The paper's Corollary 4.2: the largeness hypothesis is not a restriction,
because the normalized internal-cut cost is invariant under balanced blow-ups
(the paper's Lemma 2.2). -/
theorem provider_of_eventual (h : BCLEventual) : BCLCutCertificateProvider := by
  intro V _ _ G _ htri
  cases isEmpty_or_nonempty V with
  | inl hempty =>
      letI : IsEmpty V := hempty
      exact ⟨∅, by simp [edgeCountOn]⟩
  | inr hne =>
      exact bclCutCertificate_all_of_eventually h V G htri

/-- Theorem 1.1 of the paper: every finite triangle-free graph has
`card V / 2` vertices spanning at most `(131 / 5000) * card V ^ 2` edges. -/
theorem sparse_half_131_5000
    (hBCL : BCLEventual)
    (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) :
    HasSparseHalf G ((131 / 5000 : ℚ) * (Fintype.card V : ℚ) ^ 2) :=
  sparse_half_131_5000_of_external_certificates G htri
    (provider_of_eventual hBCL V G htri)
    (checkedC4FlagCertificateProvider V G htri)

/-- The same bound in the exact shape of the upstream Formal Conjectures
declaration for Erdos problem 128, with `1 / 50` replaced by `131 / 5000`. -/
theorem formalConjectures_131_5000 (hBCL : BCLEventual) :
    FormalConjecturesStatement131_5000 :=
  formalConjecturesStatement131_5000_of_BCL_provider (provider_of_eventual hBCL)

end Erdos128.ModuloBCL
