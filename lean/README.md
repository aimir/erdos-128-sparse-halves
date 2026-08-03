# Lean formalization of the `131 / 5000` sparse-half bound

This is a standalone Lean 4 package. It formalizes the proof in
`sparse_halves_simple.tex` that every finite triangle-free graph `G` contains
`⌊|V(G)|/2⌋` vertices spanning at most `(131/5000)·|V(G)|²` edges.

## Build

```sh
lake exe cache get      # prebuilt mathlib oleans
lake build              # the library and the endpoint
lake env lean AxiomAudit.lean   # prints the axiom audit
```

The last command prints the axiom audit. Every line must read exactly

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

which are Lean's three standard axioms. Lean and mathlib are pinned by
`lean-toolchain` and `lake-manifest.json`.

This has been run: `lake build` reports `Build completed successfully (9157
jobs)` with no errors, and the audit reports exactly those three axioms for all
five conclusions listed below. The package contains no `sorry`, `admit`,
`native_decide`, or added `axiom`.

## What is assumed

Exactly one external result, in the form its authors state it. Balogh, Clemen
and Lidický prove their internal-cut bound only for graphs of large order
(Theorem 2(a) of `arXiv:2103.14179v1`, quoted as Theorem 4.1 of the paper): for
every triangle-free `G` on `n ≥ N` vertices,
`D₂(G) ≤ n²/23.5 = (2/47)n²`. That statement, and nothing stronger, is

```lean
def BCLEventual : Prop :=
  ∃ N : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj],
    N ≤ Fintype.card W → H.CliqueFree 3 → BCLCutCertificate H
```

It is a hypothesis of each of the three conclusions below that reach the
`131/5000` bound, so it appears in their statements and is deliberately **not**
an axiom. The two `C₄` conclusions do not mention it. The largeness hypothesis
is not assumed away: it is discharged inside Lean by the balanced-blow-up
bridge, which is Lemma 2.2 and Corollary 4.2 of the paper.

The `C₄` flag inequality is **not** assumed. It is proved here, by an
exhaustive check over every triangle-free mask on six vertices, with no
`native_decide`, `sorry`, `admit`, or custom `axiom` anywhere in the package.

## Correspondence with the paper

| paper | Lean |
| --- | --- |
| Theorem 1.1, `β(G) ≤ 131/5000` | `Erdos128.ModuloBCL.sparse_half_131_5000` |
| Lemma 2.1, `β ≤ β*` (pair rounding) | `Erdos128.exists_rounding_at_most_one`, `hasSparseHalf_of_hasFractionalHalfBound` |
| Lemma 2.2, blow-up invariance of `D₂` (the identity Corollary 4.2 uses) | `Erdos128.hasNormalizedInternalCutBoundQ_balancedBlowup_iff` |
| Lemma 2.2, the other three identities (`β*`, `ρ`, `t(C₄,·)`) | `Erdos128.hasNormalizedFractionalHalfBoundQ_balancedBlowup_iff`, `edgeDensityQ_balancedBlowup`, `c4DensityQ_balancedBlowup` |
| blow-ups stay triangle-free | `Erdos128.cliqueFree_balancedBlowup` |
| Theorem 4.1 (BCL), as published | `Erdos128.ModuloBCL.BCLEventual` (hypothesis) |
| Corollary 4.2, removing "`n` large" | `Erdos128.ModuloBCL.provider_of_eventual` |
| Proposition 3.1, the `C₄` inequality | `Erdos128.C4Certificate.checkedC4FlagCertificateProvider`, `certificate_all_triangleFree_masks` |
| Lemma 3.2, the edge-anchored bound | `Erdos128.highEnvelope_of_anchor_c4`, `Erdos128.exists_highDensity_profile_of_cross_sum` |
| Lemma 4.3, the cubic neighbourhood bound | `Erdos128.exists_cubic_neighborhood` |
| Lemma 4.4, the one-step saving | `Erdos128.exists_oneStepSaving` |
| Section 4.2, the cut construction | `Erdos128.exists_lowDensity_profile` |
| Proposition 3.3, the high-density range | `Erdos128.C4Certificate.exists_highDensity_profile` |
| Lemma 4.5, the one-variable calculation | `Erdos128.LowDensity.calculus_bound` |
| Formal Conjectures shape, `131/5000` | `Erdos128.ModuloBCL.formalConjectures_131_5000` |

`HasSparseHalf G B` unfolds to
`∃ S : Finset V, S.card = Fintype.card V / 2 ∧ (edgeCountOn G S : ℚ) ≤ B`,
with `Nat` division, so it is exactly the paper's `⌊n/2⌋` vertices spanning at
most `B` edges.

`Erdos128.ModuloBCL.formalConjectures_131_5000` is stated in the shape of the
upstream `FormalConjectures/ErdosProblems/128.lean` declaration, with the
threshold `1/50` replaced by `131/5000`.

## Scope

This package proves the `131/5000` bound conditional on BCL. It is **not** the
Erdős conjecture itself (`1/50`), and it is not an unconditional theorem.

## Provenance

The 680 modules under `Erdos128/` other than `ModuloBCL.lean` are exactly the
transitive imports of the endpoint. Of those, 669 are copied unchanged from the
development in which they were written. The remaining 11 were edited to move the
split density from `8/25` to `7/22` and the threshold from `21/800` to
`131/5000`:

```
ExternalInputs  DeepMindTarget  IntegratedBound  LowDensity  GraphCertificate
HighDensity  LowDensityConstruction  SimpleBound
C4Certificate/{Soundness, Provider, GlobalBridge}
```

The constants live in `LowDensity.lean` (`M0 = 7/44`, junction `88/417`,
derivative threshold `1/100`) and `SimpleBound.lean` (`target`, `densitySplit`,
`M0`, `aStar`); the rest carry the threshold through the graph-level statements.
SHA-256 of those 680 files concatenated in `LC_ALL=C` sorted path order is

```
a2f966e79e4b4c7839566eb558ecd5e2f7bace4439f155bb6498bb0ab731265a
```

reproduced by

```sh
find Erdos128 -name '*.lean' ! -name 'ModuloBCL.lean' | LC_ALL=C sort | xargs cat | shasum -a 256
```

`Erdos128/ModuloBCL.lean`, `Erdos128.lean`, `AxiomAudit.lean`, `verify.sh` and
`lakefile.toml` are specific to this package.
