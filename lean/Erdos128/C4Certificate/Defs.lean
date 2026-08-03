import Erdos128.ExternalInputs

set_option linter.style.header false

/-!
# Exact finite semantics for the six-vertex `C₄` flag certificate

The certificate is evaluated on labelled graphs on `Fin 6`.  A mask is a
Boolean value for each of the fifteen unordered pairs.  This representation
is deliberately small and executable.  The large literal list of all label
orders lives in `OrderChunks`; keeping it out of this semantic module lets
pointwise and induced-mask proofs import these definitions cheaply.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

/-- The fifteen possible edges of a labelled graph on six vertices. -/
abbrev Mask := Fin 15 → Bool

/-- Decode the low fifteen bits of a natural number as a mask. -/
def maskOfNat (n : Nat) : Mask :=
  fun i => n.testBit i

/-- Endpoints of the bit positions, in the order used by the Python verifier. -/
def edgeEnds : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (0, 5)
  | 5 => (1, 2)
  | 6 => (1, 3)
  | 7 => (1, 4)
  | 8 => (1, 5)
  | 9 => (2, 3)
  | 10 => (2, 4)
  | 11 => (2, 5)
  | 12 => (3, 4)
  | 13 => (3, 5)
  | 14 => (4, 5)

/-- The bit position of an ordered pair `i < j`. -/
def orderedEdgeIndex : Nat → Nat → Option (Fin 15)
  | 0, 1 => some 0
  | 0, 2 => some 1
  | 0, 3 => some 2
  | 0, 4 => some 3
  | 0, 5 => some 4
  | 1, 2 => some 5
  | 1, 3 => some 6
  | 1, 4 => some 7
  | 1, 5 => some 8
  | 2, 3 => some 9
  | 2, 4 => some 10
  | 2, 5 => some 11
  | 3, 4 => some 12
  | 3, 5 => some 13
  | 4, 5 => some 14
  | _, _ => none

/-- Adjacency in the labelled graph represented by a mask. -/
def maskAdj (m : Mask) (i j : Fin 6) : Bool :=
  match orderedEdgeIndex i j with
  | some e => m e
  | none =>
      match orderedEdgeIndex j i with
      | some e => m e
      | none => false

/-- The rational `0`/`1` adjacency indicator of a mask. -/
def maskAdjQ (m : Mask) (i j : Fin 6) : ℚ :=
  if maskAdj m i j then 1 else 0

/-- A mask has no (not necessarily separately distinct) adjacent triple. -/
def IsTriangleFreeMask (m : Mask) : Prop :=
  ∀ i j k : Fin 6,
    ¬(maskAdj m i j = true ∧ maskAdj m j k = true ∧ maskAdj m k i = true)

instance (m : Mask) : Decidable (IsTriangleFreeMask m) := by
  unfold IsTriangleFreeMask
  infer_instance

/-- The mask induced by a six-tuple of vertices.  Sampling is with replacement. -/
def inducedMask {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) : Mask :=
  fun e => decide (G.Adj (x (edgeEnds e).1) (x (edgeEnds e).2))

/-- The three-bit induced mask on an ordered triple. -/
def mask3 (m : Mask) (a b c : Fin 6) : Nat :=
  (if maskAdj m a b then 1 else 0) +
  (if maskAdj m a c then 2 else 0) +
  (if maskAdj m b c then 4 else 0)

/-- The canonical unlabelled key of a three-vertex flag. -/
def flag0Key (m : Mask) (a b c : Fin 6) : Nat :=
  min (mask3 m a b c)
    (min (mask3 m a c b)
      (min (mask3 m b a c)
        (min (mask3 m b c a)
          (min (mask3 m c a b) (mask3 m c b a)))))

/-- The six-bit mask on two ordered roots followed by two leaves. -/
def mask4 (m : Mask) (r₀ r₁ a b : Fin 6) : Nat :=
  (if maskAdj m r₀ r₁ then 1 else 0) +
  (if maskAdj m r₀ a then 2 else 0) +
  (if maskAdj m r₀ b then 4 else 0) +
  (if maskAdj m r₁ a then 8 else 0) +
  (if maskAdj m r₁ b then 16 else 0) +
  (if maskAdj m a b then 32 else 0)

/-- Canonicalize a two-root flag by forgetting the order of its two leaves. -/
def flag2Key (m : Mask) (r₀ r₁ a b : Fin 6) : Nat :=
  min (mask4 m r₀ r₁ a b) (mask4 m r₀ r₁ b a)

private def lift4 (i : Fin 4) : Fin 6 := ⟨i, by omega⟩

/-- Turn a six-element list into a total order function. -/
def listOrder6 (l : List (Fin 6)) : Fin 6 → Fin 6 :=
  fun i => l.getD i.val 0

/-- A six-label order with constant-time coordinate lookup. -/
def order6 (a b c d e f : Fin 6) : Fin 6 → Fin 6
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f

private def listOrder4 (l : List (Fin 4)) : Fin 4 → Fin 4 :=
  fun i => l.getD i.val 0

private def order4 (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private def allRootOrders : List (Fin 4 → Fin 4) :=
[order4 0 1 2 3,
    order4 0 1 3 2,
    order4 0 2 1 3,
    order4 0 2 3 1,
    order4 0 3 1 2,
    order4 0 3 2 1,
    order4 1 0 2 3,
    order4 1 0 3 2,
    order4 1 2 0 3,
    order4 1 2 3 0,
    order4 1 3 0 2,
    order4 1 3 2 0,
    order4 2 0 1 3,
    order4 2 0 3 1,
    order4 2 1 0 3,
    order4 2 1 3 0,
    order4 2 3 0 1,
    order4 2 3 1 0,
    order4 3 0 1 2,
    order4 3 0 2 1,
    order4 3 1 0 2,
    order4 3 1 2 0,
    order4 3 2 0 1,
    order4 3 2 1 0]

/-- Six-bit induced mask of four roots after a root permutation. -/
def rootMask (m : Mask) (r : Fin 4 → Fin 6) (p : Fin 4 → Fin 4) : Nat :=
  mask4 m (r (p 0)) (r (p 1)) (r (p 2)) (r (p 3))

/-- Base-four encoding of a permutation, used for the verifier's tie-break. -/
def perm4Code (p : Fin 4 → Fin 4) : Nat :=
  64 * (p 0).val + 16 * (p 1).val + 4 * (p 2).val + (p 3).val

/-- The verifier first minimizes the root mask, then the root-order tuple. -/
def canonicalRootCode (m : Mask) (r : Fin 4 → Fin 6) : Nat :=
  (allRootOrders.map
    (fun p => 256 * rootMask m r p + perm4Code p)).foldl min 65536

/-- The canonical unlabelled four-root mask. -/
def canonicalRootMask (m : Mask) (r : Fin 4 → Fin 6) : Nat :=
  canonicalRootCode m r / 256

private def codeDigit (code place : Nat) : Fin 4 :=
  ⟨code / 4 ^ place % 4, Nat.mod_lt _ (by omega)⟩

/-- The leaf adjacency profile for an already selected canonical root code. -/
def leafProfileAtCode (m : Mask) (r : Fin 4 → Fin 6) (leaf : Fin 6)
    (code : Nat) : Nat :=
  let code := code % 256
  (if maskAdj m leaf (r (codeDigit code 3)) then 1 else 0) +
  (if maskAdj m leaf (r (codeDigit code 2)) then 2 else 0) +
  (if maskAdj m leaf (r (codeDigit code 1)) then 4 else 0) +
  (if maskAdj m leaf (r (codeDigit code 0)) then 8 else 0)

/-- The leaf adjacency profile after the canonical root relabelling. -/
def canonicalLeafProfile (m : Mask) (r : Fin 4 → Fin 6) (leaf : Fin 6) : Nat :=
  leafProfileAtCode m r leaf (canonicalRootCode m r)

/-- The four root positions selected by a permutation of the six labels. -/
def rootsOfPerm (p : Fin 6 → Fin 6) : Fin 4 → Fin 6 :=
  fun i => p (lift4 i)

/-- One summand of
`t(C₄) - ρ³ + (3/64 + 1/50000000000)ρ`, before averaging labels. -/
def targetAt (m : Mask) (p : Fin 6 → Fin 6) : ℚ :=
  maskAdjQ m (p 0) (p 1) * maskAdjQ m (p 1) (p 2) *
      maskAdjQ m (p 2) (p 3) * maskAdjQ m (p 3) (p 0) -
    maskAdjQ m (p 0) (p 1) * maskAdjQ m (p 2) (p 3) *
      maskAdjQ m (p 4) (p 5) +
    c4FlagGamma * maskAdjQ m (p 0) (p 1)

/-- Index of a key in a list.  This small transparent version is used by the
kernel checks instead of an optimized opaque search routine. -/
def keyIndex (key : Nat) : List Nat → Option Nat
  | [] => none
  | k :: ks => if key = k then some 0 else (keyIndex key ks).map Nat.succ

/-- Lookup aligned key/value lists, returning zero outside the flag basis. -/
def lookup (keys : List Nat) (values : List ℚ) (key : Nat) : ℚ :=
  match keyIndex key keys with
  | some i => values.getD i 0
  | none => 0

/-- The three kinds of conditional rank-one square in the certificate. -/
inductive Block where
  | s0
  | s2 (rootEdge : Bool)
  | u4 (rootMask : Nat)
  deriving DecidableEq, Repr

/-- A positive rational multiple of one averaged rank-one flag square. -/
structure RankOneTerm where
  block : Block
  weight : ℚ
  vector : List ℚ
  deriving Repr

/-- Coordinate keys, in exactly the order used by the external verifier. -/
def blockKeys : Block → List Nat
  | .s0 => [0, 1, 3]
  | .s2 false => [0, 2, 6, 8, 10, 12, 14, 24, 26, 30, 32, 34, 40, 42, 44]
  | .s2 true => [1, 3, 7, 9, 13, 25, 33, 35, 41, 45]
  | .u4 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  | .u4 1 => [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14]
  | .u4 3 => [0, 1, 2, 4, 6, 8, 9, 10, 12, 14]
  | .u4 7 => [0, 1, 2, 4, 6, 8, 10, 12, 14]
  | .u4 12 => [0, 1, 2, 3, 4, 5, 8, 10, 12]
  | .u4 13 => [0, 1, 2, 4, 5, 8, 10, 12]
  | .u4 30 => [0, 1, 2, 3, 4, 8, 12]
  | .u4 _ => []

/-- The coordinate of a flag in its block, or `none` when the root type does
not match that block. -/
def featureIndex (block : Block) (m : Mask) (p : Fin 6 → Fin 6)
    (right : Bool) : Option Nat :=
  match block with
  | .s0 =>
      let key := if right then flag0Key m (p 3) (p 4) (p 5)
        else flag0Key m (p 0) (p 1) (p 2)
      keyIndex key (blockKeys .s0)
  | .s2 rootEdge =>
      if maskAdj m (p 0) (p 1) = rootEdge then
        let key := if right then flag2Key m (p 0) (p 1) (p 4) (p 5)
          else flag2Key m (p 0) (p 1) (p 2) (p 3)
        keyIndex key (blockKeys (.s2 rootEdge))
      else none
  | .u4 root =>
      let roots := rootsOfPerm p
      if canonicalRootMask m roots = root then
        let leaf := if right then p 5 else p 4
        keyIndex
          (canonicalLeafProfile m roots leaf)
          (blockKeys (.u4 root))
      else none

/-- Both coordinate indices for an order, sharing the four-root
canonicalization between the two leaves. -/
def featureIndexPair (block : Block) (m : Mask) (p : Fin 6 → Fin 6) :
    Option (Nat × Nat) :=
  match block with
  | .s0 =>
      match (keyIndex (flag0Key m (p 0) (p 1) (p 2)) (blockKeys .s0),
          keyIndex (flag0Key m (p 3) (p 4) (p 5)) (blockKeys .s0)) with
      | (some i, some j) => some (i, j)
      | _ => none
  | .s2 rootEdge =>
      if maskAdj m (p 0) (p 1) = rootEdge then
        match (keyIndex (flag2Key m (p 0) (p 1) (p 2) (p 3))
              (blockKeys (.s2 rootEdge)),
            keyIndex (flag2Key m (p 0) (p 1) (p 4) (p 5))
              (blockKeys (.s2 rootEdge))) with
        | (some i, some j) => some (i, j)
        | _ => none
      else none
  | .u4 root =>
      let roots := rootsOfPerm p
      let code := canonicalRootCode m roots
      if code / 256 = root then
        match (keyIndex (leafProfileAtCode m roots (p 4) code) (blockKeys (.u4 root)),
            keyIndex (leafProfileAtCode m roots (p 5) code) (blockKeys (.u4 root))) with
        | (some i, some j) => some (i, j)
        | _ => none
      else none

/-- The flag-vector coordinate seen by one half of a rank-one term. -/
def feature (t : RankOneTerm) (m : Mask) (p : Fin 6 → Fin 6)
    (right : Bool) : ℚ :=
  match featureIndex t.block m p right with
  | some i => t.vector.getD i 0
  | none => 0

/-- Contribution of one rank-one term at one ordering of a host. -/
def termAt (t : RankOneTerm) (m : Mask) (p : Fin 6 → Fin 6) : ℚ :=
  t.weight * feature t m p false * feature t m p true

end Erdos128.C4Certificate
