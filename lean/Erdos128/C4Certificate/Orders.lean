import Erdos128.C4Certificate.OrderChunks

set_option linter.style.header false

/-!
# The complete six-label order enumeration

The 720 orders are stored in six independently compilable chunks.  This thin
module assembles them and defines the two certificate quantities that really
need the complete enumeration.  In particular, importing `Defs` no longer
loads the large order term.
-/

namespace Erdos128.C4Certificate

/-- All `6!` label orders, assembled from the six literal 120-order chunks. -/
def allOrders : List (Fin 6 → Fin 6) :=
  allOrderChunks.flatten

set_option maxRecDepth 1000000 in
theorem allOrders_eq_flatten_orderChunks :
    allOrders = allOrderChunks.flatten := by
  rfl

/-- The unnormalized (factor `6!`) target coefficient of a labelled host. -/
def targetCoefficient (m : Mask) : ℚ :=
  (allOrders.map (targetAt m)).sum

/-- The integer moment matrix entry obtained from the 720 label orders. -/
def momentCount (block : Block) (m : Mask) (i j : Nat) : Nat :=
  (allOrders.filter fun p ↦
    featureIndex block m p false = some i ∧
    featureIndex block m p true = some j).length

end Erdos128.C4Certificate
