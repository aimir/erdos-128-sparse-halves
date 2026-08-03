import Erdos128.FiniteHostData.Codes

set_option linter.style.header false

/-!
# Generated order-0 to order-1 host extensions

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

def step0Row0 : Array (Transition 0) := #[
  { parentIndex := 0, profileCode := 0, childIndex := 0, swaps := [] }
]

def step0 : ExtensionCertificate 0 where
  parentCodes := order0Codes
  childCodes := order1Codes
  transitionRows := #[
    step0Row0
  ]

set_option maxHeartbeats 0 in
-- Exact reduction of the finite generated transition table.
set_option maxRecDepth 1000000 in
theorem step0_valid : step0.Valid := by
  decide

end Erdos128.FiniteHostClassification
