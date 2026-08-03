import Erdos128.FiniteHostData.Codes

set_option linter.style.header false

/-!
# Generated order-1 to order-2 host extensions

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

def step1Row0 : Array (Transition 1) := #[
  { parentIndex := 0, profileCode := 0, childIndex := 0, swaps := [] },
  { parentIndex := 0, profileCode := 1, childIndex := 1, swaps := [] }
]

def step1 : ExtensionCertificate 1 where
  parentCodes := order1Codes
  childCodes := order2Codes
  transitionRows := #[
    step1Row0
  ]

set_option maxHeartbeats 0 in
-- Exact reduction of the finite generated transition table.
set_option maxRecDepth 1000000 in
theorem step1_valid : step1.Valid := by
  decide

end Erdos128.FiniteHostClassification
