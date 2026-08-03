import Erdos128.FiniteHostData.Codes

set_option linter.style.header false

/-!
# Generated order-2 to order-3 host extensions

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

def step2Row0 : Array (Transition 2) := #[
  { parentIndex := 0, profileCode := 0, childIndex := 0, swaps := [] },
  { parentIndex := 0, profileCode := 1, childIndex := 1, swaps := [(0, 1)] },
  { parentIndex := 0, profileCode := 2, childIndex := 1, swaps := [] },
  { parentIndex := 0, profileCode := 3, childIndex := 2, swaps := [] }
]

def step2Row1 : Array (Transition 2) := #[
  { parentIndex := 1, profileCode := 0, childIndex := 1, swaps := [(0, 2), (1, 0)] },
  { parentIndex := 1, profileCode := 1, childIndex := 2, swaps := [(0, 1), (0, 2)] },
  { parentIndex := 1, profileCode := 2, childIndex := 2, swaps := [(1, 2)] },
  { parentIndex := 1, profileCode := 3, childIndex := 0, swaps := [] }
]

def step2 : ExtensionCertificate 2 where
  parentCodes := order2Codes
  childCodes := order3Codes
  transitionRows := #[
    step2Row0,
    step2Row1
  ]

set_option maxHeartbeats 0 in
-- Exact reduction of the finite generated transition table.
set_option maxRecDepth 1000000 in
theorem step2_valid : step2.Valid := by
  decide

end Erdos128.FiniteHostClassification
