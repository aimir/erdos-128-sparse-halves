import Erdos128.FiniteHostData.Codes

set_option linter.style.header false

/-!
# Generated order-3 to order-4 host extensions

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

def step3Row0 : Array (Transition 3) := #[
  { parentIndex := 0, profileCode := 0, childIndex := 0, swaps := [] },
  { parentIndex := 0, profileCode := 1, childIndex := 1, swaps := [(0, 1), (0, 2)] },
  { parentIndex := 0, profileCode := 2, childIndex := 1, swaps := [(1, 2)] },
  { parentIndex := 0, profileCode := 3, childIndex := 2, swaps := [(0, 2), (1, 0)] },
  { parentIndex := 0, profileCode := 4, childIndex := 1, swaps := [] },
  { parentIndex := 0, profileCode := 5, childIndex := 2, swaps := [(0, 1)] },
  { parentIndex := 0, profileCode := 6, childIndex := 2, swaps := [] },
  { parentIndex := 0, profileCode := 7, childIndex := 3, swaps := [] }
]

def step3Row1 : Array (Transition 3) := #[
  { parentIndex := 1, profileCode := 0, childIndex := 1, swaps := [(1, 3), (2, 1)] },
  { parentIndex := 1, profileCode := 1, childIndex := 5, swaps := [] },
  { parentIndex := 1, profileCode := 2, childIndex := 2, swaps := [(1, 2), (1, 3)] },
  { parentIndex := 1, profileCode := 3, childIndex := 4, swaps := [(1, 2)] },
  { parentIndex := 1, profileCode := 4, childIndex := 2, swaps := [(2, 3)] },
  { parentIndex := 1, profileCode := 5, childIndex := 4, swaps := [] },
  { parentIndex := 1, profileCode := 6, childIndex := 0, swaps := [] },
  { parentIndex := 1, profileCode := 7, childIndex := 0, swaps := [] }
]

def step3Row2 : Array (Transition 3) := #[
  { parentIndex := 2, profileCode := 0, childIndex := 2, swaps := [(0, 3), (1, 0), (2, 1)] },
  { parentIndex := 2, profileCode := 1, childIndex := 4, swaps := [(0, 1), (0, 3), (2, 0)] },
  { parentIndex := 2, profileCode := 2, childIndex := 4, swaps := [(1, 3), (2, 1)] },
  { parentIndex := 2, profileCode := 3, childIndex := 6, swaps := [] },
  { parentIndex := 2, profileCode := 4, childIndex := 3, swaps := [(2, 3)] },
  { parentIndex := 2, profileCode := 5, childIndex := 0, swaps := [] },
  { parentIndex := 2, profileCode := 6, childIndex := 0, swaps := [] },
  { parentIndex := 2, profileCode := 7, childIndex := 0, swaps := [] }
]

def step3 : ExtensionCertificate 3 where
  parentCodes := order3Codes
  childCodes := order4Codes
  transitionRows := #[
    step3Row0,
    step3Row1,
    step3Row2
  ]

set_option maxHeartbeats 0 in
-- Exact reduction of the finite generated transition table.
set_option maxRecDepth 1000000 in
theorem step3_valid : step3.Valid := by
  decide

end Erdos128.FiniteHostClassification
