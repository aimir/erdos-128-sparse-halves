import Erdos128.FiniteHostData.Codes

set_option linter.style.header false

/-!
# Generated order-4 to order-5 host extensions

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

def step4Row0 : Array (Transition 4) := #[
  { parentIndex := 0, profileCode := 0, childIndex := 0, swaps := [] },
  { parentIndex := 0, profileCode := 1, childIndex := 1, swaps := [(0, 1), (0, 2), (0, 3)] },
  { parentIndex := 0, profileCode := 2, childIndex := 1, swaps := [(1, 2), (1, 3)] },
  { parentIndex := 0, profileCode := 3, childIndex := 2, swaps := [(0, 2), (1, 3)] },
  { parentIndex := 0, profileCode := 4, childIndex := 1, swaps := [(2, 3)] },
  { parentIndex := 0, profileCode := 5, childIndex := 2, swaps := [(0, 1), (0, 3), (2, 0)] },
  { parentIndex := 0, profileCode := 6, childIndex := 2, swaps := [(1, 3), (2, 1)] },
  { parentIndex := 0, profileCode := 7, childIndex := 3, swaps := [(0, 3), (1, 0), (2, 1)] },
  { parentIndex := 0, profileCode := 8, childIndex := 1, swaps := [] },
  { parentIndex := 0, profileCode := 9, childIndex := 2, swaps := [(0, 1), (0, 2)] },
  { parentIndex := 0, profileCode := 10, childIndex := 2, swaps := [(1, 2)] },
  { parentIndex := 0, profileCode := 11, childIndex := 3, swaps := [(0, 2), (1, 0)] },
  { parentIndex := 0, profileCode := 12, childIndex := 2, swaps := [] },
  { parentIndex := 0, profileCode := 13, childIndex := 3, swaps := [(0, 1)] },
  { parentIndex := 0, profileCode := 14, childIndex := 3, swaps := [] },
  { parentIndex := 0, profileCode := 15, childIndex := 4, swaps := [] }
]

def step4Row1 : Array (Transition 4) := #[
  { parentIndex := 1, profileCode := 0, childIndex := 1, swaps := [(2, 4), (3, 2)] },
  { parentIndex := 1, profileCode := 1, childIndex := 5, swaps := [(0, 1)] },
  { parentIndex := 1, profileCode := 2, childIndex := 5, swaps := [] },
  { parentIndex := 1, profileCode := 3, childIndex := 6, swaps := [] },
  { parentIndex := 1, profileCode := 4, childIndex := 2, swaps := [(2, 3), (2, 4)] },
  { parentIndex := 1, profileCode := 5, childIndex := 7, swaps := [(0, 1), (2, 3)] },
  { parentIndex := 1, profileCode := 6, childIndex := 7, swaps := [(2, 3)] },
  { parentIndex := 1, profileCode := 7, childIndex := 8, swaps := [(2, 3)] },
  { parentIndex := 1, profileCode := 8, childIndex := 2, swaps := [(3, 4)] },
  { parentIndex := 1, profileCode := 9, childIndex := 7, swaps := [(0, 1)] },
  { parentIndex := 1, profileCode := 10, childIndex := 7, swaps := [] },
  { parentIndex := 1, profileCode := 11, childIndex := 8, swaps := [] },
  { parentIndex := 1, profileCode := 12, childIndex := 0, swaps := [] },
  { parentIndex := 1, profileCode := 13, childIndex := 0, swaps := [] },
  { parentIndex := 1, profileCode := 14, childIndex := 0, swaps := [] },
  { parentIndex := 1, profileCode := 15, childIndex := 0, swaps := [] }
]

def step4Row2 : Array (Transition 4) := #[
  { parentIndex := 2, profileCode := 0, childIndex := 2, swaps := [(1, 4), (2, 1), (3, 2)] },
  { parentIndex := 2, profileCode := 1, childIndex := 6, swaps := [(0, 1), (0, 2), (3, 4)] },
  { parentIndex := 2, profileCode := 2, childIndex := 7, swaps := [(1, 2), (1, 4), (3, 1)] },
  { parentIndex := 2, profileCode := 3, childIndex := 10, swaps := [(1, 2)] },
  { parentIndex := 2, profileCode := 4, childIndex := 7, swaps := [(2, 4), (3, 2)] },
  { parentIndex := 2, profileCode := 5, childIndex := 10, swaps := [] },
  { parentIndex := 2, profileCode := 6, childIndex := 9, swaps := [] },
  { parentIndex := 2, profileCode := 7, childIndex := 12, swaps := [] },
  { parentIndex := 2, profileCode := 8, childIndex := 3, swaps := [(3, 4)] },
  { parentIndex := 2, profileCode := 9, childIndex := 8, swaps := [(0, 1), (0, 2), (3, 4)] },
  { parentIndex := 2, profileCode := 10, childIndex := 0, swaps := [] },
  { parentIndex := 2, profileCode := 11, childIndex := 0, swaps := [] },
  { parentIndex := 2, profileCode := 12, childIndex := 0, swaps := [] },
  { parentIndex := 2, profileCode := 13, childIndex := 0, swaps := [] },
  { parentIndex := 2, profileCode := 14, childIndex := 0, swaps := [] },
  { parentIndex := 2, profileCode := 15, childIndex := 0, swaps := [] }
]

def step4Row3 : Array (Transition 4) := #[
  { parentIndex := 3, profileCode := 0, childIndex := 3, swaps := [(0, 4), (1, 0), (2, 1), (3, 2)] },
  { parentIndex := 3, profileCode := 1, childIndex := 8, swaps := [(0, 1), (0, 2), (0, 4), (3, 0)] },
  { parentIndex := 3, profileCode := 2, childIndex := 8, swaps := [(1, 2), (1, 4), (3, 1)] },
  { parentIndex := 3, profileCode := 3, childIndex := 12, swaps := [(0, 2), (1, 0), (3, 4)] },
  { parentIndex := 3, profileCode := 4, childIndex := 8, swaps := [(2, 4), (3, 2)] },
  { parentIndex := 3, profileCode := 5, childIndex := 12, swaps := [(0, 1), (3, 4)] },
  { parentIndex := 3, profileCode := 6, childIndex := 12, swaps := [(3, 4)] },
  { parentIndex := 3, profileCode := 7, childIndex := 11, swaps := [] },
  { parentIndex := 3, profileCode := 8, childIndex := 4, swaps := [(3, 4)] },
  { parentIndex := 3, profileCode := 9, childIndex := 0, swaps := [] },
  { parentIndex := 3, profileCode := 10, childIndex := 0, swaps := [] },
  { parentIndex := 3, profileCode := 11, childIndex := 0, swaps := [] },
  { parentIndex := 3, profileCode := 12, childIndex := 0, swaps := [] },
  { parentIndex := 3, profileCode := 13, childIndex := 0, swaps := [] },
  { parentIndex := 3, profileCode := 14, childIndex := 0, swaps := [] },
  { parentIndex := 3, profileCode := 15, childIndex := 0, swaps := [] }
]

def step4Row4 : Array (Transition 4) := #[
  { parentIndex := 4, profileCode := 0, childIndex := 7, swaps := [(0, 4), (1, 0), (2, 1), (3, 2)] },
  { parentIndex := 4, profileCode := 1, childIndex := 10, swaps := [(0, 1), (0, 4), (2, 3), (2, 0)] },
  { parentIndex := 4, profileCode := 2, childIndex := 10, swaps := [(1, 4), (3, 1)] },
  { parentIndex := 4, profileCode := 3, childIndex := 13, swaps := [] },
  { parentIndex := 4, profileCode := 4, childIndex := 8, swaps := [(0, 1), (0, 4), (2, 0)] },
  { parentIndex := 4, profileCode := 5, childIndex := 12, swaps := [(0, 1), (0, 3), (2, 4)] },
  { parentIndex := 4, profileCode := 6, childIndex := 0, swaps := [] },
  { parentIndex := 4, profileCode := 7, childIndex := 0, swaps := [] },
  { parentIndex := 4, profileCode := 8, childIndex := 8, swaps := [(1, 4), (2, 1), (3, 2)] },
  { parentIndex := 4, profileCode := 9, childIndex := 0, swaps := [] },
  { parentIndex := 4, profileCode := 10, childIndex := 12, swaps := [(1, 2), (1, 4), (3, 1)] },
  { parentIndex := 4, profileCode := 11, childIndex := 0, swaps := [] },
  { parentIndex := 4, profileCode := 12, childIndex := 0, swaps := [] },
  { parentIndex := 4, profileCode := 13, childIndex := 0, swaps := [] },
  { parentIndex := 4, profileCode := 14, childIndex := 0, swaps := [] },
  { parentIndex := 4, profileCode := 15, childIndex := 0, swaps := [] }
]

def step4Row5 : Array (Transition 4) := #[
  { parentIndex := 5, profileCode := 0, childIndex := 5, swaps := [(0, 4), (1, 0), (2, 1), (3, 2)] },
  { parentIndex := 5, profileCode := 1, childIndex := 6, swaps := [(0, 3), (1, 4), (2, 1), (0, 2)] },
  { parentIndex := 5, profileCode := 2, childIndex := 6, swaps := [(0, 2), (1, 4)] },
  { parentIndex := 5, profileCode := 3, childIndex := 10, swaps := [(0, 2), (1, 3), (0, 4), (1, 0)] },
  { parentIndex := 5, profileCode := 4, childIndex := 6, swaps := [(0, 1), (0, 4), (2, 0)] },
  { parentIndex := 5, profileCode := 5, childIndex := 10, swaps := [(0, 1), (0, 3), (2, 4)] },
  { parentIndex := 5, profileCode := 6, childIndex := 0, swaps := [] },
  { parentIndex := 5, profileCode := 7, childIndex := 0, swaps := [] },
  { parentIndex := 5, profileCode := 8, childIndex := 6, swaps := [(1, 4), (2, 1), (3, 2)] },
  { parentIndex := 5, profileCode := 9, childIndex := 0, swaps := [] },
  { parentIndex := 5, profileCode := 10, childIndex := 10, swaps := [(1, 2), (1, 4), (3, 1)] },
  { parentIndex := 5, profileCode := 11, childIndex := 0, swaps := [] },
  { parentIndex := 5, profileCode := 12, childIndex := 10, swaps := [(2, 4), (3, 2)] },
  { parentIndex := 5, profileCode := 13, childIndex := 0, swaps := [] },
  { parentIndex := 5, profileCode := 14, childIndex := 0, swaps := [] },
  { parentIndex := 5, profileCode := 15, childIndex := 0, swaps := [] }
]

def step4Row6 : Array (Transition 4) := #[
  { parentIndex := 6, profileCode := 0, childIndex := 9, swaps := [(0, 4), (1, 0), (2, 1), (3, 2)] },
  { parentIndex := 6, profileCode := 1, childIndex := 12, swaps := [(0, 4), (1, 2), (1, 3)] },
  { parentIndex := 6, profileCode := 2, childIndex := 12, swaps := [(0, 4), (1, 2), (1, 3), (1, 0)] },
  { parentIndex := 6, profileCode := 3, childIndex := 11, swaps := [(0, 2), (1, 3), (0, 4), (1, 0)] },
  { parentIndex := 6, profileCode := 4, childIndex := 12, swaps := [(0, 4), (1, 0), (2, 1)] },
  { parentIndex := 6, profileCode := 5, childIndex := 0, swaps := [] },
  { parentIndex := 6, profileCode := 6, childIndex := 0, swaps := [] },
  { parentIndex := 6, profileCode := 7, childIndex := 0, swaps := [] },
  { parentIndex := 6, profileCode := 8, childIndex := 12, swaps := [(0, 4), (1, 0), (2, 1), (3, 2)] },
  { parentIndex := 6, profileCode := 9, childIndex := 0, swaps := [] },
  { parentIndex := 6, profileCode := 10, childIndex := 0, swaps := [] },
  { parentIndex := 6, profileCode := 11, childIndex := 0, swaps := [] },
  { parentIndex := 6, profileCode := 12, childIndex := 11, swaps := [(2, 4), (3, 2)] },
  { parentIndex := 6, profileCode := 13, childIndex := 0, swaps := [] },
  { parentIndex := 6, profileCode := 14, childIndex := 0, swaps := [] },
  { parentIndex := 6, profileCode := 15, childIndex := 0, swaps := [] }
]

def step4 : ExtensionCertificate 4 where
  parentCodes := order4Codes
  childCodes := order5Codes
  transitionRows := #[
    step4Row0,
    step4Row1,
    step4Row2,
    step4Row3,
    step4Row4,
    step4Row5,
    step4Row6
  ]

set_option maxHeartbeats 0 in
-- Exact reduction of the finite generated transition table.
set_option maxRecDepth 1000000 in
theorem step4_valid : step4.Valid := by
  decide

end Erdos128.FiniteHostClassification
