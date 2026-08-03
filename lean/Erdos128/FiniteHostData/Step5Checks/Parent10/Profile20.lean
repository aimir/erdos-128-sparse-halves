import Erdos128.FiniteHostData.Step5Data

set_option linter.style.header false

/-!
# Checked order-5 parent 10, profile index 20 (code 5)

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

set_option maxHeartbeats 0 in
-- Exact reduction of one generated parent/profile transition.
set_option maxRecDepth 1000000 in
theorem step5_parent10_profile20_valid :
    step5.ValidAt ⟨10, by decide⟩ ((allProfiles 5).get ⟨20, by decide⟩) := by
  apply (step5.validAtCheck_eq_true_iff
    ⟨10, by decide⟩
    ((allProfiles 5).get ⟨20, by decide⟩)).mp
  rfl

end Erdos128.FiniteHostClassification
