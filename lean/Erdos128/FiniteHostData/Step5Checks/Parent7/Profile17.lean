import Erdos128.FiniteHostData.Step5Data

set_option linter.style.header false

/-!
# Checked order-5 parent 7, profile index 17 (code 17)

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

set_option maxHeartbeats 0 in
-- Exact reduction of one generated parent/profile transition.
set_option maxRecDepth 1000000 in
theorem step5_parent7_profile17_valid :
    step5.ValidAt ⟨7, by decide⟩ ((allProfiles 5).get ⟨17, by decide⟩) := by
  apply (step5.validAtCheck_eq_true_iff
    ⟨7, by decide⟩
    ((allProfiles 5).get ⟨17, by decide⟩)).mp
  rfl

end Erdos128.FiniteHostClassification
