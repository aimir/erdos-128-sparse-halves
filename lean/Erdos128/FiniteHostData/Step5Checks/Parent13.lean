import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile3
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile5
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile10
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent13.Profile24

set_option linter.style.header false

/-!
# Checked order-5 extension parent 13

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent13_valid :
    step5.ParentValid ⟨13, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent13_profile0_valid
  · exact step5_parent13_profile1_valid
  · exact step5_parent13_profile2_valid
  · exact step5_parent13_profile3_valid
  · exact step5_parent13_profile4_valid
  · exact step5_parent13_profile5_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent13_profile8_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent13_profile10_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent13_profile16_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent13_profile20_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent13_profile24_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide

end Erdos128.FiniteHostClassification
