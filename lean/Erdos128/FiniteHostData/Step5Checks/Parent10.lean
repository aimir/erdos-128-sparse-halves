import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile3
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile9
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile12
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile18
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile24
import Erdos128.FiniteHostData.Step5Checks.Parent10.Profile28

set_option linter.style.header false

/-!
# Checked order-5 extension parent 10

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent10_valid :
    step5.ParentValid ⟨10, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent10_profile0_valid
  · exact step5_parent10_profile1_valid
  · exact step5_parent10_profile2_valid
  · exact step5_parent10_profile3_valid
  · exact step5_parent10_profile4_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent10_profile8_valid
  · exact step5_parent10_profile9_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent10_profile12_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent10_profile16_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent10_profile18_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent10_profile20_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent10_profile24_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent10_profile28_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide

end Erdos128.FiniteHostClassification
