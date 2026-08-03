import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile5
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile10
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile12
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile17
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile18
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile21
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile24
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile26
import Erdos128.FiniteHostData.Step5Checks.Parent7.Profile28

set_option linter.style.header false

/-!
# Checked order-5 extension parent 7

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent7_valid :
    step5.ParentValid ⟨7, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent7_profile0_valid
  · exact step5_parent7_profile1_valid
  · exact step5_parent7_profile2_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile4_valid
  · exact step5_parent7_profile5_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile8_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile10_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile12_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile16_valid
  · exact step5_parent7_profile17_valid
  · exact step5_parent7_profile18_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile20_valid
  · exact step5_parent7_profile21_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile24_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile26_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent7_profile28_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide

end Erdos128.FiniteHostClassification
