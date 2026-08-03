import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile6
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile9
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile10
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile12
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile14
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile17
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile18
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile22
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile24
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile25
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile26
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile28
import Erdos128.FiniteHostData.Step5Checks.Parent2.Profile30

set_option linter.style.header false

/-!
# Checked order-5 extension parent 2

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent2_valid :
    step5.ParentValid ⟨2, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent2_profile0_valid
  · exact step5_parent2_profile1_valid
  · exact step5_parent2_profile2_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile4_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile6_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile8_valid
  · exact step5_parent2_profile9_valid
  · exact step5_parent2_profile10_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile12_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile14_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile16_valid
  · exact step5_parent2_profile17_valid
  · exact step5_parent2_profile18_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile20_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile22_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile24_valid
  · exact step5_parent2_profile25_valid
  · exact step5_parent2_profile26_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile28_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent2_profile30_valid
  · apply step5.validAt_of_not_independent
    decide

end Erdos128.FiniteHostClassification
