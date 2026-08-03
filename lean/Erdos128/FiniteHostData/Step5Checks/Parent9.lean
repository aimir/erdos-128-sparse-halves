import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile3
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile12
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile17
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile18
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile19
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile24
import Erdos128.FiniteHostData.Step5Checks.Parent9.Profile28

set_option linter.style.header false

/-!
# Checked order-5 extension parent 9

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent9_valid :
    step5.ParentValid ⟨9, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent9_profile0_valid
  · exact step5_parent9_profile1_valid
  · exact step5_parent9_profile2_valid
  · exact step5_parent9_profile3_valid
  · exact step5_parent9_profile4_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent9_profile8_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent9_profile12_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent9_profile16_valid
  · exact step5_parent9_profile17_valid
  · exact step5_parent9_profile18_valid
  · exact step5_parent9_profile19_valid
  · exact step5_parent9_profile20_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent9_profile24_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent9_profile28_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide

end Erdos128.FiniteHostClassification
