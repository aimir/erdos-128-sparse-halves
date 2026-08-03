import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile6
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile10
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile12
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile14
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile17
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile18
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile22
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile24
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile26
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile28
import Erdos128.FiniteHostData.Step5Checks.Parent3.Profile30

set_option linter.style.header false

/-!
# Checked order-5 extension parent 3

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent3_valid :
    step5.ParentValid ⟨3, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent3_profile0_valid
  · exact step5_parent3_profile1_valid
  · exact step5_parent3_profile2_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile4_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile6_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile8_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile10_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile12_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile14_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile16_valid
  · exact step5_parent3_profile17_valid
  · exact step5_parent3_profile18_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile20_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile22_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile24_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile26_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile28_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent3_profile30_valid
  · apply step5.validAt_of_not_independent
    decide

end Erdos128.FiniteHostClassification
