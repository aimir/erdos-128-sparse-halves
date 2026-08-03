import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile3
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile5
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile10
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile12
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile17
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile18
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile19
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile21
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile24
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile26
import Erdos128.FiniteHostData.Step5Checks.Parent5.Profile28

set_option linter.style.header false

/-!
# Checked order-5 extension parent 5

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent5_valid :
    step5.ParentValid ⟨5, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent5_profile0_valid
  · exact step5_parent5_profile1_valid
  · exact step5_parent5_profile2_valid
  · exact step5_parent5_profile3_valid
  · exact step5_parent5_profile4_valid
  · exact step5_parent5_profile5_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent5_profile8_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent5_profile10_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent5_profile12_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent5_profile16_valid
  · exact step5_parent5_profile17_valid
  · exact step5_parent5_profile18_valid
  · exact step5_parent5_profile19_valid
  · exact step5_parent5_profile20_valid
  · exact step5_parent5_profile21_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent5_profile24_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent5_profile26_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent5_profile28_valid
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide
  · apply step5.validAt_of_not_independent
    decide

end Erdos128.FiniteHostClassification
