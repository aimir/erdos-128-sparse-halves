import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile5
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile6
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile9
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile10
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile12
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile13
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile14
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile17
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile18
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile21
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile22
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile24
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile25
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile26
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile28
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile29
import Erdos128.FiniteHostData.Step5Checks.Parent1.Profile30

set_option linter.style.header false

/-!
# Checked order-5 extension parent 1

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent1_valid :
    step5.ParentValid ⟨1, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent1_profile0_valid
  · exact step5_parent1_profile1_valid
  · exact step5_parent1_profile2_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent1_profile4_valid
  · exact step5_parent1_profile5_valid
  · exact step5_parent1_profile6_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent1_profile8_valid
  · exact step5_parent1_profile9_valid
  · exact step5_parent1_profile10_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent1_profile12_valid
  · exact step5_parent1_profile13_valid
  · exact step5_parent1_profile14_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent1_profile16_valid
  · exact step5_parent1_profile17_valid
  · exact step5_parent1_profile18_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent1_profile20_valid
  · exact step5_parent1_profile21_valid
  · exact step5_parent1_profile22_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent1_profile24_valid
  · exact step5_parent1_profile25_valid
  · exact step5_parent1_profile26_valid
  · apply step5.validAt_of_not_independent
    decide
  · exact step5_parent1_profile28_valid
  · exact step5_parent1_profile29_valid
  · exact step5_parent1_profile30_valid
  · apply step5.validAt_of_not_independent
    decide

end Erdos128.FiniteHostClassification
