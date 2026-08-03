import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile0
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile1
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile2
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile3
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile4
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile5
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile6
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile7
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile8
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile9
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile10
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile11
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile12
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile13
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile14
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile15
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile16
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile17
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile18
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile19
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile20
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile21
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile22
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile23
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile24
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile25
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile26
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile27
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile28
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile29
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile30
import Erdos128.FiniteHostData.Step5Checks.Parent0.Profile31

set_option linter.style.header false

/-!
# Checked order-5 extension parent 0

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_parent0_valid :
    step5.ParentValid ⟨0, by decide⟩ := by
  apply step5.parentValid_of_allProfiles
  intro profileIndex
  fin_cases profileIndex
  · exact step5_parent0_profile0_valid
  · exact step5_parent0_profile1_valid
  · exact step5_parent0_profile2_valid
  · exact step5_parent0_profile3_valid
  · exact step5_parent0_profile4_valid
  · exact step5_parent0_profile5_valid
  · exact step5_parent0_profile6_valid
  · exact step5_parent0_profile7_valid
  · exact step5_parent0_profile8_valid
  · exact step5_parent0_profile9_valid
  · exact step5_parent0_profile10_valid
  · exact step5_parent0_profile11_valid
  · exact step5_parent0_profile12_valid
  · exact step5_parent0_profile13_valid
  · exact step5_parent0_profile14_valid
  · exact step5_parent0_profile15_valid
  · exact step5_parent0_profile16_valid
  · exact step5_parent0_profile17_valid
  · exact step5_parent0_profile18_valid
  · exact step5_parent0_profile19_valid
  · exact step5_parent0_profile20_valid
  · exact step5_parent0_profile21_valid
  · exact step5_parent0_profile22_valid
  · exact step5_parent0_profile23_valid
  · exact step5_parent0_profile24_valid
  · exact step5_parent0_profile25_valid
  · exact step5_parent0_profile26_valid
  · exact step5_parent0_profile27_valid
  · exact step5_parent0_profile28_valid
  · exact step5_parent0_profile29_valid
  · exact step5_parent0_profile30_valid
  · exact step5_parent0_profile31_valid

end Erdos128.FiniteHostClassification
