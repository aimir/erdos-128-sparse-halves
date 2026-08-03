import Erdos128.FiniteHostData.Step5Checks.Parent0
import Erdos128.FiniteHostData.Step5Checks.Parent1
import Erdos128.FiniteHostData.Step5Checks.Parent2
import Erdos128.FiniteHostData.Step5Checks.Parent3
import Erdos128.FiniteHostData.Step5Checks.Parent4
import Erdos128.FiniteHostData.Step5Checks.Parent5
import Erdos128.FiniteHostData.Step5Checks.Parent6
import Erdos128.FiniteHostData.Step5Checks.Parent7
import Erdos128.FiniteHostData.Step5Checks.Parent8
import Erdos128.FiniteHostData.Step5Checks.Parent9
import Erdos128.FiniteHostData.Step5Checks.Parent10
import Erdos128.FiniteHostData.Step5Checks.Parent11
import Erdos128.FiniteHostData.Step5Checks.Parent12
import Erdos128.FiniteHostData.Step5Checks.Parent13

set_option linter.style.header false

/-!
# Checked order-5 to order-6 extension step

Generated from `F_edges2__n8_unlabeled.txt` by
`bcl_reconstruction/generate_host_classification.py`.
Every transition and relabelling below is checked by Lean.
-/

namespace Erdos128.FiniteHostClassification

theorem step5_valid : step5.Valid := by
  intro parentIndex profile
  fin_cases parentIndex
  · exact step5_parent0_valid profile
  · exact step5_parent1_valid profile
  · exact step5_parent2_valid profile
  · exact step5_parent3_valid profile
  · exact step5_parent4_valid profile
  · exact step5_parent5_valid profile
  · exact step5_parent6_valid profile
  · exact step5_parent7_valid profile
  · exact step5_parent8_valid profile
  · exact step5_parent9_valid profile
  · exact step5_parent10_valid profile
  · exact step5_parent11_valid profile
  · exact step5_parent12_valid profile
  · exact step5_parent13_valid profile

end Erdos128.FiniteHostClassification
