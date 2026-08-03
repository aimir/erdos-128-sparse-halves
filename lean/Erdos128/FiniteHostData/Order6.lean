import Erdos128.FiniteHostData.Step0
import Erdos128.FiniteHostData.Step1
import Erdos128.FiniteHostData.Step2
import Erdos128.FiniteHostData.Step3
import Erdos128.FiniteHostData.Step4
import Erdos128.FiniteHostData.Step5

set_option linter.style.header false

/-!
# Triangle-free host classification through order six

The C4 certificate needs only the 38 representatives on six vertices.  This
module exposes that prefix of the generated classification without importing
the substantially larger order-seven and order-eight extension checks.
-/

namespace Erdos128.FiniteHostClassification

theorem covers_order0_through6 : Covers 0 order0Codes := covers_zero

theorem covers_order1_through6 : Covers 1 order1Codes := by
  exact covers_succ step0 covers_order0_through6 step0_valid

theorem covers_order2_through6 : Covers 2 order2Codes := by
  exact covers_succ step1 covers_order1_through6 step1_valid

theorem covers_order3_through6 : Covers 3 order3Codes := by
  exact covers_succ step2 covers_order2_through6 step2_valid

theorem covers_order4_through6 : Covers 4 order4Codes := by
  exact covers_succ step3 covers_order3_through6 step3_valid

theorem covers_order5_through6 : Covers 5 order5Codes := by
  exact covers_succ step4 covers_order4_through6 step4_valid

/-- Every labelled triangle-free graph on six vertices is isomorphic to one
of the 38 generated representatives, checked entirely by Lean reduction. -/
theorem covers_order6_checked : Covers 6 order6Codes := by
  exact covers_succ step5 covers_order5_through6 step5_valid

end Erdos128.FiniteHostClassification
