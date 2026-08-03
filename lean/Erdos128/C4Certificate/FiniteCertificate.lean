import Erdos128.C4Certificate.ClassificationSoundness
import Erdos128.C4Certificate.HostData
import Erdos128.FiniteHostData.Order6

set_option linter.style.header false

/-!
# Checked C4 inequality for every six-vertex triangle-free mask

This is the thin assembly layer joining the two independent finite checks:
the generated orbit cover and the 38 representative certificate evaluations.
-/

namespace Erdos128.C4Certificate

open Erdos128.FiniteHostClassification

theorem checkedHostCertificateFamily : HostCertificateFamily := by
  apply hostCertificateFamily_of_mem
  intro n hn
  apply certificate_of_mem_hostMasks
  simpa [classificationHostMasks, hostMasks] using hn

/-- The rational certificate inequality holds pointwise on every labelled
triangle-free mask on six vertices. -/
theorem certificate_all_triangleFree_masks
    (m : Mask) (htriangle : IsTriangleFreeMask m) :
    sosCoefficient m ≤ targetCoefficient m :=
  certificate_of_cover covers_order6_checked checkedHostCertificateFamily
    m htriangle

end Erdos128.C4Certificate
