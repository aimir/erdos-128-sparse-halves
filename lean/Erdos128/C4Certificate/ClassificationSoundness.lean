import Erdos128.C4Certificate.Relabel
import Erdos128.FiniteHostData.Codes

set_option linter.style.header false

/-!
# From checked host representatives to every six-vertex host

This module is deliberately independent of both large generated proof trees:
it assumes a checked cover of the 38 order-six representatives and assumes the
38 pointwise certificate inequalities.  The lightweight symbolic theorem then
transports those inequalities to every triangle-free labelled mask.  A final
module can instantiate the two assumptions with `covers_order6` and the
checkpointed host computations once both generated trees have been built.
-/

namespace Erdos128.C4Certificate

open Erdos128.FiniteHostClassification

/-- The row-major representatives used by the C4 certificate.  Their order is
the order imposed on `order6Codes` by the host-classification generator. -/
def classificationHostMasks : List Nat :=
  [0, 16384, 16388, 96, 28, 20496, 6400, 16420, 24588, 10512,
    4680, 8290, 60, 20528, 8266, 4776, 4649, 26896, 929, 12295,
    9313, 4696, 21009, 24620, 1731, 126, 8302, 15426, 1752, 4905,
    21041, 23202, 26850, 21045, 12857, 15768, 23217, 23221]

theorem order6Codes_length_eq_classificationHostMasks :
    order6Codes.length = classificationHostMasks.length := by
  rfl

@[simp]
theorem maskAdj_edgeEnds (m : Mask) (e : Fin 15) :
    maskAdj m (edgeEnds e).1 (edgeEnds e).2 = m e := by
  fin_cases e <;> rfl

theorem toClassificationMask_injective :
    Function.Injective toClassificationMask := by
  intro left right h
  funext e
  have hadj := congrFun (congrFun h (edgeEnds e).1) (edgeEnds e).2
  simpa [toClassificationMask] using hadj

/-- The recursive column-major codes used by the generic classifier decode to
exactly the row-major representatives used by the C4 computation.  This is a
small kernel check (38 representatives times 36 adjacency entries), separate
from the much larger extension and moment checks. -/
theorem order6Code_get_eq_classificationHostMask
    (index : Fin order6Codes.length) :
    codeMask 6 (order6Codes.get index) =
      toClassificationMask
        (maskOfNat
          (classificationHostMasks.get
            (Fin.cast order6Codes_length_eq_classificationHostMasks index))) := by
  fin_cases index <;> decide

/-- An abstract family of the 38 pointwise finite certificate checks. -/
def HostCertificateFamily : Prop :=
  forall index : Fin classificationHostMasks.length,
    sosCoefficient (maskOfNat (classificationHostMasks.get index)) <=
      targetCoefficient (maskOfNat (classificationHostMasks.get index))

theorem hostCertificateFamily_of_mem
    (hcertificate : forall n : Nat, n ∈ classificationHostMasks ->
      sosCoefficient (maskOfNat n) <= targetCoefficient (maskOfNat n)) :
    HostCertificateFamily := by
  intro index
  exact hcertificate _ (classificationHostMasks.get_mem index)

/-- Relabelling and the checked orbit cover extend the 38 representative
inequalities to every triangle-free labelled six-vertex mask. -/
theorem certificate_of_cover
    (hcover : Covers 6 order6Codes)
    (hcertificate : HostCertificateFamily)
    (m : Mask) (htriangle : IsTriangleFreeMask m) :
    sosCoefficient m <= targetCoefficient m := by
  obtain ⟨index, sigma, hiso⟩ :=
    hcover (toClassificationMask m) (toClassificationMask_isSimple m)
      (toClassificationMask_isTriangleFree htriangle)
  let hostIndex : Fin classificationHostMasks.length :=
    Fin.cast order6Codes_length_eq_classificationHostMasks index
  have hclassification :
      toClassificationMask (relabelMask m sigma) =
        toClassificationMask
          (maskOfNat (classificationHostMasks.get hostIndex)) := by
    rw [← toClassificationMask_relabel]
    exact hiso.trans (order6Code_get_eq_classificationHostMask index)
  have hmask :
      relabelMask m sigma =
        maskOfNat (classificationHostMasks.get hostIndex) :=
    toClassificationMask_injective hclassification
  calc
    sosCoefficient m = sosCoefficient (relabelMask m sigma) :=
      (sosCoefficient_relabelMask m sigma).symm
    _ = sosCoefficient (maskOfNat (classificationHostMasks.get hostIndex)) :=
      congrArg sosCoefficient hmask
    _ <= targetCoefficient (maskOfNat (classificationHostMasks.get hostIndex)) :=
      hcertificate hostIndex
    _ = targetCoefficient (relabelMask m sigma) :=
      congrArg targetCoefficient hmask.symm
    _ = targetCoefficient m := targetCoefficient_relabelMask m sigma

end Erdos128.C4Certificate
