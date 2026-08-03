import Erdos128.C4Certificate.FiniteCertificate
import Erdos128.C4Certificate.GlobalBridge

set_option linter.style.header false

/-!
# Checked C4 flag-certificate provider

This leaf module joins the exhaustive finite six-vertex certificate with the
symbolic averaging bridge.  Its exported theorem has exactly the provider type
consumed by the integrated `131 / 5000` argument.
-/

namespace Erdos128.C4Certificate

/-- The fully checked finite C4 certificate, averaged over labelled
six-tuples, supplies the graph-level provider used by `IntegratedBound`. -/
theorem checkedC4FlagCertificateProvider : C4FlagCertificateProvider :=
  c4FlagCertificateProvider_of_mask_bound certificate_all_triangleFree_masks

/-- Once the checked C4 provider is installed, the exact Formal Conjectures
statement depends only on the still-separate BCL provider. -/
theorem formalConjecturesStatement131_5000_of_BCL_provider
    (hBCL : BCLCutCertificateProvider) :
    FormalConjecturesStatement131_5000 :=
  formalConjecturesStatement131_5000_of_certificate_providers hBCL
    checkedC4FlagCertificateProvider

/-- The solved-answer wrapper after discharging the C4 input.  Its right-hand
side is definitionally the upstream Erdős 128 proposition with only the
numerical threshold changed to `131 / 5000`. -/
theorem formalConjecturesAnswerTrue_iff_131_5000_of_BCL_provider
    (hBCL : BCLCutCertificateProvider) :
    True ↔ FormalConjecturesStatement131_5000 :=
  formalConjecturesAnswerTrue_iff_131_5000_of_certificate_providers hBCL
    checkedC4FlagCertificateProvider

end Erdos128.C4Certificate
