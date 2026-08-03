import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host0

namespace Erdos128.C4Certificate

def fastHostTables0 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 720⟩]
  s20 := denseArray 15 [⟨0, 0, 720⟩]
  s21 := denseArray 10 []
  u40 := denseArray 16 [⟨0, 0, 720⟩]
  u41 := denseArray 12 []
  u43 := denseArray 10 []
  u47 := denseArray 9 []
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host0 :
    fastMomentTables (maskOfNat 0) =
      fastHostTables0 := by
  calc
    fastMomentTables (maskOfNat 0) =
        host0Checkpoint6 :=
      fastMomentTables_eq_host0Checkpoint
    _ = fastHostTables0 := by rfl
def hostTables0 : MomentTables := mkMomentTables
  [⟨0, 0, 720⟩]
  [⟨0, 0, 720⟩]
  []
  [⟨0, 0, 720⟩]
  []
  []
  []
  []
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host0 : momentTables (maskOfNat 0) = hostTables0 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host0
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host0 : targetCounts (maskOfNat 0) = (0, 0, 0) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound0 : sosFromTables hostTables0 ≤ targetCoefficient (maskOfNat 0) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host0]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables0, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host0 :
    sosCoefficient (maskOfNat 0) ≤ targetCoefficient (maskOfNat 0) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host0]
  exact hostBound0

end Erdos128.C4Certificate
