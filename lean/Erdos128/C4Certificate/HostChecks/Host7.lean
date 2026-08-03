import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host7

namespace Erdos128.C4Certificate

def fastHostTables7 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 288⟩, ⟨1, 1, 432⟩]
  s20 := denseArray 15 [⟨1, 3, 192⟩, ⟨3, 1, 192⟩, ⟨5, 10, 96⟩, ⟨10, 5, 96⟩]
  s21 := denseArray 10 [⟨0, 0, 96⟩, ⟨6, 6, 48⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨3, 6, 288⟩, ⟨6, 3, 288⟩]
  u43 := denseArray 10 []
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨0, 0, 144⟩]
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host7 :
    fastMomentTables (maskOfNat 16420) =
      fastHostTables7 := by
  calc
    fastMomentTables (maskOfNat 16420) =
        host7Checkpoint6 :=
      fastMomentTables_eq_host7Checkpoint
    _ = fastHostTables7 := by rfl
def hostTables7 : MomentTables := mkMomentTables
  [⟨0, 0, 288⟩, ⟨1, 1, 432⟩]
  [⟨1, 3, 192⟩, ⟨3, 1, 192⟩, ⟨5, 10, 96⟩, ⟨10, 5, 96⟩]
  [⟨0, 0, 96⟩, ⟨6, 6, 48⟩]
  []
  [⟨3, 6, 288⟩, ⟨6, 3, 288⟩]
  []
  []
  [⟨0, 0, 144⟩]
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host7 : momentTables (maskOfNat 16420) = hostTables7 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host7
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host7 : targetCounts (maskOfNat 16420) = (0, 48, 144) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound7 : sosFromTables hostTables7 ≤ targetCoefficient (maskOfNat 16420) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host7]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables7, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host7 :
    sosCoefficient (maskOfNat 16420) ≤ targetCoefficient (maskOfNat 16420) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host7]
  exact hostBound7

end Erdos128.C4Certificate
