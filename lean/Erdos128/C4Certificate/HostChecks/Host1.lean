import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host1

namespace Erdos128.C4Certificate

def fastHostTables1 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 432⟩, ⟨0, 1, 144⟩, ⟨1, 0, 144⟩]
  s20 := denseArray 15 [⟨0, 0, 192⟩, ⟨0, 1, 96⟩, ⟨0, 3, 96⟩, ⟨0, 10, 48⟩, ⟨1, 0, 96⟩, ⟨3, 0, 96⟩, ⟨10, 0, 48⟩]
  s21 := denseArray 10 [⟨0, 0, 48⟩]
  u40 := denseArray 16 [⟨0, 0, 48⟩, ⟨0, 1, 48⟩, ⟨0, 2, 48⟩, ⟨0, 4, 48⟩, ⟨0, 8, 48⟩, ⟨1, 0, 48⟩, ⟨2, 0, 48⟩, ⟨4, 0, 48⟩, ⟨8, 0, 48⟩]
  u41 := denseArray 12 [⟨0, 0, 288⟩]
  u43 := denseArray 10 []
  u47 := denseArray 9 []
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host1 :
    fastMomentTables (maskOfNat 16384) =
      fastHostTables1 := by
  calc
    fastMomentTables (maskOfNat 16384) =
        host1Checkpoint6 :=
      fastMomentTables_eq_host1Checkpoint
    _ = fastHostTables1 := by rfl
def hostTables1 : MomentTables := mkMomentTables
  [⟨0, 0, 432⟩, ⟨0, 1, 144⟩, ⟨1, 0, 144⟩]
  [⟨0, 0, 192⟩, ⟨0, 1, 96⟩, ⟨0, 3, 96⟩, ⟨0, 10, 48⟩, ⟨1, 0, 96⟩, ⟨3, 0, 96⟩, ⟨10, 0, 48⟩]
  [⟨0, 0, 48⟩]
  [⟨0, 0, 48⟩, ⟨0, 1, 48⟩, ⟨0, 2, 48⟩, ⟨0, 4, 48⟩, ⟨0, 8, 48⟩, ⟨1, 0, 48⟩, ⟨2, 0, 48⟩, ⟨4, 0, 48⟩, ⟨8, 0, 48⟩]
  [⟨0, 0, 288⟩]
  []
  []
  []
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host1 : momentTables (maskOfNat 16384) = hostTables1 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host1
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host1 : targetCounts (maskOfNat 16384) = (0, 0, 48) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound1 : sosFromTables hostTables1 ≤ targetCoefficient (maskOfNat 16384) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host1]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables1, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host1 :
    sosCoefficient (maskOfNat 16384) ≤ targetCoefficient (maskOfNat 16384) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host1]
  exact hostBound1

end Erdos128.C4Certificate
