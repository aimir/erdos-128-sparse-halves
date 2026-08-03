import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host8

namespace Erdos128.C4Certificate

def fastHostTables8 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 144⟩, ⟨0, 2, 144⟩, ⟨1, 1, 288⟩, ⟨2, 0, 144⟩]
  s20 := denseArray 15 [⟨0, 0, 16⟩, ⟨0, 2, 32⟩, ⟨0, 7, 32⟩, ⟨0, 9, 16⟩, ⟨1, 11, 64⟩, ⟨2, 0, 32⟩, ⟨3, 12, 64⟩, ⟨4, 4, 64⟩, ⟨7, 0, 32⟩, ⟨9, 0, 16⟩, ⟨10, 10, 32⟩, ⟨11, 1, 64⟩, ⟨12, 3, 64⟩]
  s21 := denseArray 10 [⟨0, 9, 32⟩, ⟨1, 3, 64⟩, ⟨3, 1, 64⟩, ⟨9, 0, 32⟩]
  u40 := denseArray 16 [⟨3, 3, 16⟩, ⟨5, 5, 16⟩, ⟨6, 6, 16⟩, ⟨9, 9, 16⟩, ⟨10, 10, 16⟩, ⟨12, 12, 16⟩]
  u41 := denseArray 12 [⟨1, 2, 96⟩, ⟨2, 1, 96⟩]
  u43 := denseArray 10 [⟨0, 4, 192⟩, ⟨4, 0, 192⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 [⟨0, 0, 48⟩]

theorem fastMomentTables_host8 :
    fastMomentTables (maskOfNat 24588) =
      fastHostTables8 := by
  calc
    fastMomentTables (maskOfNat 24588) =
        host8Checkpoint6 :=
      fastMomentTables_eq_host8Checkpoint
    _ = fastHostTables8 := by rfl
def hostTables8 : MomentTables := mkMomentTables
  [⟨0, 0, 144⟩, ⟨0, 2, 144⟩, ⟨1, 1, 288⟩, ⟨2, 0, 144⟩]
  [⟨0, 0, 16⟩, ⟨0, 2, 32⟩, ⟨0, 7, 32⟩, ⟨0, 9, 16⟩, ⟨1, 11, 64⟩, ⟨2, 0, 32⟩, ⟨3, 12, 64⟩, ⟨4, 4, 64⟩, ⟨7, 0, 32⟩, ⟨9, 0, 16⟩, ⟨10, 10, 32⟩, ⟨11, 1, 64⟩, ⟨12, 3, 64⟩]
  [⟨0, 9, 32⟩, ⟨1, 3, 64⟩, ⟨3, 1, 64⟩, ⟨9, 0, 32⟩]
  [⟨3, 3, 16⟩, ⟨5, 5, 16⟩, ⟨6, 6, 16⟩, ⟨9, 9, 16⟩, ⟨10, 10, 16⟩, ⟨12, 12, 16⟩]
  [⟨1, 2, 96⟩, ⟨2, 1, 96⟩]
  [⟨0, 4, 192⟩, ⟨4, 0, 192⟩]
  []
  []
  []
  [⟨0, 0, 48⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host8 : momentTables (maskOfNat 24588) = hostTables8 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host8
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host8 : targetCounts (maskOfNat 24588) = (16, 0, 192) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound8 : sosFromTables hostTables8 ≤ targetCoefficient (maskOfNat 24588) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host8]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables8, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host8 :
    sosCoefficient (maskOfNat 24588) ≤ targetCoefficient (maskOfNat 24588) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host8]
  exact hostBound8

end Erdos128.C4Certificate
