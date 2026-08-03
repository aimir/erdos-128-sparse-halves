import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host2

namespace Erdos128.C4Certificate

def fastHostTables2 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 288⟩, ⟨0, 1, 144⟩, ⟨1, 0, 144⟩, ⟨1, 1, 144⟩]
  s20 := denseArray 15 [⟨0, 0, 32⟩, ⟨0, 1, 64⟩, ⟨0, 3, 64⟩, ⟨0, 5, 32⟩, ⟨1, 0, 64⟩, ⟨1, 3, 64⟩, ⟨1, 10, 32⟩, ⟨3, 0, 64⟩, ⟨3, 1, 64⟩, ⟨3, 10, 32⟩, ⟨5, 0, 32⟩, ⟨10, 1, 32⟩, ⟨10, 3, 32⟩, ⟨10, 10, 16⟩]
  s21 := denseArray 10 [⟨0, 0, 64⟩, ⟨0, 6, 16⟩, ⟨6, 0, 16⟩]
  u40 := denseArray 16 [⟨1, 2, 16⟩, ⟨1, 4, 16⟩, ⟨1, 8, 16⟩, ⟨2, 1, 16⟩, ⟨2, 4, 16⟩, ⟨2, 8, 16⟩, ⟨4, 1, 16⟩, ⟨4, 2, 16⟩, ⟨4, 8, 16⟩, ⟨8, 1, 16⟩, ⟨8, 2, 16⟩, ⟨8, 4, 16⟩]
  u41 := denseArray 12 [⟨0, 0, 96⟩, ⟨0, 3, 96⟩, ⟨0, 6, 96⟩, ⟨3, 0, 96⟩, ⟨6, 0, 96⟩]
  u43 := denseArray 10 []
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨0, 0, 48⟩]
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host2 :
    fastMomentTables (maskOfNat 16388) =
      fastHostTables2 := by
  calc
    fastMomentTables (maskOfNat 16388) =
        host2Checkpoint6 :=
      fastMomentTables_eq_host2Checkpoint
    _ = fastHostTables2 := by rfl
def hostTables2 : MomentTables := mkMomentTables
  [⟨0, 0, 288⟩, ⟨0, 1, 144⟩, ⟨1, 0, 144⟩, ⟨1, 1, 144⟩]
  [⟨0, 0, 32⟩, ⟨0, 1, 64⟩, ⟨0, 3, 64⟩, ⟨0, 5, 32⟩, ⟨1, 0, 64⟩, ⟨1, 3, 64⟩, ⟨1, 10, 32⟩, ⟨3, 0, 64⟩, ⟨3, 1, 64⟩, ⟨3, 10, 32⟩, ⟨5, 0, 32⟩, ⟨10, 1, 32⟩, ⟨10, 3, 32⟩, ⟨10, 10, 16⟩]
  [⟨0, 0, 64⟩, ⟨0, 6, 16⟩, ⟨6, 0, 16⟩]
  [⟨1, 2, 16⟩, ⟨1, 4, 16⟩, ⟨1, 8, 16⟩, ⟨2, 1, 16⟩, ⟨2, 4, 16⟩, ⟨2, 8, 16⟩, ⟨4, 1, 16⟩, ⟨4, 2, 16⟩, ⟨4, 8, 16⟩, ⟨8, 1, 16⟩, ⟨8, 2, 16⟩, ⟨8, 4, 16⟩]
  [⟨0, 0, 96⟩, ⟨0, 3, 96⟩, ⟨0, 6, 96⟩, ⟨3, 0, 96⟩, ⟨6, 0, 96⟩]
  []
  []
  [⟨0, 0, 48⟩]
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host2 : momentTables (maskOfNat 16388) = hostTables2 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host2
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host2 : targetCounts (maskOfNat 16388) = (0, 0, 96) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound2 : sosFromTables hostTables2 ≤ targetCoefficient (maskOfNat 16388) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host2]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables2, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host2 :
    sosCoefficient (maskOfNat 16388) ≤ targetCoefficient (maskOfNat 16388) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host2]
  exact hostBound2

end Erdos128.C4Certificate
