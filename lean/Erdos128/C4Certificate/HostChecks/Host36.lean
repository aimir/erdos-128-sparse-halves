import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host36

namespace Erdos128.C4Certificate

def fastHostTables36 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨1, 2, 144⟩, ⟨2, 1, 144⟩, ⟨2, 2, 360⟩]
  s20 := denseArray 15 [⟨2, 7, 8⟩, ⟨4, 9, 16⟩, ⟨6, 13, 32⟩, ⟨7, 2, 8⟩, ⟨8, 13, 32⟩, ⟨9, 4, 16⟩, ⟨9, 11, 16⟩, ⟨9, 12, 16⟩, ⟨9, 13, 32⟩, ⟨11, 9, 16⟩, ⟨12, 9, 16⟩, ⟨13, 6, 32⟩, ⟨13, 8, 32⟩, ⟨13, 9, 32⟩, ⟨14, 14, 32⟩]
  s21 := denseArray 10 [⟨1, 5, 16⟩, ⟨2, 3, 16⟩, ⟨2, 5, 32⟩, ⟨3, 2, 16⟩, ⟨4, 9, 32⟩, ⟨5, 1, 16⟩, ⟨5, 2, 32⟩, ⟨7, 9, 32⟩, ⟨8, 9, 32⟩, ⟨9, 4, 32⟩, ⟨9, 7, 32⟩, ⟨9, 8, 32⟩, ⟨9, 9, 64⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 []
  u43 := denseArray 10 [⟨9, 9, 96⟩]
  u47 := denseArray 9 [⟨4, 8, 32⟩, ⟨6, 8, 32⟩, ⟨7, 8, 32⟩, ⟨8, 4, 32⟩, ⟨8, 6, 32⟩, ⟨8, 7, 32⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨4, 6, 96⟩, ⟨6, 4, 96⟩]
  u430 := denseArray 7 [⟨1, 6, 24⟩, ⟨2, 6, 24⟩, ⟨3, 4, 24⟩, ⟨3, 5, 24⟩, ⟨3, 6, 24⟩, ⟨4, 3, 24⟩, ⟨5, 3, 24⟩, ⟨6, 1, 24⟩, ⟨6, 2, 24⟩, ⟨6, 3, 24⟩]

theorem fastMomentTables_host36 :
    fastMomentTables (maskOfNat 23217) =
      fastHostTables36 := by
  calc
    fastMomentTables (maskOfNat 23217) =
        host36Checkpoint6 :=
      fastMomentTables_eq_host36Checkpoint
    _ = fastHostTables36 := by rfl
def hostTables36 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨1, 2, 144⟩, ⟨2, 1, 144⟩, ⟨2, 2, 360⟩]
  [⟨2, 7, 8⟩, ⟨4, 9, 16⟩, ⟨6, 13, 32⟩, ⟨7, 2, 8⟩, ⟨8, 13, 32⟩, ⟨9, 4, 16⟩, ⟨9, 11, 16⟩, ⟨9, 12, 16⟩, ⟨9, 13, 32⟩, ⟨11, 9, 16⟩, ⟨12, 9, 16⟩, ⟨13, 6, 32⟩, ⟨13, 8, 32⟩, ⟨13, 9, 32⟩, ⟨14, 14, 32⟩]
  [⟨1, 5, 16⟩, ⟨2, 3, 16⟩, ⟨2, 5, 32⟩, ⟨3, 2, 16⟩, ⟨4, 9, 32⟩, ⟨5, 1, 16⟩, ⟨5, 2, 32⟩, ⟨7, 9, 32⟩, ⟨8, 9, 32⟩, ⟨9, 4, 32⟩, ⟨9, 7, 32⟩, ⟨9, 8, 32⟩, ⟨9, 9, 64⟩]
  []
  []
  [⟨9, 9, 96⟩]
  [⟨4, 8, 32⟩, ⟨6, 8, 32⟩, ⟨7, 8, 32⟩, ⟨8, 4, 32⟩, ⟨8, 6, 32⟩, ⟨8, 7, 32⟩]
  []
  [⟨4, 6, 96⟩, ⟨6, 4, 96⟩]
  [⟨1, 6, 24⟩, ⟨2, 6, 24⟩, ⟨3, 4, 24⟩, ⟨3, 5, 24⟩, ⟨3, 6, 24⟩, ⟨4, 3, 24⟩, ⟨5, 3, 24⟩, ⟨6, 1, 24⟩, ⟨6, 2, 24⟩, ⟨6, 3, 24⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host36 : momentTables (maskOfNat 23217) = hostTables36 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host36
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host36 : targetCounts (maskOfNat 23217) = (80, 192, 384) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound36 : sosFromTables hostTables36 ≤ targetCoefficient (maskOfNat 23217) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host36]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables36, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host36 :
    sosCoefficient (maskOfNat 23217) ≤ targetCoefficient (maskOfNat 23217) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host36]
  exact hostBound36

end Erdos128.C4Certificate
