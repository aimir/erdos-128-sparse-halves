import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host18

namespace Erdos128.C4Certificate

def fastHostTables18 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 108⟩, ⟨0, 2, 144⟩, ⟨1, 0, 108⟩, ⟨1, 2, 108⟩, ⟨2, 0, 144⟩, ⟨2, 1, 108⟩]
  s20 := denseArray 15 [⟨0, 4, 24⟩, ⟨0, 6, 12⟩, ⟨0, 8, 12⟩, ⟨0, 13, 24⟩, ⟨0, 14, 24⟩, ⟨1, 12, 24⟩, ⟨1, 13, 24⟩, ⟨2, 6, 12⟩, ⟨3, 11, 24⟩, ⟨3, 13, 24⟩, ⟨4, 0, 24⟩, ⟨6, 0, 12⟩, ⟨6, 2, 12⟩, ⟨7, 8, 12⟩, ⟨8, 0, 12⟩, ⟨8, 7, 12⟩, ⟨10, 13, 24⟩, ⟨11, 3, 24⟩, ⟨12, 1, 24⟩, ⟨13, 0, 24⟩, ⟨13, 1, 24⟩, ⟨13, 3, 24⟩, ⟨13, 10, 24⟩, ⟨14, 0, 24⟩]
  s21 := denseArray 10 [⟨0, 7, 12⟩, ⟨0, 8, 12⟩, ⟨1, 2, 24⟩, ⟨2, 1, 24⟩, ⟨2, 4, 12⟩, ⟨2, 7, 12⟩, ⟨3, 5, 24⟩, ⟨4, 2, 12⟩, ⟨4, 5, 12⟩, ⟨5, 3, 24⟩, ⟨5, 4, 12⟩, ⟨5, 8, 12⟩, ⟨7, 0, 12⟩, ⟨7, 2, 12⟩, ⟨8, 0, 12⟩, ⟨8, 5, 12⟩]
  u40 := denseArray 16 [⟨1, 14, 6⟩, ⟨1, 15, 6⟩, ⟨2, 13, 6⟩, ⟨2, 15, 6⟩, ⟨4, 11, 6⟩, ⟨4, 15, 6⟩, ⟨7, 8, 6⟩, ⟨8, 7, 6⟩, ⟨8, 15, 6⟩, ⟨11, 4, 6⟩, ⟨13, 2, 6⟩, ⟨14, 1, 6⟩, ⟨15, 1, 6⟩, ⟨15, 2, 6⟩, ⟨15, 4, 6⟩, ⟨15, 8, 6⟩]
  u41 := denseArray 12 [⟨0, 10, 36⟩, ⟨0, 11, 36⟩, ⟨10, 0, 36⟩, ⟨11, 0, 36⟩]
  u43 := denseArray 10 [⟨1, 6, 72⟩, ⟨6, 1, 72⟩]
  u47 := denseArray 9 [⟨0, 1, 24⟩, ⟨1, 0, 24⟩, ⟨1, 2, 24⟩, ⟨1, 3, 24⟩, ⟨1, 5, 24⟩, ⟨2, 1, 24⟩, ⟨3, 1, 24⟩, ⟨5, 1, 24⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨1, 1, 72⟩, ⟨2, 2, 72⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host18 :
    fastMomentTables (maskOfNat 929) =
      fastHostTables18 := by
  calc
    fastMomentTables (maskOfNat 929) =
        host18Checkpoint6 :=
      fastMomentTables_eq_host18Checkpoint
    _ = fastHostTables18 := by rfl
def hostTables18 : MomentTables := mkMomentTables
  [⟨0, 1, 108⟩, ⟨0, 2, 144⟩, ⟨1, 0, 108⟩, ⟨1, 2, 108⟩, ⟨2, 0, 144⟩, ⟨2, 1, 108⟩]
  [⟨0, 4, 24⟩, ⟨0, 6, 12⟩, ⟨0, 8, 12⟩, ⟨0, 13, 24⟩, ⟨0, 14, 24⟩, ⟨1, 12, 24⟩, ⟨1, 13, 24⟩, ⟨2, 6, 12⟩, ⟨3, 11, 24⟩, ⟨3, 13, 24⟩, ⟨4, 0, 24⟩, ⟨6, 0, 12⟩, ⟨6, 2, 12⟩, ⟨7, 8, 12⟩, ⟨8, 0, 12⟩, ⟨8, 7, 12⟩, ⟨10, 13, 24⟩, ⟨11, 3, 24⟩, ⟨12, 1, 24⟩, ⟨13, 0, 24⟩, ⟨13, 1, 24⟩, ⟨13, 3, 24⟩, ⟨13, 10, 24⟩, ⟨14, 0, 24⟩]
  [⟨0, 7, 12⟩, ⟨0, 8, 12⟩, ⟨1, 2, 24⟩, ⟨2, 1, 24⟩, ⟨2, 4, 12⟩, ⟨2, 7, 12⟩, ⟨3, 5, 24⟩, ⟨4, 2, 12⟩, ⟨4, 5, 12⟩, ⟨5, 3, 24⟩, ⟨5, 4, 12⟩, ⟨5, 8, 12⟩, ⟨7, 0, 12⟩, ⟨7, 2, 12⟩, ⟨8, 0, 12⟩, ⟨8, 5, 12⟩]
  [⟨1, 14, 6⟩, ⟨1, 15, 6⟩, ⟨2, 13, 6⟩, ⟨2, 15, 6⟩, ⟨4, 11, 6⟩, ⟨4, 15, 6⟩, ⟨7, 8, 6⟩, ⟨8, 7, 6⟩, ⟨8, 15, 6⟩, ⟨11, 4, 6⟩, ⟨13, 2, 6⟩, ⟨14, 1, 6⟩, ⟨15, 1, 6⟩, ⟨15, 2, 6⟩, ⟨15, 4, 6⟩, ⟨15, 8, 6⟩]
  [⟨0, 10, 36⟩, ⟨0, 11, 36⟩, ⟨10, 0, 36⟩, ⟨11, 0, 36⟩]
  [⟨1, 6, 72⟩, ⟨6, 1, 72⟩]
  [⟨0, 1, 24⟩, ⟨1, 0, 24⟩, ⟨1, 2, 24⟩, ⟨1, 3, 24⟩, ⟨1, 5, 24⟩, ⟨2, 1, 24⟩, ⟨3, 1, 24⟩, ⟨5, 1, 24⟩]
  []
  [⟨1, 1, 72⟩, ⟨2, 2, 72⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host18 : momentTables (maskOfNat 929) = hostTables18 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host18
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host18 : targetCounts (maskOfNat 929) = (0, 0, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound18 : sosFromTables hostTables18 ≤ targetCoefficient (maskOfNat 929) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host18]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables18, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host18 :
    sosCoefficient (maskOfNat 929) ≤ targetCoefficient (maskOfNat 929) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host18]
  exact hostBound18

end Erdos128.C4Certificate
