import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host20

namespace Erdos128.C4Certificate

def fastHostTables20 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 1, 72⟩, ⟨0, 2, 36⟩, ⟨1, 0, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 144⟩, ⟨2, 0, 36⟩, ⟨2, 1, 144⟩]
  s20 := denseArray 15 [⟨1, 3, 16⟩, ⟨1, 4, 8⟩, ⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨1, 12, 16⟩, ⟨1, 13, 8⟩, ⟨1, 14, 8⟩, ⟨2, 3, 8⟩, ⟨2, 4, 8⟩, ⟨3, 1, 16⟩, ⟨3, 2, 8⟩, ⟨3, 4, 8⟩, ⟨3, 6, 8⟩, ⟨3, 8, 8⟩, ⟨3, 11, 16⟩, ⟨3, 13, 8⟩, ⟨3, 14, 8⟩, ⟨4, 1, 8⟩, ⟨4, 2, 8⟩, ⟨4, 3, 8⟩, ⟨4, 7, 8⟩, ⟨5, 10, 8⟩, ⟨5, 11, 8⟩, ⟨5, 12, 8⟩, ⟨5, 13, 8⟩, ⟨6, 1, 8⟩, ⟨6, 3, 8⟩, ⟨6, 10, 8⟩, ⟨6, 11, 8⟩, ⟨7, 1, 8⟩, ⟨7, 4, 8⟩, ⟨8, 1, 8⟩, ⟨8, 3, 8⟩, ⟨8, 10, 8⟩, ⟨8, 12, 8⟩, ⟨10, 5, 8⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨10, 14, 16⟩, ⟨11, 3, 16⟩, ⟨11, 5, 8⟩, ⟨11, 6, 8⟩, ⟨12, 1, 16⟩, ⟨12, 5, 8⟩, ⟨12, 8, 8⟩, ⟨13, 1, 8⟩, ⟨13, 3, 8⟩, ⟨13, 5, 8⟩, ⟨14, 1, 8⟩, ⟨14, 3, 8⟩, ⟨14, 10, 16⟩]
  s21 := denseArray 10 [⟨0, 1, 8⟩, ⟨0, 2, 4⟩, ⟨0, 3, 8⟩, ⟨0, 5, 4⟩, ⟨0, 7, 8⟩, ⟨0, 8, 8⟩, ⟨1, 0, 8⟩, ⟨1, 1, 8⟩, ⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨2, 0, 4⟩, ⟨2, 3, 8⟩, ⟨3, 0, 8⟩, ⟨3, 2, 8⟩, ⟨3, 3, 8⟩, ⟨3, 4, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 7, 8⟩, ⟨4, 8, 8⟩, ⟨5, 0, 4⟩, ⟨5, 1, 8⟩, ⟨6, 7, 8⟩, ⟨6, 8, 8⟩, ⟨7, 0, 8⟩, ⟨7, 4, 8⟩, ⟨7, 6, 8⟩, ⟨7, 7, 8⟩, ⟨8, 0, 8⟩, ⟨8, 4, 8⟩, ⟨8, 6, 8⟩, ⟨8, 8, 8⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨3, 7, 12⟩, ⟨3, 8, 12⟩, ⟨3, 10, 12⟩, ⟨3, 11, 12⟩, ⟨4, 6, 12⟩, ⟨4, 7, 12⟩, ⟨5, 6, 12⟩, ⟨5, 8, 12⟩, ⟨6, 4, 12⟩, ⟨6, 5, 12⟩, ⟨6, 10, 12⟩, ⟨6, 11, 12⟩, ⟨7, 3, 12⟩, ⟨7, 4, 12⟩, ⟨8, 3, 12⟩, ⟨8, 5, 12⟩, ⟨10, 3, 12⟩, ⟨10, 6, 12⟩, ⟨11, 3, 12⟩, ⟨11, 6, 12⟩]
  u43 := denseArray 10 [⟨2, 6, 24⟩, ⟨2, 7, 24⟩, ⟨3, 6, 24⟩, ⟨3, 8, 24⟩, ⟨6, 2, 24⟩, ⟨6, 3, 24⟩, ⟨7, 2, 24⟩, ⟨8, 3, 24⟩]
  u47 := denseArray 9 [⟨2, 3, 8⟩, ⟨2, 5, 8⟩, ⟨3, 2, 8⟩, ⟨3, 5, 8⟩, ⟨5, 2, 8⟩, ⟨5, 3, 8⟩]
  u412 := denseArray 9 [⟨0, 3, 6⟩, ⟨0, 5, 6⟩, ⟨0, 7, 6⟩, ⟨0, 8, 6⟩, ⟨3, 0, 6⟩, ⟨5, 0, 6⟩, ⟨7, 0, 6⟩, ⟨8, 0, 6⟩]
  u413 := denseArray 8 [⟨0, 1, 24⟩, ⟨0, 2, 24⟩, ⟨1, 0, 24⟩, ⟨1, 5, 24⟩, ⟨2, 0, 24⟩, ⟨2, 3, 24⟩, ⟨3, 2, 24⟩, ⟨5, 1, 24⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host20 :
    fastMomentTables (maskOfNat 9313) =
      fastHostTables20 := by
  calc
    fastMomentTables (maskOfNat 9313) =
        host20Checkpoint6 :=
      fastMomentTables_eq_host20Checkpoint
    _ = fastHostTables20 := by rfl
def hostTables20 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 1, 72⟩, ⟨0, 2, 36⟩, ⟨1, 0, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 144⟩, ⟨2, 0, 36⟩, ⟨2, 1, 144⟩]
  [⟨1, 3, 16⟩, ⟨1, 4, 8⟩, ⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨1, 12, 16⟩, ⟨1, 13, 8⟩, ⟨1, 14, 8⟩, ⟨2, 3, 8⟩, ⟨2, 4, 8⟩, ⟨3, 1, 16⟩, ⟨3, 2, 8⟩, ⟨3, 4, 8⟩, ⟨3, 6, 8⟩, ⟨3, 8, 8⟩, ⟨3, 11, 16⟩, ⟨3, 13, 8⟩, ⟨3, 14, 8⟩, ⟨4, 1, 8⟩, ⟨4, 2, 8⟩, ⟨4, 3, 8⟩, ⟨4, 7, 8⟩, ⟨5, 10, 8⟩, ⟨5, 11, 8⟩, ⟨5, 12, 8⟩, ⟨5, 13, 8⟩, ⟨6, 1, 8⟩, ⟨6, 3, 8⟩, ⟨6, 10, 8⟩, ⟨6, 11, 8⟩, ⟨7, 1, 8⟩, ⟨7, 4, 8⟩, ⟨8, 1, 8⟩, ⟨8, 3, 8⟩, ⟨8, 10, 8⟩, ⟨8, 12, 8⟩, ⟨10, 5, 8⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨10, 14, 16⟩, ⟨11, 3, 16⟩, ⟨11, 5, 8⟩, ⟨11, 6, 8⟩, ⟨12, 1, 16⟩, ⟨12, 5, 8⟩, ⟨12, 8, 8⟩, ⟨13, 1, 8⟩, ⟨13, 3, 8⟩, ⟨13, 5, 8⟩, ⟨14, 1, 8⟩, ⟨14, 3, 8⟩, ⟨14, 10, 16⟩]
  [⟨0, 1, 8⟩, ⟨0, 2, 4⟩, ⟨0, 3, 8⟩, ⟨0, 5, 4⟩, ⟨0, 7, 8⟩, ⟨0, 8, 8⟩, ⟨1, 0, 8⟩, ⟨1, 1, 8⟩, ⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨2, 0, 4⟩, ⟨2, 3, 8⟩, ⟨3, 0, 8⟩, ⟨3, 2, 8⟩, ⟨3, 3, 8⟩, ⟨3, 4, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 7, 8⟩, ⟨4, 8, 8⟩, ⟨5, 0, 4⟩, ⟨5, 1, 8⟩, ⟨6, 7, 8⟩, ⟨6, 8, 8⟩, ⟨7, 0, 8⟩, ⟨7, 4, 8⟩, ⟨7, 6, 8⟩, ⟨7, 7, 8⟩, ⟨8, 0, 8⟩, ⟨8, 4, 8⟩, ⟨8, 6, 8⟩, ⟨8, 8, 8⟩]
  []
  [⟨3, 7, 12⟩, ⟨3, 8, 12⟩, ⟨3, 10, 12⟩, ⟨3, 11, 12⟩, ⟨4, 6, 12⟩, ⟨4, 7, 12⟩, ⟨5, 6, 12⟩, ⟨5, 8, 12⟩, ⟨6, 4, 12⟩, ⟨6, 5, 12⟩, ⟨6, 10, 12⟩, ⟨6, 11, 12⟩, ⟨7, 3, 12⟩, ⟨7, 4, 12⟩, ⟨8, 3, 12⟩, ⟨8, 5, 12⟩, ⟨10, 3, 12⟩, ⟨10, 6, 12⟩, ⟨11, 3, 12⟩, ⟨11, 6, 12⟩]
  [⟨2, 6, 24⟩, ⟨2, 7, 24⟩, ⟨3, 6, 24⟩, ⟨3, 8, 24⟩, ⟨6, 2, 24⟩, ⟨6, 3, 24⟩, ⟨7, 2, 24⟩, ⟨8, 3, 24⟩]
  [⟨2, 3, 8⟩, ⟨2, 5, 8⟩, ⟨3, 2, 8⟩, ⟨3, 5, 8⟩, ⟨5, 2, 8⟩, ⟨5, 3, 8⟩]
  [⟨0, 3, 6⟩, ⟨0, 5, 6⟩, ⟨0, 7, 6⟩, ⟨0, 8, 6⟩, ⟨3, 0, 6⟩, ⟨5, 0, 6⟩, ⟨7, 0, 6⟩, ⟨8, 0, 6⟩]
  [⟨0, 1, 24⟩, ⟨0, 2, 24⟩, ⟨1, 0, 24⟩, ⟨1, 5, 24⟩, ⟨2, 0, 24⟩, ⟨2, 3, 24⟩, ⟨3, 2, 24⟩, ⟨5, 1, 24⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host20 : momentTables (maskOfNat 9313) = hostTables20 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host20
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host20 : targetCounts (maskOfNat 9313) = (0, 48, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound20 : sosFromTables hostTables20 ≤ targetCoefficient (maskOfNat 9313) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host20]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables20, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host20 :
    sosCoefficient (maskOfNat 9313) ≤ targetCoefficient (maskOfNat 9313) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host20]
  exact hostBound20

end Erdos128.C4Certificate
