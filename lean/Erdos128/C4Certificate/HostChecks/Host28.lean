import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host28

namespace Erdos128.C4Certificate

def fastHostTables28 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 1, 36⟩, ⟨1, 0, 36⟩, ⟨1, 1, 144⟩, ⟨1, 2, 180⟩, ⟨2, 1, 180⟩, ⟨2, 2, 72⟩]
  s20 := denseArray 15 [⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 3, 8⟩, ⟨2, 4, 4⟩, ⟨2, 7, 8⟩, ⟨2, 12, 4⟩, ⟨3, 2, 8⟩, ⟨3, 6, 8⟩, ⟨4, 2, 4⟩, ⟨4, 4, 16⟩, ⟨4, 6, 8⟩, ⟨4, 7, 4⟩, ⟨4, 8, 8⟩, ⟨4, 13, 8⟩, ⟨5, 11, 16⟩, ⟨5, 12, 16⟩, ⟨5, 13, 16⟩, ⟨5, 14, 16⟩, ⟨6, 3, 8⟩, ⟨6, 4, 8⟩, ⟨6, 11, 8⟩, ⟨6, 12, 8⟩, ⟨7, 1, 8⟩, ⟨7, 2, 8⟩, ⟨7, 4, 4⟩, ⟨7, 11, 4⟩, ⟨8, 1, 8⟩, ⟨8, 4, 8⟩, ⟨8, 11, 8⟩, ⟨8, 12, 8⟩, ⟨9, 10, 8⟩, ⟨9, 11, 4⟩, ⟨9, 12, 4⟩, ⟨10, 9, 8⟩, ⟨11, 5, 16⟩, ⟨11, 6, 8⟩, ⟨11, 7, 4⟩, ⟨11, 8, 8⟩, ⟨11, 9, 4⟩, ⟨11, 14, 8⟩, ⟨12, 2, 4⟩, ⟨12, 5, 16⟩, ⟨12, 6, 8⟩, ⟨12, 8, 8⟩, ⟨12, 9, 4⟩, ⟨12, 14, 8⟩, ⟨13, 4, 8⟩, ⟨13, 5, 16⟩, ⟨14, 5, 16⟩, ⟨14, 11, 8⟩, ⟨14, 12, 8⟩]
  s21 := denseArray 10 [⟨0, 1, 4⟩, ⟨0, 3, 4⟩, ⟨1, 0, 4⟩, ⟨1, 3, 16⟩, ⟨1, 4, 8⟩, ⟨1, 5, 12⟩, ⟨1, 8, 8⟩, ⟨2, 3, 12⟩, ⟨3, 0, 4⟩, ⟨3, 1, 16⟩, ⟨3, 2, 12⟩, ⟨3, 4, 8⟩, ⟨3, 7, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 7, 8⟩, ⟨4, 8, 8⟩, ⟨5, 1, 12⟩, ⟨6, 7, 8⟩, ⟨6, 8, 8⟩, ⟨6, 9, 16⟩, ⟨7, 3, 8⟩, ⟨7, 4, 8⟩, ⟨7, 6, 8⟩, ⟨7, 9, 8⟩, ⟨8, 1, 8⟩, ⟨8, 4, 8⟩, ⟨8, 6, 8⟩, ⟨8, 9, 8⟩, ⟨9, 6, 16⟩, ⟨9, 7, 8⟩, ⟨9, 8, 8⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨9, 10, 12⟩, ⟨9, 11, 12⟩, ⟨10, 9, 12⟩, ⟨11, 9, 12⟩]
  u43 := denseArray 10 [⟨4, 5, 24⟩, ⟨4, 6, 24⟩, ⟨4, 7, 24⟩, ⟨4, 8, 24⟩, ⟨5, 4, 24⟩, ⟨5, 9, 24⟩, ⟨6, 4, 24⟩, ⟨7, 4, 24⟩, ⟨7, 7, 24⟩, ⟨8, 4, 24⟩, ⟨8, 8, 24⟩, ⟨9, 5, 24⟩]
  u47 := denseArray 9 [⟨2, 7, 8⟩, ⟨3, 6, 8⟩, ⟨4, 5, 8⟩, ⟨5, 4, 8⟩, ⟨6, 3, 8⟩, ⟨7, 2, 8⟩]
  u412 := denseArray 9 [⟨1, 7, 6⟩, ⟨1, 8, 6⟩, ⟨2, 5, 6⟩, ⟨2, 8, 6⟩, ⟨3, 4, 6⟩, ⟨3, 6, 6⟩, ⟨4, 3, 6⟩, ⟨4, 7, 6⟩, ⟨5, 2, 6⟩, ⟨5, 6, 6⟩, ⟨6, 3, 6⟩, ⟨6, 5, 6⟩, ⟨7, 1, 6⟩, ⟨7, 4, 6⟩, ⟨8, 1, 6⟩, ⟨8, 2, 6⟩]
  u413 := denseArray 8 [⟨1, 5, 24⟩, ⟨2, 3, 24⟩, ⟨3, 2, 24⟩, ⟨3, 6, 24⟩, ⟨4, 5, 24⟩, ⟨5, 1, 24⟩, ⟨5, 4, 24⟩, ⟨6, 3, 24⟩]
  u430 := denseArray 7 [⟨0, 1, 6⟩, ⟨0, 2, 6⟩, ⟨0, 4, 6⟩, ⟨0, 5, 6⟩, ⟨1, 0, 6⟩, ⟨2, 0, 6⟩, ⟨4, 0, 6⟩, ⟨5, 0, 6⟩]

theorem fastMomentTables_host28 :
    fastMomentTables (maskOfNat 1752) =
      fastHostTables28 := by
  calc
    fastMomentTables (maskOfNat 1752) =
        host28Checkpoint6 :=
      fastMomentTables_eq_host28Checkpoint
    _ = fastHostTables28 := by rfl
def hostTables28 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 1, 36⟩, ⟨1, 0, 36⟩, ⟨1, 1, 144⟩, ⟨1, 2, 180⟩, ⟨2, 1, 180⟩, ⟨2, 2, 72⟩]
  [⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 3, 8⟩, ⟨2, 4, 4⟩, ⟨2, 7, 8⟩, ⟨2, 12, 4⟩, ⟨3, 2, 8⟩, ⟨3, 6, 8⟩, ⟨4, 2, 4⟩, ⟨4, 4, 16⟩, ⟨4, 6, 8⟩, ⟨4, 7, 4⟩, ⟨4, 8, 8⟩, ⟨4, 13, 8⟩, ⟨5, 11, 16⟩, ⟨5, 12, 16⟩, ⟨5, 13, 16⟩, ⟨5, 14, 16⟩, ⟨6, 3, 8⟩, ⟨6, 4, 8⟩, ⟨6, 11, 8⟩, ⟨6, 12, 8⟩, ⟨7, 1, 8⟩, ⟨7, 2, 8⟩, ⟨7, 4, 4⟩, ⟨7, 11, 4⟩, ⟨8, 1, 8⟩, ⟨8, 4, 8⟩, ⟨8, 11, 8⟩, ⟨8, 12, 8⟩, ⟨9, 10, 8⟩, ⟨9, 11, 4⟩, ⟨9, 12, 4⟩, ⟨10, 9, 8⟩, ⟨11, 5, 16⟩, ⟨11, 6, 8⟩, ⟨11, 7, 4⟩, ⟨11, 8, 8⟩, ⟨11, 9, 4⟩, ⟨11, 14, 8⟩, ⟨12, 2, 4⟩, ⟨12, 5, 16⟩, ⟨12, 6, 8⟩, ⟨12, 8, 8⟩, ⟨12, 9, 4⟩, ⟨12, 14, 8⟩, ⟨13, 4, 8⟩, ⟨13, 5, 16⟩, ⟨14, 5, 16⟩, ⟨14, 11, 8⟩, ⟨14, 12, 8⟩]
  [⟨0, 1, 4⟩, ⟨0, 3, 4⟩, ⟨1, 0, 4⟩, ⟨1, 3, 16⟩, ⟨1, 4, 8⟩, ⟨1, 5, 12⟩, ⟨1, 8, 8⟩, ⟨2, 3, 12⟩, ⟨3, 0, 4⟩, ⟨3, 1, 16⟩, ⟨3, 2, 12⟩, ⟨3, 4, 8⟩, ⟨3, 7, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 7, 8⟩, ⟨4, 8, 8⟩, ⟨5, 1, 12⟩, ⟨6, 7, 8⟩, ⟨6, 8, 8⟩, ⟨6, 9, 16⟩, ⟨7, 3, 8⟩, ⟨7, 4, 8⟩, ⟨7, 6, 8⟩, ⟨7, 9, 8⟩, ⟨8, 1, 8⟩, ⟨8, 4, 8⟩, ⟨8, 6, 8⟩, ⟨8, 9, 8⟩, ⟨9, 6, 16⟩, ⟨9, 7, 8⟩, ⟨9, 8, 8⟩]
  []
  [⟨9, 10, 12⟩, ⟨9, 11, 12⟩, ⟨10, 9, 12⟩, ⟨11, 9, 12⟩]
  [⟨4, 5, 24⟩, ⟨4, 6, 24⟩, ⟨4, 7, 24⟩, ⟨4, 8, 24⟩, ⟨5, 4, 24⟩, ⟨5, 9, 24⟩, ⟨6, 4, 24⟩, ⟨7, 4, 24⟩, ⟨7, 7, 24⟩, ⟨8, 4, 24⟩, ⟨8, 8, 24⟩, ⟨9, 5, 24⟩]
  [⟨2, 7, 8⟩, ⟨3, 6, 8⟩, ⟨4, 5, 8⟩, ⟨5, 4, 8⟩, ⟨6, 3, 8⟩, ⟨7, 2, 8⟩]
  [⟨1, 7, 6⟩, ⟨1, 8, 6⟩, ⟨2, 5, 6⟩, ⟨2, 8, 6⟩, ⟨3, 4, 6⟩, ⟨3, 6, 6⟩, ⟨4, 3, 6⟩, ⟨4, 7, 6⟩, ⟨5, 2, 6⟩, ⟨5, 6, 6⟩, ⟨6, 3, 6⟩, ⟨6, 5, 6⟩, ⟨7, 1, 6⟩, ⟨7, 4, 6⟩, ⟨8, 1, 6⟩, ⟨8, 2, 6⟩]
  [⟨1, 5, 24⟩, ⟨2, 3, 24⟩, ⟨3, 2, 24⟩, ⟨3, 6, 24⟩, ⟨4, 5, 24⟩, ⟨5, 1, 24⟩, ⟨5, 4, 24⟩, ⟨6, 3, 24⟩]
  [⟨0, 1, 6⟩, ⟨0, 2, 6⟩, ⟨0, 4, 6⟩, ⟨0, 5, 6⟩, ⟨1, 0, 6⟩, ⟨2, 0, 6⟩, ⟨4, 0, 6⟩, ⟨5, 0, 6⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host28 : momentTables (maskOfNat 1752) = hostTables28 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host28
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host28 : targetCounts (maskOfNat 1752) = (16, 96, 288) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound28 : sosFromTables hostTables28 ≤ targetCoefficient (maskOfNat 1752) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host28]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables28, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host28 :
    sosCoefficient (maskOfNat 1752) ≤ targetCoefficient (maskOfNat 1752) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host28]
  exact hostBound28

end Erdos128.C4Certificate
