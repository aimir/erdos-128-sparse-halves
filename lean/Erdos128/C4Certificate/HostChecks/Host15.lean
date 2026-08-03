import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host15

namespace Erdos128.C4Certificate

def fastHostTables15 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 1, 36⟩, ⟨0, 2, 108⟩, ⟨1, 0, 36⟩, ⟨1, 1, 144⟩, ⟨1, 2, 108⟩, ⟨2, 0, 108⟩, ⟨2, 1, 108⟩]
  s20 := denseArray 15 [⟨0, 1, 4⟩, ⟨0, 2, 8⟩, ⟨0, 3, 4⟩, ⟨0, 6, 8⟩, ⟨0, 7, 8⟩, ⟨0, 8, 8⟩, ⟨0, 9, 8⟩, ⟨1, 0, 4⟩, ⟨1, 2, 4⟩, ⟨1, 7, 4⟩, ⟨1, 9, 4⟩, ⟨1, 11, 16⟩, ⟨1, 13, 8⟩, ⟨1, 14, 8⟩, ⟨2, 0, 8⟩, ⟨2, 1, 4⟩, ⟨2, 3, 4⟩, ⟨2, 10, 4⟩, ⟨2, 11, 8⟩, ⟨3, 0, 4⟩, ⟨3, 2, 4⟩, ⟨3, 7, 4⟩, ⟨3, 9, 4⟩, ⟨3, 12, 16⟩, ⟨3, 13, 8⟩, ⟨3, 14, 8⟩, ⟨4, 4, 16⟩, ⟨4, 6, 8⟩, ⟨4, 8, 8⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨4, 13, 8⟩, ⟨6, 0, 8⟩, ⟨6, 4, 8⟩, ⟨7, 0, 8⟩, ⟨7, 1, 4⟩, ⟨7, 3, 4⟩, ⟨7, 10, 4⟩, ⟨7, 12, 8⟩, ⟨8, 0, 8⟩, ⟨8, 4, 8⟩, ⟨9, 0, 8⟩, ⟨9, 1, 4⟩, ⟨9, 3, 4⟩, ⟨10, 2, 4⟩, ⟨10, 7, 4⟩, ⟨10, 11, 8⟩, ⟨10, 12, 8⟩, ⟨11, 1, 16⟩, ⟨11, 2, 8⟩, ⟨11, 4, 8⟩, ⟨11, 10, 8⟩, ⟨11, 11, 16⟩, ⟨12, 3, 16⟩, ⟨12, 4, 8⟩, ⟨12, 7, 8⟩, ⟨12, 10, 8⟩, ⟨12, 12, 16⟩, ⟨13, 1, 8⟩, ⟨13, 3, 8⟩, ⟨13, 4, 8⟩, ⟨14, 1, 8⟩, ⟨14, 3, 8⟩]
  s21 := denseArray 10 [⟨0, 2, 4⟩, ⟨0, 5, 4⟩, ⟨0, 9, 16⟩, ⟨1, 3, 16⟩, ⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨1, 9, 8⟩, ⟨2, 0, 4⟩, ⟨2, 3, 8⟩, ⟨3, 1, 16⟩, ⟨3, 2, 8⟩, ⟨3, 4, 8⟩, ⟨3, 7, 8⟩, ⟨3, 8, 8⟩, ⟨3, 9, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨5, 0, 4⟩, ⟨5, 1, 8⟩, ⟨7, 1, 8⟩, ⟨7, 3, 8⟩, ⟨8, 1, 8⟩, ⟨8, 3, 8⟩, ⟨9, 0, 16⟩, ⟨9, 1, 8⟩, ⟨9, 3, 8⟩]
  u40 := denseArray 16 [⟨3, 7, 2⟩, ⟨3, 11, 2⟩, ⟨5, 7, 2⟩, ⟨5, 13, 2⟩, ⟨6, 7, 2⟩, ⟨6, 14, 2⟩, ⟨7, 3, 2⟩, ⟨7, 5, 2⟩, ⟨7, 6, 2⟩, ⟨9, 11, 2⟩, ⟨9, 13, 2⟩, ⟨10, 11, 2⟩, ⟨10, 14, 2⟩, ⟨11, 3, 2⟩, ⟨11, 9, 2⟩, ⟨11, 10, 2⟩, ⟨12, 13, 2⟩, ⟨12, 14, 2⟩, ⟨13, 5, 2⟩, ⟨13, 9, 2⟩, ⟨13, 12, 2⟩, ⟨14, 6, 2⟩, ⟨14, 10, 2⟩, ⟨14, 12, 2⟩]
  u41 := denseArray 12 [⟨1, 5, 12⟩, ⟨1, 8, 12⟩, ⟨2, 4, 12⟩, ⟨2, 7, 12⟩, ⟨4, 2, 12⟩, ⟨4, 4, 12⟩, ⟨5, 1, 12⟩, ⟨5, 5, 12⟩, ⟨7, 2, 12⟩, ⟨7, 7, 12⟩, ⟨8, 1, 12⟩, ⟨8, 8, 12⟩]
  u43 := denseArray 10 [⟨0, 4, 24⟩, ⟨0, 9, 24⟩, ⟨1, 2, 24⟩, ⟨1, 3, 24⟩, ⟨1, 4, 24⟩, ⟨2, 1, 24⟩, ⟨2, 4, 24⟩, ⟨3, 1, 24⟩, ⟨3, 4, 24⟩, ⟨4, 0, 24⟩, ⟨4, 1, 24⟩, ⟨4, 2, 24⟩, ⟨4, 3, 24⟩, ⟨9, 0, 24⟩]
  u47 := denseArray 9 [⟨0, 4, 8⟩, ⟨0, 6, 8⟩, ⟨0, 7, 8⟩, ⟨4, 0, 8⟩, ⟨6, 0, 8⟩, ⟨7, 0, 8⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨0, 4, 24⟩, ⟨0, 6, 24⟩, ⟨4, 0, 24⟩, ⟨6, 0, 24⟩]
  u430 := denseArray 7 [⟨0, 1, 6⟩, ⟨0, 2, 6⟩, ⟨0, 4, 6⟩, ⟨0, 5, 6⟩, ⟨1, 0, 6⟩, ⟨2, 0, 6⟩, ⟨4, 0, 6⟩, ⟨5, 0, 6⟩]

theorem fastMomentTables_host15 :
    fastMomentTables (maskOfNat 4776) =
      fastHostTables15 := by
  calc
    fastMomentTables (maskOfNat 4776) =
        host15Checkpoint6 :=
      fastMomentTables_eq_host15Checkpoint
    _ = fastHostTables15 := by rfl
def hostTables15 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 1, 36⟩, ⟨0, 2, 108⟩, ⟨1, 0, 36⟩, ⟨1, 1, 144⟩, ⟨1, 2, 108⟩, ⟨2, 0, 108⟩, ⟨2, 1, 108⟩]
  [⟨0, 1, 4⟩, ⟨0, 2, 8⟩, ⟨0, 3, 4⟩, ⟨0, 6, 8⟩, ⟨0, 7, 8⟩, ⟨0, 8, 8⟩, ⟨0, 9, 8⟩, ⟨1, 0, 4⟩, ⟨1, 2, 4⟩, ⟨1, 7, 4⟩, ⟨1, 9, 4⟩, ⟨1, 11, 16⟩, ⟨1, 13, 8⟩, ⟨1, 14, 8⟩, ⟨2, 0, 8⟩, ⟨2, 1, 4⟩, ⟨2, 3, 4⟩, ⟨2, 10, 4⟩, ⟨2, 11, 8⟩, ⟨3, 0, 4⟩, ⟨3, 2, 4⟩, ⟨3, 7, 4⟩, ⟨3, 9, 4⟩, ⟨3, 12, 16⟩, ⟨3, 13, 8⟩, ⟨3, 14, 8⟩, ⟨4, 4, 16⟩, ⟨4, 6, 8⟩, ⟨4, 8, 8⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨4, 13, 8⟩, ⟨6, 0, 8⟩, ⟨6, 4, 8⟩, ⟨7, 0, 8⟩, ⟨7, 1, 4⟩, ⟨7, 3, 4⟩, ⟨7, 10, 4⟩, ⟨7, 12, 8⟩, ⟨8, 0, 8⟩, ⟨8, 4, 8⟩, ⟨9, 0, 8⟩, ⟨9, 1, 4⟩, ⟨9, 3, 4⟩, ⟨10, 2, 4⟩, ⟨10, 7, 4⟩, ⟨10, 11, 8⟩, ⟨10, 12, 8⟩, ⟨11, 1, 16⟩, ⟨11, 2, 8⟩, ⟨11, 4, 8⟩, ⟨11, 10, 8⟩, ⟨11, 11, 16⟩, ⟨12, 3, 16⟩, ⟨12, 4, 8⟩, ⟨12, 7, 8⟩, ⟨12, 10, 8⟩, ⟨12, 12, 16⟩, ⟨13, 1, 8⟩, ⟨13, 3, 8⟩, ⟨13, 4, 8⟩, ⟨14, 1, 8⟩, ⟨14, 3, 8⟩]
  [⟨0, 2, 4⟩, ⟨0, 5, 4⟩, ⟨0, 9, 16⟩, ⟨1, 3, 16⟩, ⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨1, 9, 8⟩, ⟨2, 0, 4⟩, ⟨2, 3, 8⟩, ⟨3, 1, 16⟩, ⟨3, 2, 8⟩, ⟨3, 4, 8⟩, ⟨3, 7, 8⟩, ⟨3, 8, 8⟩, ⟨3, 9, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨5, 0, 4⟩, ⟨5, 1, 8⟩, ⟨7, 1, 8⟩, ⟨7, 3, 8⟩, ⟨8, 1, 8⟩, ⟨8, 3, 8⟩, ⟨9, 0, 16⟩, ⟨9, 1, 8⟩, ⟨9, 3, 8⟩]
  [⟨3, 7, 2⟩, ⟨3, 11, 2⟩, ⟨5, 7, 2⟩, ⟨5, 13, 2⟩, ⟨6, 7, 2⟩, ⟨6, 14, 2⟩, ⟨7, 3, 2⟩, ⟨7, 5, 2⟩, ⟨7, 6, 2⟩, ⟨9, 11, 2⟩, ⟨9, 13, 2⟩, ⟨10, 11, 2⟩, ⟨10, 14, 2⟩, ⟨11, 3, 2⟩, ⟨11, 9, 2⟩, ⟨11, 10, 2⟩, ⟨12, 13, 2⟩, ⟨12, 14, 2⟩, ⟨13, 5, 2⟩, ⟨13, 9, 2⟩, ⟨13, 12, 2⟩, ⟨14, 6, 2⟩, ⟨14, 10, 2⟩, ⟨14, 12, 2⟩]
  [⟨1, 5, 12⟩, ⟨1, 8, 12⟩, ⟨2, 4, 12⟩, ⟨2, 7, 12⟩, ⟨4, 2, 12⟩, ⟨4, 4, 12⟩, ⟨5, 1, 12⟩, ⟨5, 5, 12⟩, ⟨7, 2, 12⟩, ⟨7, 7, 12⟩, ⟨8, 1, 12⟩, ⟨8, 8, 12⟩]
  [⟨0, 4, 24⟩, ⟨0, 9, 24⟩, ⟨1, 2, 24⟩, ⟨1, 3, 24⟩, ⟨1, 4, 24⟩, ⟨2, 1, 24⟩, ⟨2, 4, 24⟩, ⟨3, 1, 24⟩, ⟨3, 4, 24⟩, ⟨4, 0, 24⟩, ⟨4, 1, 24⟩, ⟨4, 2, 24⟩, ⟨4, 3, 24⟩, ⟨9, 0, 24⟩]
  [⟨0, 4, 8⟩, ⟨0, 6, 8⟩, ⟨0, 7, 8⟩, ⟨4, 0, 8⟩, ⟨6, 0, 8⟩, ⟨7, 0, 8⟩]
  []
  [⟨0, 4, 24⟩, ⟨0, 6, 24⟩, ⟨4, 0, 24⟩, ⟨6, 0, 24⟩]
  [⟨0, 1, 6⟩, ⟨0, 2, 6⟩, ⟨0, 4, 6⟩, ⟨0, 5, 6⟩, ⟨1, 0, 6⟩, ⟨2, 0, 6⟩, ⟨4, 0, 6⟩, ⟨5, 0, 6⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host15 : momentTables (maskOfNat 4776) = hostTables15 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host15
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host15 : targetCounts (maskOfNat 4776) = (16, 0, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound15 : sosFromTables hostTables15 ≤ targetCoefficient (maskOfNat 4776) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host15]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables15, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host15 :
    sosCoefficient (maskOfNat 4776) ≤ targetCoefficient (maskOfNat 4776) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host15]
  exact hostBound15

end Erdos128.C4Certificate
