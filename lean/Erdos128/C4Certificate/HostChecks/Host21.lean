import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host21

namespace Erdos128.C4Certificate

def fastHostTables21 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 144⟩, ⟨0, 2, 36⟩, ⟨1, 0, 144⟩, ⟨1, 1, 144⟩, ⟨1, 2, 72⟩, ⟨2, 0, 36⟩, ⟨2, 1, 72⟩, ⟨2, 2, 72⟩]
  s20 := denseArray 15 [⟨0, 4, 8⟩, ⟨0, 5, 16⟩, ⟨0, 6, 12⟩, ⟨0, 8, 12⟩, ⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨1, 12, 8⟩, ⟨1, 14, 8⟩, ⟨2, 5, 8⟩, ⟨2, 8, 4⟩, ⟨2, 12, 8⟩, ⟨2, 14, 4⟩, ⟨3, 4, 8⟩, ⟨3, 5, 8⟩, ⟨3, 11, 8⟩, ⟨3, 14, 8⟩, ⟨4, 0, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 10, 8⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨5, 0, 16⟩, ⟨5, 1, 8⟩, ⟨5, 2, 8⟩, ⟨5, 3, 8⟩, ⟨5, 6, 8⟩, ⟨5, 7, 8⟩, ⟨5, 8, 8⟩, ⟨6, 0, 12⟩, ⟨6, 5, 8⟩, ⟨6, 7, 4⟩, ⟨7, 5, 8⟩, ⟨7, 6, 4⟩, ⟨7, 11, 8⟩, ⟨7, 14, 4⟩, ⟨8, 0, 12⟩, ⟨8, 2, 4⟩, ⟨8, 5, 8⟩, ⟨10, 4, 8⟩, ⟨10, 13, 8⟩, ⟨11, 3, 8⟩, ⟨11, 4, 8⟩, ⟨11, 7, 8⟩, ⟨11, 12, 16⟩, ⟨11, 13, 8⟩, ⟨12, 1, 8⟩, ⟨12, 2, 8⟩, ⟨12, 4, 8⟩, ⟨12, 11, 16⟩, ⟨12, 13, 8⟩, ⟨13, 10, 8⟩, ⟨13, 11, 8⟩, ⟨13, 12, 8⟩, ⟨14, 1, 8⟩, ⟨14, 2, 4⟩, ⟨14, 3, 8⟩, ⟨14, 7, 4⟩]
  s21 := denseArray 10 [⟨0, 4, 8⟩, ⟨0, 7, 4⟩, ⟨0, 8, 4⟩, ⟨1, 1, 16⟩, ⟨1, 4, 8⟩, ⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 6, 8⟩, ⟨2, 8, 4⟩, ⟨3, 3, 16⟩, ⟨3, 4, 8⟩, ⟨3, 6, 8⟩, ⟨3, 7, 8⟩, ⟨3, 8, 8⟩, ⟨4, 0, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨5, 6, 8⟩, ⟨5, 7, 4⟩, ⟨6, 1, 8⟩, ⟨6, 2, 8⟩, ⟨6, 3, 8⟩, ⟨6, 5, 8⟩, ⟨7, 0, 4⟩, ⟨7, 1, 8⟩, ⟨7, 3, 8⟩, ⟨7, 5, 4⟩, ⟨8, 0, 4⟩, ⟨8, 1, 8⟩, ⟨8, 2, 4⟩, ⟨8, 3, 8⟩]
  u40 := denseArray 16 [⟨3, 13, 2⟩, ⟨3, 14, 2⟩, ⟨5, 11, 2⟩, ⟨5, 14, 2⟩, ⟨6, 11, 2⟩, ⟨6, 13, 2⟩, ⟨7, 9, 2⟩, ⟨7, 10, 2⟩, ⟨7, 12, 2⟩, ⟨9, 7, 2⟩, ⟨9, 14, 2⟩, ⟨10, 7, 2⟩, ⟨10, 13, 2⟩, ⟨11, 5, 2⟩, ⟨11, 6, 2⟩, ⟨11, 12, 2⟩, ⟨12, 7, 2⟩, ⟨12, 11, 2⟩, ⟨13, 3, 2⟩, ⟨13, 6, 2⟩, ⟨13, 10, 2⟩, ⟨14, 3, 2⟩, ⟨14, 5, 2⟩, ⟨14, 9, 2⟩]
  u41 := denseArray 12 [⟨1, 9, 12⟩, ⟨1, 11, 12⟩, ⟨2, 9, 12⟩, ⟨2, 10, 12⟩, ⟨9, 1, 12⟩, ⟨9, 2, 12⟩, ⟨10, 2, 12⟩, ⟨11, 1, 12⟩]
  u43 := denseArray 10 [⟨0, 7, 24⟩, ⟨0, 8, 24⟩, ⟨1, 5, 24⟩, ⟨1, 7, 24⟩, ⟨1, 8, 24⟩, ⟨5, 1, 24⟩, ⟨5, 6, 24⟩, ⟨6, 5, 24⟩, ⟨7, 0, 24⟩, ⟨7, 1, 24⟩, ⟨8, 0, 24⟩, ⟨8, 1, 24⟩]
  u47 := denseArray 9 [⟨0, 2, 8⟩, ⟨0, 3, 8⟩, ⟨0, 5, 8⟩, ⟨2, 0, 8⟩, ⟨3, 0, 8⟩, ⟨5, 0, 8⟩]
  u412 := denseArray 9 [⟨1, 3, 6⟩, ⟨1, 5, 6⟩, ⟨2, 3, 6⟩, ⟨2, 7, 6⟩, ⟨3, 1, 6⟩, ⟨3, 2, 6⟩, ⟨4, 5, 6⟩, ⟨4, 8, 6⟩, ⟨5, 1, 6⟩, ⟨5, 4, 6⟩, ⟨6, 7, 6⟩, ⟨6, 8, 6⟩, ⟨7, 2, 6⟩, ⟨7, 6, 6⟩, ⟨8, 4, 6⟩, ⟨8, 6, 6⟩]
  u413 := denseArray 8 [⟨1, 3, 24⟩, ⟨2, 5, 24⟩, ⟨3, 1, 24⟩, ⟨3, 3, 24⟩, ⟨5, 2, 24⟩, ⟨5, 5, 24⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host21 :
    fastMomentTables (maskOfNat 4696) =
      fastHostTables21 := by
  calc
    fastMomentTables (maskOfNat 4696) =
        host21Checkpoint6 :=
      fastMomentTables_eq_host21Checkpoint
    _ = fastHostTables21 := by rfl
def hostTables21 : MomentTables := mkMomentTables
  [⟨0, 1, 144⟩, ⟨0, 2, 36⟩, ⟨1, 0, 144⟩, ⟨1, 1, 144⟩, ⟨1, 2, 72⟩, ⟨2, 0, 36⟩, ⟨2, 1, 72⟩, ⟨2, 2, 72⟩]
  [⟨0, 4, 8⟩, ⟨0, 5, 16⟩, ⟨0, 6, 12⟩, ⟨0, 8, 12⟩, ⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨1, 12, 8⟩, ⟨1, 14, 8⟩, ⟨2, 5, 8⟩, ⟨2, 8, 4⟩, ⟨2, 12, 8⟩, ⟨2, 14, 4⟩, ⟨3, 4, 8⟩, ⟨3, 5, 8⟩, ⟨3, 11, 8⟩, ⟨3, 14, 8⟩, ⟨4, 0, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 10, 8⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨5, 0, 16⟩, ⟨5, 1, 8⟩, ⟨5, 2, 8⟩, ⟨5, 3, 8⟩, ⟨5, 6, 8⟩, ⟨5, 7, 8⟩, ⟨5, 8, 8⟩, ⟨6, 0, 12⟩, ⟨6, 5, 8⟩, ⟨6, 7, 4⟩, ⟨7, 5, 8⟩, ⟨7, 6, 4⟩, ⟨7, 11, 8⟩, ⟨7, 14, 4⟩, ⟨8, 0, 12⟩, ⟨8, 2, 4⟩, ⟨8, 5, 8⟩, ⟨10, 4, 8⟩, ⟨10, 13, 8⟩, ⟨11, 3, 8⟩, ⟨11, 4, 8⟩, ⟨11, 7, 8⟩, ⟨11, 12, 16⟩, ⟨11, 13, 8⟩, ⟨12, 1, 8⟩, ⟨12, 2, 8⟩, ⟨12, 4, 8⟩, ⟨12, 11, 16⟩, ⟨12, 13, 8⟩, ⟨13, 10, 8⟩, ⟨13, 11, 8⟩, ⟨13, 12, 8⟩, ⟨14, 1, 8⟩, ⟨14, 2, 4⟩, ⟨14, 3, 8⟩, ⟨14, 7, 4⟩]
  [⟨0, 4, 8⟩, ⟨0, 7, 4⟩, ⟨0, 8, 4⟩, ⟨1, 1, 16⟩, ⟨1, 4, 8⟩, ⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 6, 8⟩, ⟨2, 8, 4⟩, ⟨3, 3, 16⟩, ⟨3, 4, 8⟩, ⟨3, 6, 8⟩, ⟨3, 7, 8⟩, ⟨3, 8, 8⟩, ⟨4, 0, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨5, 6, 8⟩, ⟨5, 7, 4⟩, ⟨6, 1, 8⟩, ⟨6, 2, 8⟩, ⟨6, 3, 8⟩, ⟨6, 5, 8⟩, ⟨7, 0, 4⟩, ⟨7, 1, 8⟩, ⟨7, 3, 8⟩, ⟨7, 5, 4⟩, ⟨8, 0, 4⟩, ⟨8, 1, 8⟩, ⟨8, 2, 4⟩, ⟨8, 3, 8⟩]
  [⟨3, 13, 2⟩, ⟨3, 14, 2⟩, ⟨5, 11, 2⟩, ⟨5, 14, 2⟩, ⟨6, 11, 2⟩, ⟨6, 13, 2⟩, ⟨7, 9, 2⟩, ⟨7, 10, 2⟩, ⟨7, 12, 2⟩, ⟨9, 7, 2⟩, ⟨9, 14, 2⟩, ⟨10, 7, 2⟩, ⟨10, 13, 2⟩, ⟨11, 5, 2⟩, ⟨11, 6, 2⟩, ⟨11, 12, 2⟩, ⟨12, 7, 2⟩, ⟨12, 11, 2⟩, ⟨13, 3, 2⟩, ⟨13, 6, 2⟩, ⟨13, 10, 2⟩, ⟨14, 3, 2⟩, ⟨14, 5, 2⟩, ⟨14, 9, 2⟩]
  [⟨1, 9, 12⟩, ⟨1, 11, 12⟩, ⟨2, 9, 12⟩, ⟨2, 10, 12⟩, ⟨9, 1, 12⟩, ⟨9, 2, 12⟩, ⟨10, 2, 12⟩, ⟨11, 1, 12⟩]
  [⟨0, 7, 24⟩, ⟨0, 8, 24⟩, ⟨1, 5, 24⟩, ⟨1, 7, 24⟩, ⟨1, 8, 24⟩, ⟨5, 1, 24⟩, ⟨5, 6, 24⟩, ⟨6, 5, 24⟩, ⟨7, 0, 24⟩, ⟨7, 1, 24⟩, ⟨8, 0, 24⟩, ⟨8, 1, 24⟩]
  [⟨0, 2, 8⟩, ⟨0, 3, 8⟩, ⟨0, 5, 8⟩, ⟨2, 0, 8⟩, ⟨3, 0, 8⟩, ⟨5, 0, 8⟩]
  [⟨1, 3, 6⟩, ⟨1, 5, 6⟩, ⟨2, 3, 6⟩, ⟨2, 7, 6⟩, ⟨3, 1, 6⟩, ⟨3, 2, 6⟩, ⟨4, 5, 6⟩, ⟨4, 8, 6⟩, ⟨5, 1, 6⟩, ⟨5, 4, 6⟩, ⟨6, 7, 6⟩, ⟨6, 8, 6⟩, ⟨7, 2, 6⟩, ⟨7, 6, 6⟩, ⟨8, 4, 6⟩, ⟨8, 6, 6⟩]
  [⟨1, 3, 24⟩, ⟨2, 5, 24⟩, ⟨3, 1, 24⟩, ⟨3, 3, 24⟩, ⟨5, 2, 24⟩, ⟨5, 5, 24⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host21 : momentTables (maskOfNat 4696) = hostTables21 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host21
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host21 : targetCounts (maskOfNat 4696) = (0, 0, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound21 : sosFromTables hostTables21 ≤ targetCoefficient (maskOfNat 4696) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host21]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables21, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host21 :
    sosCoefficient (maskOfNat 4696) ≤ targetCoefficient (maskOfNat 4696) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host21]
  exact hostBound21

end Erdos128.C4Certificate
