import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host11

namespace Erdos128.C4Certificate

def fastHostTables11 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 1, 144⟩, ⟨0, 2, 36⟩, ⟨1, 0, 144⟩, ⟨1, 1, 144⟩, ⟨1, 2, 72⟩, ⟨2, 0, 36⟩, ⟨2, 1, 72⟩]
  s20 := denseArray 15 [⟨0, 1, 8⟩, ⟨0, 2, 4⟩, ⟨0, 3, 8⟩, ⟨0, 5, 8⟩, ⟨0, 6, 8⟩, ⟨0, 7, 4⟩, ⟨0, 8, 8⟩, ⟨1, 0, 8⟩, ⟨1, 1, 24⟩, ⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨1, 10, 8⟩, ⟨1, 11, 8⟩, ⟨1, 12, 8⟩, ⟨1, 14, 8⟩, ⟨2, 0, 4⟩, ⟨2, 3, 8⟩, ⟨2, 10, 8⟩, ⟨3, 0, 8⟩, ⟨3, 2, 8⟩, ⟨3, 3, 24⟩, ⟨3, 4, 8⟩, ⟨3, 5, 8⟩, ⟨3, 6, 8⟩, ⟨3, 10, 8⟩, ⟨3, 11, 8⟩, ⟨3, 12, 8⟩, ⟨3, 14, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 5, 8⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨5, 0, 8⟩, ⟨5, 1, 8⟩, ⟨5, 3, 8⟩, ⟨5, 4, 8⟩, ⟨6, 0, 8⟩, ⟨6, 3, 8⟩, ⟨7, 0, 4⟩, ⟨7, 1, 8⟩, ⟨7, 10, 8⟩, ⟨8, 0, 8⟩, ⟨8, 1, 8⟩, ⟨10, 1, 8⟩, ⟨10, 2, 8⟩, ⟨10, 3, 8⟩, ⟨10, 7, 8⟩, ⟨10, 11, 8⟩, ⟨10, 12, 8⟩, ⟨11, 1, 8⟩, ⟨11, 3, 8⟩, ⟨11, 4, 8⟩, ⟨11, 10, 8⟩, ⟨11, 11, 8⟩, ⟨12, 1, 8⟩, ⟨12, 3, 8⟩, ⟨12, 4, 8⟩, ⟨12, 10, 8⟩, ⟨12, 12, 8⟩, ⟨14, 1, 8⟩, ⟨14, 3, 8⟩]
  s21 := denseArray 10 [⟨0, 1, 8⟩, ⟨0, 3, 8⟩, ⟨0, 4, 16⟩, ⟨0, 7, 8⟩, ⟨0, 8, 8⟩, ⟨1, 0, 8⟩, ⟨1, 3, 16⟩, ⟨1, 6, 8⟩, ⟨1, 8, 8⟩, ⟨3, 0, 8⟩, ⟨3, 1, 16⟩, ⟨3, 6, 8⟩, ⟨3, 7, 8⟩, ⟨4, 0, 16⟩, ⟨6, 1, 8⟩, ⟨6, 3, 8⟩, ⟨7, 0, 8⟩, ⟨7, 3, 8⟩, ⟨8, 0, 8⟩, ⟨8, 1, 8⟩]
  u40 := denseArray 16 [⟨3, 5, 2⟩, ⟨3, 6, 2⟩, ⟨3, 9, 2⟩, ⟨3, 10, 2⟩, ⟨5, 3, 2⟩, ⟨5, 6, 2⟩, ⟨5, 9, 2⟩, ⟨5, 12, 2⟩, ⟨6, 3, 2⟩, ⟨6, 5, 2⟩, ⟨6, 10, 2⟩, ⟨6, 12, 2⟩, ⟨9, 3, 2⟩, ⟨9, 5, 2⟩, ⟨9, 10, 2⟩, ⟨9, 12, 2⟩, ⟨10, 3, 2⟩, ⟨10, 6, 2⟩, ⟨10, 9, 2⟩, ⟨10, 12, 2⟩, ⟨12, 5, 2⟩, ⟨12, 6, 2⟩, ⟨12, 9, 2⟩, ⟨12, 10, 2⟩]
  u41 := denseArray 12 [⟨1, 3, 12⟩, ⟨1, 5, 12⟩, ⟨1, 6, 12⟩, ⟨1, 8, 12⟩, ⟨2, 3, 12⟩, ⟨2, 4, 12⟩, ⟨2, 6, 12⟩, ⟨2, 7, 12⟩, ⟨3, 1, 12⟩, ⟨3, 2, 12⟩, ⟨3, 4, 12⟩, ⟨3, 5, 12⟩, ⟨4, 2, 12⟩, ⟨4, 3, 12⟩, ⟨5, 1, 12⟩, ⟨5, 3, 12⟩, ⟨6, 1, 12⟩, ⟨6, 2, 12⟩, ⟨6, 7, 12⟩, ⟨6, 8, 12⟩, ⟨7, 2, 12⟩, ⟨7, 6, 12⟩, ⟨8, 1, 12⟩, ⟨8, 6, 12⟩]
  u43 := denseArray 10 [⟨0, 2, 24⟩, ⟨0, 3, 24⟩, ⟨0, 7, 24⟩, ⟨0, 8, 24⟩, ⟨2, 0, 24⟩, ⟨2, 3, 24⟩, ⟨3, 0, 24⟩, ⟨3, 2, 24⟩, ⟨7, 0, 24⟩, ⟨8, 0, 24⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨0, 3, 6⟩, ⟨0, 5, 6⟩, ⟨0, 7, 6⟩, ⟨0, 8, 6⟩, ⟨3, 0, 6⟩, ⟨5, 0, 6⟩, ⟨7, 0, 6⟩, ⟨8, 0, 6⟩]
  u413 := denseArray 8 [⟨0, 3, 24⟩, ⟨0, 5, 24⟩, ⟨3, 0, 24⟩, ⟨5, 0, 24⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host11 :
    fastMomentTables (maskOfNat 8290) =
      fastHostTables11 := by
  calc
    fastMomentTables (maskOfNat 8290) =
        host11Checkpoint6 :=
      fastMomentTables_eq_host11Checkpoint
    _ = fastHostTables11 := by rfl
def hostTables11 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 1, 144⟩, ⟨0, 2, 36⟩, ⟨1, 0, 144⟩, ⟨1, 1, 144⟩, ⟨1, 2, 72⟩, ⟨2, 0, 36⟩, ⟨2, 1, 72⟩]
  [⟨0, 1, 8⟩, ⟨0, 2, 4⟩, ⟨0, 3, 8⟩, ⟨0, 5, 8⟩, ⟨0, 6, 8⟩, ⟨0, 7, 4⟩, ⟨0, 8, 8⟩, ⟨1, 0, 8⟩, ⟨1, 1, 24⟩, ⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨1, 10, 8⟩, ⟨1, 11, 8⟩, ⟨1, 12, 8⟩, ⟨1, 14, 8⟩, ⟨2, 0, 4⟩, ⟨2, 3, 8⟩, ⟨2, 10, 8⟩, ⟨3, 0, 8⟩, ⟨3, 2, 8⟩, ⟨3, 3, 24⟩, ⟨3, 4, 8⟩, ⟨3, 5, 8⟩, ⟨3, 6, 8⟩, ⟨3, 10, 8⟩, ⟨3, 11, 8⟩, ⟨3, 12, 8⟩, ⟨3, 14, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 5, 8⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨5, 0, 8⟩, ⟨5, 1, 8⟩, ⟨5, 3, 8⟩, ⟨5, 4, 8⟩, ⟨6, 0, 8⟩, ⟨6, 3, 8⟩, ⟨7, 0, 4⟩, ⟨7, 1, 8⟩, ⟨7, 10, 8⟩, ⟨8, 0, 8⟩, ⟨8, 1, 8⟩, ⟨10, 1, 8⟩, ⟨10, 2, 8⟩, ⟨10, 3, 8⟩, ⟨10, 7, 8⟩, ⟨10, 11, 8⟩, ⟨10, 12, 8⟩, ⟨11, 1, 8⟩, ⟨11, 3, 8⟩, ⟨11, 4, 8⟩, ⟨11, 10, 8⟩, ⟨11, 11, 8⟩, ⟨12, 1, 8⟩, ⟨12, 3, 8⟩, ⟨12, 4, 8⟩, ⟨12, 10, 8⟩, ⟨12, 12, 8⟩, ⟨14, 1, 8⟩, ⟨14, 3, 8⟩]
  [⟨0, 1, 8⟩, ⟨0, 3, 8⟩, ⟨0, 4, 16⟩, ⟨0, 7, 8⟩, ⟨0, 8, 8⟩, ⟨1, 0, 8⟩, ⟨1, 3, 16⟩, ⟨1, 6, 8⟩, ⟨1, 8, 8⟩, ⟨3, 0, 8⟩, ⟨3, 1, 16⟩, ⟨3, 6, 8⟩, ⟨3, 7, 8⟩, ⟨4, 0, 16⟩, ⟨6, 1, 8⟩, ⟨6, 3, 8⟩, ⟨7, 0, 8⟩, ⟨7, 3, 8⟩, ⟨8, 0, 8⟩, ⟨8, 1, 8⟩]
  [⟨3, 5, 2⟩, ⟨3, 6, 2⟩, ⟨3, 9, 2⟩, ⟨3, 10, 2⟩, ⟨5, 3, 2⟩, ⟨5, 6, 2⟩, ⟨5, 9, 2⟩, ⟨5, 12, 2⟩, ⟨6, 3, 2⟩, ⟨6, 5, 2⟩, ⟨6, 10, 2⟩, ⟨6, 12, 2⟩, ⟨9, 3, 2⟩, ⟨9, 5, 2⟩, ⟨9, 10, 2⟩, ⟨9, 12, 2⟩, ⟨10, 3, 2⟩, ⟨10, 6, 2⟩, ⟨10, 9, 2⟩, ⟨10, 12, 2⟩, ⟨12, 5, 2⟩, ⟨12, 6, 2⟩, ⟨12, 9, 2⟩, ⟨12, 10, 2⟩]
  [⟨1, 3, 12⟩, ⟨1, 5, 12⟩, ⟨1, 6, 12⟩, ⟨1, 8, 12⟩, ⟨2, 3, 12⟩, ⟨2, 4, 12⟩, ⟨2, 6, 12⟩, ⟨2, 7, 12⟩, ⟨3, 1, 12⟩, ⟨3, 2, 12⟩, ⟨3, 4, 12⟩, ⟨3, 5, 12⟩, ⟨4, 2, 12⟩, ⟨4, 3, 12⟩, ⟨5, 1, 12⟩, ⟨5, 3, 12⟩, ⟨6, 1, 12⟩, ⟨6, 2, 12⟩, ⟨6, 7, 12⟩, ⟨6, 8, 12⟩, ⟨7, 2, 12⟩, ⟨7, 6, 12⟩, ⟨8, 1, 12⟩, ⟨8, 6, 12⟩]
  [⟨0, 2, 24⟩, ⟨0, 3, 24⟩, ⟨0, 7, 24⟩, ⟨0, 8, 24⟩, ⟨2, 0, 24⟩, ⟨2, 3, 24⟩, ⟨3, 0, 24⟩, ⟨3, 2, 24⟩, ⟨7, 0, 24⟩, ⟨8, 0, 24⟩]
  []
  [⟨0, 3, 6⟩, ⟨0, 5, 6⟩, ⟨0, 7, 6⟩, ⟨0, 8, 6⟩, ⟨3, 0, 6⟩, ⟨5, 0, 6⟩, ⟨7, 0, 6⟩, ⟨8, 0, 6⟩]
  [⟨0, 3, 24⟩, ⟨0, 5, 24⟩, ⟨3, 0, 24⟩, ⟨5, 0, 24⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host11 : momentTables (maskOfNat 8290) = hostTables11 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host11
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host11 : targetCounts (maskOfNat 8290) = (0, 0, 192) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound11 : sosFromTables hostTables11 ≤ targetCoefficient (maskOfNat 8290) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host11]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables11, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host11 :
    sosCoefficient (maskOfNat 8290) ≤ targetCoefficient (maskOfNat 8290) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host11]
  exact hostBound11

end Erdos128.C4Certificate
