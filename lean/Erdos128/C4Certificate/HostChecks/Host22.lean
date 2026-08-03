import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host22

namespace Erdos128.C4Certificate

def fastHostTables22 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 1, 72⟩, ⟨1, 0, 72⟩, ⟨1, 1, 288⟩, ⟨1, 2, 72⟩, ⟨2, 1, 72⟩, ⟨2, 2, 72⟩]
  s20 := denseArray 15 [⟨1, 3, 8⟩, ⟨1, 4, 8⟩, ⟨1, 5, 16⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 3, 8⟩, ⟨2, 7, 8⟩, ⟨2, 12, 8⟩, ⟨3, 1, 8⟩, ⟨3, 2, 8⟩, ⟨3, 4, 8⟩, ⟨3, 5, 16⟩, ⟨3, 6, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 5, 16⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨5, 1, 16⟩, ⟨5, 3, 16⟩, ⟨5, 4, 16⟩, ⟨5, 5, 16⟩, ⟨5, 10, 8⟩, ⟨5, 11, 8⟩, ⟨5, 12, 8⟩, ⟨5, 14, 8⟩, ⟨6, 3, 8⟩, ⟨6, 10, 8⟩, ⟨6, 12, 8⟩, ⟨7, 1, 8⟩, ⟨7, 2, 8⟩, ⟨7, 11, 8⟩, ⟨8, 1, 8⟩, ⟨8, 10, 8⟩, ⟨8, 11, 8⟩, ⟨10, 5, 8⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨11, 4, 8⟩, ⟨11, 5, 8⟩, ⟨11, 7, 8⟩, ⟨11, 8, 8⟩, ⟨11, 12, 8⟩, ⟨11, 14, 8⟩, ⟨12, 2, 8⟩, ⟨12, 4, 8⟩, ⟨12, 5, 8⟩, ⟨12, 6, 8⟩, ⟨12, 11, 8⟩, ⟨12, 14, 8⟩, ⟨14, 5, 8⟩, ⟨14, 11, 8⟩, ⟨14, 12, 8⟩]
  s21 := denseArray 10 [⟨0, 1, 8⟩, ⟨0, 3, 8⟩, ⟨0, 4, 8⟩, ⟨1, 0, 8⟩, ⟨1, 3, 24⟩, ⟨1, 6, 8⟩, ⟨1, 8, 8⟩, ⟨3, 0, 8⟩, ⟨3, 1, 24⟩, ⟨3, 6, 8⟩, ⟨3, 7, 8⟩, ⟨4, 0, 8⟩, ⟨4, 6, 16⟩, ⟨6, 1, 8⟩, ⟨6, 3, 8⟩, ⟨6, 4, 16⟩, ⟨6, 7, 8⟩, ⟨6, 8, 8⟩, ⟨7, 3, 8⟩, ⟨7, 6, 8⟩, ⟨7, 8, 8⟩, ⟨8, 1, 8⟩, ⟨8, 6, 8⟩, ⟨8, 7, 8⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨4, 8, 12⟩, ⟨4, 9, 12⟩, ⟨5, 7, 12⟩, ⟨5, 9, 12⟩, ⟨7, 5, 12⟩, ⟨7, 9, 12⟩, ⟨8, 4, 12⟩, ⟨8, 9, 12⟩, ⟨9, 4, 12⟩, ⟨9, 5, 12⟩, ⟨9, 7, 12⟩, ⟨9, 8, 12⟩]
  u43 := denseArray 10 [⟨2, 5, 24⟩, ⟨2, 8, 24⟩, ⟨3, 5, 24⟩, ⟨3, 7, 24⟩, ⟨5, 2, 24⟩, ⟨5, 3, 24⟩, ⟨5, 7, 24⟩, ⟨5, 8, 24⟩, ⟨7, 3, 24⟩, ⟨7, 5, 24⟩, ⟨8, 2, 24⟩, ⟨8, 5, 24⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨1, 2, 6⟩, ⟨1, 4, 6⟩, ⟨1, 7, 6⟩, ⟨1, 8, 6⟩, ⟨2, 1, 6⟩, ⟨2, 5, 6⟩, ⟨2, 6, 6⟩, ⟨2, 8, 6⟩, ⟨3, 4, 6⟩, ⟨3, 6, 6⟩, ⟨4, 1, 6⟩, ⟨4, 3, 6⟩, ⟨4, 6, 6⟩, ⟨4, 7, 6⟩, ⟨5, 2, 6⟩, ⟨5, 6, 6⟩, ⟨6, 2, 6⟩, ⟨6, 3, 6⟩, ⟨6, 4, 6⟩, ⟨6, 5, 6⟩, ⟨7, 1, 6⟩, ⟨7, 4, 6⟩, ⟨8, 1, 6⟩, ⟨8, 2, 6⟩]
  u413 := denseArray 8 [⟨0, 3, 24⟩, ⟨0, 5, 24⟩, ⟨3, 0, 24⟩, ⟨3, 5, 24⟩, ⟨5, 0, 24⟩, ⟨5, 3, 24⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host22 :
    fastMomentTables (maskOfNat 21009) =
      fastHostTables22 := by
  calc
    fastMomentTables (maskOfNat 21009) =
        host22Checkpoint6 :=
      fastMomentTables_eq_host22Checkpoint
    _ = fastHostTables22 := by rfl
def hostTables22 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 1, 72⟩, ⟨1, 0, 72⟩, ⟨1, 1, 288⟩, ⟨1, 2, 72⟩, ⟨2, 1, 72⟩, ⟨2, 2, 72⟩]
  [⟨1, 3, 8⟩, ⟨1, 4, 8⟩, ⟨1, 5, 16⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 3, 8⟩, ⟨2, 7, 8⟩, ⟨2, 12, 8⟩, ⟨3, 1, 8⟩, ⟨3, 2, 8⟩, ⟨3, 4, 8⟩, ⟨3, 5, 16⟩, ⟨3, 6, 8⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 5, 16⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨5, 1, 16⟩, ⟨5, 3, 16⟩, ⟨5, 4, 16⟩, ⟨5, 5, 16⟩, ⟨5, 10, 8⟩, ⟨5, 11, 8⟩, ⟨5, 12, 8⟩, ⟨5, 14, 8⟩, ⟨6, 3, 8⟩, ⟨6, 10, 8⟩, ⟨6, 12, 8⟩, ⟨7, 1, 8⟩, ⟨7, 2, 8⟩, ⟨7, 11, 8⟩, ⟨8, 1, 8⟩, ⟨8, 10, 8⟩, ⟨8, 11, 8⟩, ⟨10, 5, 8⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨11, 4, 8⟩, ⟨11, 5, 8⟩, ⟨11, 7, 8⟩, ⟨11, 8, 8⟩, ⟨11, 12, 8⟩, ⟨11, 14, 8⟩, ⟨12, 2, 8⟩, ⟨12, 4, 8⟩, ⟨12, 5, 8⟩, ⟨12, 6, 8⟩, ⟨12, 11, 8⟩, ⟨12, 14, 8⟩, ⟨14, 5, 8⟩, ⟨14, 11, 8⟩, ⟨14, 12, 8⟩]
  [⟨0, 1, 8⟩, ⟨0, 3, 8⟩, ⟨0, 4, 8⟩, ⟨1, 0, 8⟩, ⟨1, 3, 24⟩, ⟨1, 6, 8⟩, ⟨1, 8, 8⟩, ⟨3, 0, 8⟩, ⟨3, 1, 24⟩, ⟨3, 6, 8⟩, ⟨3, 7, 8⟩, ⟨4, 0, 8⟩, ⟨4, 6, 16⟩, ⟨6, 1, 8⟩, ⟨6, 3, 8⟩, ⟨6, 4, 16⟩, ⟨6, 7, 8⟩, ⟨6, 8, 8⟩, ⟨7, 3, 8⟩, ⟨7, 6, 8⟩, ⟨7, 8, 8⟩, ⟨8, 1, 8⟩, ⟨8, 6, 8⟩, ⟨8, 7, 8⟩]
  []
  [⟨4, 8, 12⟩, ⟨4, 9, 12⟩, ⟨5, 7, 12⟩, ⟨5, 9, 12⟩, ⟨7, 5, 12⟩, ⟨7, 9, 12⟩, ⟨8, 4, 12⟩, ⟨8, 9, 12⟩, ⟨9, 4, 12⟩, ⟨9, 5, 12⟩, ⟨9, 7, 12⟩, ⟨9, 8, 12⟩]
  [⟨2, 5, 24⟩, ⟨2, 8, 24⟩, ⟨3, 5, 24⟩, ⟨3, 7, 24⟩, ⟨5, 2, 24⟩, ⟨5, 3, 24⟩, ⟨5, 7, 24⟩, ⟨5, 8, 24⟩, ⟨7, 3, 24⟩, ⟨7, 5, 24⟩, ⟨8, 2, 24⟩, ⟨8, 5, 24⟩]
  []
  [⟨1, 2, 6⟩, ⟨1, 4, 6⟩, ⟨1, 7, 6⟩, ⟨1, 8, 6⟩, ⟨2, 1, 6⟩, ⟨2, 5, 6⟩, ⟨2, 6, 6⟩, ⟨2, 8, 6⟩, ⟨3, 4, 6⟩, ⟨3, 6, 6⟩, ⟨4, 1, 6⟩, ⟨4, 3, 6⟩, ⟨4, 6, 6⟩, ⟨4, 7, 6⟩, ⟨5, 2, 6⟩, ⟨5, 6, 6⟩, ⟨6, 2, 6⟩, ⟨6, 3, 6⟩, ⟨6, 4, 6⟩, ⟨6, 5, 6⟩, ⟨7, 1, 6⟩, ⟨7, 4, 6⟩, ⟨8, 1, 6⟩, ⟨8, 2, 6⟩]
  [⟨0, 3, 24⟩, ⟨0, 5, 24⟩, ⟨3, 0, 24⟩, ⟨3, 5, 24⟩, ⟨5, 0, 24⟩, ⟨5, 3, 24⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host22 : momentTables (maskOfNat 21009) = hostTables22 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host22
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host22 : targetCounts (maskOfNat 21009) = (0, 48, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound22 : sosFromTables hostTables22 ≤ targetCoefficient (maskOfNat 21009) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host22]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables22, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host22 :
    sosCoefficient (maskOfNat 21009) ≤ targetCoefficient (maskOfNat 21009) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host22]
  exact hostBound22

end Erdos128.C4Certificate
