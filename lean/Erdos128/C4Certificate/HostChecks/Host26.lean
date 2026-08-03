import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host26

namespace Erdos128.C4Certificate

def fastHostTables26 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 2, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 144⟩, ⟨2, 0, 72⟩, ⟨2, 1, 144⟩, ⟨2, 2, 72⟩]
  s20 := denseArray 15 [⟨1, 3, 8⟩, ⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 9, 8⟩, ⟨1, 13, 8⟩, ⟨1, 14, 8⟩, ⟨2, 3, 8⟩, ⟨2, 13, 8⟩, ⟨3, 1, 8⟩, ⟨3, 2, 8⟩, ⟨3, 8, 8⟩, ⟨3, 9, 8⟩, ⟨3, 13, 8⟩, ⟨3, 14, 8⟩, ⟨4, 6, 8⟩, ⟨4, 8, 8⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨6, 1, 8⟩, ⟨6, 4, 8⟩, ⟨6, 10, 8⟩, ⟨6, 11, 8⟩, ⟨6, 13, 8⟩, ⟨7, 1, 8⟩, ⟨7, 13, 8⟩, ⟨8, 3, 8⟩, ⟨8, 4, 8⟩, ⟨8, 10, 8⟩, ⟨8, 12, 8⟩, ⟨8, 13, 8⟩, ⟨9, 1, 8⟩, ⟨9, 3, 8⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨10, 14, 8⟩, ⟨11, 4, 8⟩, ⟨11, 6, 8⟩, ⟨11, 12, 8⟩, ⟨11, 14, 8⟩, ⟨12, 4, 8⟩, ⟨12, 8, 8⟩, ⟨12, 11, 8⟩, ⟨12, 14, 8⟩, ⟨13, 1, 8⟩, ⟨13, 2, 8⟩, ⟨13, 3, 8⟩, ⟨13, 6, 8⟩, ⟨13, 7, 8⟩, ⟨13, 8, 8⟩, ⟨14, 1, 8⟩, ⟨14, 3, 8⟩, ⟨14, 10, 8⟩, ⟨14, 11, 8⟩, ⟨14, 12, 8⟩]
  s21 := denseArray 10 [⟨0, 2, 8⟩, ⟨0, 5, 8⟩, ⟨0, 9, 8⟩, ⟨1, 3, 8⟩, ⟨1, 5, 8⟩, ⟨1, 7, 8⟩, ⟨1, 9, 8⟩, ⟨2, 0, 8⟩, ⟨2, 3, 8⟩, ⟨2, 5, 8⟩, ⟨3, 1, 8⟩, ⟨3, 2, 8⟩, ⟨3, 8, 8⟩, ⟨3, 9, 8⟩, ⟨4, 4, 16⟩, ⟨4, 7, 8⟩, ⟨4, 8, 8⟩, ⟨4, 9, 8⟩, ⟨5, 0, 8⟩, ⟨5, 1, 8⟩, ⟨5, 2, 8⟩, ⟨7, 1, 8⟩, ⟨7, 4, 8⟩, ⟨7, 7, 16⟩, ⟨7, 8, 8⟩, ⟨8, 3, 8⟩, ⟨8, 4, 8⟩, ⟨8, 7, 8⟩, ⟨8, 8, 16⟩, ⟨9, 0, 8⟩, ⟨9, 1, 8⟩, ⟨9, 3, 8⟩, ⟨9, 4, 8⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨4, 8, 12⟩, ⟨4, 10, 12⟩, ⟨5, 7, 12⟩, ⟨5, 11, 12⟩, ⟨7, 5, 12⟩, ⟨7, 10, 12⟩, ⟨8, 4, 12⟩, ⟨8, 11, 12⟩, ⟨10, 4, 12⟩, ⟨10, 7, 12⟩, ⟨11, 5, 12⟩, ⟨11, 8, 12⟩]
  u43 := denseArray 10 [⟨2, 6, 24⟩, ⟨2, 9, 24⟩, ⟨3, 6, 24⟩, ⟨3, 9, 24⟩, ⟨6, 2, 24⟩, ⟨6, 3, 24⟩, ⟨9, 2, 24⟩, ⟨9, 3, 24⟩]
  u47 := denseArray 9 [⟨2, 4, 8⟩, ⟨2, 6, 8⟩, ⟨3, 4, 8⟩, ⟨3, 7, 8⟩, ⟨4, 2, 8⟩, ⟨4, 3, 8⟩, ⟨5, 6, 8⟩, ⟨5, 7, 8⟩, ⟨6, 2, 8⟩, ⟨6, 5, 8⟩, ⟨7, 3, 8⟩, ⟨7, 5, 8⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨0, 4, 24⟩, ⟨0, 6, 24⟩, ⟨1, 2, 24⟩, ⟨1, 6, 24⟩, ⟨2, 1, 24⟩, ⟨2, 4, 24⟩, ⟨4, 0, 24⟩, ⟨4, 2, 24⟩, ⟨6, 0, 24⟩, ⟨6, 1, 24⟩]
  u430 := denseArray 7 [⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨2, 4, 6⟩, ⟨2, 5, 6⟩, ⟨4, 1, 6⟩, ⟨4, 2, 6⟩, ⟨5, 1, 6⟩, ⟨5, 2, 6⟩]

theorem fastMomentTables_host26 :
    fastMomentTables (maskOfNat 8302) =
      fastHostTables26 := by
  calc
    fastMomentTables (maskOfNat 8302) =
        host26Checkpoint6 :=
      fastMomentTables_eq_host26Checkpoint
    _ = fastHostTables26 := by rfl
def hostTables26 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 2, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 144⟩, ⟨2, 0, 72⟩, ⟨2, 1, 144⟩, ⟨2, 2, 72⟩]
  [⟨1, 3, 8⟩, ⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 9, 8⟩, ⟨1, 13, 8⟩, ⟨1, 14, 8⟩, ⟨2, 3, 8⟩, ⟨2, 13, 8⟩, ⟨3, 1, 8⟩, ⟨3, 2, 8⟩, ⟨3, 8, 8⟩, ⟨3, 9, 8⟩, ⟨3, 13, 8⟩, ⟨3, 14, 8⟩, ⟨4, 6, 8⟩, ⟨4, 8, 8⟩, ⟨4, 11, 8⟩, ⟨4, 12, 8⟩, ⟨6, 1, 8⟩, ⟨6, 4, 8⟩, ⟨6, 10, 8⟩, ⟨6, 11, 8⟩, ⟨6, 13, 8⟩, ⟨7, 1, 8⟩, ⟨7, 13, 8⟩, ⟨8, 3, 8⟩, ⟨8, 4, 8⟩, ⟨8, 10, 8⟩, ⟨8, 12, 8⟩, ⟨8, 13, 8⟩, ⟨9, 1, 8⟩, ⟨9, 3, 8⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨10, 14, 8⟩, ⟨11, 4, 8⟩, ⟨11, 6, 8⟩, ⟨11, 12, 8⟩, ⟨11, 14, 8⟩, ⟨12, 4, 8⟩, ⟨12, 8, 8⟩, ⟨12, 11, 8⟩, ⟨12, 14, 8⟩, ⟨13, 1, 8⟩, ⟨13, 2, 8⟩, ⟨13, 3, 8⟩, ⟨13, 6, 8⟩, ⟨13, 7, 8⟩, ⟨13, 8, 8⟩, ⟨14, 1, 8⟩, ⟨14, 3, 8⟩, ⟨14, 10, 8⟩, ⟨14, 11, 8⟩, ⟨14, 12, 8⟩]
  [⟨0, 2, 8⟩, ⟨0, 5, 8⟩, ⟨0, 9, 8⟩, ⟨1, 3, 8⟩, ⟨1, 5, 8⟩, ⟨1, 7, 8⟩, ⟨1, 9, 8⟩, ⟨2, 0, 8⟩, ⟨2, 3, 8⟩, ⟨2, 5, 8⟩, ⟨3, 1, 8⟩, ⟨3, 2, 8⟩, ⟨3, 8, 8⟩, ⟨3, 9, 8⟩, ⟨4, 4, 16⟩, ⟨4, 7, 8⟩, ⟨4, 8, 8⟩, ⟨4, 9, 8⟩, ⟨5, 0, 8⟩, ⟨5, 1, 8⟩, ⟨5, 2, 8⟩, ⟨7, 1, 8⟩, ⟨7, 4, 8⟩, ⟨7, 7, 16⟩, ⟨7, 8, 8⟩, ⟨8, 3, 8⟩, ⟨8, 4, 8⟩, ⟨8, 7, 8⟩, ⟨8, 8, 16⟩, ⟨9, 0, 8⟩, ⟨9, 1, 8⟩, ⟨9, 3, 8⟩, ⟨9, 4, 8⟩]
  []
  [⟨4, 8, 12⟩, ⟨4, 10, 12⟩, ⟨5, 7, 12⟩, ⟨5, 11, 12⟩, ⟨7, 5, 12⟩, ⟨7, 10, 12⟩, ⟨8, 4, 12⟩, ⟨8, 11, 12⟩, ⟨10, 4, 12⟩, ⟨10, 7, 12⟩, ⟨11, 5, 12⟩, ⟨11, 8, 12⟩]
  [⟨2, 6, 24⟩, ⟨2, 9, 24⟩, ⟨3, 6, 24⟩, ⟨3, 9, 24⟩, ⟨6, 2, 24⟩, ⟨6, 3, 24⟩, ⟨9, 2, 24⟩, ⟨9, 3, 24⟩]
  [⟨2, 4, 8⟩, ⟨2, 6, 8⟩, ⟨3, 4, 8⟩, ⟨3, 7, 8⟩, ⟨4, 2, 8⟩, ⟨4, 3, 8⟩, ⟨5, 6, 8⟩, ⟨5, 7, 8⟩, ⟨6, 2, 8⟩, ⟨6, 5, 8⟩, ⟨7, 3, 8⟩, ⟨7, 5, 8⟩]
  []
  [⟨0, 4, 24⟩, ⟨0, 6, 24⟩, ⟨1, 2, 24⟩, ⟨1, 6, 24⟩, ⟨2, 1, 24⟩, ⟨2, 4, 24⟩, ⟨4, 0, 24⟩, ⟨4, 2, 24⟩, ⟨6, 0, 24⟩, ⟨6, 1, 24⟩]
  [⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨2, 4, 6⟩, ⟨2, 5, 6⟩, ⟨4, 1, 6⟩, ⟨4, 2, 6⟩, ⟨5, 1, 6⟩, ⟨5, 2, 6⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host26 : momentTables (maskOfNat 8302) = hostTables26 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host26
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host26 : targetCounts (maskOfNat 8302) = (16, 48, 288) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound26 : sosFromTables hostTables26 ≤ targetCoefficient (maskOfNat 8302) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host26]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables26, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host26 :
    sosCoefficient (maskOfNat 8302) ≤ targetCoefficient (maskOfNat 8302) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host26]
  exact hostBound26

end Erdos128.C4Certificate
