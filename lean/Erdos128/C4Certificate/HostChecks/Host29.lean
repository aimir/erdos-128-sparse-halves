import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host29

namespace Erdos128.C4Certificate

def fastHostTables29 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 108⟩, ⟨1, 0, 108⟩, ⟨1, 1, 144⟩, ⟨1, 2, 108⟩, ⟨2, 1, 108⟩, ⟨2, 2, 144⟩]
  s20 := denseArray 15 [⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨1, 8, 16⟩, ⟨2, 8, 8⟩, ⟨2, 12, 8⟩, ⟨3, 4, 8⟩, ⟨3, 5, 8⟩, ⟨3, 6, 16⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 14, 16⟩, ⟨5, 1, 8⟩, ⟨5, 3, 8⟩, ⟨5, 6, 8⟩, ⟨5, 8, 8⟩, ⟨6, 3, 16⟩, ⟨6, 5, 8⟩, ⟨6, 7, 8⟩, ⟨6, 10, 8⟩, ⟨6, 12, 8⟩, ⟨6, 14, 8⟩, ⟨7, 6, 8⟩, ⟨7, 11, 8⟩, ⟨8, 1, 16⟩, ⟨8, 2, 8⟩, ⟨8, 5, 8⟩, ⟨8, 10, 8⟩, ⟨8, 11, 8⟩, ⟨8, 14, 8⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨11, 7, 8⟩, ⟨11, 8, 8⟩, ⟨11, 13, 8⟩, ⟨11, 14, 8⟩, ⟨12, 2, 8⟩, ⟨12, 6, 8⟩, ⟨12, 13, 8⟩, ⟨12, 14, 8⟩, ⟨13, 11, 8⟩, ⟨13, 12, 8⟩, ⟨13, 14, 8⟩, ⟨14, 4, 16⟩, ⟨14, 6, 8⟩, ⟨14, 8, 8⟩, ⟨14, 11, 8⟩, ⟨14, 12, 8⟩, ⟨14, 13, 8⟩]
  s21 := denseArray 10 [⟨0, 4, 16⟩, ⟨1, 1, 8⟩, ⟨1, 4, 8⟩, ⟨1, 8, 16⟩, ⟨2, 6, 4⟩, ⟨2, 8, 8⟩, ⟨3, 3, 8⟩, ⟨3, 4, 8⟩, ⟨3, 7, 16⟩, ⟨4, 0, 16⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 6, 8⟩, ⟨4, 7, 8⟩, ⟨4, 8, 8⟩, ⟨5, 6, 4⟩, ⟨5, 7, 8⟩, ⟨6, 2, 4⟩, ⟨6, 4, 8⟩, ⟨6, 5, 4⟩, ⟨7, 3, 16⟩, ⟨7, 4, 8⟩, ⟨7, 5, 8⟩, ⟨7, 7, 8⟩, ⟨7, 8, 16⟩, ⟨8, 1, 16⟩, ⟨8, 2, 8⟩, ⟨8, 4, 8⟩, ⟨8, 7, 16⟩, ⟨8, 8, 8⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨4, 11, 12⟩, ⟨5, 10, 12⟩, ⟨7, 11, 12⟩, ⟨8, 10, 12⟩, ⟨10, 5, 12⟩, ⟨10, 8, 12⟩, ⟨11, 4, 12⟩, ⟨11, 7, 12⟩]
  u43 := denseArray 10 [⟨2, 8, 24⟩, ⟨3, 7, 24⟩, ⟨6, 7, 24⟩, ⟨6, 8, 24⟩, ⟨7, 3, 24⟩, ⟨7, 6, 24⟩, ⟨8, 2, 24⟩, ⟨8, 6, 24⟩]
  u47 := denseArray 9 [⟨2, 3, 8⟩, ⟨2, 5, 8⟩, ⟨3, 2, 8⟩, ⟨3, 5, 8⟩, ⟨5, 2, 8⟩, ⟨5, 3, 8⟩]
  u412 := denseArray 9 [⟨3, 5, 6⟩, ⟨3, 7, 6⟩, ⟨5, 3, 6⟩, ⟨5, 8, 6⟩, ⟨7, 3, 6⟩, ⟨7, 8, 6⟩, ⟨8, 5, 6⟩, ⟨8, 7, 6⟩]
  u413 := denseArray 8 [⟨0, 7, 24⟩, ⟨1, 3, 24⟩, ⟨1, 7, 24⟩, ⟨2, 5, 24⟩, ⟨2, 7, 24⟩, ⟨3, 1, 24⟩, ⟨3, 7, 24⟩, ⟨5, 2, 24⟩, ⟨5, 7, 24⟩, ⟨7, 0, 24⟩, ⟨7, 1, 24⟩, ⟨7, 2, 24⟩, ⟨7, 3, 24⟩, ⟨7, 5, 24⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host29 :
    fastMomentTables (maskOfNat 4905) =
      fastHostTables29 := by
  calc
    fastMomentTables (maskOfNat 4905) =
        host29Checkpoint6 :=
      fastMomentTables_eq_host29Checkpoint
    _ = fastHostTables29 := by rfl
def hostTables29 : MomentTables := mkMomentTables
  [⟨0, 1, 108⟩, ⟨1, 0, 108⟩, ⟨1, 1, 144⟩, ⟨1, 2, 108⟩, ⟨2, 1, 108⟩, ⟨2, 2, 144⟩]
  [⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨1, 8, 16⟩, ⟨2, 8, 8⟩, ⟨2, 12, 8⟩, ⟨3, 4, 8⟩, ⟨3, 5, 8⟩, ⟨3, 6, 16⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 14, 16⟩, ⟨5, 1, 8⟩, ⟨5, 3, 8⟩, ⟨5, 6, 8⟩, ⟨5, 8, 8⟩, ⟨6, 3, 16⟩, ⟨6, 5, 8⟩, ⟨6, 7, 8⟩, ⟨6, 10, 8⟩, ⟨6, 12, 8⟩, ⟨6, 14, 8⟩, ⟨7, 6, 8⟩, ⟨7, 11, 8⟩, ⟨8, 1, 16⟩, ⟨8, 2, 8⟩, ⟨8, 5, 8⟩, ⟨8, 10, 8⟩, ⟨8, 11, 8⟩, ⟨8, 14, 8⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨11, 7, 8⟩, ⟨11, 8, 8⟩, ⟨11, 13, 8⟩, ⟨11, 14, 8⟩, ⟨12, 2, 8⟩, ⟨12, 6, 8⟩, ⟨12, 13, 8⟩, ⟨12, 14, 8⟩, ⟨13, 11, 8⟩, ⟨13, 12, 8⟩, ⟨13, 14, 8⟩, ⟨14, 4, 16⟩, ⟨14, 6, 8⟩, ⟨14, 8, 8⟩, ⟨14, 11, 8⟩, ⟨14, 12, 8⟩, ⟨14, 13, 8⟩]
  [⟨0, 4, 16⟩, ⟨1, 1, 8⟩, ⟨1, 4, 8⟩, ⟨1, 8, 16⟩, ⟨2, 6, 4⟩, ⟨2, 8, 8⟩, ⟨3, 3, 8⟩, ⟨3, 4, 8⟩, ⟨3, 7, 16⟩, ⟨4, 0, 16⟩, ⟨4, 1, 8⟩, ⟨4, 3, 8⟩, ⟨4, 6, 8⟩, ⟨4, 7, 8⟩, ⟨4, 8, 8⟩, ⟨5, 6, 4⟩, ⟨5, 7, 8⟩, ⟨6, 2, 4⟩, ⟨6, 4, 8⟩, ⟨6, 5, 4⟩, ⟨7, 3, 16⟩, ⟨7, 4, 8⟩, ⟨7, 5, 8⟩, ⟨7, 7, 8⟩, ⟨7, 8, 16⟩, ⟨8, 1, 16⟩, ⟨8, 2, 8⟩, ⟨8, 4, 8⟩, ⟨8, 7, 16⟩, ⟨8, 8, 8⟩]
  []
  [⟨4, 11, 12⟩, ⟨5, 10, 12⟩, ⟨7, 11, 12⟩, ⟨8, 10, 12⟩, ⟨10, 5, 12⟩, ⟨10, 8, 12⟩, ⟨11, 4, 12⟩, ⟨11, 7, 12⟩]
  [⟨2, 8, 24⟩, ⟨3, 7, 24⟩, ⟨6, 7, 24⟩, ⟨6, 8, 24⟩, ⟨7, 3, 24⟩, ⟨7, 6, 24⟩, ⟨8, 2, 24⟩, ⟨8, 6, 24⟩]
  [⟨2, 3, 8⟩, ⟨2, 5, 8⟩, ⟨3, 2, 8⟩, ⟨3, 5, 8⟩, ⟨5, 2, 8⟩, ⟨5, 3, 8⟩]
  [⟨3, 5, 6⟩, ⟨3, 7, 6⟩, ⟨5, 3, 6⟩, ⟨5, 8, 6⟩, ⟨7, 3, 6⟩, ⟨7, 8, 6⟩, ⟨8, 5, 6⟩, ⟨8, 7, 6⟩]
  [⟨0, 7, 24⟩, ⟨1, 3, 24⟩, ⟨1, 7, 24⟩, ⟨2, 5, 24⟩, ⟨2, 7, 24⟩, ⟨3, 1, 24⟩, ⟨3, 7, 24⟩, ⟨5, 2, 24⟩, ⟨5, 7, 24⟩, ⟨7, 0, 24⟩, ⟨7, 1, 24⟩, ⟨7, 2, 24⟩, ⟨7, 3, 24⟩, ⟨7, 5, 24⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host29 : momentTables (maskOfNat 4905) = hostTables29 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host29
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host29 : targetCounts (maskOfNat 4905) = (0, 48, 288) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound29 : sosFromTables hostTables29 ≤ targetCoefficient (maskOfNat 4905) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host29]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables29, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host29 :
    sosCoefficient (maskOfNat 4905) ≤ targetCoefficient (maskOfNat 4905) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host29]
  exact hostBound29

end Erdos128.C4Certificate
