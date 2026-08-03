import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host25

namespace Erdos128.C4Certificate

def fastHostTables25 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 72⟩, ⟨0, 2, 108⟩, ⟨1, 0, 72⟩, ⟨1, 2, 144⟩, ⟨2, 0, 108⟩, ⟨2, 1, 144⟩, ⟨2, 2, 72⟩]
  s20 := denseArray 15 [⟨0, 4, 8⟩, ⟨0, 6, 16⟩, ⟨0, 8, 16⟩, ⟨0, 9, 8⟩, ⟨1, 13, 16⟩, ⟨1, 14, 16⟩, ⟨2, 9, 4⟩, ⟨2, 12, 8⟩, ⟨3, 13, 16⟩, ⟨3, 14, 16⟩, ⟨4, 0, 8⟩, ⟨4, 13, 16⟩, ⟨6, 0, 16⟩, ⟨6, 6, 16⟩, ⟨7, 9, 4⟩, ⟨7, 11, 8⟩, ⟨8, 0, 16⟩, ⟨8, 8, 16⟩, ⟨9, 0, 8⟩, ⟨9, 2, 4⟩, ⟨9, 7, 4⟩, ⟨10, 13, 16⟩, ⟨11, 7, 8⟩, ⟨11, 13, 16⟩, ⟨12, 2, 8⟩, ⟨12, 13, 16⟩, ⟨13, 1, 16⟩, ⟨13, 3, 16⟩, ⟨13, 4, 16⟩, ⟨13, 10, 16⟩, ⟨13, 11, 16⟩, ⟨13, 12, 16⟩, ⟨14, 1, 16⟩, ⟨14, 3, 16⟩]
  s21 := denseArray 10 [⟨0, 9, 16⟩, ⟨1, 2, 8⟩, ⟨1, 8, 16⟩, ⟨2, 1, 8⟩, ⟨2, 4, 16⟩, ⟨2, 7, 16⟩, ⟨2, 9, 8⟩, ⟨3, 5, 8⟩, ⟨3, 7, 16⟩, ⟨4, 2, 16⟩, ⟨4, 5, 16⟩, ⟨5, 3, 8⟩, ⟨5, 4, 16⟩, ⟨5, 8, 16⟩, ⟨5, 9, 8⟩, ⟨7, 2, 16⟩, ⟨7, 3, 16⟩, ⟨8, 1, 16⟩, ⟨8, 5, 16⟩, ⟨9, 0, 16⟩, ⟨9, 2, 8⟩, ⟨9, 5, 8⟩]
  u40 := denseArray 16 [⟨3, 15, 4⟩, ⟨5, 15, 4⟩, ⟨6, 15, 4⟩, ⟨9, 15, 4⟩, ⟨10, 15, 4⟩, ⟨12, 15, 4⟩, ⟨15, 3, 4⟩, ⟨15, 5, 4⟩, ⟨15, 6, 4⟩, ⟨15, 9, 4⟩, ⟨15, 10, 4⟩, ⟨15, 12, 4⟩]
  u41 := denseArray 12 [⟨1, 11, 24⟩, ⟨2, 10, 24⟩, ⟨10, 2, 24⟩, ⟨11, 1, 24⟩]
  u43 := denseArray 10 [⟨0, 9, 48⟩, ⟨6, 6, 48⟩, ⟨9, 0, 48⟩]
  u47 := denseArray 9 [⟨1, 2, 16⟩, ⟨1, 3, 16⟩, ⟨1, 4, 16⟩, ⟨1, 5, 16⟩, ⟨1, 6, 16⟩, ⟨1, 7, 16⟩, ⟨2, 1, 16⟩, ⟨3, 1, 16⟩, ⟨4, 1, 16⟩, ⟨5, 1, 16⟩, ⟨6, 1, 16⟩, ⟨7, 1, 16⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨1, 4, 48⟩, ⟨2, 6, 48⟩, ⟨4, 1, 48⟩, ⟨6, 2, 48⟩]
  u430 := denseArray 7 [⟨1, 1, 12⟩, ⟨2, 2, 12⟩, ⟨4, 4, 12⟩, ⟨5, 5, 12⟩]

theorem fastMomentTables_host25 :
    fastMomentTables (maskOfNat 126) =
      fastHostTables25 := by
  calc
    fastMomentTables (maskOfNat 126) =
        host25Checkpoint6 :=
      fastMomentTables_eq_host25Checkpoint
    _ = fastHostTables25 := by rfl
def hostTables25 : MomentTables := mkMomentTables
  [⟨0, 1, 72⟩, ⟨0, 2, 108⟩, ⟨1, 0, 72⟩, ⟨1, 2, 144⟩, ⟨2, 0, 108⟩, ⟨2, 1, 144⟩, ⟨2, 2, 72⟩]
  [⟨0, 4, 8⟩, ⟨0, 6, 16⟩, ⟨0, 8, 16⟩, ⟨0, 9, 8⟩, ⟨1, 13, 16⟩, ⟨1, 14, 16⟩, ⟨2, 9, 4⟩, ⟨2, 12, 8⟩, ⟨3, 13, 16⟩, ⟨3, 14, 16⟩, ⟨4, 0, 8⟩, ⟨4, 13, 16⟩, ⟨6, 0, 16⟩, ⟨6, 6, 16⟩, ⟨7, 9, 4⟩, ⟨7, 11, 8⟩, ⟨8, 0, 16⟩, ⟨8, 8, 16⟩, ⟨9, 0, 8⟩, ⟨9, 2, 4⟩, ⟨9, 7, 4⟩, ⟨10, 13, 16⟩, ⟨11, 7, 8⟩, ⟨11, 13, 16⟩, ⟨12, 2, 8⟩, ⟨12, 13, 16⟩, ⟨13, 1, 16⟩, ⟨13, 3, 16⟩, ⟨13, 4, 16⟩, ⟨13, 10, 16⟩, ⟨13, 11, 16⟩, ⟨13, 12, 16⟩, ⟨14, 1, 16⟩, ⟨14, 3, 16⟩]
  [⟨0, 9, 16⟩, ⟨1, 2, 8⟩, ⟨1, 8, 16⟩, ⟨2, 1, 8⟩, ⟨2, 4, 16⟩, ⟨2, 7, 16⟩, ⟨2, 9, 8⟩, ⟨3, 5, 8⟩, ⟨3, 7, 16⟩, ⟨4, 2, 16⟩, ⟨4, 5, 16⟩, ⟨5, 3, 8⟩, ⟨5, 4, 16⟩, ⟨5, 8, 16⟩, ⟨5, 9, 8⟩, ⟨7, 2, 16⟩, ⟨7, 3, 16⟩, ⟨8, 1, 16⟩, ⟨8, 5, 16⟩, ⟨9, 0, 16⟩, ⟨9, 2, 8⟩, ⟨9, 5, 8⟩]
  [⟨3, 15, 4⟩, ⟨5, 15, 4⟩, ⟨6, 15, 4⟩, ⟨9, 15, 4⟩, ⟨10, 15, 4⟩, ⟨12, 15, 4⟩, ⟨15, 3, 4⟩, ⟨15, 5, 4⟩, ⟨15, 6, 4⟩, ⟨15, 9, 4⟩, ⟨15, 10, 4⟩, ⟨15, 12, 4⟩]
  [⟨1, 11, 24⟩, ⟨2, 10, 24⟩, ⟨10, 2, 24⟩, ⟨11, 1, 24⟩]
  [⟨0, 9, 48⟩, ⟨6, 6, 48⟩, ⟨9, 0, 48⟩]
  [⟨1, 2, 16⟩, ⟨1, 3, 16⟩, ⟨1, 4, 16⟩, ⟨1, 5, 16⟩, ⟨1, 6, 16⟩, ⟨1, 7, 16⟩, ⟨2, 1, 16⟩, ⟨3, 1, 16⟩, ⟨4, 1, 16⟩, ⟨5, 1, 16⟩, ⟨6, 1, 16⟩, ⟨7, 1, 16⟩]
  []
  [⟨1, 4, 48⟩, ⟨2, 6, 48⟩, ⟨4, 1, 48⟩, ⟨6, 2, 48⟩]
  [⟨1, 1, 12⟩, ⟨2, 2, 12⟩, ⟨4, 4, 12⟩, ⟨5, 5, 12⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host25 : momentTables (maskOfNat 126) = hostTables25 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host25
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host25 : targetCounts (maskOfNat 126) = (16, 0, 288) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound25 : sosFromTables hostTables25 ≤ targetCoefficient (maskOfNat 126) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host25]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables25, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host25 :
    sosCoefficient (maskOfNat 126) ≤ targetCoefficient (maskOfNat 126) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host25]
  exact hostBound25

end Erdos128.C4Certificate
