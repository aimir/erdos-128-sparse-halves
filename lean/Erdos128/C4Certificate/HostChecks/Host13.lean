import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host13

namespace Erdos128.C4Certificate

def fastHostTables13 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 144⟩, ⟨0, 1, 72⟩, ⟨1, 0, 72⟩, ⟨1, 1, 288⟩, ⟨1, 2, 72⟩, ⟨2, 1, 72⟩]
  s20 := denseArray 15 [⟨1, 3, 48⟩, ⟨1, 4, 16⟩, ⟨1, 5, 16⟩, ⟨1, 7, 16⟩, ⟨1, 12, 16⟩, ⟨2, 3, 16⟩, ⟨3, 1, 48⟩, ⟨3, 2, 16⟩, ⟨3, 4, 16⟩, ⟨3, 5, 16⟩, ⟨3, 11, 16⟩, ⟨4, 1, 16⟩, ⟨4, 3, 16⟩, ⟨5, 1, 16⟩, ⟨5, 3, 16⟩, ⟨5, 10, 32⟩, ⟨5, 11, 16⟩, ⟨5, 12, 16⟩, ⟨6, 10, 8⟩, ⟨7, 1, 16⟩, ⟨8, 10, 8⟩, ⟨10, 5, 32⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨10, 14, 8⟩, ⟨11, 3, 16⟩, ⟨11, 5, 16⟩, ⟨12, 1, 16⟩, ⟨12, 5, 16⟩, ⟨14, 10, 8⟩]
  s21 := denseArray 10 [⟨0, 0, 16⟩, ⟨0, 1, 16⟩, ⟨0, 3, 16⟩, ⟨0, 6, 8⟩, ⟨1, 0, 16⟩, ⟨1, 3, 16⟩, ⟨3, 0, 16⟩, ⟨3, 1, 16⟩, ⟨4, 6, 8⟩, ⟨6, 0, 8⟩, ⟨6, 4, 8⟩, ⟨6, 6, 16⟩, ⟨6, 7, 8⟩, ⟨6, 8, 8⟩, ⟨7, 6, 8⟩, ⟨8, 6, 8⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨3, 6, 24⟩, ⟨3, 7, 24⟩, ⟨3, 8, 24⟩, ⟨3, 9, 24⟩, ⟨4, 6, 24⟩, ⟨5, 6, 24⟩, ⟨6, 3, 24⟩, ⟨6, 4, 24⟩, ⟨6, 5, 24⟩, ⟨6, 9, 24⟩, ⟨7, 3, 24⟩, ⟨8, 3, 24⟩, ⟨9, 3, 24⟩, ⟨9, 6, 24⟩]
  u43 := denseArray 10 [⟨2, 5, 48⟩, ⟨3, 5, 48⟩, ⟨5, 2, 48⟩, ⟨5, 3, 48⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨0, 1, 12⟩, ⟨0, 2, 12⟩, ⟨0, 4, 12⟩, ⟨0, 6, 12⟩, ⟨1, 0, 12⟩, ⟨1, 6, 12⟩, ⟨2, 0, 12⟩, ⟨2, 4, 12⟩, ⟨4, 0, 12⟩, ⟨4, 2, 12⟩, ⟨6, 0, 12⟩, ⟨6, 1, 12⟩]
  u413 := denseArray 8 [⟨0, 0, 48⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host13 :
    fastMomentTables (maskOfNat 20528) =
      fastHostTables13 := by
  calc
    fastMomentTables (maskOfNat 20528) =
        host13Checkpoint6 :=
      fastMomentTables_eq_host13Checkpoint
    _ = fastHostTables13 := by rfl
def hostTables13 : MomentTables := mkMomentTables
  [⟨0, 0, 144⟩, ⟨0, 1, 72⟩, ⟨1, 0, 72⟩, ⟨1, 1, 288⟩, ⟨1, 2, 72⟩, ⟨2, 1, 72⟩]
  [⟨1, 3, 48⟩, ⟨1, 4, 16⟩, ⟨1, 5, 16⟩, ⟨1, 7, 16⟩, ⟨1, 12, 16⟩, ⟨2, 3, 16⟩, ⟨3, 1, 48⟩, ⟨3, 2, 16⟩, ⟨3, 4, 16⟩, ⟨3, 5, 16⟩, ⟨3, 11, 16⟩, ⟨4, 1, 16⟩, ⟨4, 3, 16⟩, ⟨5, 1, 16⟩, ⟨5, 3, 16⟩, ⟨5, 10, 32⟩, ⟨5, 11, 16⟩, ⟨5, 12, 16⟩, ⟨6, 10, 8⟩, ⟨7, 1, 16⟩, ⟨8, 10, 8⟩, ⟨10, 5, 32⟩, ⟨10, 6, 8⟩, ⟨10, 8, 8⟩, ⟨10, 14, 8⟩, ⟨11, 3, 16⟩, ⟨11, 5, 16⟩, ⟨12, 1, 16⟩, ⟨12, 5, 16⟩, ⟨14, 10, 8⟩]
  [⟨0, 0, 16⟩, ⟨0, 1, 16⟩, ⟨0, 3, 16⟩, ⟨0, 6, 8⟩, ⟨1, 0, 16⟩, ⟨1, 3, 16⟩, ⟨3, 0, 16⟩, ⟨3, 1, 16⟩, ⟨4, 6, 8⟩, ⟨6, 0, 8⟩, ⟨6, 4, 8⟩, ⟨6, 6, 16⟩, ⟨6, 7, 8⟩, ⟨6, 8, 8⟩, ⟨7, 6, 8⟩, ⟨8, 6, 8⟩]
  []
  [⟨3, 6, 24⟩, ⟨3, 7, 24⟩, ⟨3, 8, 24⟩, ⟨3, 9, 24⟩, ⟨4, 6, 24⟩, ⟨5, 6, 24⟩, ⟨6, 3, 24⟩, ⟨6, 4, 24⟩, ⟨6, 5, 24⟩, ⟨6, 9, 24⟩, ⟨7, 3, 24⟩, ⟨8, 3, 24⟩, ⟨9, 3, 24⟩, ⟨9, 6, 24⟩]
  [⟨2, 5, 48⟩, ⟨3, 5, 48⟩, ⟨5, 2, 48⟩, ⟨5, 3, 48⟩]
  []
  [⟨0, 1, 12⟩, ⟨0, 2, 12⟩, ⟨0, 4, 12⟩, ⟨0, 6, 12⟩, ⟨1, 0, 12⟩, ⟨1, 6, 12⟩, ⟨2, 0, 12⟩, ⟨2, 4, 12⟩, ⟨4, 0, 12⟩, ⟨4, 2, 12⟩, ⟨6, 0, 12⟩, ⟨6, 1, 12⟩]
  [⟨0, 0, 48⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host13 : momentTables (maskOfNat 20528) = hostTables13 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host13
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host13 : targetCounts (maskOfNat 20528) = (0, 48, 192) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound13 : sosFromTables hostTables13 ≤ targetCoefficient (maskOfNat 20528) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host13]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables13, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host13 :
    sosCoefficient (maskOfNat 20528) ≤ targetCoefficient (maskOfNat 20528) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host13]
  exact hostBound13

end Erdos128.C4Certificate
