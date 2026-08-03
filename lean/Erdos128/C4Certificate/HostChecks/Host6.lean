import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host6

namespace Erdos128.C4Certificate

def fastHostTables6 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 144⟩, ⟨0, 1, 180⟩, ⟨1, 0, 180⟩, ⟨1, 1, 144⟩, ⟨1, 2, 36⟩, ⟨2, 1, 36⟩]
  s20 := denseArray 15 [⟨0, 1, 24⟩, ⟨0, 3, 24⟩, ⟨0, 4, 16⟩, ⟨0, 5, 32⟩, ⟨1, 0, 24⟩, ⟨1, 1, 16⟩, ⟨1, 3, 32⟩, ⟨1, 5, 16⟩, ⟨1, 7, 8⟩, ⟨1, 10, 16⟩, ⟨1, 12, 16⟩, ⟨2, 3, 8⟩, ⟨2, 10, 4⟩, ⟨3, 0, 24⟩, ⟨3, 1, 32⟩, ⟨3, 2, 8⟩, ⟨3, 3, 16⟩, ⟨3, 5, 16⟩, ⟨3, 10, 16⟩, ⟨3, 11, 16⟩, ⟨4, 0, 16⟩, ⟨4, 10, 8⟩, ⟨5, 0, 32⟩, ⟨5, 1, 16⟩, ⟨5, 3, 16⟩, ⟨7, 1, 8⟩, ⟨7, 10, 4⟩, ⟨10, 1, 16⟩, ⟨10, 2, 4⟩, ⟨10, 3, 16⟩, ⟨10, 4, 8⟩, ⟨10, 7, 4⟩, ⟨10, 11, 8⟩, ⟨10, 12, 8⟩, ⟨11, 3, 16⟩, ⟨11, 10, 8⟩, ⟨12, 1, 16⟩, ⟨12, 10, 8⟩]
  s21 := denseArray 10 [⟨0, 0, 16⟩, ⟨0, 1, 16⟩, ⟨0, 3, 16⟩, ⟨0, 6, 16⟩, ⟨1, 0, 16⟩, ⟨1, 6, 8⟩, ⟨3, 0, 16⟩, ⟨3, 6, 8⟩, ⟨6, 0, 16⟩, ⟨6, 1, 8⟩, ⟨6, 3, 8⟩]
  u40 := denseArray 16 [⟨1, 6, 4⟩, ⟨1, 10, 4⟩, ⟨1, 12, 4⟩, ⟨2, 5, 4⟩, ⟨2, 9, 4⟩, ⟨2, 12, 4⟩, ⟨3, 4, 4⟩, ⟨3, 8, 4⟩, ⟨4, 3, 4⟩, ⟨4, 9, 4⟩, ⟨4, 10, 4⟩, ⟨5, 2, 4⟩, ⟨5, 8, 4⟩, ⟨6, 1, 4⟩, ⟨6, 8, 4⟩, ⟨8, 3, 4⟩, ⟨8, 5, 4⟩, ⟨8, 6, 4⟩, ⟨9, 2, 4⟩, ⟨9, 4, 4⟩, ⟨10, 1, 4⟩, ⟨10, 4, 4⟩, ⟨12, 1, 4⟩, ⟨12, 2, 4⟩]
  u41 := denseArray 12 [⟨0, 3, 24⟩, ⟨0, 6, 24⟩, ⟨0, 9, 24⟩, ⟨1, 3, 24⟩, ⟨1, 6, 24⟩, ⟨2, 3, 24⟩, ⟨2, 6, 24⟩, ⟨3, 0, 24⟩, ⟨3, 1, 24⟩, ⟨3, 2, 24⟩, ⟨3, 3, 24⟩, ⟨6, 0, 24⟩, ⟨6, 1, 24⟩, ⟨6, 2, 24⟩, ⟨6, 6, 24⟩, ⟨9, 0, 24⟩]
  u43 := denseArray 10 [⟨0, 0, 48⟩, ⟨0, 5, 48⟩, ⟨5, 0, 48⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨0, 1, 12⟩, ⟨0, 2, 12⟩, ⟨0, 4, 12⟩, ⟨0, 6, 12⟩, ⟨1, 0, 12⟩, ⟨2, 0, 12⟩, ⟨4, 0, 12⟩, ⟨6, 0, 12⟩]
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host6 :
    fastMomentTables (maskOfNat 6400) =
      fastHostTables6 := by
  calc
    fastMomentTables (maskOfNat 6400) =
        host6Checkpoint6 :=
      fastMomentTables_eq_host6Checkpoint
    _ = fastHostTables6 := by rfl
def hostTables6 : MomentTables := mkMomentTables
  [⟨0, 0, 144⟩, ⟨0, 1, 180⟩, ⟨1, 0, 180⟩, ⟨1, 1, 144⟩, ⟨1, 2, 36⟩, ⟨2, 1, 36⟩]
  [⟨0, 1, 24⟩, ⟨0, 3, 24⟩, ⟨0, 4, 16⟩, ⟨0, 5, 32⟩, ⟨1, 0, 24⟩, ⟨1, 1, 16⟩, ⟨1, 3, 32⟩, ⟨1, 5, 16⟩, ⟨1, 7, 8⟩, ⟨1, 10, 16⟩, ⟨1, 12, 16⟩, ⟨2, 3, 8⟩, ⟨2, 10, 4⟩, ⟨3, 0, 24⟩, ⟨3, 1, 32⟩, ⟨3, 2, 8⟩, ⟨3, 3, 16⟩, ⟨3, 5, 16⟩, ⟨3, 10, 16⟩, ⟨3, 11, 16⟩, ⟨4, 0, 16⟩, ⟨4, 10, 8⟩, ⟨5, 0, 32⟩, ⟨5, 1, 16⟩, ⟨5, 3, 16⟩, ⟨7, 1, 8⟩, ⟨7, 10, 4⟩, ⟨10, 1, 16⟩, ⟨10, 2, 4⟩, ⟨10, 3, 16⟩, ⟨10, 4, 8⟩, ⟨10, 7, 4⟩, ⟨10, 11, 8⟩, ⟨10, 12, 8⟩, ⟨11, 3, 16⟩, ⟨11, 10, 8⟩, ⟨12, 1, 16⟩, ⟨12, 10, 8⟩]
  [⟨0, 0, 16⟩, ⟨0, 1, 16⟩, ⟨0, 3, 16⟩, ⟨0, 6, 16⟩, ⟨1, 0, 16⟩, ⟨1, 6, 8⟩, ⟨3, 0, 16⟩, ⟨3, 6, 8⟩, ⟨6, 0, 16⟩, ⟨6, 1, 8⟩, ⟨6, 3, 8⟩]
  [⟨1, 6, 4⟩, ⟨1, 10, 4⟩, ⟨1, 12, 4⟩, ⟨2, 5, 4⟩, ⟨2, 9, 4⟩, ⟨2, 12, 4⟩, ⟨3, 4, 4⟩, ⟨3, 8, 4⟩, ⟨4, 3, 4⟩, ⟨4, 9, 4⟩, ⟨4, 10, 4⟩, ⟨5, 2, 4⟩, ⟨5, 8, 4⟩, ⟨6, 1, 4⟩, ⟨6, 8, 4⟩, ⟨8, 3, 4⟩, ⟨8, 5, 4⟩, ⟨8, 6, 4⟩, ⟨9, 2, 4⟩, ⟨9, 4, 4⟩, ⟨10, 1, 4⟩, ⟨10, 4, 4⟩, ⟨12, 1, 4⟩, ⟨12, 2, 4⟩]
  [⟨0, 3, 24⟩, ⟨0, 6, 24⟩, ⟨0, 9, 24⟩, ⟨1, 3, 24⟩, ⟨1, 6, 24⟩, ⟨2, 3, 24⟩, ⟨2, 6, 24⟩, ⟨3, 0, 24⟩, ⟨3, 1, 24⟩, ⟨3, 2, 24⟩, ⟨3, 3, 24⟩, ⟨6, 0, 24⟩, ⟨6, 1, 24⟩, ⟨6, 2, 24⟩, ⟨6, 6, 24⟩, ⟨9, 0, 24⟩]
  [⟨0, 0, 48⟩, ⟨0, 5, 48⟩, ⟨5, 0, 48⟩]
  []
  [⟨0, 1, 12⟩, ⟨0, 2, 12⟩, ⟨0, 4, 12⟩, ⟨0, 6, 12⟩, ⟨1, 0, 12⟩, ⟨2, 0, 12⟩, ⟨4, 0, 12⟩, ⟨6, 0, 12⟩]
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host6 : momentTables (maskOfNat 6400) = hostTables6 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host6
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host6 : targetCounts (maskOfNat 6400) = (0, 0, 144) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound6 : sosFromTables hostTables6 ≤ targetCoefficient (maskOfNat 6400) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host6]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables6, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host6 :
    sosCoefficient (maskOfNat 6400) ≤ targetCoefficient (maskOfNat 6400) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host6]
  exact hostBound6

end Erdos128.C4Certificate
