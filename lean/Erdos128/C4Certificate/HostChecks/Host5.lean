import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host5

namespace Erdos128.C4Certificate

def fastHostTables5 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 144⟩, ⟨0, 1, 144⟩, ⟨0, 2, 72⟩, ⟨1, 0, 144⟩, ⟨1, 1, 144⟩, ⟨2, 0, 72⟩]
  s20 := denseArray 15 [⟨0, 0, 16⟩, ⟨0, 1, 16⟩, ⟨0, 2, 16⟩, ⟨0, 3, 16⟩, ⟨0, 6, 8⟩, ⟨0, 7, 16⟩, ⟨0, 8, 8⟩, ⟨0, 10, 8⟩, ⟨0, 11, 16⟩, ⟨0, 12, 16⟩, ⟨0, 14, 8⟩, ⟨1, 0, 16⟩, ⟨1, 1, 32⟩, ⟨1, 3, 16⟩, ⟨1, 4, 16⟩, ⟨1, 10, 16⟩, ⟨1, 11, 16⟩, ⟨2, 0, 16⟩, ⟨3, 0, 16⟩, ⟨3, 1, 16⟩, ⟨3, 3, 32⟩, ⟨3, 4, 16⟩, ⟨3, 10, 16⟩, ⟨3, 12, 16⟩, ⟨4, 1, 16⟩, ⟨4, 3, 16⟩, ⟨6, 0, 8⟩, ⟨7, 0, 16⟩, ⟨8, 0, 8⟩, ⟨10, 0, 8⟩, ⟨10, 1, 16⟩, ⟨10, 3, 16⟩, ⟨10, 10, 16⟩, ⟨11, 0, 16⟩, ⟨11, 1, 16⟩, ⟨12, 0, 16⟩, ⟨12, 3, 16⟩, ⟨14, 0, 8⟩]
  s21 := denseArray 10 [⟨0, 1, 16⟩, ⟨0, 3, 16⟩, ⟨0, 4, 8⟩, ⟨0, 7, 8⟩, ⟨0, 8, 8⟩, ⟨1, 0, 16⟩, ⟨1, 3, 16⟩, ⟨3, 0, 16⟩, ⟨3, 1, 16⟩, ⟨4, 0, 8⟩, ⟨7, 0, 8⟩, ⟨8, 0, 8⟩]
  u40 := denseArray 16 [⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨1, 4, 4⟩, ⟨1, 5, 4⟩, ⟨1, 8, 4⟩, ⟨1, 9, 4⟩, ⟨2, 1, 4⟩, ⟨2, 3, 4⟩, ⟨2, 4, 4⟩, ⟨2, 6, 4⟩, ⟨2, 8, 4⟩, ⟨2, 10, 4⟩, ⟨3, 1, 4⟩, ⟨3, 2, 4⟩, ⟨4, 1, 4⟩, ⟨4, 2, 4⟩, ⟨4, 5, 4⟩, ⟨4, 6, 4⟩, ⟨4, 8, 4⟩, ⟨4, 12, 4⟩, ⟨5, 1, 4⟩, ⟨5, 4, 4⟩, ⟨6, 2, 4⟩, ⟨6, 4, 4⟩, ⟨8, 1, 4⟩, ⟨8, 2, 4⟩, ⟨8, 4, 4⟩, ⟨8, 9, 4⟩, ⟨8, 10, 4⟩, ⟨8, 12, 4⟩, ⟨9, 1, 4⟩, ⟨9, 8, 4⟩, ⟨10, 2, 4⟩, ⟨10, 8, 4⟩, ⟨12, 4, 4⟩, ⟨12, 8, 4⟩]
  u41 := denseArray 12 [⟨0, 1, 24⟩, ⟨0, 2, 24⟩, ⟨0, 4, 24⟩, ⟨0, 5, 24⟩, ⟨0, 7, 24⟩, ⟨0, 8, 24⟩, ⟨1, 0, 24⟩, ⟨1, 2, 24⟩, ⟨2, 0, 24⟩, ⟨2, 1, 24⟩, ⟨4, 0, 24⟩, ⟨5, 0, 24⟩, ⟨7, 0, 24⟩, ⟨8, 0, 24⟩]
  u43 := denseArray 10 [⟨0, 2, 48⟩, ⟨0, 3, 48⟩, ⟨2, 0, 48⟩, ⟨3, 0, 48⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨0, 0, 48⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host5 :
    fastMomentTables (maskOfNat 20496) =
      fastHostTables5 := by
  calc
    fastMomentTables (maskOfNat 20496) =
        host5Checkpoint6 :=
      fastMomentTables_eq_host5Checkpoint
    _ = fastHostTables5 := by rfl
def hostTables5 : MomentTables := mkMomentTables
  [⟨0, 0, 144⟩, ⟨0, 1, 144⟩, ⟨0, 2, 72⟩, ⟨1, 0, 144⟩, ⟨1, 1, 144⟩, ⟨2, 0, 72⟩]
  [⟨0, 0, 16⟩, ⟨0, 1, 16⟩, ⟨0, 2, 16⟩, ⟨0, 3, 16⟩, ⟨0, 6, 8⟩, ⟨0, 7, 16⟩, ⟨0, 8, 8⟩, ⟨0, 10, 8⟩, ⟨0, 11, 16⟩, ⟨0, 12, 16⟩, ⟨0, 14, 8⟩, ⟨1, 0, 16⟩, ⟨1, 1, 32⟩, ⟨1, 3, 16⟩, ⟨1, 4, 16⟩, ⟨1, 10, 16⟩, ⟨1, 11, 16⟩, ⟨2, 0, 16⟩, ⟨3, 0, 16⟩, ⟨3, 1, 16⟩, ⟨3, 3, 32⟩, ⟨3, 4, 16⟩, ⟨3, 10, 16⟩, ⟨3, 12, 16⟩, ⟨4, 1, 16⟩, ⟨4, 3, 16⟩, ⟨6, 0, 8⟩, ⟨7, 0, 16⟩, ⟨8, 0, 8⟩, ⟨10, 0, 8⟩, ⟨10, 1, 16⟩, ⟨10, 3, 16⟩, ⟨10, 10, 16⟩, ⟨11, 0, 16⟩, ⟨11, 1, 16⟩, ⟨12, 0, 16⟩, ⟨12, 3, 16⟩, ⟨14, 0, 8⟩]
  [⟨0, 1, 16⟩, ⟨0, 3, 16⟩, ⟨0, 4, 8⟩, ⟨0, 7, 8⟩, ⟨0, 8, 8⟩, ⟨1, 0, 16⟩, ⟨1, 3, 16⟩, ⟨3, 0, 16⟩, ⟨3, 1, 16⟩, ⟨4, 0, 8⟩, ⟨7, 0, 8⟩, ⟨8, 0, 8⟩]
  [⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨1, 4, 4⟩, ⟨1, 5, 4⟩, ⟨1, 8, 4⟩, ⟨1, 9, 4⟩, ⟨2, 1, 4⟩, ⟨2, 3, 4⟩, ⟨2, 4, 4⟩, ⟨2, 6, 4⟩, ⟨2, 8, 4⟩, ⟨2, 10, 4⟩, ⟨3, 1, 4⟩, ⟨3, 2, 4⟩, ⟨4, 1, 4⟩, ⟨4, 2, 4⟩, ⟨4, 5, 4⟩, ⟨4, 6, 4⟩, ⟨4, 8, 4⟩, ⟨4, 12, 4⟩, ⟨5, 1, 4⟩, ⟨5, 4, 4⟩, ⟨6, 2, 4⟩, ⟨6, 4, 4⟩, ⟨8, 1, 4⟩, ⟨8, 2, 4⟩, ⟨8, 4, 4⟩, ⟨8, 9, 4⟩, ⟨8, 10, 4⟩, ⟨8, 12, 4⟩, ⟨9, 1, 4⟩, ⟨9, 8, 4⟩, ⟨10, 2, 4⟩, ⟨10, 8, 4⟩, ⟨12, 4, 4⟩, ⟨12, 8, 4⟩]
  [⟨0, 1, 24⟩, ⟨0, 2, 24⟩, ⟨0, 4, 24⟩, ⟨0, 5, 24⟩, ⟨0, 7, 24⟩, ⟨0, 8, 24⟩, ⟨1, 0, 24⟩, ⟨1, 2, 24⟩, ⟨2, 0, 24⟩, ⟨2, 1, 24⟩, ⟨4, 0, 24⟩, ⟨5, 0, 24⟩, ⟨7, 0, 24⟩, ⟨8, 0, 24⟩]
  [⟨0, 2, 48⟩, ⟨0, 3, 48⟩, ⟨2, 0, 48⟩, ⟨3, 0, 48⟩]
  []
  []
  [⟨0, 0, 48⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host5 : momentTables (maskOfNat 20496) = hostTables5 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host5
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host5 : targetCounts (maskOfNat 20496) = (0, 0, 144) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound5 : sosFromTables hostTables5 ≤ targetCoefficient (maskOfNat 20496) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host5]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables5, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host5 :
    sosCoefficient (maskOfNat 20496) ≤ targetCoefficient (maskOfNat 20496) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host5]
  exact hostBound5

end Erdos128.C4Certificate
