import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host4

namespace Erdos128.C4Certificate

def fastHostTables4 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 1, 216⟩, ⟨0, 2, 108⟩, ⟨1, 0, 216⟩, ⟨2, 0, 108⟩]
  s20 := denseArray 15 [⟨0, 1, 24⟩, ⟨0, 3, 24⟩, ⟨0, 4, 48⟩, ⟨0, 10, 24⟩, ⟨0, 11, 48⟩, ⟨0, 12, 48⟩, ⟨0, 13, 24⟩, ⟨1, 0, 24⟩, ⟨1, 2, 24⟩, ⟨2, 1, 24⟩, ⟨3, 0, 24⟩, ⟨3, 7, 24⟩, ⟨4, 0, 48⟩, ⟨7, 3, 24⟩, ⟨10, 0, 24⟩, ⟨11, 0, 48⟩, ⟨12, 0, 48⟩, ⟨13, 0, 24⟩]
  s21 := denseArray 10 [⟨0, 2, 12⟩, ⟨0, 5, 12⟩, ⟨1, 1, 48⟩, ⟨2, 0, 12⟩, ⟨3, 3, 48⟩, ⟨5, 0, 12⟩]
  u40 := denseArray 16 [⟨0, 3, 12⟩, ⟨0, 5, 12⟩, ⟨0, 6, 12⟩, ⟨0, 7, 12⟩, ⟨0, 9, 12⟩, ⟨0, 10, 12⟩, ⟨0, 11, 12⟩, ⟨0, 12, 12⟩, ⟨0, 13, 12⟩, ⟨0, 14, 12⟩, ⟨3, 0, 12⟩, ⟨5, 0, 12⟩, ⟨6, 0, 12⟩, ⟨7, 0, 12⟩, ⟨9, 0, 12⟩, ⟨10, 0, 12⟩, ⟨11, 0, 12⟩, ⟨12, 0, 12⟩, ⟨13, 0, 12⟩, ⟨14, 0, 12⟩]
  u41 := denseArray 12 [⟨1, 1, 72⟩, ⟨2, 2, 72⟩]
  u43 := denseArray 10 [⟨0, 1, 144⟩, ⟨1, 0, 144⟩]
  u47 := denseArray 9 [⟨0, 0, 48⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host4 :
    fastMomentTables (maskOfNat 28) =
      fastHostTables4 := by
  calc
    fastMomentTables (maskOfNat 28) =
        host4Checkpoint6 :=
      fastMomentTables_eq_host4Checkpoint
    _ = fastHostTables4 := by rfl
def hostTables4 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 1, 216⟩, ⟨0, 2, 108⟩, ⟨1, 0, 216⟩, ⟨2, 0, 108⟩]
  [⟨0, 1, 24⟩, ⟨0, 3, 24⟩, ⟨0, 4, 48⟩, ⟨0, 10, 24⟩, ⟨0, 11, 48⟩, ⟨0, 12, 48⟩, ⟨0, 13, 24⟩, ⟨1, 0, 24⟩, ⟨1, 2, 24⟩, ⟨2, 1, 24⟩, ⟨3, 0, 24⟩, ⟨3, 7, 24⟩, ⟨4, 0, 48⟩, ⟨7, 3, 24⟩, ⟨10, 0, 24⟩, ⟨11, 0, 48⟩, ⟨12, 0, 48⟩, ⟨13, 0, 24⟩]
  [⟨0, 2, 12⟩, ⟨0, 5, 12⟩, ⟨1, 1, 48⟩, ⟨2, 0, 12⟩, ⟨3, 3, 48⟩, ⟨5, 0, 12⟩]
  [⟨0, 3, 12⟩, ⟨0, 5, 12⟩, ⟨0, 6, 12⟩, ⟨0, 7, 12⟩, ⟨0, 9, 12⟩, ⟨0, 10, 12⟩, ⟨0, 11, 12⟩, ⟨0, 12, 12⟩, ⟨0, 13, 12⟩, ⟨0, 14, 12⟩, ⟨3, 0, 12⟩, ⟨5, 0, 12⟩, ⟨6, 0, 12⟩, ⟨7, 0, 12⟩, ⟨9, 0, 12⟩, ⟨10, 0, 12⟩, ⟨11, 0, 12⟩, ⟨12, 0, 12⟩, ⟨13, 0, 12⟩, ⟨14, 0, 12⟩]
  [⟨1, 1, 72⟩, ⟨2, 2, 72⟩]
  [⟨0, 1, 144⟩, ⟨1, 0, 144⟩]
  [⟨0, 0, 48⟩]
  []
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host4 : momentTables (maskOfNat 28) = hostTables4 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host4
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host4 : targetCounts (maskOfNat 28) = (0, 0, 144) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound4 : sosFromTables hostTables4 ≤ targetCoefficient (maskOfNat 28) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host4]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables4, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host4 :
    sosCoefficient (maskOfNat 28) ≤ targetCoefficient (maskOfNat 28) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host4]
  exact hostBound4

end Erdos128.C4Certificate
