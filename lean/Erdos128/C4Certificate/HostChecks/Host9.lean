import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host9

namespace Erdos128.C4Certificate

def fastHostTables9 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 144⟩, ⟨0, 2, 216⟩, ⟨1, 0, 144⟩, ⟨2, 0, 216⟩]
  s20 := denseArray 15 [⟨0, 4, 48⟩, ⟨0, 11, 48⟩, ⟨0, 12, 48⟩, ⟨0, 13, 96⟩, ⟨2, 2, 24⟩, ⟨4, 0, 48⟩, ⟨7, 7, 24⟩, ⟨11, 0, 48⟩, ⟨12, 0, 48⟩, ⟨13, 0, 96⟩]
  s21 := denseArray 10 [⟨1, 2, 48⟩, ⟨2, 1, 48⟩, ⟨3, 5, 48⟩, ⟨5, 3, 48⟩]
  u40 := denseArray 16 [⟨0, 7, 24⟩, ⟨0, 11, 24⟩, ⟨0, 13, 24⟩, ⟨0, 14, 24⟩, ⟨0, 15, 24⟩, ⟨7, 0, 24⟩, ⟨11, 0, 24⟩, ⟨13, 0, 24⟩, ⟨14, 0, 24⟩, ⟨15, 0, 24⟩]
  u41 := denseArray 12 []
  u43 := denseArray 10 [⟨1, 1, 288⟩]
  u47 := denseArray 9 [⟨0, 1, 96⟩, ⟨1, 0, 96⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host9 :
    fastMomentTables (maskOfNat 10512) =
      fastHostTables9 := by
  calc
    fastMomentTables (maskOfNat 10512) =
        host9Checkpoint6 :=
      fastMomentTables_eq_host9Checkpoint
    _ = fastHostTables9 := by rfl
def hostTables9 : MomentTables := mkMomentTables
  [⟨0, 1, 144⟩, ⟨0, 2, 216⟩, ⟨1, 0, 144⟩, ⟨2, 0, 216⟩]
  [⟨0, 4, 48⟩, ⟨0, 11, 48⟩, ⟨0, 12, 48⟩, ⟨0, 13, 96⟩, ⟨2, 2, 24⟩, ⟨4, 0, 48⟩, ⟨7, 7, 24⟩, ⟨11, 0, 48⟩, ⟨12, 0, 48⟩, ⟨13, 0, 96⟩]
  [⟨1, 2, 48⟩, ⟨2, 1, 48⟩, ⟨3, 5, 48⟩, ⟨5, 3, 48⟩]
  [⟨0, 7, 24⟩, ⟨0, 11, 24⟩, ⟨0, 13, 24⟩, ⟨0, 14, 24⟩, ⟨0, 15, 24⟩, ⟨7, 0, 24⟩, ⟨11, 0, 24⟩, ⟨13, 0, 24⟩, ⟨14, 0, 24⟩, ⟨15, 0, 24⟩]
  []
  [⟨1, 1, 288⟩]
  [⟨0, 1, 96⟩, ⟨1, 0, 96⟩]
  []
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host9 : momentTables (maskOfNat 10512) = hostTables9 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host9
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host9 : targetCounts (maskOfNat 10512) = (0, 0, 192) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound9 : sosFromTables hostTables9 ≤ targetCoefficient (maskOfNat 10512) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host9]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables9, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host9 :
    sosCoefficient (maskOfNat 10512) ≤ targetCoefficient (maskOfNat 10512) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host9]
  exact hostBound9

end Erdos128.C4Certificate
