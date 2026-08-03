import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host12

namespace Erdos128.C4Certificate

def fastHostTables12 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 252⟩, ⟨1, 0, 252⟩, ⟨1, 2, 108⟩, ⟨2, 1, 108⟩]
  s20 := denseArray 15 [⟨0, 4, 48⟩, ⟨0, 5, 48⟩, ⟨1, 12, 48⟩, ⟨2, 5, 24⟩, ⟨3, 11, 48⟩, ⟨4, 0, 48⟩, ⟨5, 0, 48⟩, ⟨5, 2, 24⟩, ⟨5, 7, 24⟩, ⟨7, 5, 24⟩, ⟨10, 13, 24⟩, ⟨11, 3, 48⟩, ⟨12, 1, 48⟩, ⟨13, 10, 24⟩]
  s21 := denseArray 10 [⟨0, 6, 24⟩, ⟨1, 1, 48⟩, ⟨2, 6, 12⟩, ⟨3, 3, 48⟩, ⟨5, 6, 12⟩, ⟨6, 0, 24⟩, ⟨6, 2, 12⟩, ⟨6, 5, 12⟩]
  u40 := denseArray 16 [⟨1, 14, 12⟩, ⟨2, 13, 12⟩, ⟨4, 11, 12⟩, ⟨7, 8, 12⟩, ⟨8, 7, 12⟩, ⟨11, 4, 12⟩, ⟨13, 2, 12⟩, ⟨14, 1, 12⟩]
  u41 := denseArray 12 [⟨0, 9, 72⟩, ⟨9, 0, 72⟩]
  u43 := denseArray 10 [⟨1, 5, 144⟩, ⟨5, 1, 144⟩]
  u47 := denseArray 9 [⟨0, 0, 48⟩]
  u412 := denseArray 9 [⟨1, 1, 36⟩, ⟨2, 2, 36⟩, ⟨4, 4, 36⟩, ⟨6, 6, 36⟩]
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host12 :
    fastMomentTables (maskOfNat 60) =
      fastHostTables12 := by
  calc
    fastMomentTables (maskOfNat 60) =
        host12Checkpoint6 :=
      fastMomentTables_eq_host12Checkpoint
    _ = fastHostTables12 := by rfl
def hostTables12 : MomentTables := mkMomentTables
  [⟨0, 1, 252⟩, ⟨1, 0, 252⟩, ⟨1, 2, 108⟩, ⟨2, 1, 108⟩]
  [⟨0, 4, 48⟩, ⟨0, 5, 48⟩, ⟨1, 12, 48⟩, ⟨2, 5, 24⟩, ⟨3, 11, 48⟩, ⟨4, 0, 48⟩, ⟨5, 0, 48⟩, ⟨5, 2, 24⟩, ⟨5, 7, 24⟩, ⟨7, 5, 24⟩, ⟨10, 13, 24⟩, ⟨11, 3, 48⟩, ⟨12, 1, 48⟩, ⟨13, 10, 24⟩]
  [⟨0, 6, 24⟩, ⟨1, 1, 48⟩, ⟨2, 6, 12⟩, ⟨3, 3, 48⟩, ⟨5, 6, 12⟩, ⟨6, 0, 24⟩, ⟨6, 2, 12⟩, ⟨6, 5, 12⟩]
  [⟨1, 14, 12⟩, ⟨2, 13, 12⟩, ⟨4, 11, 12⟩, ⟨7, 8, 12⟩, ⟨8, 7, 12⟩, ⟨11, 4, 12⟩, ⟨13, 2, 12⟩, ⟨14, 1, 12⟩]
  [⟨0, 9, 72⟩, ⟨9, 0, 72⟩]
  [⟨1, 5, 144⟩, ⟨5, 1, 144⟩]
  [⟨0, 0, 48⟩]
  [⟨1, 1, 36⟩, ⟨2, 2, 36⟩, ⟨4, 4, 36⟩, ⟨6, 6, 36⟩]
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host12 : momentTables (maskOfNat 60) = hostTables12 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host12
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host12 : targetCounts (maskOfNat 60) = (0, 0, 192) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound12 : sosFromTables hostTables12 ≤ targetCoefficient (maskOfNat 60) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host12]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables12, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host12 :
    sosCoefficient (maskOfNat 60) ≤ targetCoefficient (maskOfNat 60) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host12]
  exact hostBound12

end Erdos128.C4Certificate
