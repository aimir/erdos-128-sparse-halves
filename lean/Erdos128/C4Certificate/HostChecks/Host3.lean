import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host3

namespace Erdos128.C4Certificate

def fastHostTables3 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 216⟩, ⟨0, 1, 216⟩, ⟨0, 2, 36⟩, ⟨1, 0, 216⟩, ⟨2, 0, 36⟩]
  s20 := denseArray 15 [⟨0, 0, 48⟩, ⟨0, 1, 48⟩, ⟨0, 2, 12⟩, ⟨0, 3, 48⟩, ⟨0, 4, 24⟩, ⟨0, 7, 12⟩, ⟨0, 10, 48⟩, ⟨0, 11, 24⟩, ⟨0, 12, 24⟩, ⟨1, 0, 48⟩, ⟨1, 1, 48⟩, ⟨2, 0, 12⟩, ⟨3, 0, 48⟩, ⟨3, 3, 48⟩, ⟨4, 0, 24⟩, ⟨7, 0, 12⟩, ⟨10, 0, 48⟩, ⟨11, 0, 24⟩, ⟨12, 0, 24⟩]
  s21 := denseArray 10 [⟨0, 1, 24⟩, ⟨0, 3, 24⟩, ⟨1, 0, 24⟩, ⟨3, 0, 24⟩]
  u40 := denseArray 16 [⟨0, 1, 12⟩, ⟨0, 2, 12⟩, ⟨0, 3, 12⟩, ⟨0, 4, 12⟩, ⟨0, 5, 12⟩, ⟨0, 6, 12⟩, ⟨0, 8, 12⟩, ⟨0, 9, 12⟩, ⟨0, 10, 12⟩, ⟨0, 12, 12⟩, ⟨1, 0, 12⟩, ⟨1, 1, 12⟩, ⟨2, 0, 12⟩, ⟨2, 2, 12⟩, ⟨3, 0, 12⟩, ⟨4, 0, 12⟩, ⟨4, 4, 12⟩, ⟨5, 0, 12⟩, ⟨6, 0, 12⟩, ⟨8, 0, 12⟩, ⟨8, 8, 12⟩, ⟨9, 0, 12⟩, ⟨10, 0, 12⟩, ⟨12, 0, 12⟩]
  u41 := denseArray 12 [⟨0, 1, 72⟩, ⟨0, 2, 72⟩, ⟨1, 0, 72⟩, ⟨2, 0, 72⟩]
  u43 := denseArray 10 [⟨0, 0, 144⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host3 :
    fastMomentTables (maskOfNat 96) =
      fastHostTables3 := by
  calc
    fastMomentTables (maskOfNat 96) =
        host3Checkpoint6 :=
      fastMomentTables_eq_host3Checkpoint
    _ = fastHostTables3 := by rfl
def hostTables3 : MomentTables := mkMomentTables
  [⟨0, 0, 216⟩, ⟨0, 1, 216⟩, ⟨0, 2, 36⟩, ⟨1, 0, 216⟩, ⟨2, 0, 36⟩]
  [⟨0, 0, 48⟩, ⟨0, 1, 48⟩, ⟨0, 2, 12⟩, ⟨0, 3, 48⟩, ⟨0, 4, 24⟩, ⟨0, 7, 12⟩, ⟨0, 10, 48⟩, ⟨0, 11, 24⟩, ⟨0, 12, 24⟩, ⟨1, 0, 48⟩, ⟨1, 1, 48⟩, ⟨2, 0, 12⟩, ⟨3, 0, 48⟩, ⟨3, 3, 48⟩, ⟨4, 0, 24⟩, ⟨7, 0, 12⟩, ⟨10, 0, 48⟩, ⟨11, 0, 24⟩, ⟨12, 0, 24⟩]
  [⟨0, 1, 24⟩, ⟨0, 3, 24⟩, ⟨1, 0, 24⟩, ⟨3, 0, 24⟩]
  [⟨0, 1, 12⟩, ⟨0, 2, 12⟩, ⟨0, 3, 12⟩, ⟨0, 4, 12⟩, ⟨0, 5, 12⟩, ⟨0, 6, 12⟩, ⟨0, 8, 12⟩, ⟨0, 9, 12⟩, ⟨0, 10, 12⟩, ⟨0, 12, 12⟩, ⟨1, 0, 12⟩, ⟨1, 1, 12⟩, ⟨2, 0, 12⟩, ⟨2, 2, 12⟩, ⟨3, 0, 12⟩, ⟨4, 0, 12⟩, ⟨4, 4, 12⟩, ⟨5, 0, 12⟩, ⟨6, 0, 12⟩, ⟨8, 0, 12⟩, ⟨8, 8, 12⟩, ⟨9, 0, 12⟩, ⟨10, 0, 12⟩, ⟨12, 0, 12⟩]
  [⟨0, 1, 72⟩, ⟨0, 2, 72⟩, ⟨1, 0, 72⟩, ⟨2, 0, 72⟩]
  [⟨0, 0, 144⟩]
  []
  []
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host3 : momentTables (maskOfNat 96) = hostTables3 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host3
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host3 : targetCounts (maskOfNat 96) = (0, 0, 96) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound3 : sosFromTables hostTables3 ≤ targetCoefficient (maskOfNat 96) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host3]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables3, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host3 :
    sosCoefficient (maskOfNat 96) ≤ targetCoefficient (maskOfNat 96) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host3]
  exact hostBound3

end Erdos128.C4Certificate
