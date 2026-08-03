import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host30

namespace Erdos128.C4Certificate

def fastHostTables30 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨1, 1, 432⟩, ⟨2, 2, 216⟩]
  s20 := denseArray 15 [⟨2, 7, 24⟩, ⟨4, 5, 48⟩, ⟨5, 4, 48⟩, ⟨5, 5, 48⟩, ⟨6, 12, 48⟩, ⟨7, 2, 24⟩, ⟨8, 11, 48⟩, ⟨11, 8, 48⟩, ⟨12, 6, 48⟩, ⟨14, 14, 48⟩]
  s21 := denseArray 10 [⟨1, 3, 48⟩, ⟨3, 1, 48⟩, ⟨4, 6, 48⟩, ⟨6, 4, 48⟩, ⟨7, 8, 48⟩, ⟨8, 7, 48⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 []
  u43 := denseArray 10 [⟨7, 8, 144⟩, ⟨8, 7, 144⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨3, 8, 36⟩, ⟨5, 7, 36⟩, ⟨7, 5, 36⟩, ⟨8, 3, 36⟩]
  u413 := denseArray 8 [⟨3, 5, 144⟩, ⟨5, 3, 144⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host30 :
    fastMomentTables (maskOfNat 21041) =
      fastHostTables30 := by
  calc
    fastMomentTables (maskOfNat 21041) =
        host30Checkpoint6 :=
      fastMomentTables_eq_host30Checkpoint
    _ = fastHostTables30 := by rfl
def hostTables30 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨1, 1, 432⟩, ⟨2, 2, 216⟩]
  [⟨2, 7, 24⟩, ⟨4, 5, 48⟩, ⟨5, 4, 48⟩, ⟨5, 5, 48⟩, ⟨6, 12, 48⟩, ⟨7, 2, 24⟩, ⟨8, 11, 48⟩, ⟨11, 8, 48⟩, ⟨12, 6, 48⟩, ⟨14, 14, 48⟩]
  [⟨1, 3, 48⟩, ⟨3, 1, 48⟩, ⟨4, 6, 48⟩, ⟨6, 4, 48⟩, ⟨7, 8, 48⟩, ⟨8, 7, 48⟩]
  []
  []
  [⟨7, 8, 144⟩, ⟨8, 7, 144⟩]
  []
  [⟨3, 8, 36⟩, ⟨5, 7, 36⟩, ⟨7, 5, 36⟩, ⟨8, 3, 36⟩]
  [⟨3, 5, 144⟩, ⟨5, 3, 144⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host30 : momentTables (maskOfNat 21041) = hostTables30 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host30
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host30 : targetCounts (maskOfNat 21041) = (0, 96, 288) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound30 : sosFromTables hostTables30 ≤ targetCoefficient (maskOfNat 21041) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host30]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables30, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host30 :
    sosCoefficient (maskOfNat 21041) ≤ targetCoefficient (maskOfNat 21041) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host30]
  exact hostBound30

end Erdos128.C4Certificate
