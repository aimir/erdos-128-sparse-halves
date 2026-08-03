import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host24

namespace Erdos128.C4Certificate

def fastHostTables24 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 2, 108⟩, ⟨1, 2, 216⟩, ⟨2, 0, 108⟩, ⟨2, 1, 216⟩]
  s20 := denseArray 15 [⟨0, 2, 12⟩, ⟨0, 7, 12⟩, ⟨0, 9, 24⟩, ⟨2, 0, 12⟩, ⟨2, 11, 24⟩, ⟨4, 9, 24⟩, ⟨4, 13, 48⟩, ⟨7, 0, 12⟩, ⟨7, 12, 24⟩, ⟨9, 0, 24⟩, ⟨9, 4, 24⟩, ⟨11, 2, 24⟩, ⟨11, 11, 48⟩, ⟨12, 7, 24⟩, ⟨12, 12, 48⟩, ⟨13, 4, 48⟩]
  s21 := denseArray 10 [⟨1, 5, 24⟩, ⟨1, 9, 48⟩, ⟨2, 3, 24⟩, ⟨3, 2, 24⟩, ⟨3, 9, 48⟩, ⟨5, 1, 24⟩, ⟨9, 1, 48⟩, ⟨9, 3, 48⟩]
  u40 := denseArray 16 [⟨7, 7, 12⟩, ⟨11, 11, 12⟩, ⟨13, 13, 12⟩, ⟨14, 14, 12⟩]
  u41 := denseArray 12 []
  u43 := denseArray 10 [⟨1, 4, 144⟩, ⟨4, 1, 144⟩, ⟨4, 4, 144⟩]
  u47 := denseArray 9 [⟨0, 8, 48⟩, ⟨8, 0, 48⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 [⟨0, 3, 36⟩, ⟨0, 6, 36⟩, ⟨3, 0, 36⟩, ⟨6, 0, 36⟩]

theorem fastMomentTables_host24 :
    fastMomentTables (maskOfNat 1731) =
      fastHostTables24 := by
  calc
    fastMomentTables (maskOfNat 1731) =
        host24Checkpoint6 :=
      fastMomentTables_eq_host24Checkpoint
    _ = fastHostTables24 := by rfl
def hostTables24 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 2, 108⟩, ⟨1, 2, 216⟩, ⟨2, 0, 108⟩, ⟨2, 1, 216⟩]
  [⟨0, 2, 12⟩, ⟨0, 7, 12⟩, ⟨0, 9, 24⟩, ⟨2, 0, 12⟩, ⟨2, 11, 24⟩, ⟨4, 9, 24⟩, ⟨4, 13, 48⟩, ⟨7, 0, 12⟩, ⟨7, 12, 24⟩, ⟨9, 0, 24⟩, ⟨9, 4, 24⟩, ⟨11, 2, 24⟩, ⟨11, 11, 48⟩, ⟨12, 7, 24⟩, ⟨12, 12, 48⟩, ⟨13, 4, 48⟩]
  [⟨1, 5, 24⟩, ⟨1, 9, 48⟩, ⟨2, 3, 24⟩, ⟨3, 2, 24⟩, ⟨3, 9, 48⟩, ⟨5, 1, 24⟩, ⟨9, 1, 48⟩, ⟨9, 3, 48⟩]
  [⟨7, 7, 12⟩, ⟨11, 11, 12⟩, ⟨13, 13, 12⟩, ⟨14, 14, 12⟩]
  []
  [⟨1, 4, 144⟩, ⟨4, 1, 144⟩, ⟨4, 4, 144⟩]
  [⟨0, 8, 48⟩, ⟨8, 0, 48⟩]
  []
  []
  [⟨0, 3, 36⟩, ⟨0, 6, 36⟩, ⟨3, 0, 36⟩, ⟨6, 0, 36⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host24 : momentTables (maskOfNat 1731) = hostTables24 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host24
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host24 : targetCounts (maskOfNat 1731) = (48, 0, 288) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound24 : sosFromTables hostTables24 ≤ targetCoefficient (maskOfNat 1731) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host24]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables24, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host24 :
    sosCoefficient (maskOfNat 1731) ≤ targetCoefficient (maskOfNat 1731) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host24]
  exact hostBound24

end Erdos128.C4Certificate
