import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host34

namespace Erdos128.C4Certificate

def fastHostTables34 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 72⟩, ⟨1, 0, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 72⟩, ⟨2, 1, 72⟩, ⟨2, 2, 288⟩]
  s20 := denseArray 15 [⟨1, 8, 16⟩, ⟨2, 8, 8⟩, ⟨3, 6, 16⟩, ⟨4, 4, 16⟩, ⟨6, 3, 16⟩, ⟨6, 7, 8⟩, ⟨6, 8, 16⟩, ⟨6, 12, 16⟩, ⟨6, 14, 16⟩, ⟨7, 6, 8⟩, ⟨8, 1, 16⟩, ⟨8, 2, 8⟩, ⟨8, 6, 16⟩, ⟨8, 11, 16⟩, ⟨8, 14, 16⟩, ⟨9, 10, 8⟩, ⟨9, 14, 8⟩, ⟨10, 9, 8⟩, ⟨11, 8, 16⟩, ⟨12, 6, 16⟩, ⟨13, 13, 16⟩, ⟨13, 14, 32⟩, ⟨14, 6, 16⟩, ⟨14, 8, 16⟩, ⟨14, 9, 8⟩, ⟨14, 13, 32⟩]
  s21 := denseArray 10 [⟨0, 4, 8⟩, ⟨1, 4, 16⟩, ⟨2, 8, 24⟩, ⟨3, 4, 16⟩, ⟨4, 0, 8⟩, ⟨4, 1, 16⟩, ⟨4, 3, 16⟩, ⟨4, 7, 16⟩, ⟨4, 8, 16⟩, ⟨5, 7, 24⟩, ⟨7, 4, 16⟩, ⟨7, 5, 24⟩, ⟨7, 8, 16⟩, ⟨7, 9, 16⟩, ⟨8, 2, 24⟩, ⟨8, 4, 16⟩, ⟨8, 7, 16⟩, ⟨8, 9, 16⟩, ⟨9, 7, 16⟩, ⟨9, 8, 16⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨10, 11, 24⟩, ⟨11, 10, 24⟩]
  u43 := denseArray 10 [⟨6, 9, 48⟩, ⟨9, 6, 48⟩]
  u47 := denseArray 9 [⟨2, 7, 16⟩, ⟨3, 6, 16⟩, ⟨4, 5, 16⟩, ⟨5, 4, 16⟩, ⟨6, 3, 16⟩, ⟨7, 2, 16⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨1, 7, 48⟩, ⟨2, 7, 48⟩, ⟨4, 7, 48⟩, ⟨6, 7, 48⟩, ⟨7, 1, 48⟩, ⟨7, 2, 48⟩, ⟨7, 4, 48⟩, ⟨7, 6, 48⟩, ⟨7, 7, 48⟩]
  u430 := denseArray 7 [⟨1, 2, 12⟩, ⟨2, 1, 12⟩, ⟨4, 5, 12⟩, ⟨5, 4, 12⟩]

theorem fastMomentTables_host34 :
    fastMomentTables (maskOfNat 12857) =
      fastHostTables34 := by
  calc
    fastMomentTables (maskOfNat 12857) =
        host34Checkpoint6 :=
      fastMomentTables_eq_host34Checkpoint
    _ = fastHostTables34 := by rfl
def hostTables34 : MomentTables := mkMomentTables
  [⟨0, 1, 72⟩, ⟨1, 0, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 72⟩, ⟨2, 1, 72⟩, ⟨2, 2, 288⟩]
  [⟨1, 8, 16⟩, ⟨2, 8, 8⟩, ⟨3, 6, 16⟩, ⟨4, 4, 16⟩, ⟨6, 3, 16⟩, ⟨6, 7, 8⟩, ⟨6, 8, 16⟩, ⟨6, 12, 16⟩, ⟨6, 14, 16⟩, ⟨7, 6, 8⟩, ⟨8, 1, 16⟩, ⟨8, 2, 8⟩, ⟨8, 6, 16⟩, ⟨8, 11, 16⟩, ⟨8, 14, 16⟩, ⟨9, 10, 8⟩, ⟨9, 14, 8⟩, ⟨10, 9, 8⟩, ⟨11, 8, 16⟩, ⟨12, 6, 16⟩, ⟨13, 13, 16⟩, ⟨13, 14, 32⟩, ⟨14, 6, 16⟩, ⟨14, 8, 16⟩, ⟨14, 9, 8⟩, ⟨14, 13, 32⟩]
  [⟨0, 4, 8⟩, ⟨1, 4, 16⟩, ⟨2, 8, 24⟩, ⟨3, 4, 16⟩, ⟨4, 0, 8⟩, ⟨4, 1, 16⟩, ⟨4, 3, 16⟩, ⟨4, 7, 16⟩, ⟨4, 8, 16⟩, ⟨5, 7, 24⟩, ⟨7, 4, 16⟩, ⟨7, 5, 24⟩, ⟨7, 8, 16⟩, ⟨7, 9, 16⟩, ⟨8, 2, 24⟩, ⟨8, 4, 16⟩, ⟨8, 7, 16⟩, ⟨8, 9, 16⟩, ⟨9, 7, 16⟩, ⟨9, 8, 16⟩]
  []
  [⟨10, 11, 24⟩, ⟨11, 10, 24⟩]
  [⟨6, 9, 48⟩, ⟨9, 6, 48⟩]
  [⟨2, 7, 16⟩, ⟨3, 6, 16⟩, ⟨4, 5, 16⟩, ⟨5, 4, 16⟩, ⟨6, 3, 16⟩, ⟨7, 2, 16⟩]
  []
  [⟨1, 7, 48⟩, ⟨2, 7, 48⟩, ⟨4, 7, 48⟩, ⟨6, 7, 48⟩, ⟨7, 1, 48⟩, ⟨7, 2, 48⟩, ⟨7, 4, 48⟩, ⟨7, 6, 48⟩, ⟨7, 7, 48⟩]
  [⟨1, 2, 12⟩, ⟨2, 1, 12⟩, ⟨4, 5, 12⟩, ⟨5, 4, 12⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host34 : momentTables (maskOfNat 12857) = hostTables34 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host34
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host34 : targetCounts (maskOfNat 12857) = (16, 96, 336) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound34 : sosFromTables hostTables34 ≤ targetCoefficient (maskOfNat 12857) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host34]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables34, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host34 :
    sosCoefficient (maskOfNat 12857) ≤ targetCoefficient (maskOfNat 12857) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host34]
  exact hostBound34

end Erdos128.C4Certificate
