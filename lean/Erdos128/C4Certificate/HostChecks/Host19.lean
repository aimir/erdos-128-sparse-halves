import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host19

namespace Erdos128.C4Certificate

def fastHostTables19 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 2, 144⟩, ⟨1, 1, 288⟩, ⟨2, 0, 144⟩, ⟨2, 2, 72⟩]
  s20 := denseArray 15 [⟨0, 13, 16⟩, ⟨0, 14, 32⟩, ⟨1, 3, 32⟩, ⟨1, 6, 32⟩, ⟨2, 13, 16⟩, ⟨3, 1, 32⟩, ⟨3, 8, 32⟩, ⟨4, 10, 32⟩, ⟨6, 1, 32⟩, ⟨7, 13, 16⟩, ⟨8, 3, 32⟩, ⟨10, 4, 32⟩, ⟨11, 12, 32⟩, ⟨12, 11, 32⟩, ⟨13, 0, 16⟩, ⟨13, 2, 16⟩, ⟨13, 7, 16⟩, ⟨14, 0, 32⟩]
  s21 := denseArray 10 [⟨0, 2, 16⟩, ⟨0, 5, 16⟩, ⟨1, 7, 32⟩, ⟨2, 0, 16⟩, ⟨2, 5, 8⟩, ⟨3, 8, 32⟩, ⟨4, 4, 32⟩, ⟨5, 0, 16⟩, ⟨5, 2, 8⟩, ⟨7, 1, 32⟩, ⟨8, 3, 32⟩]
  u40 := denseArray 16 [⟨3, 12, 8⟩, ⟨5, 10, 8⟩, ⟨6, 9, 8⟩, ⟨9, 6, 8⟩, ⟨10, 5, 8⟩, ⟨12, 3, 8⟩]
  u41 := denseArray 12 [⟨1, 10, 48⟩, ⟨2, 11, 48⟩, ⟨10, 1, 48⟩, ⟨11, 2, 48⟩]
  u43 := denseArray 10 [⟨0, 6, 96⟩, ⟨6, 0, 96⟩]
  u47 := denseArray 9 [⟨2, 2, 32⟩, ⟨3, 3, 32⟩, ⟨5, 5, 32⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨1, 2, 96⟩, ⟨2, 1, 96⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host19 :
    fastMomentTables (maskOfNat 12295) =
      fastHostTables19 := by
  calc
    fastMomentTables (maskOfNat 12295) =
        host19Checkpoint6 :=
      fastMomentTables_eq_host19Checkpoint
    _ = fastHostTables19 := by rfl
def hostTables19 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 2, 144⟩, ⟨1, 1, 288⟩, ⟨2, 0, 144⟩, ⟨2, 2, 72⟩]
  [⟨0, 13, 16⟩, ⟨0, 14, 32⟩, ⟨1, 3, 32⟩, ⟨1, 6, 32⟩, ⟨2, 13, 16⟩, ⟨3, 1, 32⟩, ⟨3, 8, 32⟩, ⟨4, 10, 32⟩, ⟨6, 1, 32⟩, ⟨7, 13, 16⟩, ⟨8, 3, 32⟩, ⟨10, 4, 32⟩, ⟨11, 12, 32⟩, ⟨12, 11, 32⟩, ⟨13, 0, 16⟩, ⟨13, 2, 16⟩, ⟨13, 7, 16⟩, ⟨14, 0, 32⟩]
  [⟨0, 2, 16⟩, ⟨0, 5, 16⟩, ⟨1, 7, 32⟩, ⟨2, 0, 16⟩, ⟨2, 5, 8⟩, ⟨3, 8, 32⟩, ⟨4, 4, 32⟩, ⟨5, 0, 16⟩, ⟨5, 2, 8⟩, ⟨7, 1, 32⟩, ⟨8, 3, 32⟩]
  [⟨3, 12, 8⟩, ⟨5, 10, 8⟩, ⟨6, 9, 8⟩, ⟨9, 6, 8⟩, ⟨10, 5, 8⟩, ⟨12, 3, 8⟩]
  [⟨1, 10, 48⟩, ⟨2, 11, 48⟩, ⟨10, 1, 48⟩, ⟨11, 2, 48⟩]
  [⟨0, 6, 96⟩, ⟨6, 0, 96⟩]
  [⟨2, 2, 32⟩, ⟨3, 3, 32⟩, ⟨5, 5, 32⟩]
  []
  [⟨1, 2, 96⟩, ⟨2, 1, 96⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host19 : momentTables (maskOfNat 12295) = hostTables19 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host19
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host19 : targetCounts (maskOfNat 12295) = (0, 0, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound19 : sosFromTables hostTables19 ≤ targetCoefficient (maskOfNat 12295) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host19]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables19, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host19 :
    sosCoefficient (maskOfNat 12295) ≤ targetCoefficient (maskOfNat 12295) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host19]
  exact hostBound19

end Erdos128.C4Certificate
