import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host33

namespace Erdos128.C4Certificate

def fastHostTables33 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 144⟩, ⟨2, 1, 144⟩, ⟨2, 2, 216⟩]
  s20 := denseArray 15 [⟨2, 7, 16⟩, ⟨4, 6, 16⟩, ⟨4, 8, 16⟩, ⟨5, 13, 16⟩, ⟨5, 14, 16⟩, ⟨6, 4, 16⟩, ⟨6, 12, 16⟩, ⟨6, 13, 16⟩, ⟨7, 2, 16⟩, ⟨8, 4, 16⟩, ⟨8, 11, 16⟩, ⟨8, 13, 16⟩, ⟨9, 11, 16⟩, ⟨9, 12, 16⟩, ⟨11, 8, 16⟩, ⟨11, 9, 16⟩, ⟨12, 6, 16⟩, ⟨12, 9, 16⟩, ⟨13, 5, 16⟩, ⟨13, 6, 16⟩, ⟨13, 8, 16⟩, ⟨14, 5, 16⟩, ⟨14, 14, 32⟩]
  s21 := denseArray 10 [⟨1, 3, 16⟩, ⟨1, 5, 16⟩, ⟨2, 3, 16⟩, ⟨2, 5, 8⟩, ⟨3, 1, 16⟩, ⟨3, 2, 16⟩, ⟨4, 4, 16⟩, ⟨4, 7, 16⟩, ⟨4, 8, 16⟩, ⟨5, 1, 16⟩, ⟨5, 2, 8⟩, ⟨6, 9, 16⟩, ⟨7, 4, 16⟩, ⟨7, 8, 16⟩, ⟨7, 9, 16⟩, ⟨8, 4, 16⟩, ⟨8, 7, 16⟩, ⟨8, 9, 16⟩, ⟨9, 6, 16⟩, ⟨9, 7, 16⟩, ⟨9, 8, 16⟩, ⟨9, 9, 16⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 []
  u43 := denseArray 10 [⟨7, 9, 48⟩, ⟨8, 9, 48⟩, ⟨9, 7, 48⟩, ⟨9, 8, 48⟩]
  u47 := denseArray 9 [⟨4, 6, 16⟩, ⟨4, 7, 16⟩, ⟨6, 4, 16⟩, ⟨6, 7, 16⟩, ⟨7, 4, 16⟩, ⟨7, 6, 16⟩]
  u412 := denseArray 9 [⟨3, 8, 12⟩, ⟨5, 7, 12⟩, ⟨7, 5, 12⟩, ⟨8, 3, 12⟩]
  u413 := denseArray 8 [⟨3, 6, 48⟩, ⟨4, 5, 48⟩, ⟨4, 6, 48⟩, ⟨5, 4, 48⟩, ⟨6, 3, 48⟩, ⟨6, 4, 48⟩]
  u430 := denseArray 7 [⟨1, 4, 12⟩, ⟨1, 5, 12⟩, ⟨2, 4, 12⟩, ⟨2, 5, 12⟩, ⟨4, 1, 12⟩, ⟨4, 2, 12⟩, ⟨5, 1, 12⟩, ⟨5, 2, 12⟩]

theorem fastMomentTables_host33 :
    fastMomentTables (maskOfNat 21045) =
      fastHostTables33 := by
  calc
    fastMomentTables (maskOfNat 21045) =
        host33Checkpoint6 :=
      fastMomentTables_eq_host33Checkpoint
    _ = fastHostTables33 := by rfl
def hostTables33 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 144⟩, ⟨2, 1, 144⟩, ⟨2, 2, 216⟩]
  [⟨2, 7, 16⟩, ⟨4, 6, 16⟩, ⟨4, 8, 16⟩, ⟨5, 13, 16⟩, ⟨5, 14, 16⟩, ⟨6, 4, 16⟩, ⟨6, 12, 16⟩, ⟨6, 13, 16⟩, ⟨7, 2, 16⟩, ⟨8, 4, 16⟩, ⟨8, 11, 16⟩, ⟨8, 13, 16⟩, ⟨9, 11, 16⟩, ⟨9, 12, 16⟩, ⟨11, 8, 16⟩, ⟨11, 9, 16⟩, ⟨12, 6, 16⟩, ⟨12, 9, 16⟩, ⟨13, 5, 16⟩, ⟨13, 6, 16⟩, ⟨13, 8, 16⟩, ⟨14, 5, 16⟩, ⟨14, 14, 32⟩]
  [⟨1, 3, 16⟩, ⟨1, 5, 16⟩, ⟨2, 3, 16⟩, ⟨2, 5, 8⟩, ⟨3, 1, 16⟩, ⟨3, 2, 16⟩, ⟨4, 4, 16⟩, ⟨4, 7, 16⟩, ⟨4, 8, 16⟩, ⟨5, 1, 16⟩, ⟨5, 2, 8⟩, ⟨6, 9, 16⟩, ⟨7, 4, 16⟩, ⟨7, 8, 16⟩, ⟨7, 9, 16⟩, ⟨8, 4, 16⟩, ⟨8, 7, 16⟩, ⟨8, 9, 16⟩, ⟨9, 6, 16⟩, ⟨9, 7, 16⟩, ⟨9, 8, 16⟩, ⟨9, 9, 16⟩]
  []
  []
  [⟨7, 9, 48⟩, ⟨8, 9, 48⟩, ⟨9, 7, 48⟩, ⟨9, 8, 48⟩]
  [⟨4, 6, 16⟩, ⟨4, 7, 16⟩, ⟨6, 4, 16⟩, ⟨6, 7, 16⟩, ⟨7, 4, 16⟩, ⟨7, 6, 16⟩]
  [⟨3, 8, 12⟩, ⟨5, 7, 12⟩, ⟨7, 5, 12⟩, ⟨8, 3, 12⟩]
  [⟨3, 6, 48⟩, ⟨4, 5, 48⟩, ⟨4, 6, 48⟩, ⟨5, 4, 48⟩, ⟨6, 3, 48⟩, ⟨6, 4, 48⟩]
  [⟨1, 4, 12⟩, ⟨1, 5, 12⟩, ⟨2, 4, 12⟩, ⟨2, 5, 12⟩, ⟨4, 1, 12⟩, ⟨4, 2, 12⟩, ⟨5, 1, 12⟩, ⟨5, 2, 12⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host33 : momentTables (maskOfNat 21045) = hostTables33 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host33
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host33 : targetCounts (maskOfNat 21045) = (32, 144, 336) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound33 : sosFromTables hostTables33 ≤ targetCoefficient (maskOfNat 21045) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host33]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables33, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host33 :
    sosCoefficient (maskOfNat 21045) ≤ targetCoefficient (maskOfNat 21045) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host33]
  exact hostBound33

end Erdos128.C4Certificate
