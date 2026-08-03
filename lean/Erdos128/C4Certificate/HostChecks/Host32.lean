import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host32

namespace Erdos128.C4Certificate

def fastHostTables32 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 2, 36⟩, ⟨1, 2, 216⟩, ⟨2, 0, 36⟩, ⟨2, 1, 216⟩, ⟨2, 2, 144⟩]
  s20 := denseArray 15 [⟨1, 7, 8⟩, ⟨1, 9, 8⟩, ⟨2, 3, 8⟩, ⟨2, 13, 8⟩, ⟨3, 2, 8⟩, ⟨3, 9, 8⟩, ⟨4, 9, 16⟩, ⟨4, 13, 16⟩, ⟨6, 11, 16⟩, ⟨6, 13, 16⟩, ⟨7, 1, 8⟩, ⟨7, 13, 8⟩, ⟨8, 12, 16⟩, ⟨8, 13, 16⟩, ⟨9, 1, 8⟩, ⟨9, 3, 8⟩, ⟨9, 4, 16⟩, ⟨9, 10, 8⟩, ⟨9, 13, 8⟩, ⟨10, 9, 8⟩, ⟨11, 6, 16⟩, ⟨11, 14, 16⟩, ⟨12, 8, 16⟩, ⟨12, 14, 16⟩, ⟨13, 2, 8⟩, ⟨13, 4, 16⟩, ⟨13, 6, 16⟩, ⟨13, 7, 8⟩, ⟨13, 8, 16⟩, ⟨13, 9, 8⟩, ⟨14, 11, 16⟩, ⟨14, 12, 16⟩]
  s21 := denseArray 10 [⟨0, 2, 4⟩, ⟨0, 5, 4⟩, ⟨1, 5, 16⟩, ⟨1, 9, 16⟩, ⟨2, 0, 4⟩, ⟨2, 3, 16⟩, ⟨2, 5, 16⟩, ⟨3, 2, 16⟩, ⟨3, 9, 16⟩, ⟨4, 9, 32⟩, ⟨5, 0, 4⟩, ⟨5, 1, 16⟩, ⟨5, 2, 16⟩, ⟨7, 7, 16⟩, ⟨7, 9, 16⟩, ⟨8, 8, 16⟩, ⟨8, 9, 16⟩, ⟨9, 1, 16⟩, ⟨9, 3, 16⟩, ⟨9, 4, 32⟩, ⟨9, 7, 16⟩, ⟨9, 8, 16⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨10, 10, 24⟩, ⟨11, 11, 24⟩]
  u43 := denseArray 10 [⟨4, 6, 48⟩, ⟨4, 9, 48⟩, ⟨6, 4, 48⟩, ⟨9, 4, 48⟩]
  u47 := denseArray 9 [⟨2, 8, 16⟩, ⟨3, 8, 16⟩, ⟨4, 4, 16⟩, ⟨5, 8, 16⟩, ⟨6, 6, 16⟩, ⟨7, 7, 16⟩, ⟨8, 2, 16⟩, ⟨8, 3, 16⟩, ⟨8, 5, 16⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨1, 6, 48⟩, ⟨2, 4, 48⟩, ⟨4, 2, 48⟩, ⟨6, 1, 48⟩]
  u430 := denseArray 7 [⟨0, 3, 12⟩, ⟨0, 6, 12⟩, ⟨1, 6, 12⟩, ⟨2, 6, 12⟩, ⟨3, 0, 12⟩, ⟨3, 4, 12⟩, ⟨3, 5, 12⟩, ⟨4, 3, 12⟩, ⟨5, 3, 12⟩, ⟨6, 0, 12⟩, ⟨6, 1, 12⟩, ⟨6, 2, 12⟩]

theorem fastMomentTables_host32 :
    fastMomentTables (maskOfNat 26850) =
      fastHostTables32 := by
  calc
    fastMomentTables (maskOfNat 26850) =
        host32Checkpoint6 :=
      fastMomentTables_eq_host32Checkpoint
    _ = fastHostTables32 := by rfl
def hostTables32 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 2, 36⟩, ⟨1, 2, 216⟩, ⟨2, 0, 36⟩, ⟨2, 1, 216⟩, ⟨2, 2, 144⟩]
  [⟨1, 7, 8⟩, ⟨1, 9, 8⟩, ⟨2, 3, 8⟩, ⟨2, 13, 8⟩, ⟨3, 2, 8⟩, ⟨3, 9, 8⟩, ⟨4, 9, 16⟩, ⟨4, 13, 16⟩, ⟨6, 11, 16⟩, ⟨6, 13, 16⟩, ⟨7, 1, 8⟩, ⟨7, 13, 8⟩, ⟨8, 12, 16⟩, ⟨8, 13, 16⟩, ⟨9, 1, 8⟩, ⟨9, 3, 8⟩, ⟨9, 4, 16⟩, ⟨9, 10, 8⟩, ⟨9, 13, 8⟩, ⟨10, 9, 8⟩, ⟨11, 6, 16⟩, ⟨11, 14, 16⟩, ⟨12, 8, 16⟩, ⟨12, 14, 16⟩, ⟨13, 2, 8⟩, ⟨13, 4, 16⟩, ⟨13, 6, 16⟩, ⟨13, 7, 8⟩, ⟨13, 8, 16⟩, ⟨13, 9, 8⟩, ⟨14, 11, 16⟩, ⟨14, 12, 16⟩]
  [⟨0, 2, 4⟩, ⟨0, 5, 4⟩, ⟨1, 5, 16⟩, ⟨1, 9, 16⟩, ⟨2, 0, 4⟩, ⟨2, 3, 16⟩, ⟨2, 5, 16⟩, ⟨3, 2, 16⟩, ⟨3, 9, 16⟩, ⟨4, 9, 32⟩, ⟨5, 0, 4⟩, ⟨5, 1, 16⟩, ⟨5, 2, 16⟩, ⟨7, 7, 16⟩, ⟨7, 9, 16⟩, ⟨8, 8, 16⟩, ⟨8, 9, 16⟩, ⟨9, 1, 16⟩, ⟨9, 3, 16⟩, ⟨9, 4, 32⟩, ⟨9, 7, 16⟩, ⟨9, 8, 16⟩]
  []
  [⟨10, 10, 24⟩, ⟨11, 11, 24⟩]
  [⟨4, 6, 48⟩, ⟨4, 9, 48⟩, ⟨6, 4, 48⟩, ⟨9, 4, 48⟩]
  [⟨2, 8, 16⟩, ⟨3, 8, 16⟩, ⟨4, 4, 16⟩, ⟨5, 8, 16⟩, ⟨6, 6, 16⟩, ⟨7, 7, 16⟩, ⟨8, 2, 16⟩, ⟨8, 3, 16⟩, ⟨8, 5, 16⟩]
  []
  [⟨1, 6, 48⟩, ⟨2, 4, 48⟩, ⟨4, 2, 48⟩, ⟨6, 1, 48⟩]
  [⟨0, 3, 12⟩, ⟨0, 6, 12⟩, ⟨1, 6, 12⟩, ⟨2, 6, 12⟩, ⟨3, 0, 12⟩, ⟨3, 4, 12⟩, ⟨3, 5, 12⟩, ⟨4, 3, 12⟩, ⟨5, 3, 12⟩, ⟨6, 0, 12⟩, ⟨6, 1, 12⟩, ⟨6, 2, 12⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host32 : momentTables (maskOfNat 26850) = hostTables32 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host32
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host32 : targetCounts (maskOfNat 26850) = (48, 96, 336) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound32 : sosFromTables hostTables32 ≤ targetCoefficient (maskOfNat 26850) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host32]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables32, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host32 :
    sosCoefficient (maskOfNat 26850) ≤ targetCoefficient (maskOfNat 26850) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host32]
  exact hostBound32

end Erdos128.C4Certificate
