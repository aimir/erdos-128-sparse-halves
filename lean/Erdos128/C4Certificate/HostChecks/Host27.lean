import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host27

namespace Erdos128.C4Certificate

def fastHostTables27 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 72⟩, ⟨0, 2, 72⟩, ⟨1, 0, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 72⟩, ⟨2, 0, 72⟩, ⟨2, 1, 72⟩, ⟨2, 2, 144⟩]
  s20 := denseArray 15 [⟨0, 5, 8⟩, ⟨0, 6, 16⟩, ⟨0, 8, 16⟩, ⟨0, 9, 8⟩, ⟨2, 5, 8⟩, ⟨2, 14, 16⟩, ⟨4, 4, 16⟩, ⟨4, 11, 16⟩, ⟨4, 12, 16⟩, ⟨5, 0, 8⟩, ⟨5, 2, 8⟩, ⟨5, 7, 8⟩, ⟨5, 9, 8⟩, ⟨6, 0, 16⟩, ⟨6, 8, 16⟩, ⟨7, 5, 8⟩, ⟨7, 14, 16⟩, ⟨8, 0, 16⟩, ⟨8, 6, 16⟩, ⟨9, 0, 8⟩, ⟨9, 5, 8⟩, ⟨11, 4, 16⟩, ⟨11, 12, 16⟩, ⟨11, 13, 16⟩, ⟨12, 4, 16⟩, ⟨12, 11, 16⟩, ⟨12, 13, 16⟩, ⟨13, 11, 16⟩, ⟨13, 12, 16⟩, ⟨13, 13, 16⟩, ⟨14, 2, 16⟩, ⟨14, 7, 16⟩]
  s21 := denseArray 10 [⟨1, 4, 16⟩, ⟨1, 7, 16⟩, ⟨1, 9, 16⟩, ⟨2, 6, 8⟩, ⟨2, 8, 16⟩, ⟨3, 4, 16⟩, ⟨3, 8, 16⟩, ⟨3, 9, 16⟩, ⟨4, 1, 16⟩, ⟨4, 3, 16⟩, ⟨5, 6, 8⟩, ⟨5, 7, 16⟩, ⟨6, 2, 8⟩, ⟨6, 5, 8⟩, ⟨7, 1, 16⟩, ⟨7, 5, 16⟩, ⟨8, 2, 16⟩, ⟨8, 3, 16⟩, ⟨9, 1, 16⟩, ⟨9, 3, 16⟩]
  u40 := denseArray 16 [⟨7, 11, 4⟩, ⟨7, 13, 4⟩, ⟨7, 14, 4⟩, ⟨11, 7, 4⟩, ⟨11, 13, 4⟩, ⟨11, 14, 4⟩, ⟨13, 7, 4⟩, ⟨13, 11, 4⟩, ⟨13, 14, 4⟩, ⟨14, 7, 4⟩, ⟨14, 11, 4⟩, ⟨14, 13, 4⟩]
  u41 := denseArray 12 []
  u43 := denseArray 10 [⟨1, 7, 48⟩, ⟨1, 8, 48⟩, ⟨1, 9, 48⟩, ⟨7, 1, 48⟩, ⟨8, 1, 48⟩, ⟨9, 1, 48⟩]
  u47 := denseArray 9 [⟨0, 4, 16⟩, ⟨0, 6, 16⟩, ⟨0, 7, 16⟩, ⟨4, 0, 16⟩, ⟨6, 0, 16⟩, ⟨7, 0, 16⟩]
  u412 := denseArray 9 [⟨3, 3, 12⟩, ⟨5, 5, 12⟩, ⟨7, 7, 12⟩, ⟨8, 8, 12⟩]
  u413 := denseArray 8 [⟨3, 4, 48⟩, ⟨4, 3, 48⟩, ⟨5, 6, 48⟩, ⟨6, 5, 48⟩]
  u430 := denseArray 7 [⟨1, 2, 12⟩, ⟨2, 1, 12⟩, ⟨4, 5, 12⟩, ⟨5, 4, 12⟩]

theorem fastMomentTables_host27 :
    fastMomentTables (maskOfNat 15426) =
      fastHostTables27 := by
  calc
    fastMomentTables (maskOfNat 15426) =
        host27Checkpoint6 :=
      fastMomentTables_eq_host27Checkpoint
    _ = fastHostTables27 := by rfl
def hostTables27 : MomentTables := mkMomentTables
  [⟨0, 1, 72⟩, ⟨0, 2, 72⟩, ⟨1, 0, 72⟩, ⟨1, 1, 144⟩, ⟨1, 2, 72⟩, ⟨2, 0, 72⟩, ⟨2, 1, 72⟩, ⟨2, 2, 144⟩]
  [⟨0, 5, 8⟩, ⟨0, 6, 16⟩, ⟨0, 8, 16⟩, ⟨0, 9, 8⟩, ⟨2, 5, 8⟩, ⟨2, 14, 16⟩, ⟨4, 4, 16⟩, ⟨4, 11, 16⟩, ⟨4, 12, 16⟩, ⟨5, 0, 8⟩, ⟨5, 2, 8⟩, ⟨5, 7, 8⟩, ⟨5, 9, 8⟩, ⟨6, 0, 16⟩, ⟨6, 8, 16⟩, ⟨7, 5, 8⟩, ⟨7, 14, 16⟩, ⟨8, 0, 16⟩, ⟨8, 6, 16⟩, ⟨9, 0, 8⟩, ⟨9, 5, 8⟩, ⟨11, 4, 16⟩, ⟨11, 12, 16⟩, ⟨11, 13, 16⟩, ⟨12, 4, 16⟩, ⟨12, 11, 16⟩, ⟨12, 13, 16⟩, ⟨13, 11, 16⟩, ⟨13, 12, 16⟩, ⟨13, 13, 16⟩, ⟨14, 2, 16⟩, ⟨14, 7, 16⟩]
  [⟨1, 4, 16⟩, ⟨1, 7, 16⟩, ⟨1, 9, 16⟩, ⟨2, 6, 8⟩, ⟨2, 8, 16⟩, ⟨3, 4, 16⟩, ⟨3, 8, 16⟩, ⟨3, 9, 16⟩, ⟨4, 1, 16⟩, ⟨4, 3, 16⟩, ⟨5, 6, 8⟩, ⟨5, 7, 16⟩, ⟨6, 2, 8⟩, ⟨6, 5, 8⟩, ⟨7, 1, 16⟩, ⟨7, 5, 16⟩, ⟨8, 2, 16⟩, ⟨8, 3, 16⟩, ⟨9, 1, 16⟩, ⟨9, 3, 16⟩]
  [⟨7, 11, 4⟩, ⟨7, 13, 4⟩, ⟨7, 14, 4⟩, ⟨11, 7, 4⟩, ⟨11, 13, 4⟩, ⟨11, 14, 4⟩, ⟨13, 7, 4⟩, ⟨13, 11, 4⟩, ⟨13, 14, 4⟩, ⟨14, 7, 4⟩, ⟨14, 11, 4⟩, ⟨14, 13, 4⟩]
  []
  [⟨1, 7, 48⟩, ⟨1, 8, 48⟩, ⟨1, 9, 48⟩, ⟨7, 1, 48⟩, ⟨8, 1, 48⟩, ⟨9, 1, 48⟩]
  [⟨0, 4, 16⟩, ⟨0, 6, 16⟩, ⟨0, 7, 16⟩, ⟨4, 0, 16⟩, ⟨6, 0, 16⟩, ⟨7, 0, 16⟩]
  [⟨3, 3, 12⟩, ⟨5, 5, 12⟩, ⟨7, 7, 12⟩, ⟨8, 8, 12⟩]
  [⟨3, 4, 48⟩, ⟨4, 3, 48⟩, ⟨5, 6, 48⟩, ⟨6, 5, 48⟩]
  [⟨1, 2, 12⟩, ⟨2, 1, 12⟩, ⟨4, 5, 12⟩, ⟨5, 4, 12⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host27 : momentTables (maskOfNat 15426) = hostTables27 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host27
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host27 : targetCounts (maskOfNat 15426) = (16, 0, 288) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound27 : sosFromTables hostTables27 ≤ targetCoefficient (maskOfNat 15426) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host27]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables27, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host27 :
    sosCoefficient (maskOfNat 15426) ≤ targetCoefficient (maskOfNat 15426) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host27]
  exact hostBound27

end Erdos128.C4Certificate
