import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host31

namespace Erdos128.C4Certificate

def fastHostTables31 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 36⟩, ⟨0, 2, 108⟩, ⟨1, 0, 36⟩, ⟨1, 2, 108⟩, ⟨2, 0, 108⟩, ⟨2, 1, 108⟩, ⟨2, 2, 216⟩]
  s20 := denseArray 15 [⟨0, 6, 12⟩, ⟨0, 8, 12⟩, ⟨0, 9, 24⟩, ⟨2, 14, 12⟩, ⟨4, 13, 24⟩, ⟨6, 0, 12⟩, ⟨6, 9, 12⟩, ⟨7, 14, 12⟩, ⟨8, 0, 12⟩, ⟨8, 9, 12⟩, ⟨9, 0, 24⟩, ⟨9, 6, 12⟩, ⟨9, 8, 12⟩, ⟨11, 13, 24⟩, ⟨12, 13, 24⟩, ⟨13, 4, 24⟩, ⟨13, 11, 24⟩, ⟨13, 12, 24⟩, ⟨13, 13, 48⟩, ⟨14, 2, 12⟩, ⟨14, 7, 12⟩]
  s21 := denseArray 10 [⟨1, 9, 24⟩, ⟨2, 4, 12⟩, ⟨2, 7, 12⟩, ⟨2, 8, 12⟩, ⟨2, 9, 24⟩, ⟨3, 9, 24⟩, ⟨4, 2, 12⟩, ⟨4, 5, 12⟩, ⟨5, 4, 12⟩, ⟨5, 7, 12⟩, ⟨5, 8, 12⟩, ⟨5, 9, 24⟩, ⟨7, 2, 12⟩, ⟨7, 5, 12⟩, ⟨8, 2, 12⟩, ⟨8, 5, 12⟩, ⟨9, 1, 24⟩, ⟨9, 2, 24⟩, ⟨9, 3, 24⟩, ⟨9, 5, 24⟩]
  u40 := denseArray 16 [⟨7, 15, 6⟩, ⟨11, 15, 6⟩, ⟨13, 15, 6⟩, ⟨14, 15, 6⟩, ⟨15, 7, 6⟩, ⟨15, 11, 6⟩, ⟨15, 13, 6⟩, ⟨15, 14, 6⟩]
  u41 := denseArray 12 []
  u43 := denseArray 10 [⟨1, 9, 72⟩, ⟨9, 1, 72⟩]
  u47 := denseArray 9 [⟨0, 8, 24⟩, ⟨1, 4, 24⟩, ⟨1, 6, 24⟩, ⟨1, 7, 24⟩, ⟨1, 8, 24⟩, ⟨4, 1, 24⟩, ⟨6, 1, 24⟩, ⟨7, 1, 24⟩, ⟨8, 0, 24⟩, ⟨8, 1, 24⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨4, 4, 72⟩, ⟨6, 6, 72⟩]
  u430 := denseArray 7 [⟨1, 3, 18⟩, ⟨2, 3, 18⟩, ⟨3, 1, 18⟩, ⟨3, 2, 18⟩, ⟨4, 6, 18⟩, ⟨5, 6, 18⟩, ⟨6, 4, 18⟩, ⟨6, 5, 18⟩]

theorem fastMomentTables_host31 :
    fastMomentTables (maskOfNat 23202) =
      fastHostTables31 := by
  calc
    fastMomentTables (maskOfNat 23202) =
        host31Checkpoint6 :=
      fastMomentTables_eq_host31Checkpoint
    _ = fastHostTables31 := by rfl
def hostTables31 : MomentTables := mkMomentTables
  [⟨0, 1, 36⟩, ⟨0, 2, 108⟩, ⟨1, 0, 36⟩, ⟨1, 2, 108⟩, ⟨2, 0, 108⟩, ⟨2, 1, 108⟩, ⟨2, 2, 216⟩]
  [⟨0, 6, 12⟩, ⟨0, 8, 12⟩, ⟨0, 9, 24⟩, ⟨2, 14, 12⟩, ⟨4, 13, 24⟩, ⟨6, 0, 12⟩, ⟨6, 9, 12⟩, ⟨7, 14, 12⟩, ⟨8, 0, 12⟩, ⟨8, 9, 12⟩, ⟨9, 0, 24⟩, ⟨9, 6, 12⟩, ⟨9, 8, 12⟩, ⟨11, 13, 24⟩, ⟨12, 13, 24⟩, ⟨13, 4, 24⟩, ⟨13, 11, 24⟩, ⟨13, 12, 24⟩, ⟨13, 13, 48⟩, ⟨14, 2, 12⟩, ⟨14, 7, 12⟩]
  [⟨1, 9, 24⟩, ⟨2, 4, 12⟩, ⟨2, 7, 12⟩, ⟨2, 8, 12⟩, ⟨2, 9, 24⟩, ⟨3, 9, 24⟩, ⟨4, 2, 12⟩, ⟨4, 5, 12⟩, ⟨5, 4, 12⟩, ⟨5, 7, 12⟩, ⟨5, 8, 12⟩, ⟨5, 9, 24⟩, ⟨7, 2, 12⟩, ⟨7, 5, 12⟩, ⟨8, 2, 12⟩, ⟨8, 5, 12⟩, ⟨9, 1, 24⟩, ⟨9, 2, 24⟩, ⟨9, 3, 24⟩, ⟨9, 5, 24⟩]
  [⟨7, 15, 6⟩, ⟨11, 15, 6⟩, ⟨13, 15, 6⟩, ⟨14, 15, 6⟩, ⟨15, 7, 6⟩, ⟨15, 11, 6⟩, ⟨15, 13, 6⟩, ⟨15, 14, 6⟩]
  []
  [⟨1, 9, 72⟩, ⟨9, 1, 72⟩]
  [⟨0, 8, 24⟩, ⟨1, 4, 24⟩, ⟨1, 6, 24⟩, ⟨1, 7, 24⟩, ⟨1, 8, 24⟩, ⟨4, 1, 24⟩, ⟨6, 1, 24⟩, ⟨7, 1, 24⟩, ⟨8, 0, 24⟩, ⟨8, 1, 24⟩]
  []
  [⟨4, 4, 72⟩, ⟨6, 6, 72⟩]
  [⟨1, 3, 18⟩, ⟨2, 3, 18⟩, ⟨3, 1, 18⟩, ⟨3, 2, 18⟩, ⟨4, 6, 18⟩, ⟨5, 6, 18⟩, ⟨6, 4, 18⟩, ⟨6, 5, 18⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host31 : momentTables (maskOfNat 23202) = hostTables31 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host31
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host31 : targetCounts (maskOfNat 23202) = (48, 0, 336) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound31 : sosFromTables hostTables31 ≤ targetCoefficient (maskOfNat 23202) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host31]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables31, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host31 :
    sosCoefficient (maskOfNat 23202) ≤ targetCoefficient (maskOfNat 23202) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host31]
  exact hostBound31

end Erdos128.C4Certificate
