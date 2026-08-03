import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host14

namespace Erdos128.C4Certificate

def fastHostTables14 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨0, 1, 144⟩, ⟨1, 0, 144⟩, ⟨1, 1, 288⟩, ⟨2, 2, 72⟩]
  s20 := denseArray 15 [⟨0, 4, 16⟩, ⟨0, 5, 32⟩, ⟨1, 3, 32⟩, ⟨1, 5, 32⟩, ⟨2, 7, 8⟩, ⟨2, 12, 16⟩, ⟨3, 1, 32⟩, ⟨3, 5, 32⟩, ⟨4, 0, 16⟩, ⟨4, 10, 32⟩, ⟨5, 0, 32⟩, ⟨5, 1, 32⟩, ⟨5, 3, 32⟩, ⟨5, 5, 32⟩, ⟨7, 2, 8⟩, ⟨7, 11, 16⟩, ⟨10, 4, 32⟩, ⟨11, 7, 16⟩, ⟨11, 12, 32⟩, ⟨12, 2, 16⟩, ⟨12, 11, 32⟩]
  s21 := denseArray 10 [⟨0, 1, 16⟩, ⟨0, 3, 16⟩, ⟨1, 0, 16⟩, ⟨1, 6, 32⟩, ⟨3, 0, 16⟩, ⟨3, 6, 32⟩, ⟨6, 1, 32⟩, ⟨6, 3, 32⟩]
  u40 := denseArray 16 [⟨3, 12, 8⟩, ⟨5, 10, 8⟩, ⟨6, 9, 8⟩, ⟨9, 6, 8⟩, ⟨10, 5, 8⟩, ⟨12, 3, 8⟩]
  u41 := denseArray 12 [⟨1, 9, 48⟩, ⟨2, 9, 48⟩, ⟨9, 1, 48⟩, ⟨9, 2, 48⟩]
  u43 := denseArray 10 [⟨0, 5, 96⟩, ⟨5, 0, 96⟩, ⟨5, 5, 96⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨1, 2, 24⟩, ⟨1, 4, 24⟩, ⟨2, 1, 24⟩, ⟨2, 6, 24⟩, ⟨4, 1, 24⟩, ⟨4, 6, 24⟩, ⟨6, 2, 24⟩, ⟨6, 4, 24⟩]
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host14 :
    fastMomentTables (maskOfNat 8266) =
      fastHostTables14 := by
  calc
    fastMomentTables (maskOfNat 8266) =
        host14Checkpoint6 :=
      fastMomentTables_eq_host14Checkpoint
    _ = fastHostTables14 := by rfl
def hostTables14 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨0, 1, 144⟩, ⟨1, 0, 144⟩, ⟨1, 1, 288⟩, ⟨2, 2, 72⟩]
  [⟨0, 4, 16⟩, ⟨0, 5, 32⟩, ⟨1, 3, 32⟩, ⟨1, 5, 32⟩, ⟨2, 7, 8⟩, ⟨2, 12, 16⟩, ⟨3, 1, 32⟩, ⟨3, 5, 32⟩, ⟨4, 0, 16⟩, ⟨4, 10, 32⟩, ⟨5, 0, 32⟩, ⟨5, 1, 32⟩, ⟨5, 3, 32⟩, ⟨5, 5, 32⟩, ⟨7, 2, 8⟩, ⟨7, 11, 16⟩, ⟨10, 4, 32⟩, ⟨11, 7, 16⟩, ⟨11, 12, 32⟩, ⟨12, 2, 16⟩, ⟨12, 11, 32⟩]
  [⟨0, 1, 16⟩, ⟨0, 3, 16⟩, ⟨1, 0, 16⟩, ⟨1, 6, 32⟩, ⟨3, 0, 16⟩, ⟨3, 6, 32⟩, ⟨6, 1, 32⟩, ⟨6, 3, 32⟩]
  [⟨3, 12, 8⟩, ⟨5, 10, 8⟩, ⟨6, 9, 8⟩, ⟨9, 6, 8⟩, ⟨10, 5, 8⟩, ⟨12, 3, 8⟩]
  [⟨1, 9, 48⟩, ⟨2, 9, 48⟩, ⟨9, 1, 48⟩, ⟨9, 2, 48⟩]
  [⟨0, 5, 96⟩, ⟨5, 0, 96⟩, ⟨5, 5, 96⟩]
  []
  [⟨1, 2, 24⟩, ⟨1, 4, 24⟩, ⟨2, 1, 24⟩, ⟨2, 6, 24⟩, ⟨4, 1, 24⟩, ⟨4, 6, 24⟩, ⟨6, 2, 24⟩, ⟨6, 4, 24⟩]
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host14 : momentTables (maskOfNat 8266) = hostTables14 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host14
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host14 : targetCounts (maskOfNat 8266) = (0, 0, 192) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound14 : sosFromTables hostTables14 ≤ targetCoefficient (maskOfNat 8266) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host14]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables14, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host14 :
    sosCoefficient (maskOfNat 8266) ≤ targetCoefficient (maskOfNat 8266) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host14]
  exact hostBound14

end Erdos128.C4Certificate
