import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host37

namespace Erdos128.C4Certificate

def fastHostTables37 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 72⟩, ⟨2, 2, 648⟩]
  s20 := denseArray 15 [⟨9, 13, 144⟩, ⟨13, 9, 144⟩]
  s21 := denseArray 10 [⟨2, 5, 72⟩, ⟨5, 2, 72⟩, ⟨9, 9, 288⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 []
  u43 := denseArray 10 []
  u47 := denseArray 9 [⟨8, 8, 288⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 [⟨3, 6, 216⟩, ⟨6, 3, 216⟩]

theorem fastMomentTables_host37 :
    fastMomentTables (maskOfNat 23221) =
      fastHostTables37 := by
  calc
    fastMomentTables (maskOfNat 23221) =
        host37Checkpoint6 :=
      fastMomentTables_eq_host37Checkpoint
    _ = fastHostTables37 := by rfl
def hostTables37 : MomentTables := mkMomentTables
  [⟨0, 0, 72⟩, ⟨2, 2, 648⟩]
  [⟨9, 13, 144⟩, ⟨13, 9, 144⟩]
  [⟨2, 5, 72⟩, ⟨5, 2, 72⟩, ⟨9, 9, 288⟩]
  []
  []
  []
  [⟨8, 8, 288⟩]
  []
  []
  [⟨3, 6, 216⟩, ⟨6, 3, 216⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host37 : momentTables (maskOfNat 23221) = hostTables37 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host37
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host37 : targetCounts (maskOfNat 23221) = (144, 288, 432) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound37 : sosFromTables hostTables37 ≤ targetCoefficient (maskOfNat 23221) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host37]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables37, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host37 :
    sosCoefficient (maskOfNat 23221) ≤ targetCoefficient (maskOfNat 23221) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host37]
  exact hostBound37

end Erdos128.C4Certificate
