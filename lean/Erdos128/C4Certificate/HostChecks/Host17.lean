import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host17

namespace Erdos128.C4Certificate

def fastHostTables17 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 2, 360⟩, ⟨2, 0, 360⟩]
  s20 := denseArray 15 [⟨0, 13, 240⟩, ⟨13, 0, 240⟩]
  s21 := denseArray 10 [⟨2, 2, 120⟩, ⟨5, 5, 120⟩]
  u40 := denseArray 16 [⟨0, 15, 120⟩, ⟨15, 0, 120⟩]
  u41 := denseArray 12 []
  u43 := denseArray 10 []
  u47 := denseArray 9 [⟨1, 1, 480⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 []

theorem fastMomentTables_host17 :
    fastMomentTables (maskOfNat 26896) =
      fastHostTables17 := by
  calc
    fastMomentTables (maskOfNat 26896) =
        host17Checkpoint6 :=
      fastMomentTables_eq_host17Checkpoint
    _ = fastHostTables17 := by rfl
def hostTables17 : MomentTables := mkMomentTables
  [⟨0, 2, 360⟩, ⟨2, 0, 360⟩]
  [⟨0, 13, 240⟩, ⟨13, 0, 240⟩]
  [⟨2, 2, 120⟩, ⟨5, 5, 120⟩]
  [⟨0, 15, 120⟩, ⟨15, 0, 120⟩]
  []
  []
  [⟨1, 1, 480⟩]
  []
  []
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host17 : momentTables (maskOfNat 26896) = hostTables17 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host17
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host17 : targetCounts (maskOfNat 26896) = (0, 0, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound17 : sosFromTables hostTables17 ≤ targetCoefficient (maskOfNat 26896) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host17]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables17, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host17 :
    sosCoefficient (maskOfNat 26896) ≤ targetCoefficient (maskOfNat 26896) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host17]
  exact hostBound17

end Erdos128.C4Certificate
