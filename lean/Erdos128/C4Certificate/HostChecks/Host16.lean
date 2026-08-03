import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host16

namespace Erdos128.C4Certificate

def fastHostTables16 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 1, 180⟩, ⟨1, 0, 180⟩, ⟨1, 2, 180⟩, ⟨2, 1, 180⟩]
  s20 := denseArray 15 [⟨1, 1, 40⟩, ⟨1, 8, 40⟩, ⟨2, 10, 20⟩, ⟨3, 3, 40⟩, ⟨3, 6, 40⟩, ⟨4, 14, 40⟩, ⟨6, 3, 40⟩, ⟨7, 10, 20⟩, ⟨8, 1, 40⟩, ⟨10, 2, 20⟩, ⟨10, 7, 20⟩, ⟨11, 11, 40⟩, ⟨12, 12, 40⟩, ⟨14, 4, 40⟩]
  s21 := denseArray 10 [⟨0, 4, 40⟩, ⟨1, 8, 40⟩, ⟨3, 7, 40⟩, ⟨4, 0, 40⟩, ⟨7, 3, 40⟩, ⟨8, 1, 40⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨4, 5, 60⟩, ⟨5, 4, 60⟩, ⟨7, 8, 60⟩, ⟨8, 7, 60⟩]
  u43 := denseArray 10 [⟨2, 3, 120⟩, ⟨3, 2, 120⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 []
  u413 := denseArray 8 [⟨0, 7, 120⟩, ⟨7, 0, 120⟩]
  u430 := denseArray 7 []

theorem fastMomentTables_host16 :
    fastMomentTables (maskOfNat 4649) =
      fastHostTables16 := by
  calc
    fastMomentTables (maskOfNat 4649) =
        host16Checkpoint6 :=
      fastMomentTables_eq_host16Checkpoint
    _ = fastHostTables16 := by rfl
def hostTables16 : MomentTables := mkMomentTables
  [⟨0, 1, 180⟩, ⟨1, 0, 180⟩, ⟨1, 2, 180⟩, ⟨2, 1, 180⟩]
  [⟨1, 1, 40⟩, ⟨1, 8, 40⟩, ⟨2, 10, 20⟩, ⟨3, 3, 40⟩, ⟨3, 6, 40⟩, ⟨4, 14, 40⟩, ⟨6, 3, 40⟩, ⟨7, 10, 20⟩, ⟨8, 1, 40⟩, ⟨10, 2, 20⟩, ⟨10, 7, 20⟩, ⟨11, 11, 40⟩, ⟨12, 12, 40⟩, ⟨14, 4, 40⟩]
  [⟨0, 4, 40⟩, ⟨1, 8, 40⟩, ⟨3, 7, 40⟩, ⟨4, 0, 40⟩, ⟨7, 3, 40⟩, ⟨8, 1, 40⟩]
  []
  [⟨4, 5, 60⟩, ⟨5, 4, 60⟩, ⟨7, 8, 60⟩, ⟨8, 7, 60⟩]
  [⟨2, 3, 120⟩, ⟨3, 2, 120⟩]
  []
  []
  [⟨0, 7, 120⟩, ⟨7, 0, 120⟩]
  []

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host16 : momentTables (maskOfNat 4649) = hostTables16 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host16
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host16 : targetCounts (maskOfNat 4649) = (0, 0, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound16 : sosFromTables hostTables16 ≤ targetCoefficient (maskOfNat 4649) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host16]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables16, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host16 :
    sosCoefficient (maskOfNat 4649) ≤ targetCoefficient (maskOfNat 4649) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host16]
  exact hostBound16

end Erdos128.C4Certificate
