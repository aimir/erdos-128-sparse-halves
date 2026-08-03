import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host23

namespace Erdos128.C4Certificate

def fastHostTables23 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 0, 144⟩, ⟨1, 1, 288⟩, ⟨1, 2, 144⟩, ⟨2, 1, 144⟩]
  s20 := denseArray 15 [⟨1, 7, 32⟩, ⟨2, 3, 32⟩, ⟨3, 2, 32⟩, ⟨4, 4, 64⟩, ⟨5, 11, 64⟩, ⟨5, 12, 64⟩, ⟨7, 1, 32⟩, ⟨9, 10, 16⟩, ⟨10, 9, 16⟩, ⟨11, 5, 64⟩, ⟨12, 5, 64⟩]
  s21 := denseArray 10 [⟨0, 0, 16⟩, ⟨1, 3, 64⟩, ⟨3, 1, 64⟩, ⟨6, 6, 32⟩, ⟨6, 9, 32⟩, ⟨9, 6, 32⟩]
  u40 := denseArray 16 []
  u41 := denseArray 12 [⟨9, 9, 96⟩]
  u43 := denseArray 10 [⟨4, 5, 192⟩, ⟨5, 4, 192⟩]
  u47 := denseArray 9 []
  u412 := denseArray 9 [⟨1, 6, 48⟩, ⟨2, 4, 48⟩, ⟨4, 2, 48⟩, ⟨6, 1, 48⟩]
  u413 := denseArray 8 []
  u430 := denseArray 7 [⟨0, 0, 48⟩]

theorem fastMomentTables_host23 :
    fastMomentTables (maskOfNat 24620) =
      fastHostTables23 := by
  calc
    fastMomentTables (maskOfNat 24620) =
        host23Checkpoint6 :=
      fastMomentTables_eq_host23Checkpoint
    _ = fastHostTables23 := by rfl
def hostTables23 : MomentTables := mkMomentTables
  [⟨0, 0, 144⟩, ⟨1, 1, 288⟩, ⟨1, 2, 144⟩, ⟨2, 1, 144⟩]
  [⟨1, 7, 32⟩, ⟨2, 3, 32⟩, ⟨3, 2, 32⟩, ⟨4, 4, 64⟩, ⟨5, 11, 64⟩, ⟨5, 12, 64⟩, ⟨7, 1, 32⟩, ⟨9, 10, 16⟩, ⟨10, 9, 16⟩, ⟨11, 5, 64⟩, ⟨12, 5, 64⟩]
  [⟨0, 0, 16⟩, ⟨1, 3, 64⟩, ⟨3, 1, 64⟩, ⟨6, 6, 32⟩, ⟨6, 9, 32⟩, ⟨9, 6, 32⟩]
  []
  [⟨9, 9, 96⟩]
  [⟨4, 5, 192⟩, ⟨5, 4, 192⟩]
  []
  [⟨1, 6, 48⟩, ⟨2, 4, 48⟩, ⟨4, 2, 48⟩, ⟨6, 1, 48⟩]
  []
  [⟨0, 0, 48⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host23 : momentTables (maskOfNat 24620) = hostTables23 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host23
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host23 : targetCounts (maskOfNat 24620) = (16, 96, 240) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound23 : sosFromTables hostTables23 ≤ targetCoefficient (maskOfNat 24620) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host23]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables23, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host23 :
    sosCoefficient (maskOfNat 24620) ≤ targetCoefficient (maskOfNat 24620) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host23]
  exact hostBound23

end Erdos128.C4Certificate
