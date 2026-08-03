import Erdos128.C4Certificate.Evaluation
import Erdos128.C4Certificate.HostCheckpoints.Host35

namespace Erdos128.C4Certificate

def fastHostTables35 : FastMomentTables where
  s0 := denseArray 3 [⟨0, 2, 144⟩, ⟨2, 0, 144⟩, ⟨2, 2, 432⟩]
  s20 := denseArray 15 [⟨0, 9, 48⟩, ⟨9, 0, 48⟩, ⟨9, 9, 48⟩, ⟨13, 13, 192⟩]
  s21 := denseArray 10 [⟨2, 9, 96⟩, ⟨5, 9, 96⟩, ⟨9, 2, 96⟩, ⟨9, 5, 96⟩]
  u40 := denseArray 16 [⟨15, 15, 48⟩]
  u41 := denseArray 12 []
  u43 := denseArray 10 []
  u47 := denseArray 9 [⟨1, 8, 192⟩, ⟨8, 1, 192⟩]
  u412 := denseArray 9 []
  u413 := denseArray 8 []
  u430 := denseArray 7 [⟨3, 3, 144⟩, ⟨6, 6, 144⟩]

theorem fastMomentTables_host35 :
    fastMomentTables (maskOfNat 15768) =
      fastHostTables35 := by
  calc
    fastMomentTables (maskOfNat 15768) =
        host35Checkpoint6 :=
      fastMomentTables_eq_host35Checkpoint
    _ = fastHostTables35 := by rfl
def hostTables35 : MomentTables := mkMomentTables
  [⟨0, 2, 144⟩, ⟨2, 0, 144⟩, ⟨2, 2, 432⟩]
  [⟨0, 9, 48⟩, ⟨9, 0, 48⟩, ⟨9, 9, 48⟩, ⟨13, 13, 192⟩]
  [⟨2, 9, 96⟩, ⟨5, 9, 96⟩, ⟨9, 2, 96⟩, ⟨9, 5, 96⟩]
  [⟨15, 15, 48⟩]
  []
  []
  [⟨1, 8, 192⟩, ⟨8, 1, 192⟩]
  []
  []
  [⟨3, 3, 144⟩, ⟨6, 6, 144⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem momentTables_host35 : momentTables (maskOfNat 15768) = hostTables35 := by
  have h := congrArg FastMomentTables.toMomentTables fastMomentTables_host35
  rw [toMomentTables_fastMomentTables] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem targetCounts_host35 : targetCounts (maskOfNat 15768) = (96, 0, 384) := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hostBound35 : sosFromTables hostTables35 ≤ targetCoefficient (maskOfNat 15768) := by
  rw [targetCoefficient_eq_targetCounts, targetCounts_host35]
  norm_num (config := { maxSteps := 1000000 })
    [sosFromTables, hostTables35, certificateTerms,
      tableQuadratic_mkMomentTables_s0, tableQuadratic_mkMomentTables_s20,
      tableQuadratic_mkMomentTables_s21, tableQuadratic_mkMomentTables_u40,
      tableQuadratic_mkMomentTables_u41, tableQuadratic_mkMomentTables_u43,
      tableQuadratic_mkMomentTables_u47, tableQuadratic_mkMomentTables_u412,
      tableQuadratic_mkMomentTables_u413, tableQuadratic_mkMomentTables_u430,
      sparseQuadratic, c4FlagGamma]

theorem certificate_host35 :
    sosCoefficient (maskOfNat 15768) ≤ targetCoefficient (maskOfNat 15768) := by
  rw [sosCoefficient_eq_sosFromTables, momentTables_host35]
  exact hostBound35

end Erdos128.C4Certificate
