import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-!
# The complete low-density optimization for the `131 / 5000` bound

This module formalizes the elementary two-variable calculation in
`sparse_halves_simple.tex`. It proves the exact bound for `F(a, μ)` on
`0 ≤ a ≤ 1 / 2` and `0 ≤ μ ≤ 4 I₀ (1 - a)²`, including the reduction to
three one-variable envelope branches and their monotonicity.
-/

noncomputable section
open Set
namespace Erdos128.LowDensity

def M0 : ℝ := 7 / 44
def I0 : ℝ := 2 / 47
def delta : ℝ := M0 - I0
def C (a : ℝ) : ℝ := 1-a
def P (a : ℝ) : ℝ := a*M0 + C a*I0
def H (a : ℝ) : ℝ := C a * P a / 2
def T1 (a : ℝ) : ℝ := 32*a^2*C a*(P a)^3
def E1 (a : ℝ) : ℝ := H a - T1 a
def T2 (a : ℝ) : ℝ := 8*a*(C a)^2*(P a)^3
def E2 (a : ℝ) : ℝ := H a - T2 a
def E3 (a : ℝ) : ℝ := I0*(C a)^2 - 64*(I0)^3*a*(C a)^5

def L (a : ℝ) : ℝ := min (4*a^2) (a*C a)
def X (a : ℝ) : ℝ := 2*C a*P a
def Cap (a : ℝ) : ℝ := 4*I0*(C a)^2
def B1 (a μ : ℝ) : ℝ := P a - (1+a)/(4*C a)*μ
def F (a μ : ℝ) : ℝ :=
  min (B1 a μ) (μ/4) - L a/(C a)^2*μ^3

theorem derivP (a : ℝ) : HasDerivAt P delta a := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 a := by simpa using hasDerivAt_id a
  have hc : HasDerivAt (fun x : ℝ => 1-x) (-1) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub hx using 1 <;> simp
  have h := (hx.mul_const M0).add (hc.mul_const I0)
  convert h using 1 <;> simp [P, C, delta] <;> ring

theorem derivH (a : ℝ) : HasDerivAt H ((M0 - 2*I0 - 2*delta*a)/2) a := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 a := by simpa using hasDerivAt_id a
  have hc : HasDerivAt (fun x : ℝ => 1-x) (-1) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub hx using 1 <;> simp
  have h := (hc.mul (derivP a)).div_const 2
  convert h using 1 <;> simp [H, P, C, delta] <;> ring

theorem derivT1 (a : ℝ) : HasDerivAt T1
    (32*a*(P a)^2*((2-3*a)*P a + 3*a*C a*delta)) a := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 a := by simpa using hasDerivAt_id a
  have hc : HasDerivAt (fun x : ℝ => 1-x) (-1) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub hx using 1 <;> simp
  have h32 : HasDerivAt (fun _ : ℝ => (32 : ℝ)) 0 a := hasDerivAt_const a (32 : ℝ)
  have h := ((h32.mul (hx.pow 2)).mul hc).mul ((derivP a).pow 3)
  convert h using 1 <;> simp [T1, P, C, delta] <;> ring


theorem derivE1 (a : ℝ) : HasDerivAt E1
    ((M0 - 2*I0 - 2*delta*a)/2 -
      32*a*(P a)^2*((2-3*a)*P a + 3*a*C a*delta)) a := by
  simpa [E1] using (derivH a).sub (derivT1 a)

lemma P_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 88/417) :
    0 < P a ∧ P a ≤ 7/100 := by
  constructor <;> norm_num [P, C, M0, I0] at * <;> nlinarith

lemma E1_monotone : MonotoneOn E1 (Icc 0 (1/5 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1/5 : ℝ))
  · intro x hx
    exact (derivE1 x).continuousAt.continuousWithinAt
  · intro x hx
    exact (derivE1 x).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [interior_Icc] at ha
    have ha0 : 0 ≤ a := le_of_lt ha.1
    have ha1 : a ≤ 1/5 := le_of_lt ha.2
    have hast : a ≤ 88/417 := by norm_num at * <;> linarith
    obtain ⟨hP0, hP1⟩ := P_bounds ha0 hast
    have hc0 : 0 ≤ C a := by simp [C]; linarith
    have hc1 : C a ≤ 1 := by simp [C]; linarith
    have hd0 : 0 < delta := by norm_num [delta, M0, I0]
    have hd1 : delta < 1/8 := by norm_num [delta, M0, I0]
    have hb0 : 0 ≤ (2-3*a)*P a + 3*a*C a*delta := by
      have : 0 ≤ 2-3*a := by linarith
      positivity
    have hb1 : (2-3*a)*P a + 3*a*C a*delta ≤
        2*(7/100 : ℝ) + 3/40 := by
      have hfirst : (2-3*a)*P a ≤ 2*(7/100 : ℝ) := by
        nlinarith [mul_nonneg (show 0 ≤ 3*a from by positivity) (show 0 ≤ P a from hP0.le),
          mul_nonneg (show 0 ≤ 2-3*a from by linarith) (show 0 ≤ 7/100-P a from by linarith)]
      have hsecond : 3*a*C a*delta ≤ (3/40 : ℝ) := by
        nlinarith [mul_nonneg (show 0 ≤ C a from hc0) (show 0 ≤ 1/8-delta from by linarith),
          mul_nonneg (show 0 ≤ 1/5-a from by linarith) (show 0 ≤ C a*delta from by positivity)]
      linarith
    have hP2 : (P a)^2 ≤ (7/100 : ℝ)^2 := by nlinarith [sq_nonneg (P a-7/100)]
    have hT : 32*a*(P a)^2*((2-3*a)*P a + 3*a*C a*delta) < 7/1000 := by
      calc
        32*a*(P a)^2*((2-3*a)*P a + 3*a*C a*delta)
            ≤ 32*(1/5 : ℝ)*(7/100 : ℝ)^2*(2*(7/100 : ℝ)+3/40) := by
              gcongr
        _ < 7/1000 := by norm_num
    have hH : 1/100 < (M0 - 2*I0 - 2*delta*a)/2 := by
      norm_num [M0, I0, delta] at *
      nlinarith
    rw [(derivE1 a).deriv]
    linarith

lemma E1_le_endpoint {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/5) :
    E1 a ≤ E1 (1/5) :=
  E1_monotone ⟨ha0, ha1⟩ ⟨by norm_num, le_rfl⟩ ha1


theorem derivT2 (a : ℝ) : HasDerivAt T2
    (8*C a*(P a)^2*((1-3*a)*P a + 3*a*C a*delta)) a := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 a := by simpa using hasDerivAt_id a
  have hc : HasDerivAt (fun x : ℝ => 1-x) (-1) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub hx using 1 <;> simp
  have h8 : HasDerivAt (fun _ : ℝ => (8 : ℝ)) 0 a := hasDerivAt_const a (8 : ℝ)
  have h := ((h8.mul hx).mul (hc.pow 2)).mul ((derivP a).pow 3)
  convert h using 1 <;> simp [T2, P, C, delta] <;> ring

theorem derivE2 (a : ℝ) : HasDerivAt E2
    ((M0 - 2*I0 - 2*delta*a)/2 -
      8*C a*(P a)^2*((1-3*a)*P a + 3*a*C a*delta)) a := by
  simpa [E2] using (derivH a).sub (derivT2 a)

lemma E2_monotone : MonotoneOn E2 (Icc (1/5 : ℝ) (88/417 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (1/5 : ℝ) (88/417 : ℝ))
  · intro x hx
    exact (derivE2 x).continuousAt.continuousWithinAt
  · intro x hx
    exact (derivE2 x).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [interior_Icc] at ha
    have ha0 : 0 ≤ a := by norm_num; linarith [ha.1]
    have haL : 1/5 ≤ a := le_of_lt ha.1
    have haU : a ≤ 88/417 := le_of_lt ha.2
    obtain ⟨hP0, hP1⟩ := P_bounds ha0 haU
    have hc0 : 0 ≤ C a := by simp [C]; linarith
    have hc1 : C a ≤ 4/5 := by simp [C]; linarith
    have hd0 : 0 < delta := by norm_num [delta, M0, I0]
    have hd1 : delta < 1/8 := by norm_num [delta, M0, I0]
    have ha17 : a < 17/80 := by norm_num at * <;> linarith
    have hb0 : 0 ≤ (1-3*a)*P a + 3*a*C a*delta := by
      have : 0 ≤ 1-3*a := by norm_num at * <;> linarith
      positivity
    have hb1 : (1-3*a)*P a + 3*a*C a*delta ≤
        (2/5 : ℝ)*(7/100) + 3*(17/80 : ℝ)*(4/5)*(1/8) := by
      have hfirst : (1-3*a)*P a ≤ (2/5 : ℝ)*(7/100) := by
        nlinarith [mul_nonneg (show 0 ≤ 3*(a-1/5) from by positivity) (show 0 ≤ P a from hP0.le),
          mul_nonneg (show 0 ≤ 1-3*a from by norm_num at * <;> linarith)
            (show 0 ≤ 7/100-P a from by linarith)]
      have hsecond : 3*a*C a*delta ≤ 3*(17/80 : ℝ)*(4/5)*(1/8) := by
        calc
          3*a*C a*delta ≤ 3*(17/80 : ℝ)*C a*delta := by
            gcongr
          _ ≤ 3*(17/80 : ℝ)*(4/5)*delta := by
            gcongr
          _ ≤ 3*(17/80 : ℝ)*(4/5)*(1/8) := by
            gcongr
      linarith
    have hP2 : (P a)^2 ≤ (7/100 : ℝ)^2 := by nlinarith [sq_nonneg (P a-7/100)]
    have hT : 8*C a*(P a)^2*((1-3*a)*P a + 3*a*C a*delta) < 1/300 := by
      calc
        8*C a*(P a)^2*((1-3*a)*P a + 3*a*C a*delta)
            ≤ 8*(4/5 : ℝ)*(7/100 : ℝ)^2*
                ((2/5 : ℝ)*(7/100)+3*(17/80 : ℝ)*(4/5)*(1/8)) := by
              gcongr
        _ < 1/300 := by norm_num
    have hH : 1/100 < (M0 - 2*I0 - 2*delta*a)/2 := by
      norm_num [M0, I0, delta] at *
      nlinarith
    rw [(derivE2 a).deriv]
    linarith

lemma E2_le_endpoint {a : ℝ} (haL : 1/5 ≤ a) (haU : a ≤ 88/417) :
    E2 a ≤ E2 (88/417) :=
  E2_monotone ⟨haL, haU⟩ ⟨by norm_num, le_rfl⟩ haU

theorem derivE3 (a : ℝ) : HasDerivAt E3
    (-2*I0*C a*(1-32*(I0)^2*(C a)^3*(6*a-1))) a := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 a := by simpa using hasDerivAt_id a
  have hc : HasDerivAt (fun x : ℝ => 1-x) (-1) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub hx using 1 <;> simp
  have hi : HasDerivAt (fun _ : ℝ => I0) 0 a := hasDerivAt_const a I0
  have h64i : HasDerivAt (fun _ : ℝ => 64*(I0)^3) 0 a :=
    hasDerivAt_const a (64*(I0)^3)
  have h := (hi.mul (hc.pow 2)).sub ((h64i.mul hx).mul (hc.pow 5))
  convert h using 1 <;> simp [E3, C] <;> ring

lemma E3_antitone : AntitoneOn E3 (Icc (88/417 : ℝ) (1/2 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc (88/417 : ℝ) (1/2 : ℝ))
  · intro x hx
    exact (derivE3 x).continuousAt.continuousWithinAt
  · intro x hx
    exact (derivE3 x).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [interior_Icc] at ha
    have haL : 88/417 ≤ a := le_of_lt ha.1
    have haU : a ≤ 1/2 := le_of_lt ha.2
    have hc0 : 0 ≤ C a := by simp [C]; linarith
    have hc1 : C a ≤ 1 := by simp [C]; linarith
    have h6 : 0 ≤ 6*a-1 := by norm_num at * <;> linarith
    have h6' : 6*a-1 ≤ 2 := by linarith
    have hprod : 32*(I0)^2*(C a)^3*(6*a-1) ≤ 64*(I0)^2 := by
      calc
        32*(I0)^2*(C a)^3*(6*a-1)
            ≤ 32*(I0)^2*1^3*2 := by gcongr
        _ = 64*(I0)^2 := by ring
    have hbracket : 0 < 1-32*(I0)^2*(C a)^3*(6*a-1) := by
      have : 64*(I0)^2 < 1 := by norm_num [I0]
      linarith
    rw [(derivE3 a).deriv]
    have hi : 0 < I0 := by norm_num [I0]
    have hnonneg : 0 ≤ 2*I0*C a*(1-32*(I0)^2*(C a)^3*(6*a-1)) := by positivity
    linarith

lemma E3_le_endpoint {a : ℝ} (haL : 88/417 ≤ a) (haU : a ≤ 1/2) :
    E3 a ≤ E3 (88/417) :=
  E3_antitone ⟨le_rfl, by norm_num⟩ ⟨haL, haU⟩ haL

lemma endpoint_eq : E2 (88/417) = E3 (88/417) := by
  norm_num [E2, E3, H, T2, P, C, M0, I0]

lemma endpoint_lt : E2 (88/417) < 131/5000 := by
  norm_num [E2, H, T2, P, C, M0, I0]


lemma C_pos {a : ℝ} (ha : a ≤ 1/2) : 0 < C a := by simp [C]; linarith

lemma P_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) : 0 < P a := by
  norm_num [P, C, M0, I0] at *
  nlinarith

lemma L_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) : 0 ≤ L a := by
  simp only [L, le_min_iff]
  constructor
  · positivity
  · have := C_pos ha1
    positivity

lemma L_le_quarter {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) : L a ≤ 1/4 := by
  apply (min_le_right (4*a^2) (a*C a)).trans
  simp only [C]
  nlinarith [sq_nonneg (a-1/2)]

lemma L_eq_left {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/5) : L a = 4*a^2 := by
  apply min_eq_left
  simp only [C]
  nlinarith [mul_nonneg ha0 (show 0 ≤ 1-5*a by linarith)]

lemma L_eq_right {a : ℝ} (ha : 1/5 ≤ a) : L a = a*C a := by
  apply min_eq_right
  simp only [C]
  have ha0 : 0 ≤ a := by linarith
  nlinarith [mul_nonneg ha0 (show 0 ≤ 5*a-1 by linarith)]

lemma X_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) : 0 ≤ X a := by
  have hc := (C_pos ha1).le
  have hp := (P_pos ha0 ha1).le
  simp only [X]
  positivity

lemma Cap_nonneg {a : ℝ} (ha1 : a ≤ 1/2) : 0 ≤ Cap a := by
  have hc := (C_pos ha1).le
  have hi : 0 < I0 := by norm_num [I0]
  simp only [Cap]
  positivity

lemma X_le_Cap {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 88/417) : X a ≤ Cap a := by
  have ha2 : a ≤ 1/2 := by norm_num at * <;> linarith
  have hc : 0 ≤ C a := (C_pos ha2).le
  have hfac : 0 ≤ C a * (88/417-a) := mul_nonneg hc (by linarith)
  norm_num [X, Cap, P, C, M0, I0] at *
  nlinarith

lemma Cap_le_X {a : ℝ} (ha0 : 0 ≤ a) (ha1 : 88/417 ≤ a) (ha2 : a ≤ 1/2) :
    Cap a ≤ X a := by
  have hc : 0 ≤ C a := (C_pos ha2).le
  have hfac : 0 ≤ C a * (a-88/417) := mul_nonneg hc (by linarith)
  norm_num [X, Cap, P, C, M0, I0] at *
  nlinarith

lemma cubic_increasing_to_cap {a u v : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ Cap a) :
    u/4 - L a/(C a)^2*u^3 ≤ v/4 - L a/(C a)^2*v^3 := by
  have hc : 0 < C a := C_pos ha1
  have hL0 : 0 ≤ L a := L_nonneg ha0 ha1
  have hL1 : L a ≤ 1/4 := L_le_quarter ha0 ha1
  have hcap : 0 ≤ Cap a := Cap_nonneg ha1
  have hv0 : 0 ≤ v := hu.trans huv
  have hsum0 : 0 ≤ v^2+v*u+u^2 := by positivity
  have hsum : v^2+v*u+u^2 ≤ 3*(Cap a)^2 := by
    have huC : u ≤ Cap a := huv.trans hv
    have hu2 : u^2 ≤ (Cap a)^2 := by nlinarith [sq_nonneg (u-Cap a)]
    have hv2 : v^2 ≤ (Cap a)^2 := by nlinarith [sq_nonneg (v-Cap a)]
    have huv' : v*u ≤ (Cap a)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ Cap a-v by linarith) (show 0 ≤ u from hu),
        mul_nonneg (show 0 ≤ Cap a-u by linarith) (show 0 ≤ Cap a from hcap)]
    linarith
  have hcoeff : L a/(C a)^2*(v^2+v*u+u^2) < 1/4 := by
    have hC2 : 0 < (C a)^2 := sq_pos_of_pos hc
    have hmul : L a*(v^2+v*u+u^2) ≤ (1/4)*(3*(Cap a)^2) := by
      calc
        L a*(v^2+v*u+u^2) ≤ (1/4)*(v^2+v*u+u^2) := by gcongr
        _ ≤ (1/4)*(3*(Cap a)^2) := by gcongr
    have hc1 : C a ≤ 1 := by simp [C]; linarith
    have hc2le : (C a)^2 ≤ 1 := by nlinarith [sq_nonneg (C a-1)]
    have hi : (12:ℝ)*I0^2 < 1/4 := by norm_num [I0]
    have hinner : (12:ℝ)*I0^2*(C a)^2 < 1/4 := by
      calc
        (12:ℝ)*I0^2*(C a)^2 ≤ 12*I0^2*1 := by gcongr
        _ < 1/4 := by simpa using hi
    have hnum : (1/4 : ℝ)*(3*(Cap a)^2) < (1/4)*(C a)^2 := by
      simp only [Cap]
      have hpos : 0 < (C a)^2*(1/4-12*I0^2*(C a)^2) := by positivity
      nlinarith
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hC2).2 (hmul.trans_lt hnum)
  have hfactor : 0 ≤ (v-u)*(1/4-L a/(C a)^2*(v^2+v*u+u^2)) := by positivity
  nlinarith [hfactor]

lemma affine_cubic_antitone {a u v : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) (hu : 0 ≤ u) (huv : u ≤ v) :
    B1 a v - L a/(C a)^2*v^3 ≤ B1 a u - L a/(C a)^2*u^3 := by
  have hc : 0 < C a := C_pos ha1
  have hL0 : 0 ≤ L a := L_nonneg ha0 ha1
  have hv0 : 0 ≤ v := hu.trans huv
  have hcoef : 0 ≤ (1+a)/(4*C a) := by positivity
  have hsum : 0 ≤ v^2+v*u+u^2 := by positivity
  have hfactor : 0 ≤ (v-u)*((1+a)/(4*C a) +
      L a/(C a)^2*(v^2+v*u+u^2)) := by positivity
  unfold B1
  nlinarith [hfactor]

lemma B1_at_X {a : ℝ} (ha : a ≤ 1/2) : B1 a (X a) = X a/4 := by
  have hc : C a ≠ 0 := (C_pos ha).ne'
  unfold B1 X
  field_simp [hc]
  unfold C
  ring

lemma at_X_eq_E1 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/5) :
    X a/4 - L a/(C a)^2*(X a)^3 = E1 a := by
  have ha2 : a ≤ 1/2 := by linarith
  have hc : C a ≠ 0 := (C_pos ha2).ne'
  rw [L_eq_left ha0 ha1]
  unfold X E1 H T1 C
  field_simp [hc]
  ring

lemma at_X_eq_E2 {a : ℝ} (ha0 : 0 ≤ a) (haL : 1/5 ≤ a) (haU : a ≤ 1/2) :
    X a/4 - L a/(C a)^2*(X a)^3 = E2 a := by
  have hc : C a ≠ 0 := (C_pos haU).ne'
  rw [L_eq_right haL]
  unfold X E2 H T2 C
  field_simp [hc]
  ring

lemma at_Cap_eq_E3 {a : ℝ} (haL : 1/5 ≤ a) (haU : a ≤ 1/2) :
    Cap a/4 - L a/(C a)^2*(Cap a)^3 = E3 a := by
  have hc : C a ≠ 0 := (C_pos haU).ne'
  rw [L_eq_right haL]
  unfold Cap E3 C
  field_simp [hc]
  ring

lemma F_le_E1 {a μ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/5)
    (hμ0 : 0 ≤ μ) (hμcap : μ ≤ Cap a) : F a μ ≤ E1 a := by
  have ha2 : a ≤ 1/2 := by linarith
  have hXcap : X a ≤ Cap a := X_le_Cap ha0 (by norm_num at * <;> linarith)
  have hX0 : 0 ≤ X a := X_nonneg ha0 ha2
  by_cases hμX : μ ≤ X a
  · calc
      F a μ ≤ μ/4 - L a/(C a)^2*μ^3 := by
        exact sub_le_sub_right (min_le_right _ _) _
      _ ≤ X a/4 - L a/(C a)^2*(X a)^3 :=
        cubic_increasing_to_cap ha0 ha2 hμ0 hμX hXcap
      _ = E1 a := at_X_eq_E1 ha0 ha1
  · have hXμ : X a ≤ μ := le_of_not_ge hμX
    calc
      F a μ ≤ B1 a μ - L a/(C a)^2*μ^3 := by
        exact sub_le_sub_right (min_le_left _ _) _
      _ ≤ B1 a (X a) - L a/(C a)^2*(X a)^3 :=
        affine_cubic_antitone ha0 ha2 hX0 hXμ
      _ = X a/4 - L a/(C a)^2*(X a)^3 := by rw [B1_at_X ha2]
      _ = E1 a := at_X_eq_E1 ha0 ha1

lemma F_le_E2 {a μ : ℝ} (ha0 : 0 ≤ a) (haL : 1/5 ≤ a) (haU : a ≤ 88/417)
    (hμ0 : 0 ≤ μ) (hμcap : μ ≤ Cap a) : F a μ ≤ E2 a := by
  have ha2 : a ≤ 1/2 := by norm_num at * <;> linarith
  have hXcap : X a ≤ Cap a := X_le_Cap ha0 haU
  have hX0 : 0 ≤ X a := X_nonneg ha0 ha2
  by_cases hμX : μ ≤ X a
  · calc
      F a μ ≤ μ/4 - L a/(C a)^2*μ^3 := by
        exact sub_le_sub_right (min_le_right _ _) _
      _ ≤ X a/4 - L a/(C a)^2*(X a)^3 :=
        cubic_increasing_to_cap ha0 ha2 hμ0 hμX hXcap
      _ = E2 a := at_X_eq_E2 ha0 haL ha2
  · have hXμ : X a ≤ μ := le_of_not_ge hμX
    calc
      F a μ ≤ B1 a μ - L a/(C a)^2*μ^3 := by
        exact sub_le_sub_right (min_le_left _ _) _
      _ ≤ B1 a (X a) - L a/(C a)^2*(X a)^3 :=
        affine_cubic_antitone ha0 ha2 hX0 hXμ
      _ = X a/4 - L a/(C a)^2*(X a)^3 := by rw [B1_at_X ha2]
      _ = E2 a := at_X_eq_E2 ha0 haL ha2

lemma F_le_E3 {a μ : ℝ} (ha0 : 0 ≤ a) (haL : 88/417 ≤ a) (haU : a ≤ 1/2)
    (hμ0 : 0 ≤ μ) (hμcap : μ ≤ Cap a) : F a μ ≤ E3 a := by
  have ha15 : 1/5 ≤ a := by norm_num at * <;> linarith
  calc
    F a μ ≤ μ/4 - L a/(C a)^2*μ^3 := by
      exact sub_le_sub_right (min_le_right _ _) _
    _ ≤ Cap a/4 - L a/(C a)^2*(Cap a)^3 :=
      cubic_increasing_to_cap ha0 haU hμ0 hμcap le_rfl
    _ = E3 a := at_Cap_eq_E3 ha15 haU

theorem calculus_bound {a μ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) (hμ0 : 0 ≤ μ) (hμcap : μ ≤ Cap a) :
    F a μ < 131/5000 := by
  by_cases ha : a ≤ 1/5
  · exact lt_of_le_of_lt (F_le_E1 ha0 ha hμ0 hμcap)
      (lt_of_le_of_lt (E1_le_endpoint ha0 ha) (by
        norm_num [E1, H, T1, P, C, M0, I0]))
  · have haL : 1/5 ≤ a := le_of_not_ge ha
    by_cases hast : a ≤ 88/417
    · exact lt_of_le_of_lt (F_le_E2 ha0 haL hast hμ0 hμcap)
        (lt_of_le_of_lt (E2_le_endpoint haL hast) endpoint_lt)
    · have hastL : 88/417 ≤ a := le_of_not_ge hast
      exact lt_of_le_of_lt (F_le_E3 ha0 hastL ha1 hμ0 hμcap)
        (lt_of_le_of_lt (E3_le_endpoint hastL ha1) (endpoint_eq ▸ endpoint_lt))

end Erdos128.LowDensity
