import Erdos128.C4Certificate.InducedRelabel

set_option linter.style.header false

/-!
# Six-tuple summation identities for the C4 certificate

The flag certificate is averaged over maps `Fin 6 → V`, hence sampling is
with replacement.  This file gives a named six-coordinate presentation of
that finite function space and records the three elementary factorizations
used by the unrooted, two-root, and four-root flag blocks.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u}

/-- A right-associated product containing six entries of `V`. -/
abbrev Tuple6 (V : Type u) := V × (V × (V × (V × (V × V))))

/-- Assemble six displayed coordinates into a function on `Fin 6`. -/
def sample6 {V : Type u} (a b c d e f : V) : Fin 6 → V
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f

@[simp] theorem sample6_zero {V : Type u} (a b c d e f : V) :
    sample6 a b c d e f 0 = a := rfl

@[simp] theorem sample6_one {V : Type u} (a b c d e f : V) :
    sample6 a b c d e f 1 = b := rfl

@[simp] theorem sample6_two {V : Type u} (a b c d e f : V) :
    sample6 a b c d e f 2 = c := rfl

@[simp] theorem sample6_three {V : Type u} (a b c d e f : V) :
    sample6 a b c d e f 3 = d := rfl

@[simp] theorem sample6_four {V : Type u} (a b c d e f : V) :
    sample6 a b c d e f 4 = e := rfl

@[simp] theorem sample6_five {V : Type u} (a b c d e f : V) :
    sample6 a b c d e f 5 = f := rfl

/-- Coordinatewise equivalence between six-tuples and sixfold products. -/
def tuple6Equiv (V : Type u) : (Fin 6 → V) ≃ Tuple6 V where
  toFun x := (x 0, x 1, x 2, x 3, x 4, x 5)
  invFun x := sample6 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨a, b, c, d, e, f⟩
    rfl

@[simp]
theorem tuple6Equiv_symm_apply (x : Tuple6 V) :
    (tuple6Equiv V).symm x =
      sample6 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  rfl

/-- Replace a sum over `Fin 6 → V` by six displayed nested sums. -/
theorem sum_sample6 [Fintype V] (F : (Fin 6 → V) → ℚ) :
    (∑ x : Fin 6 → V, F x) =
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
        F (sample6 a b c d e f) := by
  calc
    (∑ x : Fin 6 → V, F x) =
        ∑ y : Tuple6 V, F ((tuple6Equiv V).symm y) := by
      exact Fintype.sum_equiv (tuple6Equiv V) F
        (fun y => F ((tuple6Equiv V).symm y))
        (fun x => by simp)
    _ = _ := by
      simp only [Fintype.sum_prod_type, tuple6Equiv_symm_apply]

/-- Products on two disjoint triples factor as a square after summation. -/
theorem sum_six_unrooted_square [Fintype V]
    (weight : ℚ) (value : V → V → V → ℚ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
      weight * value a b c * value d e f) =
      weight * (∑ a : V, ∑ b : V, ∑ c : V, value a b c) ^ 2 := by
  rw [pow_two]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  ring

/-- With two fixed roots, products on two disjoint pairs of leaves factor as
a square inside the sum over roots. -/
theorem sum_six_two_root_square [Fintype V]
    (weight : ℚ) (value : V → V → V → V → ℚ) :
    (∑ r₀ : V, ∑ r₁ : V, ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
      weight * value r₀ r₁ a b * value r₀ r₁ c d) =
      ∑ r₀ : V, ∑ r₁ : V,
        weight * (∑ a : V, ∑ b : V, value r₀ r₁ a b) ^ 2 := by
  apply Finset.sum_congr rfl
  intro r₀ _
  apply Finset.sum_congr rfl
  intro r₁ _
  rw [pow_two]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  ring

/-- With four fixed roots, products on two independent leaves factor as a
square inside the sum over roots. -/
theorem sum_six_four_root_square [Fintype V]
    (weight : ℚ) (value : V → V → V → V → V → ℚ) :
    (∑ r₀ : V, ∑ r₁ : V, ∑ r₂ : V, ∑ r₃ : V, ∑ a : V, ∑ b : V,
      weight * value r₀ r₁ r₂ r₃ a * value r₀ r₁ r₂ r₃ b) =
      ∑ r₀ : V, ∑ r₁ : V, ∑ r₂ : V, ∑ r₃ : V,
        weight * (∑ a : V, value r₀ r₁ r₂ r₃ a) ^ 2 := by
  apply Finset.sum_congr rfl
  intro r₀ _
  apply Finset.sum_congr rfl
  intro r₁ _
  apply Finset.sum_congr rfl
  intro r₂ _
  apply Finset.sum_congr rfl
  intro r₃ _
  rw [pow_two]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  ring

end

end Erdos128.C4Certificate
