module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Law
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Correctness on all inputs and abstention under a law
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction.Safety
open Finset

open scoped BigOperators Classical
variable {D X Y : Type}

/-- Global safety for any truth alphabet, including pairs with zero mass. -/
def Safe (F : X → Y → D) (p : X → Y → Option D) : Prop :=
  ∀ x y b, p x y = some b → F x y = b

/-- Abstention under a possibly dependent joint law. -/
def abstain [Fintype X] [Fintype Y] (μ : Law (X × Y)) (p : X → Y → Option D) :=
  ∑ xy, if p xy.1 xy.2 = none then μ.w xy else 0

/-- Probability of returning an action on independent uniform inputs. -/
def coverage [Fintype X] [Fintype Y] (p : X → Y → Option D) : ℝ :=
  𝔼 x, 𝔼 y, if (p x y).isSome then (1 : ℝ) else 0

/-- On two independent uniform inputs the answer and refusal probabilities sum to one. -/
theorem coverage_eq_one_sub_abstain [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p : X → Y → Option D) :
    coverage p = 1 - abstain ((Law.uniform X).prod (Law.uniform Y)) p := by
  let μ := (Law.uniform X).prod (Law.uniform Y)
  rw [eq_sub_iff_add_eq, ← μ.total, abstain, coverage, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  cases p x y <;> simp [μ, Law.prod, Law.uniform, mul_comm]

end GroupTracking.Contraction.Safety
