module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform root mean square

The bounds `rms_add_le` and `rms_expect_le` allow an update to combine
contributions to the same output symbol. Translation preserves the norm.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators

variable {ι G : Type} [Fintype G]

/-- The absolute mean is bounded by the root mean square. -/
theorem sq_expect_le (s : Finset ι) (f : ι → ℝ) :
    (𝔼 i ∈ s, f i)^2 ≤ 𝔼 i ∈ s, (f i)^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  simpa [expect_const hs] using expect_mul_sq_le_sq_mul_sq s f (fun _ ↦ (1:ℝ))

/-- Root mean square is nonnegative. -/
theorem rms_nonneg (f : G → ℝ) : 0 ≤ rms f := by
  exact Real.sqrt_nonneg _

/-- Squaring recovers the second moment. -/
theorem rms_sq (f : G → ℝ) : rms f ^ 2 = 𝔼 x, (f x)^2 := by
  exact Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)

/-- Translations permute the sample space. -/
theorem rms_tr [Group G] (g : G) (f : G → ℝ) : rms (tr g f) = rms f := by
  unfold rms
  exact congrArg Real.sqrt (Fintype.expect_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ ↦ rfl)

/-- Positive homogeneity of root mean square. -/
theorem rms_mul (a : ℝ) (ha : 0 ≤ a) (f : G → ℝ) :
    rms (fun x ↦ a * f x) = a * rms f := by
  simp_rw [rms, mul_pow, ← mul_expect, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- The triangle inequality for root mean square. -/
theorem rms_add_le (f g : G → ℝ) : rms (fun x ↦ f x + g x) ≤ rms f + rms g := by
  have h := expect_mul_sq_le_sq_mul_sq univ f g
  rw [← rms_sq, ← rms_sq, ← mul_pow] at h
  have hfg := le_of_sq_le_sq h (mul_nonneg (rms_nonneg f) (rms_nonneg g))
  apply le_of_sq_le_sq _ (add_nonneg (rms_nonneg _) (rms_nonneg _))
  rw [rms_sq]
  simp_rw [add_sq, mul_assoc, expect_add_distrib, ← mul_expect, ← rms_sq]
  linarith

/-- The mean is bounded by the root mean square. -/
theorem expect_le_rms (f : G → ℝ) : 𝔼 x, f x ≤ rms f := by
  apply le_of_sq_le_sq _ (rms_nonneg _)
  rw [rms_sq]
  exact sq_expect_le _ _

/-- Root mean square vanishes on the zero column. -/
@[simp] theorem rms_zero : rms (0 : G → ℝ) = 0 := by
  simp [rms]

/-- Subadditivity for finite sums. -/
theorem rms_sum_le (s : Finset ι) (f : ι → G → ℝ) :
    rms (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, rms (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rms]
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (rms_add_le _ _).trans (add_le_add le_rfl ih)

/-- Subadditivity for averages, including empty buckets. -/
theorem rms_expect_le (s : Finset ι) (f : ι → G → ℝ) :
    rms (fun x ↦ 𝔼 i ∈ s, f i x) ≤ 𝔼 i ∈ s, rms (f i) := by
  simp_rw [expect_eq_sum_div_card, div_eq_inv_mul]
  rw [rms_mul _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (rms_sum_le s f) (by positivity)

end GroupTracking.Contraction
