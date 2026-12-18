module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Tracking.Variation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pinsker's inequality on a finite uniform space

`pinsker_density` bounds total variation between two densities by relative entropy
in nats. A scalar logarithmic inequality and Cauchy–Schwarz give the constant.
-/

@[expose] public noncomputable section
namespace GroupTracking.Tracking
open GroupTracking.Contraction Finset
open scoped BigOperators Classical

private theorem log_bound {t : ℝ} (ht : 0 < t) :
    (t - 1) * (5 * t + 1) / (2 * t * (t + 2)) ≤ Real.log t := by
  let F (x : ℝ) := Real.log x - (x - 1) * (5 * x + 1) / (2 * x * (x + 2))
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt F ((x - 1)^3 / (x^2 * (x + 2)^2)) x := by
    have h := hasDerivAt_id' x
    have hn := (h.sub_const 1).mul ((h.const_mul 5).add_const 1)
    have hb := (h.const_mul 2).mul (h.add_const 2)
    convert (Real.hasDerivAt_log hx.ne').sub (hn.div hb (by dsimp; positivity)) using 1
    dsimp
    field_simp
    ring
  have hmin : IsMinOn F (Set.Ioi 0) 1 := by
    refine isMinOn_Ioi_of_deriv (hd _ one_pos).continuousAt
      (fun x hx ↦ (hd x hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd x (zero_lt_one.trans hx)).differentiableAt.differentiableWithinAt) ?_ ?_
    · intro x hx
      rw [(hd x hx.1).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (by rw [pow_succ]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hx.2.le))
        (by positivity)
    · intro x hx
      rw [(hd x (zero_lt_one.trans hx)).deriv]
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hx)) _) (by positivity)
  simpa [F, sub_nonneg] using hmin (show t ∈ Set.Ioi (0 : ℝ) from ht)

private theorem scalar_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0) :
    3 * (x-y)^2 ≤ 2 * (x + 2*y) * (x*(Real.log x - Real.log y) - x + y) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    nlinarith [sq_nonneg y]
  have hy' := hy.lt_of_ne (Ne.symm (mt hs h.ne'))
  have b := log_bound (div_pos h hy')
  rw [Real.log_div h.ne' hy'.ne'] at b
  field_simp at b
  linarith

variable {G : Type} [Fintype G]

/-- Half the mean absolute difference under the uniform law. -/
def columnTV (p q : G → ℝ) : ℝ := (𝔼 x, |p x - q x|) / 2

/-- Pinsker's inequality for densities with respect to the finite uniform law. -/
theorem pinsker_density {p q : G → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hs : ∀ x, q x = 0 → p x = 0) (mp : (𝔼 x, p x) = 1) (mq : (𝔼 x, q x) = 1) :
    2 * columnTV p q ^ 2 ≤ 𝔼 x, p x * (Real.log (p x) - Real.log (q x)) := by
  let f (x : G) := (p x + 2 * q x) / 3
  let b (x : G) := p x * (Real.log (p x) - Real.log (q x)) - p x + q x
  have hf (x) : 0 ≤ f x := div_nonneg (by linarith [hp x, hq x]) (by norm_num)
  have pair (x) : |p x - q x| ^ 2 ≤ f x * (2 * b x) := by
    rw [sq_abs]
    unfold f b
    linarith [scalar_bound (hp x) (hq x) (hs x)]
  have hb (x) : 0 ≤ 2 * b x := by
    by_cases hx : p x = 0
    · simp [b, hx, hq]
    have h : 0 < f x := div_pos (by linarith [(hp x).lt_of_ne (Ne.symm hx), hq x]) (by norm_num)
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (pair x)) h
  have hc : (𝔼 x, |p x - q x|)^2 ≤ (𝔼 x, f x) * 𝔼 x, 2 * b x := by
    simp only [expect, smul_pow, inv_pow, smul_mul_smul_comm, ← sq]
    gcongr
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ ↦ hf x) (fun x _ ↦ hb x)
      (fun x _ ↦ pair x)
  simp only [f, b, div_eq_mul_inv, ← expect_mul, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, mp, mq] at hc
  unfold columnTV
  linarith

end GroupTracking.Tracking
