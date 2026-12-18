module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Attainment
public import GroupTracking.Contraction.Spectrum
public import GroupTracking.Contraction.Paths
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linear sketches on the binary cube

Only full independent uniform masks are counted. With `n` masks before
the read and one final mask, the explicit bound has base
`1 - (1 - exp(-β))/4`, where `β = 2/(3(b+1))`. No optimality is claimed.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G Y : Type} {W : ℕ}
open Real
variable [Fintype Y] [Nonempty Y] {b d n : ℕ} {P : CondKernel (Cube d) Y}

/-- The decoded sketch has exactly `b` binary output coordinates before readout,
including possible padding. The cap is independent of the input dimension. -/
theorem linear_contamination (hP : Controlled (2^b) n P) :
    ∃ δ ∈ Set.Icc (0:ℝ) (min 1 (cubeCap b n)), Split (LinearSketch b) P δ := by
  obtain ⟨δ, hd, Q, R, hQ, hR, he⟩ :=
    bound_of_packing (by positivity) hP (fun C ↦ cube_packing C n)
  exact ⟨δ, hd, Q, R, hQ.mono (fun _ hf ↦ sketch_linear hf), hR, he⟩

private theorem factor_bound (b : ℕ) :
    1 - (1 - exp (-cubeExponent b))/4 ≤ exp (-(1 / (12*((b:ℝ)+1)))) := by
  have hb : 0 ≤ cubeExponent b := by unfold cubeExponent; positivity
  have hb1 : cubeExponent b ≤ 1 := by
    unfold cubeExponent
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have he : exp (-cubeExponent b) ≤ 1 - cubeExponent b / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm _ (exp _)]
    calc
      (1:ℝ) ≤ (cubeExponent b + 1) * (1 - cubeExponent b / 2) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith)
  rw [show 1 / (12*((b:ℝ)+1)) = cubeExponent b / 8 by unfold cubeExponent; field_simp; ring]
  linarith [add_one_le_exp (-(cubeExponent b / 8))]

/-- A convenient exponential upper bound with all constants explicit. -/
theorem cubeCap_le_exp (b n : ℕ) :
    cubeCap b n ≤ exp ((b:ℝ) + 3 - n / (12*((b:ℝ)+1))) := by
  have hb : cubeExponent b ≤ 2/3 := by
    unfold cubeExponent
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have h1 : (8:ℝ)/3 ≤ exp (5/3) := by linarith [add_one_le_exp (5/3)]
  have h2 : (2:ℝ)^b ≤ exp 1 ^ b :=
    pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) b
  have h3 : exp (2*cubeExponent b) ≤ exp (4/3) := exp_le_exp.mpr (by linarith)
  have h4 : 0 ≤ 1 - (1 - exp (-cubeExponent b))/4 := by linarith [exp_pos (-cubeExponent b)]
  unfold cubeCap
  rw [show 8*(2:ℝ)^b/3 = 8/3*2^b by ring]
  calc
    _ ≤ exp (5/3) * exp 1 ^ b * exp (4/3) * exp (-(1 / (12*((b:ℝ)+1)))) ^ n :=
      mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
        (by positivity) (by positivity)) (pow_le_pow_left₀ h4 (factor_bound b) n)
        (pow_nonneg h4 _) (by positivity)
    _ = _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
      congr 1
      ring

/-- A sufficient whole-mask threshold. There are `n` updates and a final read. -/
theorem linear_mask_threshold (hP : Controlled (2^b) n P) {ε : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1)
    (hn : 12*((b:ℝ)+1)*((b:ℝ)+3+Real.log (1/ε)) ≤ n) :
    ∃ δ ∈ Set.Icc (0:ℝ) ε, Split (LinearSketch b) P δ := by
  obtain ⟨δ, hd, hs⟩ := linear_contamination hP
  have hc : cubeCap b n ≤ ε := by
    refine (cubeCap_le_exp b n).trans ?_
    have hh := (le_div_iff₀ (show (0:ℝ) < 12*(b+1) by positivity)).mpr
      ((mul_comm _ _).le.trans hn)
    rw [one_div, Real.log_inv] at hh
    exact (exp_le_exp.mpr (show _ ≤ log ε by linarith)).trans (exp_log he).le
  exact ⟨δ, ⟨hd.1, hd.2.trans ((min_le_min_left 1 hc).trans (min_eq_right he1).le)⟩, hs⟩

end GroupTracking.Contraction
