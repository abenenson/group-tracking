module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sharp limits for named switches

The register size and bit budget stay fixed as the number of sweeps grows.
Each horizon allows its own tables. Independent randomization averages the
scores of fixed tables, as in `seed_inf`, `seed_sup` and `safe_positive_seed`.
-/

public section
namespace GroupTracking.Switches
open GroupTracking.Contraction Filter Topology

variable {n b : ℕ}

/-- The residual weight tends to zero even with no bits of memory. -/
theorem residual_limit (b : ℕ) :
    Tendsto (fun k ↦ min 1 (cubeCap b k)) atTop (𝓝 0) := by
  have hb : 0 < cubeExponent b := by unfold cubeExponent; positivity
  have he : Real.exp (-cubeExponent b) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1 - (1 - Real.exp (-cubeExponent b))/4 by linarith [Real.exp_pos (-cubeExponent b)])
    (by linarith)
  have hc : Tendsto (cubeCap b) atTop (𝓝 0) := by
    have h := ht.const_mul ((8*(2:ℝ)^b/3) * Real.exp (2*cubeExponent b))
    rw [mul_zero] at h
    exact h
  simpa using (tendsto_const_nhds (x := (1:ℝ))).min hc

private theorem inf_limit (S : ℕ → Set ℝ) (v : ℝ)
    (h : ∀ k, v ∈ S k ∧ ∀ z ∈ S k, (1 - min 1 (cubeCap b k)) * v ≤ z) :
    Tendsto (fun k ↦ sInf (S k)) atTop (𝓝 v) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ)) |>.sub (residual_limit b)).mul_const v
  rw [sub_zero, one_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun k ↦ le_csInf ⟨v, (h k).1⟩ (h k).2)
    (fun k ↦ csInf_le ⟨_, fun _ hz ↦ (h k).2 _ hz⟩ (h k).1)

/-- The least average squared error tends to one quarter per missing bit. -/
theorem squared_tally_limit (hb : b ≤ n) :
    Tendsto (fun k ↦ sInf (squaredScores n b k)) atTop (𝓝 (((n:ℝ)-b)/4)) :=
  inf_limit _ _ (squared_tally_bounds hb)

/-- A late named bit has limiting minimum error half the fraction of missing bits. -/
theorem named_error_limit [NeZero n] (hb : b ≤ n) :
    Tendsto (fun k ↦ sInf (namedErrors n b k)) atTop (𝓝 (((n:ℝ)-b)/(2*n))) :=
  inf_limit _ _ (named_error_bounds hb)

/-- For a safe rule the limiting minimum lookup probability equals the
fraction of missing bits. -/
theorem named_lookup_limit [NeZero n] (hb : b ≤ n) :
    Tendsto (fun k ↦ sInf (namedLookups n b k)) atTop (𝓝 (1-(b:ℝ)/n)) :=
  inf_limit _ _ (named_lookup_bounds hb)

/-- The best globally safe tally coverage vanishes below half memory.
At or above half memory it tends to one reciprocal power of two per missing bit. -/
theorem tally_coverage_limit (hb : b ≤ n) :
    Tendsto (fun k ↦ sSup (tallyCoverages n b k)) atTop
      (𝓝 (if 2*b < n then (0:ℝ) else 1/(2:ℝ)^(n-b))) := by
  let v := if 2*b < n then (0:ℝ) else 1/(2:ℝ)^(n-b)
  have ht := ((tendsto_const_nhds (x := (1:ℝ)) |>.sub (residual_limit b)).mul_const v).add
    (residual_limit b)
  rw [sub_zero, one_mul, add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k ↦ le_csSup ⟨1, (coverages_bdd n b k).2⟩ (tally_coverage_bounds hb k).1)
    (fun k ↦ csSup_le ⟨v, (tally_coverage_bounds hb k).1⟩ (tally_coverage_bounds hb k).2)

end GroupTracking.Switches
