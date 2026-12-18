module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Tracking.Variation
public import GroupTracking.Switches.Timing
public import GroupTracking.Contraction.CubeBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous linear-sketch guarantees

The whole-mask exponential estimate gives a dimension-free square-root bound.
The same public seed distribution works at every final vector and for every
unit-bounded loss table.
-/

@[expose] public noncomputable section
namespace GroupTracking.Tracking
open GroupTracking.Contraction Finset Real

variable {n b k : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] {P : CondKernel (Cube n) Y}

private theorem threshold (hb : 1 ≤ b) (hk : 0 < k) {r : ℝ}
    (hr : r = 6 * ((b : ℝ)+1) * √(log ((2:ℝ)^b) / k)) (hr1 : r ≤ 1) :
    12 * ((b:ℝ)+1) * ((b:ℝ)+3+log (1/r)) ≤ k := by
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hl : 2 / 3 ≤ log ((2:ℝ)^b) := by
    rw [log_pow]
    nlinarith [Real.log_two_gt_d9]
  have hp : 0 < log ((2:ℝ)^b) := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsq : (k:ℝ) * r^2 = 36 * ((b:ℝ)+1)^2 * log ((2:ℝ)^b) := by
    rw [hr, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have aux : ((b:ℝ)+3+log (1/r)) * r^2 ≤ 3 * ((b:ℝ)+1) * log ((2:ℝ)^b) := by
    calc
      _ ≤ ((b:ℝ)+3+(1/r-1)) * r^2 := by
        exact mul_le_mul_of_nonneg_right
          (add_le_add_right (log_le_sub_one_of_pos (by positivity)) _) (sq_nonneg _)
      _ = ((b:ℝ)+2) * r^2 + r := by field_simp; ring
      _ ≤ ((b:ℝ)+2) * 1 + 1 := by gcongr; nlinarith
      _ ≤ _ := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
  rw [hsq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ 12 * ((b:ℝ)+1))).trans_eq
    (by ring)

/-- With `k + 1` independent whole masks and free last read, a public mixture of
linear sketches of exactly `b` bits simulates all final vectors simultaneously. -/
theorem linear_tv (hk : 0 < k) (hP : Controlled (2^b) k P) :
    ∃ Q, Mixture (LinearSketch b) Q ∧ ∀ t, (∑ y, |P t y - Q t y|) / 2 ≤
      min 1 (6 * ((b : ℝ)+1) * √(log ((2:ℝ)^b) / k)) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [pow_zero] at hP
    have hm := one_state_mixture hP
    refine ⟨P, hm.mono (fun f hf ↦ sketch_linear (by simpa using hf)), ?_⟩
    intro t
    simp
  let r := 6 * ((b : ℝ)+1) * √(log ((2:ℝ)^b) / k)
  have h : ∃ δ ∈ Set.Icc (0 : ℝ) (min 1 r), Split (LinearSketch b) P δ := by
    rcases le_total 1 r with h | h
    · rw [min_eq_left h]
      obtain ⟨δ, hd, hs⟩ := linear_contamination hP
      exact ⟨δ, ⟨hd.1, hd.2.trans (min_le_left _ _)⟩, hs⟩
    rw [min_eq_right h]
    have hl := Real.log_pos (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hb.ne')
    exact linear_mask_threshold hP (by unfold r; positivity) h (threshold hb hk rfl h)
  obtain ⟨δ, hd, Q, R, hQ, hR, he⟩ := h
  exact ⟨Q, hQ, fun t ↦ (rowTV_of_split hd.1 hQ.channel hR he t).trans hd.2⟩

/-- One linear simulation transfers all unit-bounded per-vector guarantees.
The horizon counts whole masks before the additional free final read. -/
theorem linear_score (hk : 0 < k) (hP : Controlled (2^b) k P) {δ : ℝ} (hd : 0 < δ)
    (ht : 36 * ((b:ℝ)+1)^2 * b * log 2 / δ^2 ≤ k) :
    ∃ Q, Mixture (LinearSketch b) Q ∧
      ∀ (ℓ : Cube n → Y → ℝ) (ε : ℝ), (∀ t y, ℓ t y ∈ Set.Icc (0:ℝ) 1) →
        (∀ t, ∑ y, P t y * ℓ t y ≤ ε) → ∀ t, ∑ y, Q t y * ℓ t y ≤ ε + δ := by
  obtain ⟨Q, hQ, he⟩ := linear_tv hk hP
  have hc : IsChannel P := by
    apply convexHull_min _ channel_convex hP
    rintro _ ⟨C, rfl⟩
    exact finish_channel C.read (boundary_channel C k)
  have hr : 6 * ((b:ℝ)+1) * √(log ((2:ℝ)^b) / k) ≤ δ := by
    rw [log_pow]
    have hlog := log_pos (by norm_num : (1:ℝ) < 2)
    apply le_of_sq_le_sq _ hd.le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)] at ht
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨Q, hQ, fun ℓ ε hℓ hε t ↦ ?_⟩
  exact (score_le_of_rowTV hc hQ.channel t (ℓ t) (hℓ t)).trans
    (add_le_add (hε t) ((he t).trans ((min_le_right _ _).trans hr)))

/-- Causality on the individual flips suffices for the simultaneous guarantee
on the stored state, with a single choice of public mixture for all words. -/
theorem causal_state_tv (hk : 0 < k)
    (s : Cube n → Switches.Masks n k → Fin (2 ^ b))
    (hs : GroupTracking.Contraction.Stream.Causal (Switches.sweeps n k Unit) (fun _ ↦ 2 ^ b)
      (Switches.onTape fun x m _ ↦ s x m)) :
    ∃ Q, Mixture (LinearSketch b) Q ∧
      ∀ t, rowTV (Switches.stateKernel s) Q t ≤
        min 1 (6 * ((b : ℝ)+1) * √(log ((2:ℝ)^b) / k)) := by
  obtain ⟨C, he⟩ := Switches.causal_state_terminal s hs
  exact linear_tv hk (subset_convexHull ℝ _ ⟨C, he⟩)

end GroupTracking.Tracking
