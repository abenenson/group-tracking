module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import GroupTracking.Contraction.Rms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A large set of close translates

For a unit column, each nonzero output bucket picks its own unit test function.
If the sum of bucket norms barely decreases, the average squared distance from
these tests is small. A strict tail bound then gives a single bucket with
more than a `1/(W+1)` fraction of all translations close to its test.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G : Type} [Group G] [Fintype G] {W : ℕ}

/-- Contribution from a single source column to output symbol `j`. -/
def bucket (v : G → Fin W) (f : G → ℝ) (j : Fin W) (x : G) :=
  𝔼 g, if v g = j then tr g f x else 0

/-- The contraction factor is nonnegative for positive width. -/
theorem rate_nonneg (hW : 0 < W) : 0 ≤ rate W := by
  have h : (1:ℝ) ≤ W := by exact_mod_cast hW
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity), one_mul]
  have hs : 1 ≤ (6 * (W : ℝ))^2 := one_le_pow₀ (by linarith)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hs) (one_le_pow₀ (by linarith))

/-- Every finite positive width gives strict contraction. -/
theorem rate_lt_one (W : ℕ) (hW : 0 < W) : rate W < 1 := by
  exact sub_lt_self _ (by positivity)

namespace Column

/-- A unit direction when the column is nonzero, zero otherwise. -/
def test (f : G → ℝ) (x : G) := (rms f)⁻¹ * f x

omit [Group G] in
private theorem test_sq (f : G → ℝ) : (𝔼 x, (test f x)^2) ≤ 1 := by
  rw [← rms_sq]
  unfold test
  rw [rms_mul _ (inv_nonneg.mpr (rms_nonneg _))]
  by_cases h : rms f = 0
  · simp [h]
  simp [h]

omit [Group G] in
private theorem test_pair (f : G → ℝ) : (𝔼 x, f x * test f x) = rms f := by
  simp_rw [test, mul_left_comm (f _) (rms f)⁻¹, ← sq, ← mul_expect, ← rms_sq]
  by_cases h : rms f = 0
  · simp [h]
  rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

private theorem pair_buckets (v : G → Fin W) (f : G → ℝ) (z : Fin W → G → ℝ) :
    (𝔼 g, 𝔼 x, tr g f x * z (v g) x) = ∑ j, 𝔼 x, bucket v f j x * z j x := by
  simp_rw [bucket, expect_mul, ite_mul, zero_mul]
  rw [← expect_sum_comm, expect_comm]
  simp_rw [← expect_sum_comm]
  simp

private theorem error_le (v : G → Fin W) {f : G → ℝ} (hu : rms f = 1) :
    (𝔼 g, 𝔼 x, (tr g f x - test (bucket v f (v g)) x)^2) ≤
      2 * (1 - ∑ j, rms (bucket v f j)) := by
  have ht : (𝔼 g, 𝔼 x, (test (bucket v f (v g)) x)^2) ≤ 1 :=
    expect_le univ_nonempty fun _ _ ↦ test_sq _
  have hp := pair_buckets v f (fun j ↦ test (bucket v f j))
  simp_rw [test_pair] at hp
  have hs (g : G) : (𝔼 x, (tr g f x)^2) = 1 := by
    rw [← rms_sq, rms_tr, hu, one_pow]
  simp_rw [sub_sq, mul_assoc, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    hs, expect_const univ_nonempty, hp]
  linarith

private theorem strict_tail {e : G → ℝ} (he : ∀ g, 0 ≤ e g) {t : ℝ} (ht : 0 < t)
    (h : (𝔼 g, e g) < t / (W + 1 : ℝ)) :
    (W + 1) * (univ.filter fun g ↦ t < e g).card < Fintype.card G := by
  let s := univ.filter fun g ↦ t < e g
  have hs : s.card * t ≤ ∑ g, e g := calc
    _ = ∑ _g ∈ s, t := by simp
    _ ≤ ∑ g ∈ s, e g := sum_le_sum fun _ hg ↦ ((mem_filter.mp hg).2).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ ↦ he g
  rw [expect_eq_sum_div_card, card_univ, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  have h' : ((W:ℝ)+1) * s.card < Fintype.card G := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith [mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ W + 1 by positivity)]
  exact_mod_cast h'

omit [Group G] in
private theorem large_fiber (v : G → Fin W) {e : G → ℝ} {t : ℝ}
    (h : (W + 1) * (univ.filter fun g ↦ t < e g).card < Fintype.card G) :
    ∃ j, Fintype.card G < (W + 1) *
      ((univ.filter fun g ↦ ¬t < e g).filter fun g ↦ v g = j).card := by
  let s := univ.filter fun g ↦ ¬t < e g
  by_contra! hn
  have hs : (W+1) * s.card ≤ W * Fintype.card G := calc
    _ = ∑ j, (W+1) * (s.filter fun g ↦ v g = j).card := by
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
      simp
    _ ≤ ∑ _j : Fin W, Fintype.card G := sum_le_sum fun j _ ↦ by simpa [s] using hn j
    _ = _ := by simp
  have hc : (univ.filter fun g ↦ t < e g).card + s.card = Fintype.card G :=
    (card_filter_add_card_filter_not _).trans card_univ
  linarith [congrArg ((W+1) * ·) hc]

/-- If cancellation alone is insufficient, many translates in one bucket are
close to the same test. The fixed positive threshold also handles zero error. -/
theorem close_set (hW : 0 < W) (v : G → Fin W) {f : G → ℝ} (hu : rms f = 1)
    (h : rate W < ∑ j, rms (bucket v f j)) :
    ∃ (j : Fin W) (B : Finset G) (z : G → ℝ), Fintype.card G < (W+1)*B.card ∧
      (∀ g ∈ B, v g = j) ∧
      ∀ g ∈ B, (𝔼 x, (tr g f x - z x)^2) ≤ 1/(64*(6*(W:ℝ))^2*((W:ℝ)+1)) := by
  let t := 1/(64*(6*(W:ℝ))^2*((W:ℝ)+1))
  let e (g : G) := 𝔼 x, (tr g f x - test (bucket v f (v g)) x)^2
  have ht : 0 < t := by unfold t; positivity
  have he : (𝔼 g, e g) < t / (W + 1 : ℝ) := calc
    _ ≤ _ := error_le v hu
    _ < 2 * (1 - rate W) := by linarith
    _ = _ := by unfold t rate; field_simp; ring
  obtain ⟨j, hj⟩ := large_fiber v (strict_tail
    (fun _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _) ht he)
  refine ⟨j, _, test (bucket v f j), hj, fun _ hg ↦ (mem_filter.mp hg).2, ?_⟩
  intro g hg
  rw [← (mem_filter.mp hg).2]
  exact le_of_not_gt (mem_filter.mp (mem_filter.mp hg).1).2

end Column
end GroupTracking.Contraction
