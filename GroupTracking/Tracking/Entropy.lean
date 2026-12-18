module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Tracking.Pinsker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An update with small posterior change

`exists_small_update` bounds the mean squared total variation at one of the
storage updates. The controller's actual next symbol supplies the comparison
density. There is no minimization over possible successors.
-/

@[expose] public noncomputable section
namespace GroupTracking.Tracking
open GroupTracking.Contraction Finset
open scoped BigOperators Classical

variable {G : Type} [Fintype G] {W : ℕ} {E : CondKernel G (Fin W)}

/-- Probability of the memory symbol under a uniform product. -/
def symbolMass (E : CondKernel G (Fin W)) (s : Fin W) := 𝔼 x, E x s

/-- Density of the conditional product relative to uniform. A symbol of zero
mass receives the uniform density, which is multiplied by zero in every average. -/
def posterior (E : CondKernel G (Fin W)) (s : Fin W) (x : G) :=
  if symbolMass E s = 0 then 1 else E x s / symbolMass E s

private def information (E : CondKernel G (Fin W)) :=
  ∑ s, 𝔼 x, E x s * Real.log (posterior E s x)

/-- The mass of a memory symbol is nonnegative. -/
theorem symbolMass_nonneg (h : IsChannel E) (s : Fin W) : 0 ≤ symbolMass E s :=
  expect_nonneg fun x _ ↦ h.1 x s

/-- A symbol of zero mass has an identically zero column. -/
theorem symbolMass_mul_posterior (h : IsChannel E) (s : Fin W) (x : G) :
    symbolMass E s * posterior E s x = E x s := by
  unfold posterior
  split
  next hz =>
    have h0 := (expect_eq_zero_iff_of_nonneg (s := univ)
      (f := fun t ↦ E t s) (fun t _ ↦ h.1 t s)).mp hz x (mem_univ _)
    rw [hz, zero_mul, h0]
  next hn => exact mul_div_cancel₀ _ hn

/-- Every posterior density is nonnegative. -/
theorem posterior_nonneg (h : IsChannel E) (s : Fin W) (x : G) : 0 ≤ posterior E s x := by
  unfold posterior
  split
  · exact zero_le_one
  · exact div_nonneg (h.1 x s) (symbolMass_nonneg h s)

section
variable [Nonempty G]

/-- Symbol masses sum to one. -/
theorem sum_symbolMass (h : IsChannel E) : ∑ s, symbolMass E s = 1 := by
  simp [symbolMass, ← expect_sum_comm, h.2]

/-- The completion on null symbols also has unit mean. -/
theorem expect_posterior (E : CondKernel G (Fin W)) (s : Fin W) : (𝔼 x, posterior E s x) = 1 := by
  by_cases hz : symbolMass E s = 0
  · simp [posterior, hz]
  simp only [posterior, ite_eq_right hz, ← expect_div]
  exact div_self hz

private theorem information_nonneg (h : IsChannel E) : 0 ≤ information E := by
  apply sum_nonneg
  intro s _
  have hkl := pinsker_density (p := posterior E s) (q := fun _ ↦ 1)
    (posterior_nonneg h s) (fun _ ↦ zero_le_one) (by simp) (expect_posterior E s) (by simp)
  simp only [Real.log_one, sub_zero] at hkl
  have h0 := mul_nonneg (symbolMass_nonneg h s) ((mul_nonneg zero_le_two (sq_nonneg _)).trans hkl)
  simpa only [mul_expect, ← mul_assoc, symbolMass_mul_posterior h] using h0

private theorem information_le (h : IsChannel E) (hW : 0 < W) :
    information E ≤ Real.log W := by
  have hw : 0 < (W : ℝ) := by positivity
  calc
    _ ≤ ∑ s, 𝔼 x, (E x s * Real.log W + posterior E s x / W - E x s) := by
      refine sum_le_sum fun s _ ↦ expect_le_expect fun x _ ↦ ?_
      have hx : E x s ≤ 1 :=
        (single_le_sum (f := E x) (fun i _ ↦ h.1 x i) (mem_univ s)).trans_eq (h.2 x)
      have hp := posterior_nonneg h s x
      rcases hp.eq_or_lt with he | he
      · have hz := (symbolMass_mul_posterior h s x).symm
        rw [← he, mul_zero] at hz
        simp [hz, ← he]
      have b := Real.log_le_sub_one_of_pos (div_pos he hw)
      rw [Real.log_div he.ne' hw.ne'] at b
      linarith [mul_le_mul_of_nonneg_left b (h.1 x s),
        mul_le_of_le_one_left (div_nonneg hp hw.le) hx]
    _ = _ := by
      simp only [expect_sub_distrib, expect_add_distrib, ← expect_mul, ← expect_div,
        expect_posterior, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← expect_sum_comm, h.2,
        Fintype.expect_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

end

variable [Group G]

/-- Translating the product leaves its uniform law unchanged. -/
theorem expect_shift (g : G) (f : G → ℝ) : (𝔼 x, f (g⁻¹*x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.mulLeft g⁻¹) _ _ (fun _ ↦ rfl)

/-- Mean square change of a symbol's posterior when the next multiplier is observed
and then compressed into the next symbol. -/
def updateCost (u : Fin W → G → Fin W) (E : CondKernel G (Fin W)) (s : Fin W) :=
  𝔼 g, columnTV (tr g (posterior E s)) (posterior (step u E) (u s g)) ^ 2

private theorem support (h : IsChannel E) (u : Fin W → G → Fin W) (s : Fin W) (g x : G)
    (hs : 0 < symbolMass E s) (hz : posterior (step u E) (u s g) x = 0) :
    tr g (posterior E s) x = 0 := by
  have h0 := (symbolMass_mul_posterior (step_channel u h) (u s g) x).symm
  rw [hz, mul_zero] at h0
  let f (b : G) (i : Fin W) := if u i b = u s g then E (b⁻¹*x) i else 0
  have hn (b i) : 0 ≤ f b i := by unfold f; split <;> simp [h.1]
  have hg := (expect_eq_zero_iff_of_nonneg (s := univ)
    (f := fun b ↦ ∑ i, f b i) (fun b _ ↦ sum_nonneg fun i _ ↦ hn b i)).mp h0 g (mem_univ _)
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hn g i)).mp hg s (mem_univ _)
  simpa [f, tr, posterior, hs.ne'] using hi

private theorem symbol_drop (h : IsChannel E) (u : Fin W → G → Fin W) (s : Fin W) (g : G) :
    2 * (symbolMass E s *
      columnTV (tr g (posterior E s)) (posterior (step u E) (u s g)) ^ 2) ≤
    𝔼 x, E (g⁻¹*x) s * (Real.log (posterior E s (g⁻¹*x)) -
      Real.log (posterior (step u E) (u s g) x)) := by
  rcases (symbolMass_nonneg h s).eq_or_lt with hz | hp
  · have he (x) : E x s = 0 := by rw [← symbolMass_mul_posterior h, ← hz, zero_mul]
    simp [← hz, he]
  have hb := pinsker_density (p := tr g (posterior E s))
    (q := posterior (step u E) (u s g)) (fun x ↦ posterior_nonneg h _ _)
    (posterior_nonneg (step_channel u h) _) (fun x ↦ support h u s g x hp)
    ((expect_shift g _).trans (expect_posterior E s)) (expect_posterior _ _)
  rw [mul_left_comm]
  simpa only [tr, mul_expect, ← mul_assoc, symbolMass_mul_posterior h] using
    mul_le_mul_of_nonneg_left hb hp.le

private theorem pair_step (u : Fin W → G → Fin W) (E b : CondKernel G (Fin W)) :
    (∑ s, 𝔼 g, 𝔼 x, E (g⁻¹*x) s * b x (u s g)) = ∑ j, 𝔼 x, step u E x j * b x j := by
  simp_rw [step, expect_mul, sum_mul, ite_mul, zero_mul]
  simp_rw [← expect_sum_comm]
  rw [expect_comm]
  refine expect_congr rfl fun x _ ↦ expect_congr rfl fun g _ ↦ ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun j s ↦
    if u s g = j then E (g⁻¹*x) s * b x j else 0)]
  simp

private theorem drop_bound (h : IsChannel E) (u : Fin W → G → Fin W) :
    2 * (∑ s, symbolMass E s * updateCost u E s) ≤ information E - information (step u E) := by
  let b (x : G) (j : Fin W) := Real.log (posterior (step u E) j x)
  have he (s : Fin W) (g : G) :
      (𝔼 x, E (g⁻¹*x) s * Real.log (posterior E s (g⁻¹*x))) =
      𝔼 x, E x s * Real.log (posterior E s x) :=
    expect_shift g (fun x ↦ E x s * Real.log (posterior E s x))
  have hb := sum_le_sum (s := univ) fun s _ ↦
    expect_le_expect (s := univ) fun g _ ↦ symbol_drop h u s g
  simp only [mul_sub, expect_sub_distrib, sum_sub_distrib, he, Fintype.expect_const,
    ← mul_expect, ← mul_sum] at hb
  unfold information
  rw [← pair_step u E b]
  exact hb

/-- Among the first `k` updates one has small expected squared posterior movement.
The free terminal read is outside these updates. -/
theorem exists_small_update {Y : Type} {k : ℕ} (C : Tables G Y W) (hW : 0 < W) (hk : 0 < k) :
    ∃ i < k, (∑ s, symbolMass (boundary C i) s * updateCost (C.update i) (boundary C i) s)
      ≤ Real.log W / (2 * (k : ℝ)) := by
  let I i := information (boundary C i)
  have h : (𝔼 i ∈ range k, (I i - I (i+1))) ≤ Real.log W / (k : ℝ) := by
    rw [expect_eq_sum_div_card, sum_range_sub', card_range]
    exact div_le_div_of_nonneg_right
      ((sub_le_self _ (information_nonneg (boundary_channel C k))).trans
        (information_le (boundary_channel C 0) hW)) (by positivity)
  obtain ⟨i, hi, hb⟩ := exists_le_of_expect_le (nonempty_range_iff.mpr hk.ne') h
  refine ⟨i, mem_range.mp hi, ?_⟩
  have he := (drop_bound (boundary_channel C i) (C.update i)).trans hb
  rw [mul_comm 2 (k : ℝ), ← div_div]
  linarith

end GroupTracking.Tracking
