module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.GroupBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total variation for a fixed final product

For a controlled kernel the row is conditional on the final product. A single
mixture of sketches must approximate every row with the same choice of weights.
-/

@[expose] public noncomputable section
namespace GroupTracking.Tracking
open GroupTracking.Contraction Finset
open scoped BigOperators

/-- Total variation between two probability rows at the same product. -/
def rowTV {G Y : Type} [Fintype Y] (P Q : CondKernel G Y) (t : G) : ℝ :=
  (∑ y, |P t y - Q t y|) / 2

variable {G Y : Type} [Fintype Y] {P Q R : CondKernel G Y} {W k : ℕ}

/-- Probability rows are at most unit distance apart. -/
theorem rowTV_le_one (hp : IsChannel P) (hq : IsChannel Q) (t : G) :
    rowTV P Q t ≤ 1 := by
  unfold rowTV
  rw [div_le_iff₀ (by norm_num)]
  calc
    _ ≤ ∑ y, (P t y + Q t y) := sum_le_sum fun y _ ↦
      abs_le.mpr ⟨by linarith [hp.1 t y], by linarith [hq.1 t y]⟩
    _ = _ := by rw [sum_add_distrib, hp.2, hq.2]; norm_num

/-- An entrywise contamination weight controls every conditional row at once. -/
theorem rowTV_of_split {δ : ℝ} (hδ : 0 ≤ δ) (hq : IsChannel Q) (hr : IsChannel R)
    (he : ∀ t y, P t y = (1-δ) * Q t y + δ * R t y) (t : G) :
    rowTV P Q t ≤ δ := by
  have h : rowTV P Q t = δ * rowTV R Q t := by
    unfold rowTV
    rw [← mul_div_assoc, mul_sum]
    refine congrArg (· / 2) (sum_congr rfl fun y _ ↦ ?_)
    rw [he, show (1-δ) * Q t y + δ * R t y - Q t y = δ * (R t y - Q t y) by ring,
      abs_mul, abs_of_nonneg hδ]
  rw [h]
  exact mul_le_of_le_one_right hδ (rowTV_le_one hr hq t)

section
variable [Group G] [Fintype G]

/-- The exponential contamination bound gives one public mixture for every final
product. `Controlled W k` starts uniformly and uses `k + 1` independent whole
uniform left multipliers. The free final read sees the previous state and the
last multiplier. This includes `k = 0` and mixtures of time-dependent tables. -/
theorem coset_tv_of_contamination [Nonempty Y] (hW : 0 < W) (hP : Controlled W k P) :
    ∃ δ ∈ Set.Icc (0 : ℝ) (min 1 (Real.sqrt W * rate W ^ k)),
      ∃ Q R, Mixture (Sketch W) Q ∧ IsChannel R ∧
        (∀ t y, P t y = (1-δ) * Q t y + δ * R t y) ∧
        ∀ t, (∑ y, |P t y - Q t y|) / 2 ≤ δ := by
  obtain ⟨δ, hd, Q, R, hq, hr, he⟩ := coset_contamination hW hP
  exact ⟨δ, hd, Q, R, hq, hr, he, rowTV_of_split hd.1 hq.channel hr he⟩

/-- A packed kernel may have nonconstant row mass. Unit *average* mass is
enough for the last multiplier to give a public mixture of sketches. -/
theorem finish_mixture (hW : 0 < W) {E : CondKernel G (Fin W)}
    (hc : ∀ s, Packed W (fun x ↦ E x s)) (hm : (𝔼 x, ∑ s, E x s) = 1)
    (r : Fin W → G → Y) : Mixture (Sketch W) (finish E r) := by
  classical
  have fit : Fits W E E := fun s ↦ ⟨hc s, fun _ ↦ le_rfl⟩
  obtain ⟨a, _, Q, hQ, he⟩ := finish_weighted hW fit r
  have ht : ∑ y, finish E r 1 y = 1 := by
    unfold finish
    rw [← expect_sum_comm, ← hm]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    simp
  simp only [he, ← mul_sum, hQ.channel.2, mul_one] at ht
  have : finish E r = Q := by ext; simp only [he, ht, one_mul]
  rw [this]
  exact hQ

/-- At width one the simulation is exact, including a single multiplier. -/
theorem one_state_mixture (hP : Controlled 1 k P) : Mixture (Sketch 1) P := by
  apply convexHull_min _ (convex_convexHull ℝ _) hP
  rintro _ ⟨C, rfl⟩
  have hc (x : G) (s : Fin 1) : boundary C k x s = 1 := by
    have h := (boundary_channel C k).2 x
    simpa only [Fintype.sum_unique, Subsingleton.elim (default : Fin 1) s] using h
  exact finish_mixture one_pos
    (fun s ↦ Packed.invariant ⊤ (by simp) (fun x ↦ (boundary_channel C k).1 x s)
      (fun _ _ _ ↦ by rw [hc, hc])) (by simp [hc]) C.read

end

/-- Simultaneous row bounds apply to every unit-bounded loss at the same product. -/
theorem score_le_of_rowTV (hp : IsChannel P) (hq : IsChannel Q) (t : G)
    (ℓ : Y → ℝ) (hℓ : ∀ y, ℓ y ∈ Set.Icc (0:ℝ) 1) :
    (∑ y, Q t y * ℓ y) ≤ (∑ y, P t y * ℓ y) + rowTV P Q t := by
  have h (y : Y) :
      2 * (Q t y * ℓ y - P t y * ℓ y) ≤ |P t y - Q t y| + Q t y - P t y := by
    rcases le_total (P t y) (Q t y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hℓ y).2)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hℓ y).1]
  have hs := sum_le_sum (s := univ) fun y _ ↦ h y
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, hp.2, hq.2] at hs
  unfold rowTV
  linarith

end GroupTracking.Tracking
