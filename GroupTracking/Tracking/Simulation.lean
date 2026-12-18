module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Tracking.Variation
public import GroupTracking.Tracking.Repair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport of a repaired boundary to the terminal read

A repaired array preserves average mass and the packing of each column.
Its individual rows need not have unit mass. Every subsequent update contracts
the average absolute error, and the last multiplier gives the same bound at
each terminal product.
-/

@[expose] public noncomputable section
namespace GroupTracking.Tracking
open GroupTracking.Contraction Finset
open scoped BigOperators

variable {G Y : Type} {W i k : ℕ} {ε : ℝ}

private theorem route_dist {X : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Fin W → Y) (A B : CondKernel X (Fin W)) :
    (∑ y, |(𝔼 x, ∑ s, if f x s = y then A x s else 0) -
      (𝔼 x, ∑ s, if f x s = y then B x s else 0)|) ≤
      𝔼 x, ∑ s, |A x s - B x s| := by
  calc
    _ ≤ ∑ y, 𝔼 x, ∑ s, if f x s = y then |A x s - B x s| else 0 := by
      refine sum_le_sum fun y _ ↦ ?_
      rw [← expect_sub_distrib]
      apply (abs_expect_le _ _).trans
      refine expect_le_expect fun x _ ↦ ?_
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun s _ ↦ ?_
      split <;> simp
    _ = _ := by
      rw [← expect_sum_comm]
      refine expect_congr rfl fun x _ ↦ ?_
      rw [sum_comm]
      simp

variable [Group G] [Fintype G] {E B : CondKernel G (Fin W)}

private theorem step_mass (u : Fin W → G → Fin W) :
    (𝔼 x, ∑ j, step u E x j) = 𝔼 x, ∑ j, E x j := by
  unfold step
  simp_rw [← expect_sum_comm (univ : Finset G) (univ : Finset (Fin W))]
  rw [expect_comm]
  conv_rhs => rw [← Fintype.expect_const (ι := G) (𝔼 x, ∑ j, E x j)]
  refine expect_congr rfl fun g _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.mulLeft g⁻¹) _ _ fun x ↦ ?_
  rw [sum_comm]
  simp

private theorem step_dist (u : Fin W → G → Fin W) :
    (𝔼 x, ∑ j, |step u B x j - step u E x j|) ≤ 𝔼 x, ∑ j, |B x j - E x j| := by
  calc
    _ ≤ 𝔼 x, 𝔼 g : G, ∑ s, |B (g⁻¹*x) s - E (g⁻¹*x) s| :=
      expect_le_expect fun x _ ↦ route_dist (fun g s ↦ u s g) _ _
    _ = _ := by
      rw [expect_comm]
      conv_rhs => rw [← Fintype.expect_const (ι := G) (𝔼 x, ∑ j, |B x j - E x j|)]
      exact expect_congr rfl fun g _ ↦
        Fintype.expect_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ ↦ rfl

private theorem step_pack (u : Fin W → G → Fin W)
    (hc : ∀ s, Packed W (fun x ↦ E x s)) (j : Fin W) :
    Packed W (fun x ↦ step u E x j) := by
  apply Packed.expect univ (fun g x ↦ ∑ s, if u s g = j then E (g⁻¹ * x) s else 0)
  intro g _
  apply Packed.sum univ (fun s x ↦ if u s g = j then E (g⁻¹ * x) s else 0)
  intro s _
  by_cases h : u s g = j
  · simp only [ite_eq_left h]
    exact (hc s).translate g
  · simp only [ite_eq_right h]
    exact Packed.zero

private theorem propagate (C : Tables G Y W) (hi : i ≤ k)
    (hc : ∀ s, Packed W (fun x ↦ E x s)) (hm : (𝔼 x, ∑ s, E x s) = 1)
    (hd : (𝔼 x, ∑ s, |boundary C i x s - E x s|) / 2 ≤ ε) :
    ∃ A : CondKernel G (Fin W), (∀ s, Packed W (fun x ↦ A x s)) ∧
      (𝔼 x, ∑ s, A x s) = 1 ∧ (𝔼 x, ∑ s, |boundary C k x s - A x s|) / 2 ≤ ε := by
  induction hi with
  | refl => exact ⟨E, hc, hm, hd⟩
  | @step k _ ih =>
    obtain ⟨A, ha, hm', hd'⟩ := ih
    refine ⟨step (C.update k) A, step_pack _ ha, (step_mass _).trans hm', ?_⟩
    rw [boundary]
    exact (div_le_div_of_nonneg_right (step_dist _) (by norm_num)).trans hd'

variable [Fintype Y]

private theorem simulate_table (C : Tables G Y W) (hW : 0 < W) (hi : i ≤ k)
    (hc : ∀ s, Packed W (fun x ↦ E x s)) (hm : (𝔼 x, ∑ s, E x s) = 1)
    (hd : (𝔼 x, ∑ s, |boundary C i x s - E x s|) / 2 ≤ ε) :
    ∃ Q, Mixture (Sketch W) Q ∧ ∀ t, rowTV (terminal C k) Q t ≤ min 1 ε := by
  classical
  obtain ⟨A, ha, hm', hd'⟩ := propagate C hi hc hm hd
  have hq := finish_mixture hW ha hm' C.read
  refine ⟨_, hq, fun t ↦ le_min ?_ ?_⟩
  · exact rowTV_le_one (finish_channel _ (boundary_channel C k)) hq.channel t
  · have h := route_dist (fun x s ↦ C.read s (t*x⁻¹)) (boundary C k) A
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans hd'

omit [Fintype G] in
private theorem simulate_convex (W : ℕ) (δ : ℝ) :
    Convex ℝ {P : CondKernel G Y | ∃ Q, Mixture (Sketch W) Q ∧ ∀ t, rowTV P Q t ≤ δ} := by
  rintro P ⟨Q, hQ, h⟩ P' ⟨Q', hQ', h'⟩ a b ha hb hab
  refine ⟨_, hQ.combine hQ' ha hb hab, fun t ↦ ?_⟩
  calc
    _ ≤ a * rowTV P Q t + b * rowTV P' Q' t := by
      unfold rowTV
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine sum_le_sum fun y _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show a * P t y + b * P' t y - (a * Q t y + b * Q' t y) =
        a * (P t y - Q t y) + b * (P' t y - Q' t y) by ring]
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * (P t y - Q t y)) (b * (P' t y - Q' t y))
    _ ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left (h t) ha)
      (mul_le_mul_of_nonneg_left (h' t) hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

/-- One good boundary per deterministic table suffices for simultaneous simulation.
Convexity mixes the repaired tables without observing the terminal product. -/
theorem simulate_of_repair {P : CondKernel G Y} (hW : 0 < W) (hP : Controlled W k P)
    (h : ∀ C : Tables G Y W, ∃ i ≤ k, ∃ E : CondKernel G (Fin W),
      (∀ s, Packed W (fun x ↦ E x s)) ∧ (𝔼 x, ∑ s, E x s) = 1 ∧
      (𝔼 x, ∑ s, |boundary C i x s - E x s|) / 2 ≤ ε) :
    ∃ Q, Mixture (Sketch W) Q ∧ ∀ t, rowTV P Q t ≤ min 1 ε := by
  apply convexHull_min _ (simulate_convex W (min 1 ε)) hP
  rintro _ ⟨C, rfl⟩
  obtain ⟨i, hi, E, hc, hm, hd⟩ := h C
  exact simulate_table C hW hi hc hm hd

/-- One public mixture of coset sketches approximates all conditional rows.
`Controlled W k` starts uniformly and uses `k + 1` independent uniform whole
left multipliers. The free final read sees the previous state and the last
multiplier. The public seed is independent of all inputs. Each sketch reads
a left coset `tJ` of index at most `W`, with no normality requirement.
The guarantee conditions on the final product and averages over its histories. -/
theorem coset_tv {P : CondKernel G Y} (hW : 0 < W) (hk : 0 < k) (hP : Controlled W k P) :
    ∃ Q, Mixture (Sketch W) Q ∧ ∀ t, (∑ y, |P t y - Q t y|) / 2 ≤
      min 1 (2 * (6 * (W : ℝ)) * Real.sqrt (((W : ℝ)+1) * Real.log W / (2 * (k : ℝ)))) := by
  exact simulate_of_repair hW hP (fun C ↦ boundary_repair C hW hk)

end GroupTracking.Tracking
