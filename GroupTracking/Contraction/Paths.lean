module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Basic
import GroupTracking.Contraction.Packing
import GroupTracking.Contraction.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# State paths on the binary cube

A fixed state path specifies an initial cell and one bucket for each mask. We convolve
their normalized densities and keep the good mask factors separately. The path weights
recover the boundary channel exactly, including when the update depends on the time.
-/

noncomputable section

namespace GroupTracking.Contraction

open Finset Real
open scoped BigOperators

variable {b d : ℕ} {Y : Type}

private abbrev Rule (b d : ℕ) := Cube d → Fin (2 ^ b)

private def mass (u : Rule b d) (j : Fin (2 ^ b)) : ℝ :=
  𝔼 g, if u g = j then (1 : ℝ) else 0

/-- The constant density on an empty bucket is immaterial because its weight is zero. -/
private def factor (u : Rule b d) (j : Fin (2 ^ b)) (g : Cube d) : ℝ :=
  if mass u j = 0 then 1 else (mass u j)⁻¹ * (if u g = j then 1 else 0)

private theorem mass_nonneg (u : Rule b d) (j : Fin (2 ^ b)) : 0 ≤ mass u j := by
  exact expect_nonneg fun _ _ ↦ by split <;> simp

private theorem sum_mass (u : Rule b d) : ∑ j, mass u j = 1 := by
  unfold mass
  rw [← expect_sum_comm]
  simp

private theorem mass_factor (u : Rule b d) (j : Fin (2 ^ b)) (g : Cube d) :
    mass u j * factor u j g = if u g = j then 1 else 0 := by
  unfold factor
  split
  next hz =>
    have h : ∀ x ∈ univ, (if u x = j then (1 : ℝ) else 0) = 0 :=
      (expect_eq_zero_iff_of_nonneg (by intro x _; split <;> simp)).mp hz
    rw [hz, zero_mul, h g (mem_univ g)]
  next h => rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

private theorem factor_nonneg (u : Rule b d) (j : Fin (2 ^ b)) (g : Cube d) :
    0 ≤ factor u j g := by
  have := mass_nonneg u j
  unfold factor
  split_ifs <;> positivity

private theorem factor_mean (u : Rule b d) (j : Fin (2 ^ b)) :
    (𝔼 g, factor u j g) = 1 := by
  by_cases hz : mass u j = 0
  · simp [factor, hz]
  apply mul_left_cancel₀ hz
  rw [mul_expect, mul_one]
  simp_rw [mass_factor]
  rfl

private def cutoff (b : ℕ) := 3 / (4 * (2 : ℝ) ^ b)

private theorem factor_le {u : Rule b d} {j : Fin (2 ^ b)} (h : cutoff b ≤ mass u j)
    (g : Cube d) : factor u j g ≤ 4 * (2 : ℝ)^b / 3 := by
  have hp : 0 < cutoff b := by unfold cutoff; positivity
  have hi := one_div_le_one_div_of_le hp h
  rw [one_div, one_div, cutoff, inv_div] at hi
  unfold factor
  rw [ite_eq_right (hp.trans_le h).ne']
  split <;> simp [hi]
  positivity

private def discount (b : ℕ) (p : ℝ) :=
  if cutoff b ≤ p then exp (-cubeExponent b) else 1

private def decay (b : ℕ) := 1 - (1 - exp (-cubeExponent b)) / 4

private theorem decay_nonneg (b : ℕ) : 0 ≤ decay b := by
  unfold decay
  linarith [exp_pos (-cubeExponent b)]

/-- At most three quarters of the mass can lie in light buckets. This estimate holds
separately for each update rule, before averaging over the previous states. -/
private theorem discount_bound (u : Rule b d) :
    (∑ j, mass u j * discount b (mass u j)) ≤ decay b := by
  have he : 0 ≤ 1 - exp (-cubeExponent b) := by
    rw [sub_nonneg, exp_le_one_iff, neg_nonpos]
    unfold cubeExponent
    positivity
  have hc : 0 ≤ cutoff b := by unfold cutoff; positivity
  calc
    _ ≤ ∑ j, (mass u j * exp (-cubeExponent b) + cutoff b * (1 - exp (-cubeExponent b))) := by
      refine sum_le_sum fun j _ ↦ ?_
      unfold discount
      split
      · exact le_add_of_nonneg_right (mul_nonneg hc he)
      next h => linarith [mul_le_mul_of_nonneg_right (not_le.mp h).le he]
    _ = decay b := by
      rw [sum_add_distrib, ← sum_mul, sum_mass, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      unfold cutoff decay
      field_simp
      ring

/-- The data retained by the proof for a fixed history of states. Only `last` is
available to the controller. The list omits the initial cell and all light buckets. -/
private structure StatePath (b d : ℕ) where
  last : Fin (2 ^ b)
  weight : ℝ
  density : Cube d → ℝ
  good : List (Cube d → ℝ)
  weight_nonneg : 0 ≤ weight
  nonneg : ∀ x, 0 ≤ density x
  mean : (𝔼 x, density x) = 1
  dense : ∀ a ∈ good, Dense b a
  bias : ∀ y, |coeff density y| ≤ (good.map fun a ↦ |coeff a y|).prod

namespace StatePath

private def start (u : Rule b d) (j : Fin (2 ^ b)) : StatePath b d where
  last := j
  weight := mass u j
  density := factor u j
  good := []
  weight_nonneg := mass_nonneg u j
  nonneg := factor_nonneg u j
  mean := factor_mean u j
  dense := by simp
  bias := by simpa using coeff_bound (factor_nonneg u j) (factor_mean u j)

private def advance (p : StatePath b d) (u : Rule b d) (j : Fin (2 ^ b)) :
    StatePath b d where
  last := j
  weight := p.weight * mass u j
  density := fun x ↦ 𝔼 g, factor u j g * p.density (g⁻¹ * x)
  good := if cutoff b ≤ mass u j then factor u j :: p.good else p.good
  weight_nonneg := mul_nonneg p.weight_nonneg (mass_nonneg u j)
  nonneg := fun _ ↦ expect_nonneg fun g _ ↦ mul_nonneg (factor_nonneg u j g) (p.nonneg _)
  mean := by
    rw [expect_comm]
    have he (g : Cube d) : (𝔼 x, p.density (g⁻¹ * x)) = 1 :=
      (Fintype.expect_equiv (Equiv.mulLeft g⁻¹) _ p.density fun _ ↦ rfl).trans p.mean
    simp_rw [← mul_expect, he, mul_one]
    exact factor_mean u j
  dense := by
    split
    next h =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨factor_nonneg u j, factor_mean u j, factor_le h⟩
      · exact p.dense a ha
    exact p.dense
  bias := by
    intro y
    rw [coeff_conv, abs_mul]
    split
    · rw [List.map_cons, List.prod_cons]
      exact mul_le_mul_of_nonneg_left (p.bias y) (abs_nonneg _)
    · exact (mul_le_of_le_one_left (abs_nonneg _)
        (coeff_bound (factor_nonneg u j) (factor_mean u j) y)).trans (p.bias y)

private def cost (p : StatePath b d) :=
  p.weight * exp (-cubeExponent b * (p.good.length : ℝ))

private def column (p : StatePath b d) (x : Cube d) (j : Fin (2 ^ b)) :=
  if p.last = j then p.weight * p.density x else 0

private theorem cost_advance (p : StatePath b d) (u : Rule b d) :
    (∑ j, (p.advance u j).cost) ≤ p.cost * decay b := by
  have hc (j : Fin (2 ^ b)) :
      (p.advance u j).cost = p.cost * (mass u j * discount b (mass u j)) := by
    simp only [cost, advance, discount]
    split
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
      ring
    · ring
  simp_rw [hc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (discount_bound u)
    (mul_nonneg p.weight_nonneg (exp_pos _).le)

private theorem sum_column_start (u : Rule b d) (x : Cube d) (j : Fin (2 ^ b)) :
    (∑ i, (start u i).column x j) = pureKernel u x j := by
  simp [column, start, mass_factor, pureKernel]

private theorem sum_column_advance (p : StatePath b d) (u : Rule b d)
    (x : Cube d) (j : Fin (2 ^ b)) :
    (∑ i, (p.advance u i).column x j) =
      𝔼 g, if u g = j then p.weight * p.density (g⁻¹ * x) else 0 := by
  simp only [column, advance, sum_ite_eq', mem_univ, ite_true, mul_expect]
  apply expect_congr rfl
  intro g _
  rw [mul_assoc, ← mul_assoc (mass u j), mass_factor]
  split <;> simp

/-- Summing over complete histories recovers the conditional state law. The second
invariant is the exponential moment of the number of good masks so far. -/
private theorem histories (C : Tables (Cube d) Y (2 ^ b)) (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (p : I → StatePath b d),
      (∀ x j, boundary C n x j = ∑ i, (p i).column x j) ∧
      (∑ i, (p i).cost) ≤ decay b ^ n := by
  induction n with
  | zero =>
    refine ⟨Fin (2 ^ b), inferInstance, start C.init, ?_, ?_⟩
    · exact fun x j ↦ (sum_column_start C.init x j).symm
    · simp [cost, start, sum_mass]
  | succ n ih =>
    obtain ⟨I, inst, p, hE, hcost⟩ := ih
    let u (i : I) := C.update n (p i).last
    refine ⟨I × Fin (2 ^ b), inferInstance,
      fun z ↦ (p z.1).advance (u z.1) z.2, ?_, ?_⟩
    · intro x j
      rw [boundary, step, Fintype.sum_prod_type]
      simp_rw [sum_column_advance, ← expect_sum_comm]
      apply expect_congr rfl
      intro g _
      simp_rw [hE, ← sum_filter]
      rw [sum_comm]
      simp [column, sum_ite_eq, u, sum_filter]
    · rw [Fintype.sum_prod_type, pow_succ]
      apply (sum_le_sum fun i _ ↦ cost_advance (p i) (u i)).trans
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hcost (decay_nonneg b)

end StatePath

/-- Regroup each path packing by the state that survives at the decoding boundary.
Every residual is counted exactly once, with its original path probability. -/
private theorem combine (C : Tables (Cube d) Y (2 ^ b)) (n : ℕ)
    (pack : ∀ p : StatePath b d, ∃ c, Packed (2 ^ b) c ∧
      (∀ x, c x ≤ p.density x) ∧
      (𝔼 x, (p.density x - c x)) ≤
        (8 * (2 : ℝ)^b / 3) * exp (2 * cubeExponent b) * exp (-cubeExponent b * (p.good.length : ℝ))) :
    ∃ c, Fits (2 ^ b) (boundary C n) c ∧ remMass (boundary C n) c ≤ cubeCap b n := by
  obtain ⟨I, inst, p, hE, hcost⟩ := StatePath.histories C n
  choose c hc using fun i ↦ pack (p i)
  let part (i : I) (j : Fin (2 ^ b)) (x : Cube d) :=
    if (p i).last = j then (p i).weight * c i x else 0
  refine ⟨fun x j ↦ ∑ i, part i j x, ?_, ?_⟩
  · intro j
    constructor
    · apply Packed.sum univ (fun i ↦ part i j)
      intro i _
      by_cases hj : (p i).last = j
      · simpa only [part, hj, ite_true] using (hc i).1.scale (p i).weight_nonneg
      · simp only [part, ite_eq_right hj]
        exact Packed.zero
    · intro x
      rw [hE]
      apply sum_le_sum
      intro i _
      unfold part StatePath.column
      split
      · exact mul_le_mul_of_nonneg_left ((hc i).2.1 x) (p i).weight_nonneg
      · exact le_rfl
  · let M := 8 * (2 : ℝ)^b / 3 * exp (2 * cubeExponent b)
    have hi (i : I) :
        (∑ j, 𝔼 x, ((p i).column x j - part i j x)) ≤ M * (p i).cost := by
      rw [← expect_sum_comm]
      simp only [sum_sub_distrib, StatePath.column, part, sum_ite_eq, mem_univ, ite_true,
        ← mul_sub, ← mul_expect]
      rw [StatePath.cost, mul_left_comm M]
      exact mul_le_mul_of_nonneg_left (hc i).2.2 (p i).weight_nonneg
    unfold remMass
    simp_rw [hE, ← sum_sub_distrib, expect_sum_comm]
    rw [sum_comm]
    apply (sum_le_sum fun i _ ↦ hi i).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hcost (show 0 ≤ M by unfold M; positivity)

/-- Every deterministic table sequence on the cube admits a packing at the boundary
before the last multiplier. The residual estimate counts only the first `n` masks. -/
public theorem cube_packing (C : Tables (Cube d) Y (2 ^ b)) (n : ℕ) :
    ∃ c, Fits (2 ^ b) (boundary C n) c ∧ remMass (boundary C n) c ≤ cubeCap b n :=
  combine C n fun p ↦ path_pack p.nonneg p.mean p.good p.dense p.bias

end GroupTracking.Contraction
