module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimating the tally from a linear sketch

`linear_squared_bound` charges one quarter per hidden coordinate. The centered
hidden bits are orthogonal to every function of the sketch. Their pairwise
orthogonality is needed only under the original uniform law.
`linear_squared_attained` stores individual coordinates and estimates each
remaining bit by one half.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction Finset
open scoped BigOperators

variable {n b : ℕ}

private def centered (t : Cube n) (i : Fin n) : ℝ :=
  (if t.toAdd i = 1 then 1 else 0) - 1 / 2

private def total (s : Finset (Fin n)) (t : Cube n) : ℝ := ∑ i ∈ s, centered t i

private theorem tally_eq (t : Cube n) :
    ((tally t).val : ℝ) = total univ t + n / 2 := by
  simp only [tally, total, centered, sum_sub_distrib, sum_boole, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin]
  ring

private theorem cancel_bit (i : Fin n) (p : Cube n → ℝ) (v : Bits n)
    (hv : v i = 1) (hp : ∀ t, p (Multiplicative.ofAdd v * t) = p t) :
    (𝔼 t, centered t i * p t) = 0 := by
  have hflip (t : Cube n) : centered (Multiplicative.ofAdd v * t) i = -centered t i := by
    have he : (Multiplicative.ofAdd v * t).toAdd i = 1 + t.toAdd i := congrArg (· + t.toAdd i) hv
    unfold centered
    rw [he]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (t.toAdd i) with h | h <;>
      norm_num [h, show (1 : ZMod 2) + 1 = 0 by decide]
  have he : (𝔼 t, -(centered t i * p t)) = 𝔼 t, centered t i * p t := by
    apply Fintype.expect_equiv (Equiv.mulLeft (Multiplicative.ofAdd v))
    intro t
    rw [show Equiv.mulLeft (Multiplicative.ofAdd v) t = Multiplicative.ofAdd v * t from rfl,
      hp, hflip, neg_mul]
  rw [expect_neg_distrib] at he
  linarith

private theorem centered_pair (i j : Fin n) :
    (𝔼 t : Cube n, centered t i * centered t j) = if i = j then 1 / 4 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ← Fintype.expect_const (ι := Cube n) (1 / 4 : ℝ)]
    refine expect_congr rfl fun t _ ↦ ?_
    unfold centered
    split <;> norm_num
  rw [ite_eq_right h]
  apply cancel_bit i (fun t ↦ centered t j) (Pi.single i 1) (Pi.single_eq_same _ _)
  intro t
  have he : (Multiplicative.ofAdd (Pi.single i 1 : Bits n) * t).toAdd j = t.toAdd j := by
    change (Pi.single i 1 : Bits n) j + t.toAdd j = _
    rw [Pi.single_eq_of_ne (Ne.symm h), zero_add]
  simp [centered, he]

private theorem total_pair {s u : Finset (Fin n)} (hs : s ⊆ u) :
    (𝔼 t, total s t * total u t) = (s.card : ℝ) / 4 := by
  simp only [total, sum_mul, mul_sum, expect_sum_comm, centered_pair]
  calc
    _ = ∑ _i ∈ s, (1 / 4 : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [sum_ite_eq, ite_eq_left (hs hi)]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private theorem hidden_cancel (L : Bits n →ₗ[ZMod 2] Bits b) (p : Cube n → ℝ)
    (hp : ∀ v, L v = 0 → ∀ t, p (Multiplicative.ofAdd v * t) = p t) :
    (𝔼 t, total (hidden L) t * p t) = 0 := by
  simp only [total, sum_mul, expect_sum_comm]
  apply sum_eq_zero
  intro i hi
  obtain ⟨v, hv, hi⟩ := mem_hidden.mp hi
  exact cancel_bit i p v hi (hp v hv)

/-- A real estimate decoded from `b` linear bits incurs at least one quarter of
mean squared error per unstored bit under the uniform word law. -/
theorem linear_squared_bound {f : Cube n → Unit → ℝ} (hf : LinearSketch b f) :
    ((n : ℝ) - b) / 4 ≤ 𝔼 t, ((tally t).val - f t ()) ^ 2 := by
  obtain ⟨L, r, hr⟩ := hf
  let s := hidden L
  have hc : (n : ℝ) - b ≤ s.card := by
    have hv : (sᶜ.card : ℝ) ≤ b := by exact_mod_cast visible_card_le L
    have he : (sᶜ.card : ℝ) + s.card = n := by
      exact_mod_cast (card_compl_add_card s).trans (Fintype.card_fin _)
    linarith
  have he := hidden_cancel L (fun t ↦ f t () - n / 2) (fun v hv t ↦ by
    rw [shifted hr hv t])
  calc
    _ ≤ (s.card : ℝ) / 4 := by linarith
    _ = 𝔼 t, (2 * (total s t * total univ t) -
        2 * (total s t * (f t () - n / 2)) - total s t * total s t) := by
      rw [expect_sub_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect,
        total_pair (subset_univ s), he, total_pair (Subset.rfl : s ⊆ s)]
      ring
    _ ≤ _ := by
      refine expect_le_expect fun t _ ↦ ?_
      rw [tally_eq]
      linarith only [sq_nonneg (total univ t + n / 2 - f t () - total s t)]

/-- Storing `b` individual bits and imputing one half for each remaining bit
attains the minimum mean squared error, including on the empty word. -/
theorem linear_squared_attained (hb : b ≤ n) :
    ∃ f : Cube n → Unit → ℝ, LinearSketch b f ∧
      ((n : ℝ) - b) / 4 = 𝔼 t, ((tally t).val - f t ()) ^ 2 := by
  obtain ⟨s, hs⟩ := exists_coordinates hb
  let f : Cube n → Unit → ℝ := fun t _ ↦ total s t + n / 2
  refine ⟨f, sketch_of_coordinates hs ?_, ?_⟩
  · intro x y h
    funext
    unfold f
    apply congrArg (· + (n : ℝ) / 2)
    unfold total
    apply sum_congr rfl
    intro i hi
    simp [centered, h i hi]
  · have he (t : Cube n) : (tally t).val - f t () = total sᶜ t := by
      rw [tally_eq]
      change total univ t + n / 2 - (total s t + n / 2) = _
      have ht : total s t + total sᶜ t = total univ t := sum_add_sum_compl s (centered t)
      linarith
    simp_rw [he, sq]
    rw [total_pair (Subset.rfl : sᶜ ⊆ sᶜ), card_compl, Fintype.card_fin, hs, Nat.cast_sub hb]

end GroupTracking.Switches
