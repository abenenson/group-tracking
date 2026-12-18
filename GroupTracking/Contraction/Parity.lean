module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity coefficients of mask densities

`coeff_conv` gives the product rule for an independent mask.
`dense_product` tests all the signs in an independent family together.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset Real
open scoped BigOperators

variable {d b : ℕ}

/-- The two real signs indexed by bits. -/
def sign₂ (v : ZMod 2) : ℝ := if v = 0 then 1 else -1

/-- Real character at frequency `y` on the binary cube. -/
def parity (y : Bits d) (x : Cube d) := sign₂ (y ⬝ᵥ x.toAdd)

/-- Fourier coefficient with uniform probability normalization. -/
def coeff (f : Cube d → ℝ) (y : Bits d) := 𝔼 x, f x * parity y x

/-- A probability density bounded by the reciprocal good-bucket threshold. -/
def Dense (b : ℕ) (a : Cube d → ℝ) : Prop :=
  (∀ x, 0 ≤ a x) ∧ (𝔼 x, a x) = 1 ∧ ∀ x, a x ≤ 4*(2:ℝ)^b/3

private lemma binary (v : ZMod 2) : v = 0 ∨ v = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) v

private lemma sign_add (v w : ZMod 2) : sign₂ (v+w) = sign₂ v * sign₂ w := by
  rcases binary v with rfl | rfl <;> rcases binary w with rfl | rfl <;>
    simp [sign₂, show (1:ZMod 2) + 1 = 0 by decide]

theorem parity_mul (y : Bits d) (g x : Cube d) :
    parity y (g*x) = parity y g * parity y x := by
  simp only [parity, show (g*x).toAdd = g.toAdd + x.toAdd from rfl,
    dotProduct_add, sign_add]

theorem abs_parity (y : Bits d) (x : Cube d) : |parity y x| = 1 := by
  simp [parity, sign₂, apply_ite abs]

/-- A normalized nonnegative density has all biases in the unit interval in magnitude. -/
theorem coeff_bound {f : Cube d → ℝ} (hf : ∀ x, 0 ≤ f x) (hm : (𝔼 x, f x) = 1)
    (y : Bits d) : |coeff f y| ≤ 1 := by
  apply (abs_expect_le _ _).trans
  simp only [abs_mul, abs_parity, mul_one, abs_of_nonneg (hf _), hm, le_refl]

/-- Fourier coefficients multiply under convolution with a mask density. -/
theorem coeff_conv (a f : Cube d → ℝ) (y : Bits d) :
    coeff (fun x ↦ 𝔼 g, a g * f (g⁻¹*x)) y = coeff a y * coeff f y := by
  unfold coeff
  simp_rw [expect_mul]
  rw [expect_comm]
  simp_rw [mul_expect]
  apply expect_congr rfl
  intro g _
  symm
  apply Fintype.expect_equiv (Equiv.mulLeft g)
  intro x
  rw [show Equiv.mulLeft g x = g*x from rfl, inv_mul_cancel_left, parity_mul]
  ring

private lemma sign_sq (v : ZMod 2) : sign₂ v * sign₂ v = 1 := by
  unfold sign₂
  split <;> norm_num

private lemma sign_ne {v w : ZMod 2} (h : v ≠ w) : sign₂ v * sign₂ w = -1 := by
  rcases binary v with rfl | rfl <;> rcases binary w with rfl | rfl <;>
    simp_all [sign₂]

private lemma orthogonal (x z : Cube d) :
    ∑ y : Bits d, parity y x * parity y z =
      if x = z then (Fintype.card (Cube d) : ℝ) else 0 := by
  by_cases h : x = z
  · subst z
    simp [parity, sign_sq, Cube]
  rw [ite_eq_right h]
  have hx : x.toAdd ≠ z.toAdd := fun e ↦ h (congrArg Multiplicative.ofAdd e)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have eq := sign_ne hi
  let f := fun y : Bits d ↦ parity y x * parity y z
  have e : (∑ y, f y) = ∑ y, -f y := by
    symm
    apply Fintype.sum_equiv (Equiv.addLeft (Pi.single i 1 : Bits d))
    intro y
    change -f y = f ((Pi.single i 1 : Bits d) + y)
    simp only [f, parity, add_dotProduct, single_one_dotProduct, sign_add]
    rw [mul_mul_mul_comm, eq, neg_one_mul]
  rw [sum_neg_distrib] at e
  change ∑ y, f y = 0
  linarith

/-- Inversion with an unnormalized sum over frequencies. -/
theorem coeff_inversion (f : Cube d → ℝ) (x : Cube d) :
    ∑ y, coeff f y * parity y x = f x := by
  simp only [coeff, expect_mul]
  rw [← expect_sum_comm]
  simp_rw [mul_assoc, ← mul_sum, orthogonal, mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, sum_ite_eq' univ x, ite_eq_left (mem_univ x)]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Parseval with uniform probability on inputs and counting measure on frequencies. -/
theorem coeff_parseval (f : Cube d → ℝ) :
    ∑ y, (coeff f y)^2 = 𝔼 x, (f x)^2 := by
  simp only [sq]
  conv_lhs =>
    arg 2
    ext y
    rhs
    unfold coeff
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  simp_rw [mul_left_comm (coeff f _) (f x), ← mul_sum, coeff_inversion]

private def probe {n : ℕ} (y : Fin n → Bits d) (x : Cube d) : Bits n :=
  fun i ↦ y i ⬝ᵥ x.toAdd

private lemma probe_onto {n : ℕ} {y : Fin n → Bits d} (hy : LinearIndependent (ZMod 2) y) :
    Function.Surjective (probe y) := by
  let M : Matrix (Fin n) (Fin d) (ZMod 2) := Matrix.of y
  have h : LinearIndependent (ZMod 2) M.row := hy
  intro z
  obtain ⟨x,hx⟩ := h.mulVec_surjective z
  exact ⟨Multiplicative.ofAdd x,hx⟩

private def agree {n : ℕ} (y : Fin n → Bits d) (z : Bits n) (x : Cube d) : ℝ :=
  if probe y x = z then 1 else 0

-- Translation permutes fibers of any full-rank family of tests.
private lemma uniform_probe {n : ℕ} {y : Fin n → Bits d} (hy : LinearIndependent (ZMod 2) y)
    (z : Bits n) : (𝔼 x, agree y z x) * 2^n = 1 := by
  have eq (w : Bits n) : (𝔼 x, agree y z x) = 𝔼 x, agree y w x := by
    obtain ⟨g,hg⟩ := probe_onto hy (w-z)
    apply Fintype.expect_equiv (Equiv.mulLeft g)
    intro x
    have e : probe y (Equiv.mulLeft g x) = (w-z) + probe y x := by
      rw [← hg]
      funext i
      exact dotProduct_add _ _ _
    have iff : (w-z) + probe y x = w ↔ probe y x = z :=
      ⟨fun h ↦ add_left_cancel (h.trans (sub_add_cancel w z).symm),
       fun h ↦ by rw [h, sub_add_cancel]⟩
    simp only [agree, e, iff]
  have card : Fintype.card (Bits n) = 2^n := by simp [Bits, ZMod.card]
  calc
    _ = ∑ _ : Bits n, 𝔼 x, agree y z x := by simp [sum_const, card, mul_comm]
    _ = ∑ w : Bits n, 𝔼 x, agree y w x := sum_congr rfl fun w _ ↦ eq w
    _ = _ := by rw [← expect_sum_comm]; simp [agree]

private lemma discrepancy {a : Cube d → ℝ} (ha : Dense b a)
    (y : Fin (b+1) → Bits d) (z : Bits (b+1)) (x : Cube d) :
    2 * a x ≤ (2 * (4 * (2:ℝ)^b / 3)) * agree y z x +
      ∑ i, (a x - a x * parity (y i) x * sign₂ (z i)) := by
  have h (i : Fin (b+1)) :
      a x - a x * parity (y i) x * sign₂ (z i) =
        if probe y x i = z i then 0 else 2 * a x := by
    change a x - a x * sign₂ (probe y x i) * sign₂ (z i) = _
    rw [mul_assoc]
    split
    next hi => rw [hi, sign_sq]; ring
    next hi => rw [sign_ne hi]; ring
  simp_rw [h]
  have nn (i : Fin (b+1)) (_ : i ∈ univ) :
      0 ≤ if probe y x i = z i then 0 else 2 * a x := by
    split
    · exact le_rfl
    exact mul_nonneg (by norm_num) (ha.1 x)
  by_cases he : probe y x = z
  · rw [agree, ite_eq_left he, mul_one]
    exact le_add_of_le_of_nonneg (by linarith [ha.2.2 x]) (sum_nonneg nn)
  rw [agree, ite_eq_right he, mul_zero, zero_add]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact (ite_eq_right hi).symm.trans_le (single_le_sum nn (mem_univ i))

private def majority (r : ℝ) : ZMod 2 := if 0 ≤ r then 0 else 1

private lemma bias (r : ℝ) : r * sign₂ (majority r) = |r| := by
  unfold majority
  split
  next h => simp [sign₂, abs_of_nonneg h]
  next h => simp [sign₂, abs_of_neg (not_le.mp h)]

/-- In any independent family of one more than the bit budget, at most
two thirds of the density can realize all majority signs simultaneously.
This bounds the product of the absolute biases. -/
theorem dense_product {a : Cube d → ℝ} (ha : Dense b a) {y : Fin (b+1) → Bits d}
    (hy : LinearIndependent (ZMod 2) y) :
    (∏ i, |coeff a (y i)|) ≤ exp (-(2/3)) := by
  let z := fun i ↦ majority (coeff a (y i))
  have h := expect_le_expect (s := univ) fun x _ ↦ discrepancy ha y z x
  rw [← mul_expect, ha.2.1, expect_add_distrib, ← mul_expect, expect_sum_comm] at h
  have e (i : Fin (b+1)) :
      (𝔼 x, (a x - a x * parity (y i) x * sign₂ (z i))) = 1 - |coeff a (y i)| := by
    rw [expect_sub_distrib, ha.2.1, ← expect_mul]
    exact congrArg (1 - ·) (bias _)
  simp_rw [e] at h
  have he := uniform_probe hy z
  rw [pow_succ] at he
  calc
    _ ≤ ∏ i, exp (-(1 - |coeff a (y i)|)) := by
      refine prod_le_prod₀ (fun i _ ↦ abs_nonneg _) ?_
      intro i _
      simpa only [neg_sub, sub_add_cancel] using add_one_le_exp (-(1 - |coeff a (y i)|))
    _ ≤ _ := by
      rw [← Real.exp_sum, exp_le_exp, sum_neg_distrib]
      linarith

end GroupTracking.Contraction
