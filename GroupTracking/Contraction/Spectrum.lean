module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Parity
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packing a cube density from good mask factors

`path_pack` sets aside two dense factors for Parseval and uses the remaining
ones to select a common spectrum. This follows the transcript Fourier approach
of Hosseini, Lovett and Yaroslavtsev, *Optimality of Linear Sketching under
Modular Updates*, §2. Here the simultaneous sign test controls the number
of bits, and the approximation is trimmed pointwise to give a packing.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset Real
open scoped BigOperators

variable {d b : ℕ}

private def biasProd (L : List (Cube d → ℝ)) (y : Bits d) :=
  (L.map fun a ↦ |coeff a y|).prod

private def cutoff (b k : ℕ) := exp (-cubeExponent b * (k:ℝ))

private lemma product_test {L : List (Cube d → ℝ)} (hl : ∀ a ∈ L, Dense b a)
    {y : Fin (b+1) → Bits d} (hy : LinearIndependent (ZMod 2) y) :
    (∏ i, biasProd L (y i)) ≤ cutoff b L.length ^ (b+1) := by
  have e : exp (-cubeExponent b) ^ (b+1) = exp (-(2/3)) := by
    rw [← exp_nat_mul, Nat.cast_succ, cubeExponent]
    congr 1
    field_simp
  induction L with
  | nil => simp [biasProd, cutoff]
  | cons a l ih =>
    have ha := dense_product (hl a (by simp)) hy
    have h := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
    have fac (i) : biasProd (a::l) (y i) = |coeff a (y i)| * biasProd l (y i) := rfl
    have eq : cutoff b (a::l).length = exp (-cubeExponent b) * cutoff b l.length := by
      rw [cutoff, cutoff, List.length_cons, Nat.cast_succ, ← exp_add]
      congr 1
      ring
    simp_rw [fac, prod_mul_distrib, eq, mul_pow, e]
    exact mul_le_mul_of_nonneg_right ha (by
      refine prod_nonneg fun i _ ↦ ?_
      unfold biasProd
      exact List.prod_nonneg fun z hz ↦ by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
        exact abs_nonneg _)
      |>.trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)

private lemma small_basis {L : List (Cube d → ℝ)} (hl : ∀ a ∈ L, Dense b a)
    (s : Set (Bits d)) [Fintype s] (hs : ∀ y ∈ s, cutoff b L.length < biasProd L y)
    (hi : LinearIndependent (ZMod 2) (fun y : s ↦ y.val)) : Fintype.card s ≤ b := by
  by_contra! h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (b+1)) ≤ Fintype.card s by simpa using h)
  have he := product_test hl (hi.comp e e.injective)
  apply he.not_gt
  conv_lhs => rw [← Fintype.card_fin (b+1), ← card_univ, ← prod_const]
  exact prod_lt_prod_of_nonempty₀ (fun _ _ ↦ exp_pos _)
    (fun i _ ↦ hs _ (e i).property) univ_nonempty

private def tests (s : Set (Bits d)) : Cube d →* Multiplicative (s → ZMod 2) where
  toFun x := Multiplicative.ofAdd fun y ↦ y.val ⬝ᵥ x.toAdd
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext y
    exact dotProduct_zero y.val
  map_mul' x z := by
    apply Multiplicative.toAdd.injective
    funext y
    exact dotProduct_add y.val x.toAdd z.toAdd

-- The retained modes all factor through the values of at most b tests.
private lemma common_kernel {L : List (Cube d → ℝ)} (hl : ∀ a ∈ L, Dense b a) :
    ∃ K : Subgroup (Cube d), K.index ≤ 2^b ∧
      ∀ k ∈ K, ∀ y, cutoff b L.length < biasProd L y → parity y k = 1 := by
  classical
  let U := {y | cutoff b L.length < biasProd L y}
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent (ZMod 2) U
  have hb := small_basis hl s (fun _ h ↦ hs h) hi
  refine ⟨(tests s).ker,?_,?_⟩
  · rw [Subgroup.index_ker]
    have hn : Nat.card (tests s).range ≤ Nat.card (Multiplicative (s → ZMod 2)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    refine hn.trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun, ZMod.card]
    exact Nat.pow_le_pow_right (by decide) hb
  intro k hk y hy
  have hz : (fun z : s ↦ z.val ⬝ᵥ k.toAdd) = 0 :=
    congrArg Multiplicative.toAdd (show tests s k = 1 from hk)
  have orth : Submodule.span (ZMod 2) s ≤
      LinearMap.ker (dotProductEquiv (ZMod 2) (Fin d) k.toAdd) := by
    apply Submodule.span_le.mpr
    intro z h
    change k.toAdd ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact congrFun hz ⟨z,h⟩
  rw [he] at orth
  have e : k.toAdd ⬝ᵥ y = 0 := orth (Submodule.subset_span (show y ∈ U from hy))
  rw [parity, dotProduct_comm, e]
  simp [sign₂]

private lemma energy {a : Cube d → ℝ} (ha : Dense b a) :
    ∑ y, (coeff a y)^2 ≤ 4*(2:ℝ)^b/3 := by
  rw [coeff_parseval]
  calc
    _ ≤ 𝔼 x, a x * (4*(2:ℝ)^b/3) := expect_le_expect fun x _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (ha.2.2 x) (ha.1 x)
    _ = _ := by rw [← expect_mul, ha.2.1, one_mul]

private lemma cross_energy {a c : Cube d → ℝ} (ha : Dense b a) (hc : Dense b c) :
    ∑ y, |coeff a y| * |coeff c y| ≤ 4*(2:ℝ)^b/3 := by
  have h : ∑ y, 2 * (|coeff a y| * |coeff c y|) ≤
      ∑ y, ((coeff a y)^2 + (coeff c y)^2) := by
    refine sum_le_sum fun y _ ↦ ?_
    have hs := sq_nonneg (|coeff a y| - |coeff c y|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith
  rw [← mul_sum, sum_add_distrib] at h
  linarith [energy ha, energy hc]

-- Retain the large frequencies. Each is constant on the kernel of the tests.
private def approx (b : ℕ) (L : List (Cube d → ℝ)) (f : Cube d → ℝ) (x : Cube d) :=
  ∑ y, if cutoff b L.length < biasProd L y then coeff f y * parity y x else 0

private lemma approx_error {f a c : Cube d → ℝ} {L : List (Cube d → ℝ)}
    (ha : Dense b a) (hc : Dense b c)
    (hp : ∀ y, |coeff f y| ≤ biasProd (a::c::L) y) (x : Cube d) :
    |f x - approx b L f x| ≤ (4*(2:ℝ)^b/3) * cutoff b L.length := by
  unfold approx
  conv_lhs => arg 1; lhs; rw [← coeff_inversion f x]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cross_energy ha hc) (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun y _ ↦ ?_
  split
  next => rw [sub_self, abs_zero]; unfold cutoff; positivity
  next h =>
    rw [sub_zero, abs_mul, abs_parity, mul_one]
    have hy := hp y
    change |coeff f y| ≤ |coeff a y| * (|coeff c y| * biasProd L y) at hy
    rw [← mul_assoc] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left (not_lt.mp h) (by positivity))

private lemma trim {f a c : Cube d → ℝ} {L : List (Cube d → ℝ)}
    (hf : ∀ x, 0 ≤ f x) (ha : Dense b a) (hc : Dense b c) (hl : ∀ g ∈ L, Dense b g)
    (hp : ∀ y, |coeff f y| ≤ biasProd (a::c::L) y) :
    ∃ p, Packed (2^b) p ∧ (∀ x, p x ≤ f x) ∧
      (𝔼 x, (f x - p x)) ≤ (8*(2:ℝ)^b/3) * cutoff b L.length := by
  obtain ⟨K,hK,hi⟩ := common_kernel hl
  let η := (4*(2:ℝ)^b/3) * cutoff b L.length
  let p := fun x ↦ max (approx b L f x - η) 0
  have he (x) : |f x - approx b L f x| ≤ η := approx_error ha hc hp x
  refine ⟨p, .invariant K hK (fun x ↦ le_max_right _ _) ?_, ?_, ?_⟩
  · intro k hk x
    have e : approx b L f (k*x) = approx b L f x := by
      apply sum_congr rfl
      intro y _
      split
      next h => rw [parity_mul, hi k hk y h, one_mul]
      rfl
    simp only [p, e]
  · intro x
    exact max_le (by linarith [(abs_le.mp (he x)).1]) (hf x)
  · calc
      _ ≤ 𝔼 _x : Cube d, 2 * η := by
        apply expect_le_expect
        intro x _
        have h : approx b L f x - η ≤ p x := le_max_left _ _
        linarith [(abs_le.mp (he x)).2]
      _ = _ := by rw [Fintype.expect_const]; unfold η; ring

private lemma small_count (b k : ℕ) (hk : k ≤ 1) :
    1 ≤ (8*(2:ℝ)^b/3)*exp (2*cubeExponent b)*exp (-cubeExponent b * (k:ℝ)) := by
  rw [mul_assoc, ← exp_add]
  have hp : 0 < cubeExponent b := by unfold cubeExponent; positivity
  have he : 1 ≤ exp (2*cubeExponent b + -cubeExponent b * (k:ℝ)) :=
    one_le_exp_iff.mpr (by nlinarith [show (k:ℝ) ≤ 1 by exact_mod_cast hk])
  exact one_le_mul_of_one_le_of_one_le
    (by linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := b)]) he

/-- Pack one normalized path density. The list includes only good masks,
and the bias bound allows omitted factors of absolute bias at most one.
Two masks provide the dimension-free pointwise error estimate. -/
theorem path_pack {b d : ℕ} {f : Cube d → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hm : (𝔼 x, f x) = 1) (L : List (Cube d → ℝ)) (hl : ∀ a ∈ L, Dense b a)
    (hc : ∀ y, |coeff f y| ≤ (L.map fun a ↦ |coeff a y|).prod) :
    ∃ c, Packed (2^b) c ∧ (∀ x, c x ≤ f x) ∧
      (𝔼 x, (f x - c x)) ≤ (8*(2:ℝ)^b/3)*exp (2*cubeExponent b)*exp (-cubeExponent b * (L.length:ℝ)) := by
  by_cases h : L.length ≤ 1
  · refine ⟨0, .zero, hf, ?_⟩
    simpa only [Pi.zero_apply, sub_zero, hm] using
      (hm.le.trans (small_count b L.length h))
  match L with
  | a::c::l =>
    obtain ⟨p,hp,hf',he⟩ := trim hf (hl a (by simp)) (hl c (by simp))
      (fun g hg ↦ hl g (by simp [hg])) hc
    refine ⟨p,hp,hf',he.trans_eq ?_⟩
    rw [cutoff, mul_assoc, ← exp_add, List.length_cons, List.length_cons]
    push_cast
    congr 2
    ring
  | [] | [_] => simp at h

/-- Every cube sketch of index at most `2^b` can be read from exactly
`b` linear bits. The decoder extends arbitrarily off the image. -/
theorem sketch_linear {d b : ℕ} {Y : Type} {f : Cube d → Y} (hf : Sketch (2^b) f) :
    LinearSketch b f := by
  obtain ⟨J,hJ,hf⟩ := hf
  let V : Submodule (ZMod 2) (Bits d) :=
    AddSubgroup.toZModSubmodule 2 (AddSubgroup.toSubgroup.symm J)
  have hc : Nat.card (Bits d ⧸ V) ≤ 2^b := hJ
  have hd : Module.finrank (ZMod 2) (Bits d ⧸ V) ≤ Module.finrank (ZMod 2) (Bits b) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card] at hc
    simpa [Bits] using (pow_le_pow_iff_right₀ (show (1:ℕ) < 2 by decide)).mp hc
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp hd
  let L := i.comp V.mkQ
  let g := fun x : Cube d ↦ L x.toAdd
  have he : Function.FactorsThrough f g := by
    intro x z hx
    have hq : V.mkQ x.toAdd = V.mkQ z.toAdd := hi hx
    have hj : x.toAdd - z.toAdd ∈ V := Submodule.Quotient.eq V |>.mp hq
    have hz := hf z (Multiplicative.ofAdd (x.toAdd - z.toAdd)) hj
    rw [show z * Multiplicative.ofAdd (x.toAdd - z.toAdd) = x from
      Multiplicative.toAdd.injective (add_sub_cancel _ _)] at hz
    exact hz
  exact ⟨L, Function.extend g f (fun _ ↦ f 1), fun x ↦
    (he.extend_apply (fun _ ↦ f 1) x).symm⟩

end GroupTracking.Contraction
