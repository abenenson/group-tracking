module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Experiment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Named queries after a linear sketch

At most `b` coordinates are determined by a sketch with `b` output bits. On every
other coordinate a translation preserves the sketch while flipping the correct answer.
This gives `linear_named_error_bound` and `linear_named_lookup_bound`. Recording
any `b` coordinates attains both bounds when `b ≤ n`.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction Finset
open scoped BigOperators

variable {n b : ℕ}

/-- Coordinates flipped by some translation that preserves the sketch. -/
def hidden (L : Bits n →ₗ[ZMod 2] Bits b) : Finset (Fin n) := by
  classical
  exact univ.filter fun i ↦ ∃ v, L v = 0 ∧ v i = 1

/-- A hidden coordinate has a kernel vector that flips it. -/
theorem mem_hidden {L : Bits n →ₗ[ZMod 2] Bits b} {i : Fin n} :
    i ∈ hidden L ↔ ∃ v, L v = 0 ∧ v i = 1 := by
  simp [hidden]

/-- The visible coordinates alone require one output bit each. -/
theorem visible_card_le (L : Bits n →ₗ[ZMod 2] Bits b) : (hidden L)ᶜ.card ≤ b := by
  let s := (hidden L)ᶜ
  let extend (x : s → ZMod 2) : Bits n := fun i ↦ if h : i ∈ s then x ⟨i, h⟩ else 0
  have hinj : Function.Injective (fun x ↦ L (extend x)) := by
    intro x y h
    funext i
    have hk : L (extend x - extend y) = 0 := by rw [map_sub, sub_eq_zero.mpr h]
    have hi := mem_compl.mp i.property
    by_contra hne
    apply hi
    refine mem_hidden.mpr ⟨_, hk, ?_⟩
    have h1 : x i - y i = 1 :=
      (by decide : ∀ a b : ZMod 2, a ≠ b → a - b = 1) _ _ hne
    simpa [extend, i.property] using h1
  have hc := Fintype.card_le_of_injective _ hinj
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [Bits, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin] using hc

/-- Every function of a fixed set of `b` coordinates is a linear sketch with decoding. -/
theorem sketch_of_coordinates {Y : Type} [Nonempty Y] {s : Finset (Fin n)} (hs : s.card = b)
    {f : Cube n → Y} (hf : ∀ x y : Cube n, (∀ i ∈ s, x.toAdd i = y.toAdd i) → f x = f y) :
    LinearSketch b f := by
  let e := Finset.equivFinOfCardEq hs
  let L : Bits n →ₗ[ZMod 2] Bits b := LinearMap.pi fun j ↦ LinearMap.proj (e.symm j).val
  have h : f.FactorsThrough (fun t : Cube n ↦ L t.toAdd) := by
    intro x y he
    apply hf
    intro i hi
    have hh := congrFun he (e ⟨i, hi⟩)
    change x.toAdd (e.symm (e ⟨i, hi⟩)).val = y.toAdd (e.symm (e ⟨i, hi⟩)).val at hh
    simpa using hh
  obtain ⟨r, hr⟩ := (Function.factorsThrough_iff f).mp h
  exact ⟨L, r, congrFun hr⟩

/-- Any feasible budget is the size of a coordinate set. -/
theorem exists_coordinates (hb : b ≤ n) : ∃ s : Finset (Fin n), s.card = b := by
  obtain ⟨s, _, hs⟩ :=
    exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := b) (by simpa using hb)
  exact ⟨s, hs⟩

private theorem half_error (i : Fin n) (p : Cube n → ZMod 2) (v : Bits n)
    (hv : v i = 1) (hp : ∀ t, p (Multiplicative.ofAdd v * t) = p t) :
    (𝔼 t, if p t = t.toAdd i then (0 : ℝ) else 1) = 1 / 2 := by
  let cost (t : Cube n) : ℝ := if p t = t.toAdd i then 0 else 1
  have he : (𝔼 t, (1 - cost t)) = 𝔼 t, cost t := by
    apply Fintype.expect_equiv (Equiv.mulLeft (Multiplicative.ofAdd v))
    intro t
    change 1 - cost t = cost (Multiplicative.ofAdd v * t)
    have hflip : (Multiplicative.ofAdd v * t).toAdd i = 1 + t.toAdd i :=
      congrArg (· + t.toAdd i) hv
    simp only [cost, hp, hflip]
    have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases bit (p t) with ha | ha <;> rcases bit (t.toAdd i) with hb | hb <;>
      norm_num [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]
  rw [expect_sub_distrib, Fintype.expect_const] at he
  change (𝔼 t, cost t) = 1 / 2
  linarith

/-- Translation along the kernel preserves the complete decoded response. -/
theorem shifted {Y : Type} {L : Bits n →ₗ[ZMod 2] Bits b} {f : Cube n → Y}
    {r : Bits b → Y} (hr : ∀ t, f t = r (L t.toAdd)) {v : Bits n} (hv : L v = 0)
    (t : Cube n) : f (Multiplicative.ofAdd v * t) = f t := by
  rw [hr, hr]
  change r (L (v + t.toAdd)) = _
  rw [map_add, hv, zero_add]

private theorem miss_mean (s : Finset (Fin n)) (c : ℝ) :
    (𝔼 i, if i ∈ s then (0 : ℝ) else c) = ((n : ℝ) - s.card) * c / n := by
  have hn : s.card ≤ n := by simpa using card_le_univ s
  have he (i : Fin n) : (if i ∈ s then (0 : ℝ) else c) = if i ∈ sᶜ then c else 0 := by
    simp [ite_not]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
    card_compl, Fintype.card_fin, Nat.cast_sub hn]

private theorem miss_bound (L : Bits n →ₗ[ZMod 2] Bits b) {c : ℝ} (hc : 0 ≤ c)
    (cost : Cube n → Fin n → ℝ) (hn : ∀ t i, 0 ≤ cost t i)
    (he : ∀ i ∈ hidden L, (𝔼 t, cost t i) = c) :
    ((n : ℝ) - b) * c / n ≤ 𝔼 t, 𝔼 i, cost t i := by
  have hv : ((hidden L)ᶜ.card : ℝ) ≤ b := by exact_mod_cast visible_card_le L
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hv (n : ℝ)) hc) (Nat.cast_nonneg n)) ?_
  rw [← miss_mean, expect_comm]
  apply expect_le_expect
  intro i _
  split
  · exact expect_nonneg fun t _ ↦ hn t i
  · rename_i hi
    exact (he i (by simpa using hi)).ge

/-- A uniform named query has error at least one half on each hidden coordinate. -/
theorem linear_named_error_bound [NeZero n] {f : Cube n → Fin n → ZMod 2} (hf : LinearSketch b f) :
    ((n : ℝ) - b) / (2*n) ≤ 𝔼 t, 𝔼 i, if f t i = t.toAdd i then (0:ℝ) else 1 := by
  obtain ⟨L, r, hr⟩ := hf
  rw [show ((n : ℝ) - b) / (2*n) = ((n : ℝ) - b) * (1/2) / n by ring]
  refine miss_bound L (by norm_num) _ (fun _ _ ↦ by split <;> norm_num) ?_
  intro i hi
  obtain ⟨v, hv, hi⟩ := mem_hidden.mp hi
  exact half_error i (fun t ↦ f t i) v hi fun t ↦ congrFun (shifted hr hv t) i

/-- Storing `b` coordinates and guessing zero on the others attains the error bound. -/
theorem linear_named_error_attained [NeZero n] (hb : b ≤ n) :
    ∃ f : Cube n → Fin n → ZMod 2, LinearSketch b f ∧
      ((n : ℝ) - b) / (2*n) = 𝔼 t, 𝔼 i, if f t i = t.toAdd i then (0:ℝ) else 1 := by
  obtain ⟨s, hs⟩ := exists_coordinates hb
  let f (t : Cube n) (i : Fin n) := if i ∈ s then t.toAdd i else 0
  refine ⟨f, sketch_of_coordinates hs ?_, ?_⟩
  · intro x y h
    funext i
    by_cases hi : i ∈ s
    · simp [f, hi, h i hi]
    · simp [f, hi]
  · rw [expect_comm, show ((n : ℝ) - b) / (2*n) = ((n : ℝ) - s.card) * (1/2) / n by
      rw [hs]; ring, ← miss_mean]
    apply expect_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [f, hi]
    · simp only [f, ite_eq_right hi]
      exact (half_error i (fun _ ↦ 0) (fun _ ↦ 1) rfl (fun _ ↦ rfl)).symm

/-- A safe decoder has to request a lookup whenever the queried coordinate is hidden. -/
theorem linear_named_lookup_bound [NeZero n] {f : Cube n → Fin n → Option (ZMod 2)}
    (hf : LinearSketch b f) (hs : Safety.Safe (fun t i ↦ t.toAdd i) f) :
    1 - (b : ℝ) / n ≤ 𝔼 t, 𝔼 i, if f t i = none then (1:ℝ) else 0 := by
  obtain ⟨L, r, hr⟩ := hf
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [show 1 - (b : ℝ) / n = ((n : ℝ) - b) * 1 / n by rw [mul_one, sub_div, div_self hn]]
  refine miss_bound L zero_le_one _ (fun _ _ ↦ by split <;> norm_num) ?_
  intro i hi
  obtain ⟨v, hv, hi⟩ := mem_hidden.mp hi
  have hnone (t : Cube n) : f t i = none := by
    cases h : f t i with
    | none => rfl
    | some a =>
      have he := (hs _ i a ((congrFun (shifted hr hv t) i).trans h)).trans (hs t i a h).symm
      change v i + t.toAdd i = t.toAdd i at he
      simp [hi] at he
  simp [hnone]

/-- Answering just the stored coordinates attains the minimum safe lookup probability. -/
theorem linear_named_lookup_attained [NeZero n] (hb : b ≤ n) :
    ∃ f : Cube n → Fin n → Option (ZMod 2), LinearSketch b f ∧
      Safety.Safe (fun t i ↦ t.toAdd i) f ∧
      1 - (b : ℝ) / n = 𝔼 t, 𝔼 i, if f t i = none then (1:ℝ) else 0 := by
  obtain ⟨s, hs⟩ := exists_coordinates hb
  let f (t : Cube n) (i : Fin n) := if i ∈ s then some (t.toAdd i) else none
  refine ⟨f, sketch_of_coordinates hs ?_, ?_, ?_⟩
  · intro x y h
    funext i
    by_cases hi : i ∈ s
    · simp [f, hi, h i hi]
    · simp [f, hi]
  · intro t i a ha
    by_cases hi : i ∈ s <;> simp [f, hi] at ha
    exact ha
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [expect_comm, show 1 - (b : ℝ) / n = ((n : ℝ) - s.card) * 1 / n by
      rw [hs, mul_one, sub_div, div_self hn], ← miss_mean]
    apply expect_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [f, hi]

end GroupTracking.Switches
