module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Linarith

/-!
# Diameter from the density of a generating set

Along a word, the displacement changes by at most the generator bound at each step.
A large displacement would therefore yield too many disjoint translates of the set.
-/

public section
namespace GroupTracking.Contraction
open Finset

variable {G : Type} [Group G] {W : ℕ} {B : Finset G}

private theorem cross_level (l : G → ℝ) (h0 : l 1 = 0) (hi : ∀ g, l g⁻¹ = l g)
    (hm : ∀ g h, l (g*h) ≤ l g + l h) {r : ℝ} (hr : 0 < r)
    (hb : ∀ g ∈ B, l g ≤ r) {t : ℝ} (ht : 0 ≤ t)
    {a : G} (ha : a ∈ Subgroup.closure (B : Set G)) (ha' : t ≤ l a) :
    ∃ x, t ≤ l x ∧ l x ≤ t + r := by
  by_contra h
  have small (x : G) (hx : l x ≤ t + r) : l x < t :=
    lt_of_not_ge fun hx' ↦ h ⟨x, hx', hx⟩
  apply (not_lt_of_ge ha')
  clear ha'
  induction ha using Subgroup.closure_induction_left with
  | one => exact small 1 (by linarith)
  | mul_left x hx y _ ih => exact small _ (by linarith [hm x y, hb x hx])
  | inv_mul_cancel x hx y _ ih => exact small _ (by linarith [hm x⁻¹ y, hi x, hb x hx])

variable [Fintype G]

/-- A dense set of short generators generates a bounded-index subgroup of small diameter. -/
theorem diameter (hB : Fintype.card G < (W+1)*B.card)
    (l : G → ℝ) (h0 : l 1 = 0) (hi : ∀ g, l g⁻¹ = l g)
    (hm : ∀ g h, l (g*h) ≤ l g + l h) {r : ℝ} (hr : 0 < r)
    (hb : ∀ g ∈ B, l g ≤ r) :
    ∃ H : Subgroup G, H.index ≤ W ∧ (∀ g ∈ B, g ∈ H) ∧
      ∀ h ∈ H, l h ≤ 6 * (W:ℝ) * r := by
  classical
  let H := Subgroup.closure (B : Set G)
  have sub : ∀ g ∈ B, g ∈ H := fun _ h ↦ Subgroup.subset_closure h
  refine ⟨H, ?_, sub, ?_⟩
  · have card : B.card ≤ Fintype.card H := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective (fun b : B ↦ (⟨b, sub b b.property⟩ : H))
        (fun _ _ e ↦ Subtype.ext (congrArg (fun a : H ↦ (a : G)) e))
    have eq := H.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at eq
    by_contra! bad
    exact hB.not_ge ((Nat.mul_le_mul bad card).trans_eq eq)
  intro a ha
  by_contra! bad
  have centers (i : Fin (W + 1)) :
      ∃ x, 6 * (i.val : ℝ) * r ≤ l x ∧ l x ≤ 6 * (i.val : ℝ) * r + r := by
    have hle : (i.val : ℝ) ≤ W := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact cross_level l h0 hi hm hr hb (by positivity) ha
      ((mul_le_mul_of_nonneg_right (by gcongr) hr.le).trans bad.le)
  choose x hx hx' using centers
  have disjoint (i j : Fin (W+1)) (b c : B) (hij : i < j) :
      x i * b.val ≠ x j * c.val := by
    intro he
    have sep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    have low := hm (x j * c.val) c.val⁻¹
    rw [mul_inv_cancel_right, hi, ← he] at low
    linarith only [low, hx j, hx' i, hm (x i) b, hb b b.property, hb c c.property,
      mul_le_mul_of_nonneg_right sep hr.le, hr]
  have inj : Function.Injective (fun p : Fin (W+1) × B ↦ x p.1 * p.2.val) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ (e : x i * b.val = x j * c.val)
    rcases lt_trichotomy i j with h | rfl | h
    · exact (disjoint i j b c h e).elim
    · exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
    · exact (disjoint j i c b h e.symm).elim
  apply hB.not_ge
  simpa using Fintype.card_le_of_injective _ inj

end GroupTracking.Contraction
