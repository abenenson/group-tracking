module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Probability laws on finite alphabets
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset

/-- Probability weights on a finite alphabet. Zero weights are allowed. -/
structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable {α β : Type} [Fintype α]

namespace Law
variable (μ : Law α)

/-- The probability of a finite event. -/
def mass (A : Finset α) := ∑ x ∈ A, μ.w x

theorem mass_nonneg (A : Finset α) : 0 ≤ μ.mass A :=
  sum_nonneg fun x _ ↦ μ.nonneg x

@[simp] theorem mass_univ : μ.mass univ = 1 := μ.total

@[simp] theorem mass_empty : μ.mass ∅ = 0 := sum_empty

theorem mass_mono {A B : Finset α} (h : A ⊆ B) : μ.mass A ≤ μ.mass B :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ μ.nonneg x

theorem mass_le_one (A : Finset α) : μ.mass A ≤ 1 :=
  (μ.mass_mono (subset_univ A)).trans_eq μ.mass_univ

end Law

/-- A message cell, including sources of weight zero. -/
def fiber [DecidableEq β] (f : α → β) (i : β) := univ.filter fun x ↦ f x = i

/-- A probability law cannot live on an empty alphabet. -/
theorem Law.nonempty (μ : Law α) : Nonempty α := by
  by_contra! he
  simpa using μ.total

/-- Some seed has risk at most the average. -/
theorem Law.exists_le (μ : Law α) (f : α → ℝ) :
    ∃ i, f i ≤ ∑ j, μ.w j * f j := by
  have := μ.nonempty
  obtain ⟨i, _, hi⟩ := exists_min_image univ f univ_nonempty
  refine ⟨i, ?_⟩
  calc
    _ = ∑ j, μ.w j * f i := by rw [← sum_mul, μ.total, one_mul]
    _ ≤ _ := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (μ.nonneg j)

/-- Independent product. -/
def Law.prod {X Y : Type} [Fintype X] [Fintype Y] (μ : Law X) (ν : Law Y) : Law (X × Y) where
  w xy := μ.w xy.1 * ν.w xy.2
  nonneg _ := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, ν.total, μ.total]

/-- Uniform probability on a nonempty finite alphabet. -/
def Law.uniform (X : Type) [Fintype X] [Nonempty X] : Law X where
  w _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp

end GroupTracking.Contraction
