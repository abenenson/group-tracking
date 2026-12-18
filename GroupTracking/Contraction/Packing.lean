module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Basic
import Mathlib.Tactic.Group

/-!
# Transport of finite packings and stochasticity of the update tables
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G Y : Type} {W : ℕ}
variable [Group G]

namespace Packed
variable {f : G → ℝ} {ι : Type}

theorem nonneg (hf : Packed W f) (x : G) : 0 ≤ f x := by
  induction hf with
  | zero => exact le_rfl
  | add _ _ ih ig => exact add_nonneg ih ig
  | invariant _ _ h _ => exact h x

theorem scale (hf : Packed W f) {a : ℝ} (ha : 0 ≤ a) : Packed W (fun x ↦ a * f x) := by
  induction hf with
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero
  | add _ _ ih ig =>
    simp only [Pi.add_apply, mul_add]
    exact ih.add ig
  | invariant K hk h hi =>
    exact invariant K hk (fun x ↦ mul_nonneg ha (h x))
      (fun k hK x ↦ congrArg (a * ·) (hi k hK x))

/-- Translating a generator by `g` conjugates its left stabilizer by `g`. -/
theorem translate (hf : Packed W f) (g : G) : Packed W (tr g f) := by
  induction hf with
  | zero => exact zero
  | add _ _ ih ig => exact ih.add ig
  | @invariant K hk f h hi =>
    apply invariant (K.map (MulAut.conj g).toMonoidHom)
      ((K.index_map_equiv (MulAut.conj g)).le.trans hk) (fun x ↦ h _)
    rintro _ ⟨k, hk', rfl⟩ x
    change f (g⁻¹ * (g * k * g⁻¹ * x)) = f (g⁻¹ * x)
    rw [show g⁻¹ * (g * k * g⁻¹ * x) = k * (g⁻¹ * x) by group, hi k hk']

theorem sum (s : Finset ι) (f : ι → G → ℝ) (h : ∀ i ∈ s, Packed W (f i)) :
    Packed W (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem expect (s : Finset ι) (f : ι → G → ℝ) (h : ∀ i ∈ s, Packed W (f i)) :
    Packed W (fun x ↦ 𝔼 i ∈ s, f i x) := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul]
  exact (sum s f h).scale (inv_nonneg.mpr (Nat.cast_nonneg _))

end Packed

omit [Group G] in
theorem pure_channel [Fintype Y] (f : G → Y) : IsChannel (pureKernel f) := by
  constructor
  · intro x y
    unfold pureKernel
    split <;> simp
  · intro x
    simp [pureKernel]

variable [Fintype G] {E : CondKernel G (Fin W)}

theorem step_channel (u : Fin W → G → Fin W) (h : IsChannel E) : IsChannel (step u E) := by
  constructor
  · exact fun x j ↦ expect_nonneg fun g _ ↦ sum_nonneg fun s _ ↦
      by split <;> first | exact h.1 _ _ | exact le_rfl
  · intro x
    unfold step
    rw [← expect_sum_comm]
    suffices ∀ g : G, (∑ j, ∑ s, if u s g = j then E (g⁻¹*x) s else 0) = 1 by
      simp [this]
    intro g
    rw [sum_comm]
    simp [h.2]

theorem boundary_channel (C : Tables G Y W) (n : ℕ) : IsChannel (boundary C n) := by
  induction n with
  | zero => exact pure_channel C.init
  | succ n ih => exact step_channel _ ih

theorem finish_channel [Fintype Y] (r : Fin W → G → Y) (h : IsChannel E) :
    IsChannel (finish E r) := by
  constructor
  · exact fun t y ↦ expect_nonneg fun x _ ↦ sum_nonneg fun s _ ↦
      by split <;> first | exact h.1 _ _ | exact le_rfl
  · intro t
    unfold finish
    rw [← expect_sum_comm]
    suffices ∀ x : G, (∑ y, ∑ s, if r s (t*x⁻¹) = y then E x s else 0) = 1 by
      simp [this]
    intro x
    rw [sum_comm]
    simp [h.2]

end GroupTracking.Contraction
