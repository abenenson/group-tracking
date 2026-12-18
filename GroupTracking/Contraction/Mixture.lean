module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Public mixtures and entrywise contamination

The unsampled part may have weight zero. We normalize only positive
weights, and use an existing probability channel for a zero residual.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G Y : Type} {W : ℕ}
variable {S : (G → Y) → Prop} {P Q : CondKernel G Y} {a b δ : ℝ}

theorem Mixture.pure {f : G → Y} (h : S f) : Mixture S (pureKernel f) :=
  subset_convexHull ℝ _ ⟨f, h, rfl⟩

theorem Mixture.combine (hp : Mixture S P) (hq : Mixture S Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : Mixture S (a • P + b • Q) :=
  convex_convexHull ℝ _ hp hq ha hb hab

theorem Mixture.mono {U : (G → Y) → Prop} (hp : Mixture S P)
    (h : ∀ f, S f → U f) : Mixture U P := by
  apply convexHull_mono _ hp
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, h f hf, rfl⟩

/-- Unnormalized mass with an input-independent public seed. -/
def Weighted (S : (G → Y) → Prop) (P : CondKernel G Y) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∃ Q, Mixture S Q ∧ ∀ x y, P x y = a * Q x y

namespace Weighted

theorem pure {f : G → Y} (h : S f) : Weighted S (pureKernel f) :=
  ⟨1, zero_le_one, _, Mixture.pure h, fun _ _ ↦ (one_mul _).symm⟩

theorem zero (h : ∃ f, S f) : Weighted S 0 := by
  obtain ⟨f, hf⟩ := h
  exact ⟨0, le_rfl, _, Mixture.pure hf, fun _ _ ↦ (zero_mul _).symm⟩

theorem scale (hp : Weighted S P) (ha : 0 ≤ a) : Weighted S (fun x y ↦ a * P x y) := by
  obtain ⟨b, hb, Q, hQ, h⟩ := hp
  exact ⟨a*b, mul_nonneg ha hb, Q, hQ, fun x y ↦ by simp only [h, mul_assoc]⟩

theorem add (hp : Weighted S P) (hq : Weighted S Q) : Weighted S (P + Q) := by
  obtain ⟨u, hu, A, hA, hP⟩ := hp
  obtain ⟨v, hv, B, hB, hQ⟩ := hq
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have zu : u = 0 := by linarith
    have zv : v = 0 := by linarith
    exact ⟨0, le_rfl, A, hA, fun x y ↦ by simp [hP, hQ, zu, zv]⟩
  refine ⟨u+v, h.le, _, hA.combine hB (div_nonneg hu h.le) (div_nonneg hv h.le)
    (by rw [← add_div, div_self h.ne']), ?_⟩
  intro x y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP, hQ]
  field_simp

theorem sum {ι : Type} (hs : ∃ f, S f) (s : Finset ι)
    (F : ι → CondKernel G Y) (h : ∀ i ∈ s, Weighted S (F i)) :
    Weighted S (fun x y ↦ ∑ i ∈ s, F i x y) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero hs
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem expect {ι : Type} [Fintype ι] (hs : ∃ f, S f)
    (F : ι → CondKernel G Y) (h : ∀ i, Weighted S (F i)) :
    Weighted S (fun x y ↦ 𝔼 i, F i x y) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (sum hs univ F (fun i _ ↦ h i)).scale (inv_nonneg.mpr (Nat.cast_nonneg _))

end Weighted

variable [Fintype Y]

theorem channel_convex : Convex ℝ {P : CondKernel G Y | IsChannel P} := by
  intro P hp Q hq a b ha hb hab
  change IsChannel P at hp
  change IsChannel Q at hq
  constructor
  · exact fun x y ↦ add_nonneg (mul_nonneg ha (hp.1 x y)) (mul_nonneg hb (hq.1 x y))
  · intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hp.2, hq.2, mul_one, hab]

theorem Mixture.channel (hp : Mixture S P) : IsChannel P := by
  apply convexHull_min _ channel_convex hp
  rintro _ ⟨f, _, rfl⟩
  exact pure_channel f

/-- Normalize the entrywise residual. For zero mass use the input channel itself. -/
theorem split_of_le (hp : IsChannel P) (hq : Mixture S Q) (hd : 0 ≤ δ)
    (hle : ∀ x y, (1-δ) * Q x y ≤ P x y) : Split S P δ := by
  let R := fun x y ↦ P x y - (1-δ) * Q x y
  have hr (x y) : 0 ≤ R x y := sub_nonneg.mpr (hle x y)
  have hs (x) : ∑ y, R x y = δ := by
    simp only [R, sum_sub_distrib, ← mul_sum, hp.2, hq.channel.2]
    ring
  rcases hd.eq_or_lt with h | h
  · refine ⟨Q, P, hq, hp, fun x y ↦ ?_⟩
    have hz := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ hr x y)).mp
      ((hs x).trans h.symm) y (mem_univ _)
    rw [← h, zero_mul, add_zero, h]
    exact sub_eq_zero.mp hz
  refine ⟨Q, fun x y ↦ R x y / δ, hq, ⟨fun x y ↦ div_nonneg (hr x y) hd, ?_⟩, ?_⟩
  · intro x
    simp only [div_eq_mul_inv, ← sum_mul, hs, mul_inv_cancel₀ h.ne']
  · intro x y
    rw [mul_div_cancel₀ _ h.ne']
    exact (add_sub_cancel _ _).symm

/-- A common contamination cap survives mixing, even when actual masses differ. -/
theorem Split.enlarge (hp : IsChannel P) {e : ℝ} (hd : 0 ≤ δ) (he : δ ≤ e)
    (hs : Split S P δ) : Split S P e := by
  obtain ⟨Q, R, hQ, hR, eq⟩ := hs
  refine split_of_le hp hQ (hd.trans he) fun x y ↦ ?_
  rw [eq]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (hQ.channel.1 x y))
    (mul_nonneg hd (hR.1 x y))

theorem split_convex (S : (G → Y) → Prop) (δ : ℝ) :
    Convex ℝ {P : CondKernel G Y | Split S P δ} := by
  rintro P ⟨A, R, hA, hR, hP⟩ Q ⟨B, T, hB, hT, hQ⟩ a b ha hb hab
  refine ⟨_, a • R + b • T, hA.combine hB ha hb hab, channel_convex hR hT ha hb hab, ?_⟩
  intro x y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP, hQ]
  ring

/-- Transfer a uniform deterministic guarantee to arbitrary finite public coins. -/
theorem controlled_split [Group G] [Fintype G] {n : ℕ}
    (h : ∀ C : Tables G Y W, Split S (terminal C n) δ) (hp : Controlled W n P) :
    Split S P δ := by
  apply convexHull_min _ (split_convex S δ) hp
  rintro _ ⟨C, rfl⟩
  exact h C

end GroupTracking.Contraction
