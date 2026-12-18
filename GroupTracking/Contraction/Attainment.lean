module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Decode
import Mathlib.Data.Fintype.EquivFin

/-!
# Implementing a single coset sketch

Left multiplication updates a left coset using only its code. Hence the
same deterministic tables work simultaneously for every horizon.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G Y : Type} {W : ℕ}
variable [Group G] [Fintype G]

private theorem step_pure (u : Fin W → G → Fin W) (e : G → Fin W)
    (hu : ∀ x g, u (e x) g = e (g*x)) : step u (pureKernel e) = pureKernel e := by
  funext x j
  unfold step
  conv_rhs => rw [← Fintype.expect_const (ι := G) (pureKernel e x j)]
  refine expect_congr rfl fun g _ ↦ ?_
  rw [sum_eq_single (e (g⁻¹*x))]
  · simp [pureKernel, hu]
  · intro s _ hs
    simp [pureKernel, Ne.symm hs]
  · simp

private theorem finish_pure (r : Fin W → G → Y) (e : G → Fin W) (f : G → Y)
    (hr : ∀ x g, r (e x) g = f (g*x)) : finish (pureKernel e) r = pureKernel f := by
  funext t y
  unfold finish
  conv_rhs => rw [← Fintype.expect_const (ι := G) (pureKernel f t y)]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [sum_eq_single (e x)]
  · simp [pureKernel, hr]
  · intro s _ hs
    simp [pureKernel, Ne.symm hs]
  · simp

/-- A deterministic sketch can be tracked without increasing width, even if the
subgroup is not normal. One table works for all positive horizons. -/
theorem sketch_tables {f : G → Y} (hf : Sketch W f) :
    ∃ C : Tables G Y W, ∀ n, terminal C n = pureKernel f := by
  obtain ⟨J, hj, hi⟩ := hf
  let _ : Fintype (G ⧸ J) := Fintype.ofFinite _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := G ⧸ J) (β := Fin W)
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hj)
  let enc := fun x : G ↦ e (x : G ⧸ J)
  let rep := fun i : Fin W ↦ (Function.invFun e i).out
  have hr (x) : ∃ j : J, rep (enc x) = x*j := by
    simp only [rep, enc, Function.leftInverse_invFun e.injective _]
    exact QuotientGroup.mk_out_eq_mul J x
  let C : Tables G Y W :=
    ⟨enc, fun _ i g ↦ enc (g * rep i), fun i g ↦ f (g * rep i)⟩
  have hb (n : ℕ) : boundary C n = pureKernel enc := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [boundary, ih]
      apply step_pure
      intro x g
      change enc (g * rep (enc x)) = enc (g*x)
      obtain ⟨j, hj⟩ := hr x
      rw [hj, ← mul_assoc]
      exact congrArg e (QuotientGroup.mk_mul_of_mem _ j.property)
  refine ⟨C, fun n ↦ ?_⟩
  rw [terminal, hb]
  apply finish_pure
  intro x g
  change f (g * rep (enc x)) = f (g*x)
  obtain ⟨j, hj⟩ := hr x
  rw [hj, ← mul_assoc, hi _ _ j.property]

theorem controlled_tables (C : Tables G Y W) (n : ℕ) : Controlled W n (terminal C n) :=
  subset_convexHull ℝ _ ⟨C, rfl⟩

/-- Every individual sketch is attainable, without coins, at every horizon. -/
theorem sketch_attainable {f : G → Y} (hf : Sketch W f) (n : ℕ) :
    Controlled W n (pureKernel f) := by
  obtain ⟨C, h⟩ := sketch_tables hf
  rw [← h n]
  exact controlled_tables _ _

theorem terminal_channel [Fintype Y] (C : Tables G Y W) (n : ℕ) : IsChannel (terminal C n) :=
  finish_channel _ (boundary_channel C n)

theorem Controlled.channel [Fintype Y] {n : ℕ} {P : CondKernel G Y}
    (hp : Controlled W n P) : IsChannel P := by
  apply convexHull_min _ channel_convex hp
  rintro _ ⟨C, rfl⟩
  exact terminal_channel _ _

/-- A uniform deterministic packing bound gives one decomposition for each
public-coin channel. We enlarge every residual to the same clipped cap before mixing. -/
theorem bound_of_packing [Fintype Y] [Nonempty Y] {n : ℕ} {cap : ℝ} {P : CondKernel G Y}
    (hW : 0 < W) (hp : Controlled W n P)
    (h : ∀ C : Tables G Y W, ∃ c, Fits W (boundary C n) c ∧ remMass (boundary C n) c ≤ cap) :
    ∃ δ ∈ Set.Icc (0:ℝ) (min 1 cap), Split (Sketch W) P δ := by
  let C₀ : Tables G Y W :=
    ⟨fun _ ↦ ⟨0, hW⟩, fun _ i _ ↦ i, fun _ _ ↦ Classical.arbitrary Y⟩
  obtain ⟨c, hc, hcap⟩ := h C₀
  have h0 : 0 ≤ cap := (remMass_nonneg hc).trans hcap
  refine ⟨min 1 cap, ⟨le_min zero_le_one h0, le_rfl⟩, controlled_split ?_ hp⟩
  intro C
  obtain ⟨p, hf, he⟩ := h C
  obtain ⟨hd, hs⟩ := decode hW (boundary_channel C n) hf C.read
  exact hs.enlarge (terminal_channel C n) hd.1 (le_min hd.2 he)

end GroupTracking.Contraction
