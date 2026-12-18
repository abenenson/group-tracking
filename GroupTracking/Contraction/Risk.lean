module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Attainment
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Risk of mixed sketches and contaminated channels

The infimum over controllers is taken separately at each horizon. The
sketch benchmark is attained by one deterministic function.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G Y : Type} {W : ℕ}
variable [Fintype G] [Fintype Y] {P Q : CondKernel G Y} {ℓ : G → Y → ℝ}

/-- Mean loss under a uniform terminal product. -/
def risk (ℓ : G → Y → ℝ) (P : CondKernel G Y) := 𝔼 x, ∑ y, P x y * ℓ x y

theorem risk_nonneg (hp : IsChannel P) (hℓ : ∀ x y, ℓ x y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ risk ℓ P :=
  expect_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (hp.1 x y) (hℓ x y).1

theorem risk_le_one (hp : IsChannel P) (hℓ : ∀ x y, ℓ x y ∈ Set.Icc (0:ℝ) 1)
    [Nonempty G] : risk ℓ P ≤ 1 := by
  rw [← Fintype.expect_const (ι := G) (1:ℝ)]
  refine expect_le_expect fun x _ ↦ ?_
  rw [← hp.2 x]
  exact sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hp.1 x y) (hℓ x y).2

private theorem risk_combine (ℓ : G → Y → ℝ) (a b : ℝ) (P Q : CondKernel G Y) :
    risk ℓ (a • P + b • Q) = a * risk ℓ P + b * risk ℓ Q := by
  simp only [risk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum, expect_add_distrib, ← mul_expect]

private theorem risk_convex (ℓ : G → Y → ℝ) (v : ℝ) :
    Convex ℝ {P : CondKernel G Y | v ≤ risk ℓ P} := by
  intro A hA B hB a b ha hb hab
  change v ≤ risk ℓ _
  rw [risk_combine]
  calc
    v = a*v + b*v := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)

variable [Group G]

/-- Optimal risk over all public-coin tables at the given horizon. -/
def optimalRisk (W n : ℕ) (ℓ : G → Y → ℝ) :=
  sInf {v | ∃ P, Controlled W n P ∧ v = risk ℓ P}

/-- Benchmark using a single decoded coset of index at most `W`. -/
def sketchRisk (W : ℕ) (ℓ : G → Y → ℝ) :=
  sInf {v | ∃ f, Sketch W f ∧ v = risk ℓ (pureKernel f)}

/-- The infimum over sketches is attained. -/
theorem sketch_min [Nonempty Y] (hW : 0 < W) (ℓ : G → Y → ℝ) :
    ∃ f, Sketch W f ∧ risk ℓ (pureKernel f) = sketchRisk W ℓ := by
  let S := {f : G → Y | Sketch W f}
  have h : S.Nonempty :=
    ⟨fun _ ↦ Classical.arbitrary Y, sketch_const (G := G) hW (Classical.arbitrary Y)⟩
  obtain ⟨f, hf, hl⟩ := Set.exists_min_image S (fun f ↦ risk ℓ (pureKernel f))
    (Set.toFinite _) h
  refine ⟨f, hf, ?_⟩
  have hm : risk ℓ (pureKernel f) ∈ {v | ∃ g, Sketch W g ∧ v = risk ℓ (pureKernel g)} :=
    ⟨f, hf, rfl⟩
  have hb : ∀ v ∈ {v | ∃ g, Sketch W g ∧ v = risk ℓ (pureKernel g)},
      risk ℓ (pureKernel f) ≤ v := by
    rintro v ⟨g, hg, rfl⟩
    exact hl g hg
  exact le_antisymm (le_csInf ⟨_, hm⟩ hb) (csInf_le ⟨_, hb⟩ hm)

theorem sketchRisk_le (hℓ : ∀ x y, ℓ x y ∈ Set.Icc (0:ℝ) 1)
    (hq : Mixture (Sketch W) Q) : sketchRisk W ℓ ≤ risk ℓ Q := by
  apply convexHull_min _ (risk_convex ℓ (sketchRisk W ℓ)) hq
  rintro _ ⟨f, hf, rfl⟩
  change sketchRisk W ℓ ≤ risk ℓ (pureKernel f)
  unfold sketchRisk
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨g, _, rfl⟩
  exact risk_nonneg (pure_channel g) hℓ

/-- Contamination of weight `δ` can improve unit-bounded loss by at most `δ`. -/
theorem split_risk {δ : ℝ} (hd : 0 ≤ δ) (hs : Split (Sketch W) P δ)
    (hℓ : ∀ x y, ℓ x y ∈ Set.Icc (0:ℝ) 1) :
    sketchRisk W ℓ - δ ≤ risk ℓ P := by
  obtain ⟨A, R, hA, hR, he⟩ := hs
  have hp : P = (1-δ) • A + δ • R := funext fun x ↦ funext (he x)
  rw [hp, risk_combine]
  linarith [sketchRisk_le hℓ hA, mul_nonneg hd (risk_nonneg hR hℓ),
    mul_le_of_le_one_right hd (risk_le_one hA.channel hℓ)]

/-- A uniform bound on the residual controls the whole interval of possible optima. -/
theorem optimalRisk_bounds [Nonempty Y] (hW : 0 < W) {n : ℕ} {cap : ℝ}
    (hℓ : ∀ x y, ℓ x y ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ A : CondKernel G Y, Controlled W n A →
      ∃ δ ∈ Set.Icc (0:ℝ) cap, Split (Sketch W) A δ) :
    sketchRisk W ℓ - cap ≤ optimalRisk W n ℓ ∧ optimalRisk W n ℓ ≤ sketchRisk W ℓ := by
  obtain ⟨f, hf, he⟩ := sketch_min hW ℓ
  have hm : sketchRisk W ℓ ∈ {v | ∃ A, Controlled W n A ∧ v = risk ℓ A} :=
    ⟨_, sketch_attainable hf n, he.symm⟩
  have hb : ∀ v ∈ {v | ∃ A, Controlled W n A ∧ v = risk ℓ A}, sketchRisk W ℓ - cap ≤ v := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨δ, hd, hs⟩ := h A hA
    exact (sub_le_sub_left hd.2 _).trans (split_risk hd.1 hs hℓ)
  exact ⟨le_csInf ⟨_, hm⟩ hb, csInf_le ⟨_, hb⟩ hm⟩

end GroupTracking.Contraction
