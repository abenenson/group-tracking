module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Contract
public import GroupTracking.Contraction.Risk
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contamination and limiting decision risk on a finite group

The final independent multiplier converts each packed column to a public
mixture of decoded sketches. The bound uses the explicit contraction factor
`1 - 1/(128 (6W)² (W+1)²)` without any optimality claim.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G Y : Type} {W : ℕ}
open Filter Topology
variable [Group G] [Fintype G] [Fintype Y] [Nonempty Y] {n : ℕ} {P : CondKernel G Y}

/-- A public mixture of decoded left cosets with unchanged width accounts for the
whole output channel except for a common, exponentially small residual weight. -/
theorem coset_contamination (hW : 0 < W) (hP : Controlled W n P) :
    ∃ δ ∈ Set.Icc (0:ℝ) (min 1 (Real.sqrt W * rate W ^ n)), Split (Sketch W) P δ :=
  bound_of_packing hW hP (fun C ↦ group_iteration hW C n)

/-- The finite-horizon advantage over the best sketch is bounded by the residual. -/
theorem risk_bounds (hW : 0 < W) (n : ℕ) (ℓ : G → Y → ℝ)
    (hℓ : ∀ x y, ℓ x y ∈ Set.Icc (0:ℝ) 1) :
    sketchRisk W ℓ - Real.sqrt W * rate W ^ n ≤ optimalRisk W n ℓ ∧
      optimalRisk W n ℓ ≤ sketchRisk W ℓ := by
  apply optimalRisk_bounds hW hℓ
  intro A hA
  obtain ⟨δ, hd, hs⟩ := coset_contamination hW hA
  exact ⟨δ, ⟨hd.1, hd.2.trans (min_le_right _ _)⟩, hs⟩

/-- As the number of whole uniform multipliers increases, optimal classical
risk converges to the minimum risk of a single width-`W` sketch. -/
theorem limiting_risk (hW : 0 < W) (ℓ : G → Y → ℝ)
    (hℓ : ∀ x y, ℓ x y ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n ↦ optimalRisk W n ℓ) atTop (𝓝 (sketchRisk W ℓ)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg hW) (rate_lt_one W hW)
  have hl : Tendsto (fun n ↦ sketchRisk W ℓ - Real.sqrt W * rate W ^ n)
      atTop (𝓝 (sketchRisk W ℓ)) := by
    simpa using (tendsto_const_nhds (x := sketchRisk W ℓ)).sub (ht.const_mul (Real.sqrt W))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n ↦ (risk_bounds hW n ℓ hℓ).1) (fun n ↦ (risk_bounds hW n ℓ hℓ).2)

end GroupTracking.Contraction
