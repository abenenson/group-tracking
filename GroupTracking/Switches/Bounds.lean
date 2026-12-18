module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Transfer
public import GroupTracking.Switches.Squared
public import GroupTracking.Switches.Exact
public import GroupTracking.Switches.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Named-switch guarantees at every positive number of sweeps

Each benchmark is attained at every horizon. The common residual weight bounds
how much a causal rule could improve on it at that horizon.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction Finset
open scoped BigOperators

variable {n b : ℕ}

/-- Finite-horizon bounds for arbitrary real estimates of the final tally. -/
theorem squared_tally_bounds (hb : b ≤ n) (k : ℕ) :
    ((n:ℝ) - b) / 4 ∈ squaredScores n b k ∧
      ∀ v ∈ squaredScores n b k,
        (1 - min 1 (cubeCap b k)) * (((n:ℝ) - b) / 4) ≤ v := by
  constructor
  · obtain ⟨f, hf, he⟩ := linear_squared_attained hb
    refine ⟨_, linear_to_sweeps hf, ?_⟩
    exact he.trans (final_expect k (fun t ↦ ((tally t).val - f t ()) ^ 2)).symm
  · rintro v ⟨p, hp, rfl⟩
    have h := causal_loss_lower hp (fun t _ a ↦ ((tally t).val - a)^2)
      (fun _ _ _ ↦ sq_nonneg _) (v := ((n:ℝ) - b) / 4)
      (by have : (b:ℝ) ≤ n := by exact_mod_cast hb
          positivity) (fun f hf _ ↦ by simpa using linear_squared_bound hf)
    simpa using h

/-- Finite-horizon error bounds for a late uniform coordinate query. -/
theorem named_error_bounds [NeZero n] (hb : b ≤ n) (k : ℕ) :
    ((n:ℝ)-b)/(2*n) ∈ namedErrors n b k ∧
      ∀ v ∈ namedErrors n b k,
        (1 - min 1 (cubeCap b k)) * (((n:ℝ)-b)/(2*n)) ≤ v := by
  constructor
  · obtain ⟨f, hf, he⟩ := linear_named_error_attained hb
    refine ⟨_, linear_to_sweeps hf, ?_⟩
    exact he.trans (final_expect k
      (fun t ↦ 𝔼 i, if f t i = t.toAdd i then (0 : ℝ) else 1)).symm
  · rintro v ⟨p, hp, rfl⟩
    apply causal_loss_lower hp (fun t i a ↦ if a = t.toAdd i then (0 : ℝ) else 1)
    · intro t i a
      split <;> simp
    · have : (b:ℝ) ≤ n := by exact_mod_cast hb
      positivity
    exact fun f hf _ ↦ linear_named_error_bound hf

private theorem safe_decoded {Q A : Type} {g : Cube n → Q → A} {k : ℕ}
    {p : Cube n → Masks n k → Q → Option A} {f : Cube n → Q → Option A}
    (hs : Safety.Safe (fun (h : Cube n × Masks n k) q ↦ g (final h.1 h.2) q)
      (fun h q ↦ p h.1 h.2 q))
    (hf : ∀ t, ∃ x m, final x m = t ∧ f t = p x m) : Safety.Safe g f := by
  intro t q a ha
  obtain ⟨x, m, rfl, h⟩ := hf t
  rw [h] at ha
  exact hs (x,m) q a ha

/-- Lookup bounds under global correctness for the named coordinate. -/
theorem named_lookup_bounds [NeZero n] (hb : b ≤ n) (k : ℕ) :
    1 - (b:ℝ)/n ∈ namedLookups n b k ∧
      ∀ v ∈ namedLookups n b k,
        (1 - min 1 (cubeCap b k)) * (1 - (b:ℝ)/n) ≤ v := by
  constructor
  · obtain ⟨f, hf, hs, he⟩ := linear_named_lookup_attained hb
    refine ⟨_, linear_to_sweeps hf, fun h ↦ hs (final h.1 h.2), ?_⟩
    exact he.trans (final_expect k
      (fun t ↦ 𝔼 i, if f t i = none then (1 : ℝ) else 0)).symm
  · rintro v ⟨p, hp, hs, rfl⟩
    apply causal_loss_lower hp (fun _ _ a ↦ if a = none then (1 : ℝ) else 0)
    · intro t i a
      split <;> simp
    · have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      exact sub_nonneg.mpr ((div_le_one hn).mpr (by exact_mod_cast hb))
    exact fun f hf hc ↦ linear_named_lookup_bound hf
      (safe_decoded (g := fun t i ↦ t.toAdd i) hs hc)

/-- Exact tally coverage at finite horizons. At the boundary `2*b = n`
the positive branch is attained by pairing every coordinate. -/
theorem tally_coverage_bounds (hb : b ≤ n) (k : ℕ) :
    let v := if 2*b < n then (0:ℝ) else 1/(2:ℝ)^(n-b)
    v ∈ tallyCoverages n b k ∧
      ∀ z ∈ tallyCoverages n b k,
        z ≤ (1 - min 1 (cubeCap b k)) * v + min 1 (cubeCap b k) := by
  intro v
  have hm : v ∈ tallyCoverages n b k := by
    obtain ⟨f, hf, hs, he⟩ := linear_tally_attained hb
    refine ⟨_, linear_to_sweeps hf, fun h ↦ hs (final h.1 h.2), ?_⟩
    exact he.trans (final_expect k
      (fun t ↦ if (f t ()).isSome then (1 : ℝ) else 0)).symm
  refine ⟨hm, ?_⟩
  rintro z ⟨p, hp, hs, rfl⟩
  have hv := sub_nonneg.mpr ((coverages_bdd n b k).2 hm)
  have h := causal_loss_lower hp (fun _ _ a ↦ 1 - if a.isSome then (1 : ℝ) else 0)
    (fun _ _ _ ↦ by split <;> norm_num) hv (by
      intro f hf hc
      have hf' := linear_tally_bound hb hf (safe_decoded (g := fun t _ ↦ tally t) hs hc)
      simpa [expect_sub_distrib, v] using sub_le_sub_left hf' 1)
  simp [expect_sub_distrib] at h
  linarith

end GroupTracking.Switches
