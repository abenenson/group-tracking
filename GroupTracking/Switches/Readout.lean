module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Experiment
public import GroupTracking.Contraction.Risk

/-!
# Scores and global safety from the terminal state

Conditioning uses the final word alone. The decision space may be infinite,
since the channel describes the finite state before the query.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction Finset
open scoped BigOperators

variable {n b k : ℕ} {Q A : Type}

/-- A state has positive conditional mass exactly when a history realizes it. -/
theorem stateKernel_pos_iff (s : Cube n → Masks n k → Fin (2 ^ b))
    (t : Cube n) (j : Fin (2 ^ b)) :
    0 < stateKernel s t j ↔ ∃ x m, final x m = t ∧ s x m = j := by
  constructor
  · intro h
    by_contra hnone
    have he (m : Masks n k) : s ((∏ i, m i)⁻¹ * t) m ≠ j :=
      fun hj ↦ hnone ⟨_, m, mul_inv_cancel_left _ _, hj⟩
    simp [stateKernel, he] at h
  · rintro ⟨x, m, rfl, rfl⟩
    exact expect_pos' (fun _ _ ↦ by split <;> norm_num)
      ⟨m, mem_univ _, by simp [final]⟩

/-- The state law is a channel even before imposing a streaming constraint. -/
theorem stateKernel_channel (s : Cube n → Masks n k → Fin (2 ^ b)) :
    IsChannel (stateKernel s) :=
  ⟨fun _ _ ↦ expect_nonneg fun _ _ ↦ by split <;> simp, stateKernel_row s⟩

/-- Safety is pointwise on histories. Every state of positive conditional mass
must decode correctly for every query at that word. -/
theorem safe_iff_state_support (g : Cube n → Q → A)
    (s : Cube n → Masks n k → Fin (2 ^ b)) (d : Fin (2 ^ b) → Q → Option A) :
    Safety.Safe (fun (h : Cube n × Masks n k) q ↦ g (final h.1 h.2) q)
        (fun h q ↦ d (s h.1 h.2) q) ↔
      ∀ t j, 0 < stateKernel s t j → ∀ q a, d j q = some a → g t q = a := by
  constructor
  · intro h t j hj
    obtain ⟨x, m, rfl, rfl⟩ := (stateKernel_pos_iff s t j).mp hj
    exact h (x,m)
  · rintro h ⟨x,m⟩
    exact h _ _ ((stateKernel_pos_iff s _ _).mpr ⟨x, m, rfl, rfl⟩)

/-- Conditional scoring for a decoder with arbitrary actions, including real
estimates under squared loss. No boundedness assumption is needed here. -/
theorem real_readout_eq [Fintype Q] (s : Cube n → Masks n k → Fin (2 ^ b))
    (d : Fin (2 ^ b) → Q → A) (ℓ : Cube n → Q → A → ℝ) :
    (𝔼 x, 𝔼 m, 𝔼 q, ℓ (final x m) q (d (s x m) q)) =
      risk (fun t j ↦ 𝔼 q, ℓ t q (d j q)) (stateKernel s) := by
  rw [expect_comm, risk]
  simp_rw [stateKernel, expect_mul, ← expect_sum_comm]
  rw [expect_comm (univ : Finset (Cube n))]
  refine expect_congr rfl fun m _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.mulLeft (∏ i, m i)) _ _ fun x ↦ ?_
  simp [final, ite_mul]

/-- Tally coverage is the shared answer probability on initial words and masks. -/
theorem tallyCoverages_iff {v : ℝ} :
    v ∈ tallyCoverages n b k ↔
      ∃ p : Cube n → Masks n k → Unit → Option (Fin (n + 1)),
        Stream.Causal (sweeps n k Unit) (fun _ ↦ 2 ^ b) (onTape p) ∧
        Safety.Safe (fun (h : Cube n × Masks n k) _ ↦ tally (final h.1 h.2))
          (fun h q ↦ p h.1 h.2 q) ∧
        v = Safety.coverage (fun x m ↦ p x m ()) := Iff.rfl

/-- Named lookup is abstention on the uniform history and query, equivalently
one minus the shared coverage. -/
theorem named_lookup_eq [NeZero n] (p : Cube n → Masks n k → Fin n → Option (ZMod 2)) :
    let f := fun (h : Cube n × Masks n k) i ↦ p h.1 h.2 i
    let μ := (Law.uniform (Cube n × Masks n k)).prod (Law.uniform (Fin n))
    (𝔼 x, 𝔼 m, 𝔼 i, if p x m i = none then (1 : ℝ) else 0) = Safety.abstain μ f ∧
    Safety.abstain μ f = 1 - Safety.coverage f := by
  intro f μ
  have he : Safety.abstain μ f = 1 - Safety.coverage f := by
    rw [Safety.coverage_eq_one_sub_abstain, sub_sub_cancel]
  refine ⟨?_, he⟩
  rw [he, Safety.coverage, ← expect_product', univ_product_univ]
  rw [eq_sub_iff_add_eq, ← expect_add_distrib]
  have hi (h : Cube n × Masks n k) (i : Fin n) :
      (if p h.1 h.2 i = none then (1 : ℝ) else 0) +
        (if (f h i).isSome then 1 else 0) = 1 := by
    unfold f
    cases p h.1 h.2 i <;> simp
  simp_rw [← expect_add_distrib, hi]
  simp

end GroupTracking.Switches
