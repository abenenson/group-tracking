module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Basic
public import GroupTracking.Contraction.Stream
public import GroupTracking.Contraction.Safety
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Prod

/-!
# Named switches

The encoder sees a uniform initial word. Each sweep visits each coordinate once
in increasing order, with an independent fair bit telling it to flip or leave
that coordinate alone. A separate last input reveals the query. In particular,
the last flip must be processed within the same state budget as earlier ones.

The nested expectations use the product law of the initial uniform word
and the uniform tape atoms. Grouping the bits by `timeline` is a bijection,
so each mask sequence and query has the same weight under `streamLaw`.
The score sets fix the random seed. Independent randomization averages
these scores and cannot improve the optimum of an averaged objective.
For a safe randomized rule, each positive-weight component must be safe.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction.Stream GroupTracking.Contraction Finset
open scoped BigOperators

variable {n k b : ℕ} {Q A : Type}

/-- A horizon indexed by `k` has `k + 1` complete sweeps. -/
abbrev Masks (n k : ℕ) := Fin (k + 1) → Cube n

/-- Final word after all named flips, written using the cube group law. -/
def final (x : Cube n) (u : Masks n k) : Cube n := (∏ j, u j) * x

/-- Number of on switches. The empty word has tally zero. -/
def tally (x : Cube n) : Fin (n + 1) :=
  ⟨(univ.filter fun i ↦ x.toAdd i = 1).card, by
    exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)⟩

/-- Prepend the `n` individual update bits for one sweep. -/
def prefixBits : ℕ → Tape → Tape
  | 0, T => T
  | n + 1, T => .more (Atom.uniform (ZMod 2)) (prefixBits n T)

/-- Prepend `t` sweeps to an arbitrary continuation. -/
def prependSweeps (n : ℕ) : ℕ → Tape → Tape
  | 0, T => T
  | t + 1, T => prefixBits n (prependSweeps n t T)

/-- Group the first `n` observations into one mask in coordinate order. -/
def readBlock (T : Tape) : (n : ℕ) → (prefixBits n T).Input ≃ Bits n × T.Input
  | 0 => (Equiv.uniqueProd T.Input (Bits 0)).symm
  | n + 1 =>
    (Equiv.prodCongr (Equiv.refl (ZMod 2)) (readBlock T n)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Fin.consEquiv fun _ ↦ ZMod 2) (Equiv.refl _)))

/-- Group successive blocks into a vector of masks in chronological order. -/
def readSweeps (n : ℕ) (T : Tape) :
    (t : ℕ) → (prependSweeps n t T).Input ≃ (Fin t → Cube n) × T.Input
  | 0 => (Equiv.uniqueProd T.Input (Fin 0 → Cube n)).symm
  | t + 1 =>
    (readBlock (prependSweeps n t T) n).trans
      ((Equiv.prodCongr Multiplicative.ofAdd (readSweeps n T t)).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          (Equiv.prodCongr (Fin.consEquiv fun _ ↦ Cube n) (Equiv.refl _))))

/-- The query comes after every update. `Unit` represents a fixed question. -/
def sweeps (n k : ℕ) (Q : Type) [Fintype Q] [Nonempty Q] : Tape :=
  prependSweeps n (k + 1) (.last (Atom.uniform Q))

/-- Expand all masks into their individual operations, leaving the query last. -/
def timeline (n k : ℕ) (Q : Type) [Fintype Q] [Nonempty Q] :
    Masks n k × Q ≃ (sweeps n k Q).Input :=
  (readSweeps n (.last (Atom.uniform Q)) (k + 1)).symm

/-- Present a response table to `Stream.Causal` on the individual observations. -/
def onTape [Fintype Q] [Nonempty Q] (p : Cube n → Masks n k → Q → A)
    (x : Cube n) (y : (sweeps n k Q).Input) : A :=
  Function.uncurry (p x) ((timeline n k Q).symm y)

/-- Conditional law of the stored state given the final word. Every mask
sequence has exactly one initial word giving the specified final word. -/
def stateKernel (s : Cube n → Masks n k → Fin (2 ^ b)) : CondKernel (Cube n) (Fin (2 ^ b)) :=
  fun t j ↦ 𝔼 u, if s ((∏ i, u i)⁻¹ * t) u = j then (1 : ℝ) else 0

/-- Attainable mean squared errors for arbitrary real estimates of the tally. -/
def squaredScores (n b k : ℕ) : Set ℝ :=
  {v | ∃ p : Cube n → Masks n k → Unit → ℝ,
    Causal (sweeps n k Unit) (fun _ ↦ 2 ^ b) (onTape p) ∧
    v = 𝔼 x, 𝔼 u, ((tally (final x u)).val - p x u ()) ^ 2}

/-- Attainable error probabilities for an independent uniform coordinate query. -/
def namedErrors (n b k : ℕ) [NeZero n] : Set ℝ :=
  {v | ∃ p : Cube n → Masks n k → Fin n → ZMod 2,
    Causal (sweeps n k (Fin n)) (fun _ ↦ 2 ^ b) (onTape p) ∧
    v = 𝔼 x, 𝔼 u, 𝔼 i, if p x u i = (final x u).toAdd i then (0 : ℝ) else 1}

/-- Lookup probabilities for globally correct answers to a uniform named query.
Every returned bit must be right on every history, for every coordinate. -/
def namedLookups (n b k : ℕ) [NeZero n] : Set ℝ :=
  {v | ∃ p : Cube n → Masks n k → Fin n → Option (ZMod 2),
    Causal (sweeps n k (Fin n)) (fun _ ↦ 2 ^ b) (onTape p) ∧
    Safety.Safe (fun (h : Cube n × Masks n k) i ↦ (final h.1 h.2).toAdd i)
      (fun h i ↦ p h.1 h.2 i) ∧
    v = 𝔼 x, 𝔼 u, 𝔼 i, if p x u i = none then (1 : ℝ) else 0}

/-- Probabilities of answering the tally without a lookup. Every answer must
be exact on every history, regardless of its probability. -/
def tallyCoverages (n b k : ℕ) : Set ℝ :=
  {v | ∃ p : Cube n → Masks n k → Unit → Option (Fin (n + 1)),
    Causal (sweeps n k Unit) (fun _ ↦ 2 ^ b) (onTape p) ∧
    Safety.Safe (fun (h : Cube n × Masks n k) _ ↦ tally (final h.1 h.2))
      (fun h q ↦ p h.1 h.2 q) ∧
    v = 𝔼 x, 𝔼 u, if (p x u ()).isSome then (1 : ℝ) else 0}

/-- Constant rules are causal at any positive width. -/
theorem causal_const {X R : Type} (T : Tape) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (c : R) :
    Causal T w (fun (_ : X) (_ : T.Input) ↦ c) := by
  induction T generalizing X w with
  | last C => exact ⟨fun _ ↦ ⟨0, hw 0⟩, fun _ _ ↦ c, fun _ _ ↦ rfl⟩
  | more B T ih =>
    exact ⟨fun _ ↦ ⟨0, hw 0⟩, fun _ _ ↦ c, ih (shift w) (fun i ↦ hw (i+1)), fun _ _ _ ↦ rfl⟩

theorem squared_nonempty (n b k : ℕ) : (squaredScores n b k).Nonempty :=
  ⟨_, fun _ _ _ ↦ 0, causal_const _ _ (fun _ ↦ Nat.two_pow_pos b) _, rfl⟩

theorem named_nonempty (n b k : ℕ) [NeZero n] : (namedErrors n b k).Nonempty :=
  ⟨_, fun _ _ _ ↦ 0, causal_const _ _ (fun _ ↦ Nat.two_pow_pos b) _, rfl⟩

theorem squared_bdd (n b k : ℕ) : 0 ∈ lowerBounds (squaredScores n b k) := by
  rintro v ⟨p, -, rfl⟩
  exact expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _

theorem named_bdd (n b k : ℕ) [NeZero n] : 0 ∈ lowerBounds (namedErrors n b k) := by
  rintro v ⟨p, -, rfl⟩
  exact expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦
    expect_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Each row of the state kernel is a probability law. -/
theorem stateKernel_row {n k b : ℕ} (s : Cube n → Masks n k → Fin (2 ^ b)) (t : Cube n) :
    ∑ j, stateKernel s t j = 1 := by
  simp only [stateKernel]
  rw [← expect_sum_comm]
  simp

/-- The state kernel is the conditional law of the state given the final word.
The joint probability is the row entry divided by the size of the cube. -/
theorem stateKernel_joint {n k b : ℕ} (s : Cube n → Masks n k → Fin (2 ^ b))
    (t : Cube n) (j : Fin (2 ^ b)) :
    (𝔼 x, 𝔼 u, if final x u = t ∧ s x u = j then (1 : ℝ) else 0) =
      stateKernel s t j / (Fintype.card (Cube n) : ℝ) := by
  simp only [stateKernel, final]
  rw [expect_comm, expect_div]
  refine expect_congr rfl fun u _ ↦ ?_
  rw [expect_eq_sum_div_card, card_univ]
  congr 1
  have h : ∀ x : Cube n, ((∏ i, u i) * x = t) ↔ x = (∏ i, u i)⁻¹ * t := fun x ↦
    ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
  simp_rw [h, ite_and]
  rw [Finset.sum_ite_eq' univ ((∏ i, u i)⁻¹ * t)]
  simp

theorem lookups_nonempty (n b k : ℕ) [NeZero n] : (namedLookups n b k).Nonempty :=
  ⟨_, fun _ _ _ ↦ none, causal_const _ _ (fun _ ↦ Nat.two_pow_pos b) _,
    (fun _ _ _ h ↦ by cases h), rfl⟩

theorem coverages_nonempty (n b k : ℕ) : (tallyCoverages n b k).Nonempty :=
  ⟨_, fun _ _ _ ↦ none, causal_const _ _ (fun _ ↦ Nat.two_pow_pos b) _,
    (fun _ _ _ h ↦ by cases h), rfl⟩

private theorem ind01 {P : Prop} [Decidable P] :
    (0 : ℝ) ≤ (if P then 1 else 0) ∧ (if P then (1:ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

private theorem le_one {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (h : ∀ i, f i ≤ 1) :
    𝔼 i, f i ≤ 1 :=
  (expect_le_expect fun i _ ↦ h i).trans (by simp)

theorem lookups_bdd (n b k : ℕ) [NeZero n] :
    0 ∈ lowerBounds (namedLookups n b k) ∧ 1 ∈ upperBounds (namedLookups n b k) := by
  refine ⟨?_, ?_⟩ <;> rintro v ⟨p, -, -, rfl⟩
  · exact expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ ind01.1
  · exact le_one _ fun _ ↦ le_one _ fun _ ↦ le_one _ fun _ ↦ ind01.2

theorem coverages_bdd (n b k : ℕ) :
    0 ∈ lowerBounds (tallyCoverages n b k) ∧ 1 ∈ upperBounds (tallyCoverages n b k) := by
  refine ⟨?_, ?_⟩ <;> rintro v ⟨p, -, -, rfl⟩
  · exact expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ ind01.1
  · exact le_one _ fun _ ↦ le_one _ fun _ ↦ ind01.2

end GroupTracking.Switches
