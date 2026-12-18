module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Law
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Finite observation streams and causal width
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction.Stream
open Finset

variable {X Y R : Type}

/-- One finite input alphabet with its marginal. -/
structure Atom where
  X : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  law : Law X

attribute [instance] Atom.fin Atom.ne

/-- Combine two independent observations. -/
def Atom.prod (A B : Atom) : Atom := ⟨A.X × B.X, A.law.prod B.law⟩

/-- One uniform observation. -/
def Atom.uniform (X : Type) [Fintype X] [Nonempty X] : Atom := ⟨X, Law.uniform X⟩

/-- Nonempty suffix, including the last input at which the report is made. -/
inductive Tape where
  | last (C : Atom)
  | more (B : Atom) (T : Tape)

/-- Joint product law for the suffix. -/
def Tape.obs : Tape → Atom
  | .last C => C
  | .more B T => B.prod T.obs

/-- Suffix input, with products associated to the right. -/
abbrev Tape.Input (T : Tape) := T.obs.X

/-- Product law of the full stream. -/
def streamLaw (A : Atom) (T : Tape) := A.law.prod T.obs.law

/-- Remaining widths after consuming one cut. -/
def shift (w : ℕ → ℕ) (i : ℕ) := w (i+1)

/-- One encoder reads the entire prefix, and its decoder the entire suffix. -/
def OneCut {X Y : Type} (S : ℕ) (p : X → Y → R) : Prop :=
  ∃ (e : X → Fin S) (d : Fin S → Y → R), ∀ x y, p x y = d (e x) y

/-- The next encoder receives just the previous message and one new observation.
The last decoder receives just the final message and last input. -/
def Causal : (T : Tape) → (ℕ → ℕ) → {X R : Type} → (X → T.Input → R) → Prop
  | .last _, w, _, _, p => OneCut (w 0) p
  | .more B T, w, X, R, p =>
    ∃ (e : X → Fin (w 0)) (q : Fin (w 0) × B.X → T.Input → R),
      Causal T (shift w) q ∧ ∀ x b y, p x (b,y) = q (e x,b) y

/-- At each proper cut one code handles all prefixes of that length.
The tables at consecutive cuts need not update one another. -/
def AtCuts : (T : Tape) → (ℕ → ℕ) → {X R : Type} → (X → T.Input → R) → Prop
  | .last _, w, _, _, p => OneCut (w 0) p
  | .more B T, w, X, _, p => OneCut (w 0) p ∧
      AtCuts T (shift w) (fun (xb : X × B.X) y ↦ p xb.1 (xb.2,y))

theorem Causal.precomp {T : Tape} {w : ℕ → ℕ} {p : X → T.Input → R}
    (hp : Causal T w p) (f : Y → X) : Causal T w (fun y ↦ p (f y)) := by
  cases T with
  | last C =>
    rw [Causal] at hp ⊢
    obtain ⟨e, d, hd⟩ := hp
    exact ⟨e ∘ f, d, fun y ↦ hd (f y)⟩
  | more B T =>
    rw [Causal] at hp ⊢
    obtain ⟨e, q, hq, he⟩ := hp
    exact ⟨e ∘ f, q, hq, fun y ↦ he (f y)⟩

/-- Every causal rule realizes a local code at every cut, pointwise on the
whole input space, including inputs of probability zero. -/
theorem causal_all_cuts {T : Tape} {w : ℕ → ℕ} {p : X → T.Input → R}
    (hp : Causal T w p) : AtCuts T w p := by
  induction T generalizing X w with
  | last C => simpa [Causal, AtCuts] using hp
  | more B T ih =>
    rw [Causal] at hp
    obtain ⟨e, q, hq, he⟩ := hp
    rw [AtCuts]
    refine ⟨⟨e, fun i tail ↦ q (i,tail.1) tail.2, ?_⟩, ih ?_⟩
    · rintro x ⟨b, y⟩
      exact he x b y
    · simp_rw [he]
      exact hq.precomp (fun xb : X × B.X ↦ (e xb.1, xb.2))

variable [Fintype X] [Fintype Y]

/-- Move the next observation to the prefix without changing any weights. -/
def reassoc {U : Type} [Fintype U] (μ : Law (X × Y × U)) : Law ((X × Y) × U) where
  w p := μ.w (p.1.1,p.1.2,p.2)
  nonneg _ := μ.nonneg _
  total := by simpa only [Fintype.sum_prod_type] using μ.total

end GroupTracking.Contraction.Stream
