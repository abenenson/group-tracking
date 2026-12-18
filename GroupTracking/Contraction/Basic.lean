module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Classical controllers under independent uniform group multiplication

The first table sees the initial uniform element. The next `n` tables each see
one fresh uniform multiplier. The final read sees the previous state and one
more fresh multiplier. All counts are in whole multipliers, so `T = n + 1`.
There is no restriction on time dependence or on choosing tables for a horizon.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G Y : Type} {W : ℕ}

/-- Row index is the current product, column index the output or memory symbol. -/
abbrev CondKernel (G Y : Type) := G → Y → ℝ

/-- A deterministic output kernel. -/
def pureKernel (f : G → Y) : CondKernel G Y := fun x y ↦ if f x = y then 1 else 0

/-- Every row is a probability law. -/
def IsChannel [Fintype Y] (P : CondKernel G Y) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

/-- Deterministic storage with a separate final read. -/
structure Tables (G Y : Type) (W : ℕ) where
  init : G → Fin W
  update : ℕ → Fin W → G → Fin W
  read : Fin W → G → Y

/-- Public mixtures use a single finite random choice independent of the row. -/
def Mixture (S : (G → Y) → Prop) (Q : CondKernel G Y) : Prop :=
  Q ∈ convexHull ℝ {P | ∃ f, S f ∧ P = pureKernel f}

/-- Entrywise decomposition with one contamination weight for all rows. -/
def Split [Fintype Y] (S : (G → Y) → Prop) (P : CondKernel G Y) (δ : ℝ) : Prop :=
  ∃ Q R, Mixture S Q ∧ IsChannel R ∧ ∀ t y, P t y = (1 - δ) * Q t y + δ * R t y

variable [Group G]

/-- Decoding depends only on the left coset `tJ`. -/
def Sketch (W : ℕ) (f : G → Y) : Prop :=
  ∃ J : Subgroup G, J.index ≤ W ∧ ∀ t, ∀ j ∈ J, f (t*j) = f t

/-- A finite packing of orbits `Kx`. Each generator may use a different subgroup. -/
inductive Packed (W : ℕ) : (G → ℝ) → Prop
  | zero : Packed W 0
  | add {f g} (hf : Packed W f) (hg : Packed W g) : Packed W (f + g)
  | invariant (K : Subgroup G) (hk : K.index ≤ W) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x)
      (hi : ∀ k ∈ K, ∀ x, f (k*x) = f x) : Packed W f

/-- A packing underneath each memory column. -/
def Fits (W : ℕ) (E c : CondKernel G (Fin W)) : Prop :=
  ∀ s, Packed W (fun x ↦ c x s) ∧ ∀ x, c x s ≤ E x s

/-- Left translation of a column. -/
def tr (g : G) (f : G → ℝ) (x : G) := f (g⁻¹*x)

variable [Fintype G]

/-- Root mean square for the uniform law. -/
def rms (f : G → ℝ) := Real.sqrt (𝔼 x, (f x)^2)

/-- Residual probability averaged over the boundary product. -/
def remMass (E c : CondKernel G (Fin W)) := ∑ s, 𝔼 x, (E x s - c x s)

/-- Sum of residual column norms for the particular packing carried along. -/
def potential (E c : CondKernel G (Fin W)) := ∑ s, rms (fun x ↦ E x s - c x s)

/-- A fresh multiplier `g` seen at product `x` had previous product `g⁻¹*x`. -/
def step (u : Fin W → G → Fin W) (E : CondKernel G (Fin W)) : CondKernel G (Fin W) :=
  fun x j ↦ 𝔼 g, ∑ s, if u s g = j then E (g⁻¹*x) s else 0

/-- Conditional state law after the first `n` updates. -/
def boundary (C : Tables G Y W) : ℕ → CondKernel G (Fin W)
  | 0 => pureKernel C.init
  | i + 1 => step (C.update i) (boundary C i)

/-- At final product `t` the previous product `x` is uniform, with multiplier `t*x⁻¹`. -/
def finish (E : CondKernel G (Fin W)) (r : Fin W → G → Y) : CondKernel G Y :=
  fun t y ↦ 𝔼 x, ∑ s, if r s (t*x⁻¹) = y then E x s else 0

/-- Conditional output law after `n+1` multiplications. -/
def terminal (C : Tables G Y W) (n : ℕ) := finish (boundary C n) C.read

/-- The convex hull covers public coins by mixing deterministic tables independently
of the product. -/
def Controlled (W n : ℕ) (P : CondKernel G Y) : Prop :=
  P ∈ convexHull ℝ {P | ∃ C : Tables G Y W, P = terminal C n}

/-- Explicit contraction factor `1 - 1/(128 (6W)² (W+1)²)`, with no optimality claim. -/
def rate (W : ℕ) : ℝ := 1 - 1 / (128 * (6 * (W : ℝ))^2 * ((W : ℝ) + 1)^2)

/-- Binary coordinates with their vector space structure. -/
abbrev Bits (d : ℕ) := Fin d → ZMod 2

/-- XOR written multiplicatively for the group interface. -/
abbrev Cube (d : ℕ) := Multiplicative (Bits d)

/-- A linear map with exactly `b` output bits followed by arbitrary decoding.
Zero padding is allowed. -/
def LinearSketch {d : ℕ} (b : ℕ) (f : Cube d → Y) : Prop :=
  ∃ L : Bits d →ₗ[ZMod 2] Bits b, ∃ r : Bits b → Y, ∀ x, f x = r (L x.toAdd)

/-- Simultaneous sign-test exponent. -/
def cubeExponent (b : ℕ) : ℝ := 2 / (3 * ((b : ℝ) + 1))

/-- Explicit cube bound `(8·2^b/3) exp(2β) (1-(1-exp(-β))/4)^n`, with no optimality claim. -/
def cubeCap (b n : ℕ) : ℝ :=
  (8*(2:ℝ)^b/3) * Real.exp (2*cubeExponent b) * (1 - (1 - Real.exp (-cubeExponent b))/4)^n

end GroupTracking.Contraction
