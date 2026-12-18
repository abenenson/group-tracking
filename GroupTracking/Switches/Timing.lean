module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Experiment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Data.Fintype.BigOperators

/-!
# From individual operations to whole masks

A causal rule can be run one sweep at a time by composing its bit updates.
The query decoder operates on the resulting state. The corresponding terminal
channel therefore uses the last whole mask to compute that state.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction.Stream GroupTracking.Contraction Finset
open scoped BigOperators

variable {n b k W : ℕ} {X A Q : Type}

/-- Run the bit updates for a block internally, keeping the state before its first bit. -/
private theorem bundle (T : Tape) (hw : ℕ)
    (p : X → (prefixBits n T).Input → A)
    (hp : Causal (prefixBits n T) (fun _ ↦ hw) p) :
    ∃ (e : X → Fin hw) (q : Fin hw × Bits n → T.Input → A),
      Causal T (fun _ ↦ hw) q ∧
      ∀ x z y, p x ((readBlock T n).symm (z,y)) = q (e x,z) y := by
  induction n generalizing X with
  | zero =>
    cases T with
    | last C =>
      obtain ⟨e, d, hd⟩ := hp
      exact ⟨e, fun z ↦ d z.1, ⟨Prod.fst, d, fun _ _ ↦ rfl⟩, fun x _ y ↦ hd x y⟩
    | more B T =>
      obtain ⟨e, q, hq, he⟩ := hp
      exact ⟨e, fun z y ↦ q (z.1,y.1) y.2, ⟨Prod.fst, q, hq, fun _ _ _ ↦ rfl⟩,
        fun x _ y ↦ he x y.1 y.2⟩
  | succ n ih =>
    obtain ⟨e, q, hq, he⟩ := hp
    obtain ⟨f, r, hr, hf⟩ := ih q hq
    let g (z : Fin hw × Bits (n + 1)) := (f (z.1,z.2 0), Fin.tail z.2)
    refine ⟨e, fun z ↦ r (g z), hr.precomp g, ?_⟩
    intro x z y
    exact (he x (z 0) ((readBlock T n).symm (Fin.tail z,y))).trans
      (hf (e x,z 0) (Fin.tail z) y)

/-- Fold whole masks in chronological order, with time-dependent tables. -/
private def run (t : ℕ) (u : ℕ → Fin W → Cube n → Fin W) (s : Fin W)
    (m : Fin t → Cube n) : Fin W :=
  match t with
  | 0 => s
  | t + 1 => run t (fun i ↦ u (i+1)) (u 0 s (m 0)) (Fin.tail m)

private theorem extract [Fintype Q] [Nonempty Q] (t : ℕ)
    (p : X → (prependSweeps n t (.last (Atom.uniform Q))).Input → A)
    (hp : Causal (prependSweeps n t (.last (Atom.uniform Q))) (fun _ ↦ W) p) :
    ∃ (e : X → Fin W) (u : ℕ → Fin W → Cube n → Fin W) (d : Fin W → Q → A),
      ∀ x m q, p x ((readSweeps n (.last (Atom.uniform Q)) t).symm (m,q)) =
        d (run t u (e x) m) q := by
  induction t generalizing X with
  | zero =>
    obtain ⟨e, d, hd⟩ := hp
    exact ⟨e, fun _ s _ ↦ s, d, fun x _ q ↦ hd x q⟩
  | succ t ih =>
    obtain ⟨e, r, hr, he⟩ := bundle (prependSweeps n t (.last (Atom.uniform Q))) W p hp
    obtain ⟨f, u, d, hf⟩ := ih r hr
    let v : ℕ → Fin W → Cube n → Fin W
      | 0 => fun s g ↦ f (s,g.toAdd)
      | i + 1 => u i
    refine ⟨e, v, d, ?_⟩
    intro x m q
    exact (he x (m 0).toAdd
      ((readSweeps n (.last (Atom.uniform Q)) t).symm (Fin.tail m,q))).trans
      (hf (e x,(m 0).toAdd) (Fin.tail m) q)

private theorem run_snoc (t : ℕ) (u : ℕ → Fin W → Cube n → Fin W) (s : Fin W)
    (m : Fin t → Cube n) (g : Cube n) :
    run (t+1) u s (Fin.snoc m g) = u t (run t u s m) g := by
  induction t generalizing u s with
  | zero => simp [run, Fin.snoc_zero]
  | succ t ih =>
    rw [← Fin.cons_self_tail m, ← Fin.cons_snoc_eq_snoc_cons, run, Fin.cons_zero, Fin.tail_cons, ih]
    simp only [run, Fin.cons_zero, Fin.tail_cons]

private theorem expect_snoc (t : ℕ) (f : (Fin (t+1) → Cube n) → ℝ) :
    (𝔼 m, f m) = 𝔼 g, 𝔼 m : Fin t → Cube n, f (Fin.snoc m g) := by
  rw [← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (Fin.snocEquiv (fun _ ↦ Cube n)).symm _ _
    (fun m ↦ congrArg f ((Fin.snocEquiv (fun _ ↦ Cube n)).apply_symm_apply m).symm)

private theorem route {M : Type} [Fintype M] (f : M → Fin W) (u : Fin W → Fin W)
    (j : Fin W) :
    (∑ s, if u s = j then (𝔼 m, if f m = s then (1 : ℝ) else 0) else 0) =
      𝔼 m, if u (f m) = j then 1 else 0 := by
  calc
    _ = ∑ s, 𝔼 m, if f m = s then (if u s = j then (1 : ℝ) else 0) else 0 := by
      refine sum_congr rfl fun s _ ↦ ?_
      by_cases h : u s = j <;> simp [h]
    _ = _ := by rw [← expect_sum_comm]; simp

private theorem boundary_run (C : Tables (Cube n) A W) (t : ℕ)
    (z : Cube n) (j : Fin W) :
    boundary C t z j = 𝔼 m : Fin t → Cube n,
      if run t C.update (C.init ((∏ i, m i)⁻¹ * z)) m = j then (1 : ℝ) else 0 := by
  induction t generalizing z j with
  | zero => simp [boundary, pureKernel, run]
  | succ t ih =>
    rw [boundary, step, expect_snoc]
    refine expect_congr rfl fun g _ ↦ ?_
    simp_rw [ih, run_snoc, Fin.prod_snoc, mul_inv_rev, mul_assoc]
    simp_rw [mul_left_comm g⁻¹]
    exact route (fun m : Fin t → Cube n ↦ run t C.update (C.init ((∏ i, m i)⁻¹ * (g⁻¹ * z))) m)
      (fun s ↦ C.update t s g) j

private theorem finish_step (E : CondKernel (Cube n) (Fin W))
    (r : Fin W → Cube n → Fin W) : finish E r = step r E := by
  funext z j
  refine Fintype.expect_equiv ((Equiv.inv (Cube n)).trans (Equiv.mulLeft z)) _ _ fun x ↦ ?_
  refine sum_congr rfl fun s _ ↦ ?_
  change _ = if r s (z * x⁻¹) = j then E ((z * x⁻¹)⁻¹ * z) s else 0
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  by_cases h : r s (z * x⁻¹) = j <;> simp [h]

private theorem state_terminal (e : Cube n → Fin (2 ^ b))
    (u : ℕ → Fin (2 ^ b) → Cube n → Fin (2 ^ b)) (a : Fin (2 ^ b) → Fin (2 ^ b))
    (s : Cube n → Masks n k → Fin (2 ^ b))
    (hs : ∀ x m, s x m = a (run (k+1) u (e x) m)) :
    ∃ C : Tables (Cube n) (Fin (2 ^ b)) (2 ^ b), stateKernel s = terminal C k := by
  let C : Tables (Cube n) (Fin (2 ^ b)) (2 ^ b) := ⟨e, u, fun i g ↦ a (u k i g)⟩
  refine ⟨C, ?_⟩
  funext z j
  rw [terminal, finish_step, step, stateKernel, expect_snoc]
  refine expect_congr rfl fun g _ ↦ ?_
  simp_rw [boundary_run, hs, run_snoc, Fin.prod_snoc, mul_inv_rev, mul_assoc,
    mul_left_comm g⁻¹]
  exact (route (fun m : Fin k → Cube n ↦ run k u (e ((∏ i, m i)⁻¹ * (g⁻¹ * z))) m)
    (fun i ↦ a (u k i g)) j).symm

private theorem extract_onTape [Fintype Q] [Nonempty Q]
    (p : Cube n → Masks n k → Q → A)
    (hp : Causal (sweeps n k Q) (fun _ ↦ 2 ^ b) (onTape p)) :
    ∃ (e : Cube n → Fin (2^b)) (u : ℕ → Fin (2^b) → Cube n → Fin (2^b))
      (d : Fin (2^b) → Q → A), ∀ x m q, p x m q = d (run (k+1) u (e x) m) q := by
  obtain ⟨e, u, d, h⟩ := extract (n := n) (Q := Q) (k+1) (onTape p) hp
  refine ⟨e, u, d, fun x m q ↦ ?_⟩
  have he : onTape p x (timeline n k Q (m,q)) = p x m q := by simp [onTape]
  exact he.symm.trans (h x m q)

/-- A causal state at width `2 ^ b` has exactly the terminal law of whole-mask
tables. There are `k + 1` masks, the last one consumed by the free read. -/
theorem causal_state_terminal (s : Cube n → Masks n k → Fin (2 ^ b))
    (hs : Causal (sweeps n k Unit) (fun _ ↦ 2 ^ b) (onTape fun x m _ ↦ s x m)) :
    ∃ C : Tables (Cube n) (Fin (2 ^ b)) (2 ^ b), stateKernel s = terminal C k := by
  obtain ⟨e, u, d, h⟩ := extract_onTape _ hs
  exact state_terminal e u (fun i ↦ d i ()) s (fun x m ↦ h x m ())

/-- Factor any causal response through a finite state before the query.
Arbitrary real-valued responses are allowed. Only the state is a channel output. -/
theorem sweeps_to_controlled [Fintype Q] [Nonempty Q]
    {p : Cube n → Masks n k → Q → A}
    (hp : Causal (sweeps n k Q) (fun _ ↦ 2 ^ b) (onTape p)) :
    ∃ (s : Cube n → Masks n k → Fin (2 ^ b)) (d : Fin (2 ^ b) → Q → A),
      Controlled (2 ^ b) k (stateKernel s) ∧ ∀ x m q, p x m q = d (s x m) q := by
  obtain ⟨e, u, d, h⟩ := extract_onTape p hp
  let s (x : Cube n) (m : Masks n k) := run (k+1) u (e x) m
  obtain ⟨C, hc⟩ := state_terminal e u id s (fun _ _ ↦ rfl)
  exact ⟨s, d, subset_convexHull ℝ _ ⟨C, hc⟩, h⟩

private theorem linear_block (T : Tape) (p : Bits b → T.Input → A)
    (hp : Causal T (fun _ ↦ 2^b) p) (L : Bits n → Bits b)
    (hL : ∀ x y, L (x+y) = L x + L y) :
    Causal (prefixBits n T) (fun _ ↦ 2^b) (fun s y ↦
      p (s + L ((readBlock T n) y).1) ((readBlock T n) y).2) := by
  let e : Bits b ≃ Fin (2^b) := Fintype.equivFinOfCardEq (by simp [Bits, ZMod.card])
  induction n with
  | zero =>
    have h (y : T.Input) : readBlock T 0 y = (0,y) := by
      apply Prod.ext (Subsingleton.elim _ _)
      have hh := congrArg Prod.snd (Equiv.uniqueProd_symm_apply (β := Bits 0) y)
      exact hh
    have hc := hp.precomp (fun s ↦ s + L 0)
    refine (congrArg (Causal T (fun _ ↦ 2^b) (X := Bits b) (R := A)) ?_).mp hc
    funext s y
    rw [h]
  | succ n ih =>
    have hadd (x y : ZMod 2) (v w : Bits n) :
        (Fin.cons x v : Bits (n+1)) + Fin.cons y w = Fin.cons (x+y) (v+w) :=
      Matrix.cons_add_cons x v y w
    let M (z : Bits n) := L (Fin.cons 0 z)
    have hM (x y : Bits n) : M (x+y) = M x + M y := by
      simp only [M, ← hL, hadd, zero_add]
    let g (z : Fin (2^b) × ZMod 2) := e.symm z.1 + L (Fin.cons z.2 (0 : Bits n))
    refine ⟨e, _, (ih M hM).precomp g, ?_⟩
    intro s a y
    change ZMod 2 at a
    change p (s + L (Fin.cons a ((readBlock T n) y).1)) ((readBlock T n) y).2 =
      p (g (e s,a) + M ((readBlock T n) y).1) ((readBlock T n) y).2
    simp only [g, M, Equiv.symm_apply_apply, add_assoc, ← hL]
    rw [hadd, add_zero, zero_add]

private theorem linear_sweeps [Fintype Q] [Nonempty Q] (t : ℕ)
    (L : Bits n →ₗ[ZMod 2] Bits b) (d : Bits b → Q → A) :
    Causal (prependSweeps n t (.last (Atom.uniform Q))) (fun _ ↦ 2^b)
      (fun s y ↦
        let z := readSweeps n (.last (Atom.uniform Q)) t y
        d (s + L (∏ i, z.1 i).toAdd) z.2) := by
  induction t with
  | zero =>
    let e : Bits b ≃ Fin (2^b) := Fintype.equivFinOfCardEq (by simp [Bits, ZMod.card])
    refine ⟨e, fun i ↦ d (e.symm i), ?_⟩
    intro s q
    simp [readSweeps]
    exact congrArg (d s) (congrArg Prod.snd (Equiv.uniqueProd_symm_apply (β := Fin 0 → Cube n) q))
  | succ t ih =>
    have h := linear_block _ _ ih L (map_add L)
    refine (congrArg (Causal (prefixBits n (prependSweeps n t (.last (Atom.uniform Q))))
      (fun _ ↦ 2^b) (X := Bits b) (R := A)) ?_).mp h
    funext s y
    let z := readBlock (prependSweeps n t (.last (Atom.uniform Q))) n y
    let a := readSweeps n (.last (Atom.uniform Q)) t z.2
    change d (s + L z.1 + L (∏ i, a.1 i).toAdd) a.2 =
      d (s + L (∏ i, (Fin.cons (Multiplicative.ofAdd z.1) a.1 : Fin (t+1) → Cube n) i).toAdd) a.2
    simp [Fin.prod_univ_succ, add_assoc]

/-- Any linear sketch with `b` output bits can be updated after each individual
flip using `2^b` states. The decoder sees the query only after all flips. -/
theorem linear_to_sweeps [Fintype Q] [Nonempty Q] {f : Cube n → Q → A}
    (hf : LinearSketch b f) :
    Causal (sweeps n k Q) (fun _ ↦ 2 ^ b) (onTape fun x m q ↦ f (final x m) q) := by
  obtain ⟨L, d, hd⟩ := hf
  have h := (linear_sweeps (k+1) L d).precomp (fun x : Cube n ↦ L x.toAdd)
  refine (congrArg (Causal (sweeps n k Q) (fun _ ↦ 2^b) (X := Cube n) (R := A)) ?_).mp h
  funext x y
  let z := (timeline n k Q).symm y
  change d (L x.toAdd + L (∏ i, z.1 i).toAdd) z.2 = f (final x z.1) z.2
  simp [hd, final, add_comm]

end GroupTracking.Switches
