module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Experiment
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# A paired sketch attaining safe tally coverage

`linear_tally_attained` pairs the first two blocks of `n - b` bits, records
each pair's XOR and copies every unpaired bit. The decoder answers when
all pairs are opposite. Below the threshold it always abstains.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction Finset
open scoped BigOperators Classical

variable {n b : ℕ}

variable {d c : ℕ}

private def blocks (d c : ℕ) :
    Bits d × Bits d × Bits c ≃ Cube (d + (d + c)) :=
  ((Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv d c)).trans
    (Fin.appendEquiv d (d + c))).trans Multiplicative.ofAdd

private def decode (d c : ℕ) (y : Bits (d+c)) (_ : Unit) : Option (Fin (d+(d+c)+1)) :=
  if (fun i : Fin d ↦ y (Fin.castAdd c i)) = 1 then
    some (tally (.ofAdd (Fin.append (0 : Bits d) y)))
  else none

private def pairMap (d c : ℕ) : Bits (d+(d+c)) →ₗ[ZMod 2] Bits (d+c) where
  toFun t := Fin.append
    (fun i : Fin d ↦ t (Fin.natAdd d (Fin.castAdd c i)) + t (Fin.castAdd (d+c) i))
    (fun i : Fin c ↦ t (Fin.natAdd d (Fin.natAdd d i)))
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp [add_add_add_comm]
  map_smul' a x := by
    funext i
    cases i using Fin.addCases <;> simp [mul_add]

private theorem pairMap_blocks (x y : Bits d) (z : Bits c) :
    pairMap d c (blocks d c (x,y,z)).toAdd = Fin.append (y + x) z := by
  funext i
  cases i using Fin.addCases <;> simp [blocks, pairMap]

private def weight (x : Bits n) : ℕ := ∑ i, if x i = 1 then 1 else 0

private theorem weight_append (x : Bits d) (y : Bits c) :
    weight (Fin.append x y) = weight x + weight y := by
  unfold weight
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem opposite_weight (x y : Bits d) (h : y + x = 1) :
    weight x + weight y = d := by
  unfold weight
  rw [← sum_add_distrib]
  have hbit : ∀ a b : ZMod 2, b + a = 1 →
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) = (1 : ℕ) := by decide
  simp only [hbit _ _ (congrFun h _), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private theorem decode_blocks (x y : Bits d) (z : Bits c) :
    decode d c (pairMap d c (blocks d c (x,y,z)).toAdd) () =
      if y = 1 - x then some (tally (blocks d c (x,y,z))) else none := by
  rw [pairMap_blocks]
  simp only [decode, Fin.append_left, eq_sub_iff_add_eq]
  split
  next h =>
    congr 1
    apply Fin.ext
    have hw (t : Bits (d+(d+c))) : (tally (.ofAdd t)).val = weight t := by
      simp [tally, weight, sum_boole]
    change (tally (.ofAdd (Fin.append (0 : Bits d) (Fin.append (y + x) z)))).val =
      (tally (.ofAdd (Fin.append x (Fin.append y z)))).val
    simp only [hw, weight_append, ← add_assoc, opposite_weight x y h]
    rw [opposite_weight 0 (y+x) (by rw [add_zero]; exact h)]
  next => rfl

private theorem paired (d c : ℕ) :
    ∃ f : Cube (d+(d+c)) → Unit → Option (Fin (d+(d+c)+1)), LinearSketch (d+c) f ∧
      Safety.Safe (fun t _ ↦ tally t) f ∧
      1 / (2 : ℝ) ^ d = 𝔼 t, if (f t ()).isSome then (1:ℝ) else 0 := by
  let f (t : Cube (d+(d+c))) := decode d c (pairMap d c t.toAdd)
  refine ⟨f, ⟨pairMap d c, decode d c, fun _ ↦ rfl⟩, ?_, ?_⟩
  · intro t u a ha
    obtain ⟨⟨x, y, z⟩, rfl⟩ := (blocks d c).surjective t
    cases u
    unfold f at ha
    rw [decode_blocks] at ha
    split at ha
    · exact Option.some.inj ha
    · contradiction
  · have he (x y : Bits d) (z : Bits c) :
        (if (f (blocks d c (x,y,z)) ()).isSome then (1 : ℝ) else 0) =
          if y = 1 - x then 1 else 0 := by
      unfold f
      rw [decode_blocks]
      split <;> rfl
    rw [Fintype.expect_eq_sum_div_card, ← Equiv.sum_comp (blocks d c)]
    simp only [Fintype.sum_prod_type, he]
    have hc (x : Bits d) :
        (∑ y, ∑ _z : Bits c, if y = 1 - x then (1 : ℝ) else 0) = (2 : ℝ)^c := by
      rw [sum_comm]
      simp [Bits, ZMod.card]
    simp only [hc, sum_const, card_univ, nsmul_eq_mul, Cube, Fintype.card_multiplicative,
      Bits, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add]
    field_simp

/-- A safe linear sketch attains the exact coverage threshold, including
the empty word and the boundary where every bit belongs to a pair. -/
theorem linear_tally_attained (hb : b ≤ n) :
    ∃ f : Cube n → Unit → Option (Fin (n+1)), LinearSketch b f ∧
      Safety.Safe (fun t _ ↦ tally t) f ∧
      (if 2*b < n then (0:ℝ) else 1/(2:ℝ)^(n-b)) =
        𝔼 t, if (f t ()).isSome then (1:ℝ) else 0 := by
  by_cases h : 2*b < n
  · refine ⟨fun _ _ ↦ none, ⟨0, fun _ _ ↦ none, fun _ ↦ rfl⟩, ?_, ?_⟩
    · intro t u a ha
      cases ha
    · simp [h]
  · obtain ⟨d, c, rfl, rfl⟩ :
        ∃ d c : ℕ, n = d+(d+c) ∧ b = d+c := ⟨n-b, 2*b-n, by omega, by omega⟩
    rw [ite_eq_right h, Nat.add_sub_cancel]
    exact paired d c

end GroupTracking.Switches
