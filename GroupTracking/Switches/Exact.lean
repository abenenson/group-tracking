module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Experiment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safe exact tallies from a linear sketch

`linear_tally_bound` counts the words on which a safe decoder can answer.
On an answered coset the signs balance separately within each nonzero
coordinate type on the kernel. One representative of each such type is
therefore determined by the other coordinates.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction Finset
open scoped BigOperators Classical

variable {n b : ℕ}

private def signBit (x : ZMod 2) : ℝ := if x = 1 then -1 else 1

private def row (L : Bits n →ₗ[ZMod 2] Bits b) (i : Fin n) :
    LinearMap.ker L → ZMod 2 := fun k ↦ k.val i

private theorem bits_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private theorem sign_add (x y : ZMod 2) : signBit (x + y) = signBit x * signBit y := by
  have he : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bits_two x with rfl | rfl <;> rcases bits_two y with rfl | rfl <;>
    simp [signBit, he]

private theorem sign_tally (x : Bits n) :
    ∑ i, signBit (x i) = n - 2 * ((tally (.ofAdd x)).val : ℝ) := by
  have h (i : Fin n) :
      signBit (x i) = 1 - 2 * (if x i = 1 then (1 : ℝ) else 0) := by
    unfold signBit
    split <;> norm_num
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

private theorem cancel_sum {K : Type} [AddGroup K] [Fintype K] (f : K → ℝ)
    (a : K) (h : ∀ k, f (a + k) = -f k) : ∑ k, f k = 0 := by
  have he := Equiv.sum_comp (Equiv.addLeft a) f
  simp only [Equiv.coe_addLeft, h, sum_neg_distrib] at he
  linarith

variable (L : Bits n →ₗ[ZMod 2] Bits b)

private theorem orthogonal (i j : Fin n) :
    (∑ k, signBit (row L j k) * signBit (row L i k)) =
      if row L j = row L i then (Fintype.card (LinearMap.ker L) : ℝ) else 0 := by
  split
  next he =>
    have h (x : ZMod 2) : signBit x * signBit x = 1 := by
      unfold signBit
      split <;> norm_num
    simp [he, h]
  next he =>
    obtain ⟨a, ha⟩ := Function.ne_iff.mp he
    have h : signBit (row L j a) * signBit (row L i a) = -1 := by
      rcases bits_two (row L j a) with hx | hx <;>
        rcases bits_two (row L i a) with hy | hy <;> simp_all [signBit]
    refine cancel_sum _ a fun k ↦ ?_
    have hadd (l : Fin n) : row L l (a + k) = row L l a + row L l k := rfl
    rw [hadd, hadd, sign_add, sign_add, mul_mul_mul_comm, h, neg_one_mul]

private theorem balance (x : Bits n) (i : Fin n) (hi : row L i ≠ 0)
    (hx : ∀ k : LinearMap.ker L, tally (.ofAdd (x + k.val)) = tally (.ofAdd x)) :
    ∑ j, (if row L j = row L i then signBit (x j) else 0) = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hi
  have ha' : row L i a = 1 := (bits_two _).resolve_left ha
  have hzero : ∑ k, signBit (row L i k) = 0 := by
    refine cancel_sum _ a fun k ↦ ?_
    change signBit (row L i a + row L i k) = _
    rw [sign_add, ha']
    rw [show signBit 1 = -1 by simp [signBit], neg_one_mul]
  have he (k : LinearMap.ker L) :
      (∑ j, signBit (x j) * signBit (row L j k)) = ∑ j, signBit (x j) := by
    simp only [← sign_add]
    exact (sign_tally (x + k.val)).trans (by rw [hx, sign_tally])
  have hz : (∑ k, (∑ j, signBit (x j) * signBit (row L j k)) *
      signBit (row L i k)) = 0 := by
    simp_rw [he, ← mul_sum, hzero, mul_zero]
  simp only [sum_mul, mul_assoc] at hz
  rw [sum_comm] at hz
  simp only [← mul_sum, orthogonal, mul_ite, mul_zero] at hz
  apply (mul_eq_zero.mp (show (∑ j, if row L j = row L i then signBit (x j) else 0) *
      (Fintype.card (LinearMap.ker L) : ℝ) = 0 from ?_)).resolve_right (by positivity)
  simpa only [sum_mul, ite_mul, zero_mul] using hz

-- The sketch and the bits at representative coordinates determine the input.
private theorem representatives :
    ∃ S : Finset (Fin n), (∀ i ∈ S, row L i ≠ 0) ∧
      Set.InjOn (row L) S ∧ n ≤ b + S.card := by
  let V := (univ.image (row L)).erase 0
  have hsur : Set.SurjOn (row L) {i | row L i ≠ 0} V := by
    intro v hv
    obtain ⟨hne, hmem⟩ := mem_erase.mp hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    exact ⟨i, hne, rfl⟩
  obtain ⟨S, hn, hi, him⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsur
  refine ⟨S, fun _ h ↦ hn h, hi, ?_⟩
  let code (x : Bits n) : Bits b × (S → ZMod 2) := (L x, fun i ↦ x i.val)
  have hinj : Function.Injective code := by
    intro x y he
    have hl : L x = L y := congrArg Prod.fst he
    let k : LinearMap.ker L := ⟨x - y, by rw [LinearMap.mem_ker, map_sub, hl, sub_self]⟩
    apply sub_eq_zero.mp
    funext i
    change row L i k = 0
    by_cases hz : row L i = 0
    · rw [hz]; rfl
    have hv : row L i ∈ S.image (row L) := by
      rw [him]
      exact mem_erase.mpr ⟨hz, mem_image_of_mem _ (mem_univ i)⟩
    obtain ⟨j, hj, heq⟩ := mem_image.mp hv
    rw [← heq]
    change x j - y j = 0
    exact sub_eq_zero.mpr (congrFun (congrArg Prod.snd he) ⟨j, hj⟩)
  have hc := Fintype.card_le_of_injective code hinj
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  simpa [Bits, Fintype.card_prod, ZMod.card, pow_add] using hc

private theorem forced {S : Finset (Fin n)} (hi : Set.InjOn (row L) S)
    (i : Fin n) (hiS : i ∈ S) (x : Bits n)
    (h : ∑ j, (if row L j = row L i then signBit (x j) else 0) = 0) :
    signBit (x i) = -∑ j ∈ Sᶜ, if row L j = row L i then signBit (x j) else 0 := by
  rw [← sum_add_sum_compl S] at h
  rw [sum_eq_single_of_mem i hiS (fun j hj hne ↦ ite_eq_right
    (fun he ↦ hne (hi hj hiS he))), ite_eq_left rfl] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem sign_injective : Function.Injective signBit := by
  intro x y h
  rcases bits_two x with rfl | rfl <;> rcases bits_two y with rfl | rfl <;>
    norm_num [signBit] at *

/-- A safe `b`-bit linear sketch of a uniform `n`-bit word never reports the
tally below half the dimension. At and above half it can report on at most
a fraction `1 / 2^(n-b)` of all words. -/
theorem linear_tally_bound (hb : b ≤ n) {f : Cube n → Unit → Option (Fin (n+1))}
    (hf : LinearSketch b f) (hs : Safety.Safe (fun t _ ↦ tally t) f) :
    (𝔼 t, if (f t ()).isSome then (1:ℝ) else 0) ≤
      if 2*b < n then (0:ℝ) else 1/(2:ℝ)^(n-b) := by
  obtain ⟨M, r, hr⟩ := hf
  obtain ⟨S, hn, hi, hd⟩ := representatives M
  have hcard := card_compl_add_card S
  rw [Fintype.card_fin] at hcard
  let A := univ.filter fun t ↦ (f t ()).isSome
  have hforce (t : Cube n) (ht : t ∈ A) (i : Fin n) (his : i ∈ S) :
      signBit (t.toAdd i) =
        -∑ j ∈ Sᶜ, if row M j = row M i then signBit (t.toAdd j) else 0 := by
    apply forced M hi i his
    apply balance M _ i (hn i his)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (mem_filter.mp ht).2
    intro k
    refine (hs _ () a ?_).trans (hs t () a ha).symm
    rw [hr] at ha ⊢
    change r (M (t.toAdd + k.val)) () = some a
    rw [map_add, LinearMap.mem_ker.mp k.property, add_zero]
    exact ha
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  change (A.card : ℝ) / _ ≤ _
  split
  next hlt =>
    suffices h : A = ∅ by simp [h]
    by_contra h
    obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.mpr h
    have him : S.image (row M) ⊆ Sᶜ.image (row M) := by
      intro v hv
      obtain ⟨i, his, rfl⟩ := mem_image.mp hv
      by_contra hmiss
      have hz := hforce t ht i his
      rw [sum_eq_zero (fun j hj ↦ ite_eq_right
        (fun he ↦ hmiss (mem_image.mpr ⟨j, hj, he⟩))), neg_zero] at hz
      unfold signBit at hz
      split at hz <;> norm_num at hz
    have hle := (card_le_card him).trans card_image_le
    rw [card_image_iff.mpr hi] at hle
    omega
  next =>
    let project : A → (↥(Sᶜ) → ZMod 2) := fun t j ↦ t.val.toAdd j.val
    have hinj : Function.Injective project := by
      intro t u he
      have hout (j : Fin n) (hj : j ∈ Sᶜ) : t.val.toAdd j = u.val.toAdd j :=
        congrFun he ⟨j, hj⟩
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      funext i
      by_cases his : i ∈ S
      · apply sign_injective
        rw [hforce _ t.property i his, hforce _ u.property i his]
        exact congrArg Neg.neg (sum_congr rfl fun j hj ↦ by rw [hout j hj])
      · exact hout i (mem_compl.mpr his)
    have hc := Fintype.card_le_of_injective project hinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, ZMod.card] at hc
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simp only [Cube, Fintype.card_multiplicative, Bits, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ (n - b)) hc).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))

end GroupTracking.Switches
