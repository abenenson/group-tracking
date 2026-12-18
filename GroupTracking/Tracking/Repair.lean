module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Tracking.Entropy
import GroupTracking.Contraction.Diameter
import Mathlib.Tactic.Linarith

/-!
# Repair at a low-information-loss update

`boundary_repair` replaces each weighted posterior by a subgroup average.
A different subgroup may be used for each symbol. The average total mass
remains one, although individual row masses may change.
-/

@[expose] public noncomputable section
namespace GroupTracking.Tracking
open GroupTracking.Contraction Finset
open scoped BigOperators Classical

variable {G : Type} [Fintype G] {W : ℕ}

-- A strict tail gives the extra unit in the denominator, including when all
-- errors are zero. At equality a threshold test with a weak tail would fail.
private theorem dense_fiber [Nonempty G] (v : G → Fin W) (e : G → ℝ) :
    ∃ j : Fin W, ∃ A : Finset G, Fintype.card G < (W+1)*A.card ∧
      ∀ g ∈ A, v g = j ∧ e g ≤ Real.sqrt (((W : ℝ)+1) * 𝔼 g, e g ^ 2) := by
  let c := 𝔼 g, e g ^ 2
  let t := ((W : ℝ)+1) * c
  let bad := univ.filter fun g ↦ t < e g ^ 2
  let good := univ.filter fun g ↦ ¬ t < e g ^ 2
  have small : (W+1) * bad.card < Fintype.card G := by
    rcases bad.eq_empty_or_nonempty with h | h
    · simpa [h] using Fintype.card_pos (α := G)
    have hlt : bad.card * t < (Fintype.card G : ℝ) * c := calc
      _ = ∑ _g ∈ bad, t := by simp
      _ < ∑ g ∈ bad, e g ^ 2 := sum_lt_sum_of_nonempty h fun g hg ↦ (mem_filter.mp hg).2
      _ ≤ ∑ g, e g ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = _ := (Fintype.card_mul_expect _).symm
    have hc : 0 ≤ c := expect_nonneg fun _ _ ↦ sq_nonneg _
    have h' : ((W : ℝ)+1) * bad.card < Fintype.card G := by
      apply lt_of_mul_lt_mul_right _ hc
      rw [mul_comm _ (bad.card : ℝ), mul_assoc]
      exact hlt
    exact_mod_cast h'
  have large : ∃ j, Fintype.card G < (W+1) * (good.filter fun g ↦ v g = j).card := by
    by_contra! hn
    have ht : (W+1) * good.card ≤ W * Fintype.card G := calc
      _ = ∑ j, (W+1) * (good.filter fun g ↦ v g = j).card := by
        rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
        simp
      _ ≤ ∑ _j : Fin W, Fintype.card G := sum_le_sum fun j _ ↦ hn j
      _ = _ := by simp
    have eq : bad.card + good.card = Fintype.card G :=
      (card_filter_add_card_filter_not _).trans card_univ
    linarith [congrArg ((W+1) * ·) eq]
  obtain ⟨j, hj⟩ := large
  refine ⟨j, _, hj, fun g hg ↦ ⟨(mem_filter.mp hg).2, Real.le_sqrt_of_sq_le ?_⟩⟩
  exact le_of_not_gt (mem_filter.mp (mem_filter.mp hg).1).2

variable [Group G]

private theorem small_subgroup {B : Finset G} (hB : Fintype.card G < (W+1)*B.card)
    (l : G → ℝ) (h0 : l 1 = 0) (hi : ∀ g, l g⁻¹ = l g)
    (hm : ∀ g h, l (g*h) ≤ l g + l h) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ g ∈ B, l g ≤ r) :
    ∃ K : Subgroup G, K.index ≤ W ∧ ∀ k ∈ K, l k ≤ 6 * (W:ℝ) * r := by
  -- At radius zero the elements of zero displacement already form a subgroup.
  rcases hr.eq_or_lt with e | pos
  · subst r
    let K : Subgroup G := {
      carrier := {x | l x ≤ 0}
      one_mem' := h0.le
      mul_mem' := fun {a b} ha hb ↦ (hm a b).trans (add_nonpos ha hb)
      inv_mem' := fun {a} ha ↦ (hi a).le.trans ha }
    refine ⟨K, ?_, fun k hk ↦ by rw [mul_zero]; exact hk⟩
    have hc : B.card ≤ Fintype.card K := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective (fun b : B ↦ (⟨b, hb b b.property⟩ : K))
        (fun _ _ h ↦ Subtype.ext (congrArg (fun x : K ↦ (x : G)) h))
    have eq := K.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at eq
    by_contra! bad
    exact hB.not_ge ((Nat.mul_le_mul bad hc).trans_eq eq)
  obtain ⟨K, hK, _, h⟩ := diameter hB l h0 hi hm pos hb
  exact ⟨K, hK, h⟩

omit [Group G] in
private theorem tv_symm (p q : G → ℝ) : columnTV p q = columnTV q p := by
  simp only [columnTV, abs_sub_comm (p _) (q _)]

omit [Group G] in
private theorem tv_triangle (p q z : G → ℝ) : columnTV p z ≤ columnTV p q + columnTV q z := by
  rw [columnTV, columnTV, columnTV, ← add_div, ← expect_add_distrib]
  exact div_le_div_of_nonneg_right
    (expect_le_expect fun x _ ↦ abs_sub_le (p x) (q x) (z x)) (by norm_num)

private theorem tv_shift (p : G → ℝ) (g h : G) :
    columnTV (tr g p) (tr h p) = columnTV (tr (h⁻¹*g) p) p := by
  rw [columnTV, columnTV, ← expect_shift h (fun x ↦ |tr (h⁻¹*g) p x - p x|)]
  simp [tr, mul_assoc]

private theorem orbit_average {K : Subgroup G} (hK : K.index ≤ W) {p : G → ℝ}
    (hp : ∀ x, 0 ≤ p x) (mp : (𝔼 x, p x) = 1) {d : ℝ}
    (hd : ∀ k ∈ K, columnTV (tr k p) p ≤ d) :
    ∃ q : G → ℝ, Packed W q ∧ (𝔼 x, q x) = 1 ∧ columnTV p q ≤ d := by
  let q (x : G) := 𝔼 k : K, tr k.val p x
  refine ⟨q, Packed.invariant K hK (fun x ↦ expect_nonneg fun _ _ ↦ hp _) ?_, ?_, ?_⟩
  · intro k hk x
    symm
    apply Fintype.expect_equiv (Equiv.mulLeft (⟨k, hk⟩ : K))
    intro i
    simp [tr, mul_assoc]
  · unfold q tr
    rw [expect_comm]
    simp_rw [expect_shift, mp, Fintype.expect_const]
  · calc
      _ ≤ 𝔼 k : K, columnTV (tr k.val p) p := by
        rw [tv_symm]
        simp only [columnTV, ← expect_div]
        rw [expect_comm (f := fun k : K ↦ fun x ↦ |tr k.val p x - p x|)]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        refine expect_le_expect fun x _ ↦ ?_
        simpa only [q, expect_sub_distrib, Fintype.expect_const] using
          abs_expect_le univ (fun k : K ↦ tr k.val p x - p x)
      _ ≤ d := expect_le univ_nonempty fun k _ ↦ hd k k.property

private theorem repair_column {E : CondKernel G (Fin W)}
    (u : Fin W → G → Fin W) (h : IsChannel E) (s : Fin W) :
    ∃ q : G → ℝ, Packed W q ∧ (𝔼 x, q x) = 1 ∧
      columnTV (posterior E s) q ≤
        2 * (6 * (W : ℝ)) * Real.sqrt (((W : ℝ)+1) * updateCost u E s) := by
  let p := posterior E s
  let z := posterior (step u E)
  let R := Real.sqrt (((W : ℝ)+1) * updateCost u E s)
  obtain ⟨j, A, hA, hc⟩ := dense_fiber (u s) (fun g ↦ columnTV (tr g p) (z (u s g)))
  have close (g) (hg : g ∈ A) : columnTV (tr g p) (z j) ≤ R := by
    rw [← (hc g hg).1]
    exact (hc g hg).2
  obtain ⟨a, ha⟩ : A.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hA
  -- A single reference multiplier turns a dense fiber into small displacements.
  let B := A.image (fun g ↦ a⁻¹ * g)
  have hB : Fintype.card G < (W+1)*B.card := by
    rwa [show B.card = A.card from card_image_of_injective _ (mul_right_injective _)]
  let l g := columnTV (tr g p) p
  have h0 : l 1 = 0 := by simp [l, columnTV, tr]
  have hi (g) : l g⁻¹ = l g := by
    have ht : tr 1 p = p := by ext x; simp [tr]
    simpa [l, ht] using (tv_shift p 1 g).symm.trans (tv_symm (tr 1 p) (tr g p))
  have hm (g b) : l (g*b) ≤ l g + l b := by
    have hab := tv_triangle (tr (g*b) p) (tr g p) p
    rw [tv_shift, inv_mul_cancel_left, add_comm] at hab
    exact hab
  have hb : ∀ g ∈ B, l g ≤ 2 * R := by
    intro g hg
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hg
    rw [show l (a⁻¹*b) = _ from (tv_shift p b a).symm, two_mul]
    exact (tv_triangle _ (z j) _).trans
      (add_le_add (close b hb) ((tv_symm _ _).le.trans (close a ha)))
  obtain ⟨K, hK, hd⟩ := small_subgroup hB l h0 hi hm (by unfold R; positivity) hb
  rw [mul_assoc, mul_left_comm (2 : ℝ)]
  exact orbit_average hK (posterior_nonneg h s) (expect_posterior E s) hd

private theorem mean_radius {E : CondKernel G (Fin W)} (h : IsChannel E)
    (u : Fin W → G → Fin W) :
    (∑ s, symbolMass E s * Real.sqrt (((W : ℝ)+1) * updateCost u E s)) ≤
      Real.sqrt (((W : ℝ)+1) * ∑ s, symbolMass E s * updateCost u E s) := by
  let b s := ((W : ℝ)+1) * updateCost u E s
  have hb (s) : 0 ≤ b s := mul_nonneg (by positivity) (expect_nonneg fun _ _ ↦ sq_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun s ↦ symbolMass E s * Real.sqrt (b s)) (f := symbolMass E)
    (g := fun s ↦ symbolMass E s * b s) (fun s _ ↦ symbolMass_nonneg h s)
    (fun s _ ↦ mul_nonneg (symbolMass_nonneg h s) (hb s))
    (fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hb s), sq, mul_assoc])
  rw [sum_symbolMass h, one_mul] at hc
  refine hc.trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ ↦ mul_left_comm _ _ _

omit [Group G] in
private theorem weighted_tv {E : CondKernel G (Fin W)} (h : IsChannel E) (q : Fin W → G → ℝ) :
    (𝔼 x, ∑ s, |E x s - symbolMass E s * q s x|) / 2 =
      ∑ s, symbolMass E s * columnTV (posterior E s) (q s) := by
  rw [expect_sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← div_eq_mul_inv, columnTV, ← mul_div_assoc, mul_expect]
  refine congrArg (· / 2) (expect_congr rfl fun x _ ↦ ?_)
  rw [← symbolMass_mul_posterior h s x, ← mul_sub, abs_mul, abs_of_nonneg (symbolMass_nonneg h s)]

/-- At some boundary before the free final read, a deterministic table admits
packed columns with unit average mass and small average total variation error. -/
theorem boundary_repair {G Y : Type} [Group G] [Fintype G] {W k : ℕ}
    (C : Tables G Y W) (hW : 0 < W) (hk : 0 < k) :
    ∃ i ≤ k, ∃ E : CondKernel G (Fin W), (∀ s, Packed W (fun x ↦ E x s)) ∧
      (𝔼 x, ∑ s, E x s) = 1 ∧
      (𝔼 x, ∑ s, |boundary C i x s - E x s|) / 2 ≤
        2 * (6 * (W : ℝ)) * Real.sqrt (((W : ℝ)+1) * Real.log W / (2 * (k : ℝ))) := by
  obtain ⟨i, hi, hcost⟩ := exists_small_update C hW hk
  let A := boundary C i
  let u := C.update i
  have h : IsChannel A := boundary_channel C i
  choose q hp hm he using repair_column u h
  refine ⟨i, hi.le, fun x s ↦ symbolMass A s * q s x,
    fun s ↦ (hp s).scale (symbolMass_nonneg h s), ?_, ?_⟩
  · simp only [expect_sum_comm, ← mul_expect, hm, mul_one, sum_symbolMass h]
  · rw [weighted_tv h q]
    calc
      _ ≤ ∑ s, symbolMass A s *
          (2 * (6 * (W : ℝ)) * Real.sqrt (((W : ℝ)+1) * updateCost u A s)) :=
        sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (he s) (symbolMass_nonneg h s)
      _ = 2 * (6 * (W : ℝ)) *
          ∑ s, symbolMass A s * Real.sqrt (((W : ℝ)+1) * updateCost u A s) := by
        rw [mul_sum]
        exact sum_congr rfl fun s _ ↦ mul_left_comm _ _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (mean_radius h u).trans (Real.sqrt_le_sqrt ?_)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hcost (by positivity)

end GroupTracking.Tracking
