module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import GroupTracking.Contraction.Variance
public import GroupTracking.Contraction.Packing
public import GroupTracking.Contraction.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From `column_contract` to `contract` and `group_iteration`

For a normalized source column, on a large set routed to one symbol we can
replace each translate by their common average without changing any output.
Subtract the same packing there and charge half a unit of norm per member.
The other translates each cost at most one unit.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G : Type} [Group G] [Fintype G] {W : ℕ}

namespace Column

/-- Route an arbitrary column for each multiplier. -/
private def route (v : G → Fin W) (F : G → G → ℝ) (j : Fin W) (x : G) :=
  𝔼 g, if v g = j then F g x else 0

omit [Group G] in
private theorem route_le (v : G → Fin W) (F : G → G → ℝ) :
    ∑ j, rms (route v F j) ≤ 𝔼 g, rms (F g) := by
  calc
    _ ≤ ∑ j, 𝔼 g, rms (fun x ↦ if v g = j then F g x else 0) :=
      sum_le_sum fun j _ ↦ rms_expect_le _ (fun g x ↦ if v g = j then F g x else 0)
    _ = _ := by
      rw [← expect_sum_comm]
      apply expect_congr rfl
      intro g _
      rw [sum_eq_single (v g)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj, rms]
      · simp

private theorem route_packed (v : G → Fin W) {F : G → G → ℝ}
    (h : ∀ g, Packed W (F g)) (j : Fin W) : Packed W (route v F j) := by
  apply Packed.expect univ (fun g x ↦ if v g = j then F g x else 0)
  intro g _
  by_cases hg : v g = j
  · simp only [ite_eq_left hg]; exact h g
  · simp only [ite_eq_right hg]; exact Packed.zero

omit [Group G] in
private theorem route_add (v : G → Fin W) (F H : G → G → ℝ) (j : Fin W) (x : G) :
    route v (fun g x ↦ F g x + H g x) j x = route v F j x + route v H j x := by
  simp only [route, ← expect_add_distrib, ite_add_ite, add_zero]

omit [Group G] in
private theorem replace_mean (v : G → Fin W) {i : Fin W} {B : Finset G}
    (hi : ∀ g ∈ B, v g = i) (F : G → G → ℝ) (j : Fin W) (x : G) :
    route v (fun g x ↦ if g ∈ B then 𝔼 h ∈ B, F h x else F g x) j x = route v F j x := by
  simp only [route, expect_eq_sum_div_card]
  congr 1
  rw [← sum_add_sum_compl B, ← sum_add_sum_compl B (fun g ↦ if v g = j then F g x else 0)]
  congr 1
  · calc
      _ = ∑ _g ∈ B, if i = j then 𝔼 h ∈ B, F h x else 0 :=
        sum_congr rfl fun g hg ↦ by rw [hi g hg, ite_eq_left hg, expect_eq_sum_div_card]
      _ = ∑ g ∈ B, if i = j then F g x else 0 := by
        rw [sum_ite_irrel, sum_ite_irrel]
        simp [card_mul_expect]
      _ = _ := sum_congr rfl fun g hg ↦ by rw [hi g hg]
  · exact sum_congr rfl fun g hg ↦ by rw [ite_eq_right (mem_compl.mp hg)]

private theorem half_saving (hW : 0 < W) {B : Finset G}
    (hB : Fintype.card G < (W+1)*B.card) {R : G → G → ℝ}
    (hin : ∀ g ∈ B, rms (R g) ≤ 1/2) (hout : ∀ g ∉ B, rms (R g) ≤ 1) :
    (𝔼 g, rms (R g)) ≤ rate W := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  have hd : (Fintype.card G : ℝ) < ((W:ℝ)+1)*B.card := by exact_mod_cast hB
  have hc : (B.card:ℝ) + Bᶜ.card = Fintype.card G := by
    exact_mod_cast card_add_card_compl B
  calc
    _ ≤ 1 - 1 / (2 * ((W:ℝ)+1)) := by
      rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ (by positivity),
        ← sum_add_sum_compl B]
      refine (add_le_add (sum_le_sum hin)
        (sum_le_sum fun g hg ↦ hout g (mem_compl.mp hg))).trans ?_
      simp only [sum_const, nsmul_eq_mul]
      field_simp
      linarith [congrArg (· * ((W:ℝ)+1)) hc]
    _ ≤ rate W := by
      apply sub_le_sub_left
      apply one_div_le_one_div_of_le (by positivity)
      have hs : 1 ≤ (6 * (W:ℝ))^2 := one_le_pow₀ (by linarith)
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · linarith
      · nlinarith

private theorem split (hW : 0 < W) (v : G → Fin W) {f : G → ℝ} (hu : rms f = 1)
    (hf : ∀ x, 0 ≤ f x) {i : Fin W} {B : Finset G} (hB : Fintype.card G < (W+1)*B.card)
    (hi : ∀ g ∈ B, v g = i) {p : G → ℝ} (hp : Packed W p)
    (hle : ∀ x, p x ≤ 𝔼 g ∈ B, tr g f x)
    (herr : rms (fun x ↦ (𝔼 g ∈ B, tr g f x) - p x) ≤ 1/2) :
    ∃ q : Fin W → G → ℝ, (∀ j, Packed W (q j) ∧ ∀ x, q j x ≤ bucket v f j x) ∧
      ∑ j, rms (fun x ↦ bucket v f j x - q j x) ≤ rate W := by
  let P (g : G) (x : G) := if g ∈ B then p x else 0
  let R (g : G) (x : G) :=
    if g ∈ B then (𝔼 h ∈ B, tr h f x) - p x else tr g f x
  have hP (g : G) : Packed W (P g) := by
    by_cases hg : g ∈ B
    · simpa only [P, hg, ↓reduceIte] using hp
    · simp only [P, hg, ↓reduceIte]; exact Packed.zero
  have hR (g x : G) : 0 ≤ R g x := by
    unfold R
    split
    · exact sub_nonneg.mpr (hle x)
    · exact hf _
  have heq (j : Fin W) (x : G) : bucket v f j x - route v P j x = route v R j x := by
    apply sub_eq_iff_eq_add.mpr
    rw [← route_add, ← show route v (fun g ↦ tr g f) j x = bucket v f j x from rfl,
      ← replace_mean v hi]
    congr 1
    funext g y
    simp only [R, P, ite_add_ite, sub_add_cancel, add_zero]
  refine ⟨route v P, fun j ↦ ⟨route_packed v hP j, fun x ↦ sub_nonneg.mp ?_⟩, ?_⟩
  · rw [heq]
    exact expect_nonneg fun g _ ↦ by split <;> first | exact hR g x | exact le_rfl
  · simp_rw [heq]
    apply (route_le v R).trans
    apply half_saving hW hB
    · intro g hg
      simpa only [R, hg, ↓reduceIte] using herr
    · intro g hg
      simp [R, hg, rms_tr, hu]

private theorem bucket_nonneg (v : G → Fin W) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    (j : Fin W) (x : G) : 0 ≤ bucket v f j x := by
  exact expect_nonneg fun _ _ ↦ by split <;> first | exact hf _ | exact le_rfl

private theorem unit_contract (hW : 0 < W) (v : G → Fin W) {f : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hu : rms f = 1) :
    ∃ p : Fin W → G → ℝ, (∀ j, Packed W (p j) ∧ ∀ x, p j x ≤ bucket v f j x) ∧
      ∑ j, rms (fun x ↦ bucket v f j x - p j x) ≤ rate W := by
  rcases le_or_gt (∑ j, rms (bucket v f j)) (rate W) with h | h
  · refine ⟨fun _ ↦ 0, fun j ↦ ⟨.zero, bucket_nonneg v hf j⟩, ?_⟩
    simpa using h
  obtain ⟨i, B, z, hB, hi, hclose⟩ := close_set hW v hu h
  obtain ⟨p, hp, hle, herr⟩ := envelope hW hB hf hclose
  exact split hW v hu hf hB hi hp hle herr

omit [Group G] in
private theorem recover (f : G → ℝ) (x : G) : rms f * test f x = f x := by
  by_cases h : rms f = 0
  · have hs : (𝔼 y, (f y)^2) = 0 := by rw [← rms_sq, h, zero_pow (by decide)]
    have hx := (expect_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs x (mem_univ x)
    simpa [h] using (eq_zero_of_pow_eq_zero hx).symm
  rw [test, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

private theorem bucket_recover (v : G → Fin W) (f : G → ℝ) (j : Fin W) (x : G) :
    bucket v f j x = rms f * bucket v (test f) j x := by
  simp only [bucket, tr, mul_expect, mul_ite, mul_zero, recover]

end Column

open Column in
/-- Routing one source column admits a packing that contracts its residual norm. -/
theorem column_contract (hW : 0 < W) (v : G → Fin W) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∃ p : Fin W → G → ℝ, (∀ j, Packed W (p j) ∧ ∀ x, p j x ≤ bucket v f j x) ∧
      ∑ j, rms (fun x ↦ bucket v f j x - p j x) ≤ rate W * rms f := by
  have hn := rms_nonneg f
  by_cases h : rms f = 0
  · refine ⟨fun _ ↦ 0, fun j ↦ ⟨.zero, bucket_nonneg v hf j⟩, ?_⟩
    have hz (j : Fin W) (x : G) : bucket v f j x = 0 := by
      rw [bucket_recover, h, zero_mul]
    rw [h]
    simp [hz, rms]
  have hu : rms (test f) = 1 := by
    unfold test
    rw [rms_mul _ (inv_nonneg.mpr hn), inv_mul_cancel₀ h]
  obtain ⟨p, hp, hr⟩ := unit_contract hW v
    (fun x ↦ mul_nonneg (inv_nonneg.mpr hn) (hf x)) hu
  refine ⟨fun j x ↦ rms f * p j x, fun j ↦ ⟨(hp j).1.scale hn, fun x ↦ ?_⟩, ?_⟩
  · rw [bucket_recover]
    exact mul_le_mul_of_nonneg_left ((hp j).2 x) hn
  · simp_rw [bucket_recover v f, ← mul_sub, rms_mul _ hn, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left hr hn).trans_eq (mul_comm _ _)

variable {E c : CondKernel G (Fin W)}

private theorem step_packed (hc : Fits W E c) (u : Fin W → G → Fin W) (j : Fin W) :
    Packed W (fun x ↦ step u c x j) := by
  unfold step
  simp_rw [expect_sum_comm]
  exact Packed.sum univ (fun s ↦ Column.route (u s) (fun g ↦
    tr g (fun x ↦ c x s)) j) fun s _ ↦ Column.route_packed _ ((hc s).1.translate) _

private theorem residual_step (E c : CondKernel G (Fin W)) (u : Fin W → G → Fin W)
    (p : Fin W → Fin W → G → ℝ) (x : G) (j : Fin W) :
    step u E x j - (step u c x j + ∑ s, p s j x) =
      ∑ s, (bucket (u s) (fun y ↦ E y s - c y s) j x - p s j x) := by
  simp only [step, bucket, tr, sub_add_eq_sub_sub,
    ← expect_sub_distrib, ← sum_sub_distrib, ite_sub_ite, sub_self]
  rw [expect_sum_comm, ← sum_sub_distrib]

/-- Transport the existing packing and augment it with one packing for each
source residual. Subadditivity at each destination bounds the new potential. -/
theorem contract (hW : 0 < W) (hc : Fits W E c)
    (u : Fin W → G → Fin W) :
    ∃ c', Fits W (step u E) c' ∧ potential (step u E) c' ≤ rate W * potential E c := by
  let f (s : Fin W) (x : G) := E x s - c x s
  have hf (s : Fin W) (x : G) : 0 ≤ f s x := sub_nonneg.mpr ((hc s).2 x)
  choose p hp hr using fun s ↦ column_contract hW (u s) (hf s)
  refine ⟨fun x j ↦ step u c x j + ∑ s, p s j x, fun j ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (step_packed hc u j).add (Packed.sum univ (fun s ↦ p s j) fun s _ ↦ (hp s j).1)
  · intro x
    apply sub_nonneg.mp
    rw [residual_step]
    exact sum_nonneg fun s _ ↦ sub_nonneg.mpr ((hp s j).2 x)
  · unfold potential
    simp_rw [residual_step]
    calc
      _ ≤ ∑ j, ∑ s, rms (fun x ↦ bucket (u s) (f s) j x - p s j x) :=
        sum_le_sum fun j _ ↦ rms_sum_le univ (fun s x ↦ bucket (u s) (f s) j x - p s j x)
      _ ≤ _ := by
        rw [sum_comm, mul_sum]
        exact sum_le_sum fun s _ ↦ hr s

private theorem initial_norm (f : G → Fin W) :
    potential (pureKernel f) 0 ≤ Real.sqrt W := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin W ↦ (1:ℝ))
    (fun s ↦ rms (fun x ↦ pureKernel f x s))
  simp only [potential, Pi.zero_apply, sub_zero]
  simpa [rms_sq, ← expect_sum_comm, pureKernel, ite_pow] using hs

omit [Group G] in
private theorem mass_le (E c : CondKernel G (Fin W)) :
    remMass E c ≤ potential E c := by
  exact sum_le_sum fun s _ ↦ expect_le_rms (fun x ↦ E x s - c x s)

variable {Y : Type}

private theorem iterate_norm (hW : 0 < W) (C : Tables G Y W) (n : ℕ) :
    ∃ c, Fits W (boundary C n) c ∧
      potential (boundary C n) c ≤ Real.sqrt W * rate W ^ n := by
  induction n with
  | zero =>
    refine ⟨0, fun j ↦ ⟨.zero, fun x ↦ (boundary_channel C 0).1 x j⟩, ?_⟩
    simpa [boundary] using initial_norm C.init
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨d, hd, h'⟩ := contract hW hc (C.update n)
    refine ⟨d, hd, h'.trans ?_⟩
    rw [pow_succ, ← mul_assoc, mul_comm _ (rate W)]
    exact mul_le_mul_of_nonneg_left h (rate_nonneg hW)

/-- After `n` deterministic updates, there is a packing with exponentially
small residual mass. The packing may depend on the tables and the horizon. -/
theorem group_iteration (hW : 0 < W) (C : Tables G Y W) (n : ℕ) :
    ∃ c, Fits W (boundary C n) c ∧
      remMass (boundary C n) c ≤ Real.sqrt W * rate W ^ n := by
  obtain ⟨c, hc, h⟩ := iterate_norm hW C n
  exact ⟨c, hc, (mass_le _ _).trans h⟩

end GroupTracking.Contraction
