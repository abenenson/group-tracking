module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Diameter
public import GroupTracking.Contraction.Rms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packing a dense bucket of nearby translates

Translate the reference column by one member of the bucket. The relative shifts
then generate a subgroup of small index and small displacement. Averaging over
this subgroup gives an invariant approximation in root mean square. Sampling
its error at distinct group elements converts this to a uniform approximation
of the bucket average. Lowering by the uniform error gives the desired packing.
-/

public section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators

variable {G : Type} [Group G] [Fintype G] {W : ℕ}

private noncomputable def gap (f g : G → ℝ) := rms (fun x ↦ f x - g x)

omit [Group G] in
private theorem flip_gap (f g : G → ℝ) : gap f g = gap g f := by
  unfold gap rms
  simp_rw [sub_sq_comm (f _)]

omit [Group G] in
private theorem gap_triangle (f g h : G → ℝ) : gap f h ≤ gap f g + gap g h := by
  simpa [gap] using rms_add_le (fun x ↦ f x - g x) (fun x ↦ g x - h x)

private theorem gap_shift (a : G) (f g : G → ℝ) : gap (tr a f) (tr a g) = gap f g := by
  exact rms_tr a (fun x ↦ f x - g x)

omit [Fintype G] in
private theorem compose_tr (a b : G) (f : G → ℝ) : tr a (tr b f) = tr (a*b) f := by
  funext x
  simp [tr, mul_assoc]

private theorem orbit_mean (H : Subgroup G) (f : G → ℝ) {d : ℝ}
    (hd : ∀ h ∈ H, gap (tr h f) f ≤ d) :
    ∃ v : G → ℝ, (∀ k ∈ H, ∀ x, v (k*x) = v x) ∧ gap f v ≤ d := by
  classical
  refine ⟨fun x ↦ 𝔼 h : H, tr h.val f x, ?_, ?_⟩
  · intro k hk x
    symm
    apply Fintype.expect_equiv (Equiv.mulLeft (⟨k, hk⟩ : H))
    intro h
    simp [tr, mul_assoc]
  rw [flip_gap]
  have h := rms_expect_le univ (fun h : H ↦ fun x ↦ tr h.val f x - f x)
  simp_rw [expect_sub_distrib, Fintype.expect_const] at h
  exact h.trans (expect_le univ_nonempty fun i _ ↦ hd i i.property)

omit [Group G] in
private theorem dense_sample {B : Finset G} (hB : Fintype.card G < (W+1)*B.card)
    (e : G → G) (he : Function.Injective e) (f : G → ℝ) :
    (𝔼 g ∈ B, f (e g))^2 ≤ ((W:ℝ)+1) * rms f ^ 2 := by
  classical
  have hpos : 0 < (B.card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by intro h; simp [h] at hB)
  have hc : (Fintype.card G : ℝ) ≤ ((W:ℝ)+1)*B.card := by exact_mod_cast hB.le
  refine (sq_expect_le B (fun g ↦ f (e g))).trans ?_
  rw [expect_eq_sum_div_card, div_le_iff₀ hpos]
  calc
    _ = ∑ x ∈ B.image e, (f x)^2 := (sum_image he.injOn).symm
    _ ≤ ∑ x, (f x)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = (Fintype.card G : ℝ) * rms f ^ 2 := by rw [rms_sq, Fintype.card_mul_expect]
    _ ≤ ((W:ℝ)+1)*B.card * rms f ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by ring

private theorem approx_orbit {B : Finset G} (hB : Fintype.card G < (W+1)*B.card)
    {f z : G → ℝ} (a : G) (ha : a ∈ B) {s : ℝ} (hs : 0 < s)
    (hclose : ∀ g ∈ B, gap (tr g f) z ≤ s) :
    ∃ (H : Subgroup G) (v : G → ℝ), H.index ≤ W ∧
      (∀ g ∈ B, g*a⁻¹ ∈ H) ∧ (∀ k ∈ H, ∀ x, v (k*x) = v x) ∧
      gap (tr a f) v ≤ 6 * (W:ℝ) * (2*s) := by
  classical
  let u := tr a f
  let l := fun g ↦ gap (tr g u) u
  have one : tr (1 : G) u = u := by ext; simp [tr]
  have h0 : l 1 = 0 := by simp [l, one, gap, rms]
  have hinv (g : G) : l g⁻¹ = l g := by
    unfold l
    rw [← gap_shift g, compose_tr, mul_inv_cancel, one, flip_gap]
  have hmul (g h : G) : l (g*h) ≤ l g + l h := by
    unfold l
    rw [← compose_tr, add_comm]
    simpa only [gap_shift] using gap_triangle (tr g (tr h u)) (tr g u) u
  let A := B.image (fun g ↦ g*a⁻¹)
  have hA : Fintype.card G < (W+1)*A.card := by
    rwa [show A.card = B.card from card_image_of_injective _ (mul_left_injective _)]
  have hb : ∀ g ∈ A, l g ≤ 2*s := by
    intro g hg
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hg
    unfold l u
    rw [compose_tr, inv_mul_cancel_right, two_mul]
    refine (gap_triangle _ z _).trans (add_le_add (hclose b hb) ?_)
    rw [flip_gap]
    exact hclose a ha
  obtain ⟨H, hH, hmem, hdiam⟩ := diameter hA l h0 hinv hmul (by positivity) hb
  obtain ⟨v, hi, hv⟩ := orbit_mean H u hdiam
  exact ⟨H, v, hH, fun g hg ↦ hmem _ (mem_image_of_mem _ hg), hi, hv⟩

private theorem sample_error {B : Finset G} (hB : Fintype.card G < (W+1)*B.card)
    {a : G} (ha : a ∈ B) (f v : G → ℝ) {H : Subgroup G}
    (hmem : ∀ g ∈ B, g*a⁻¹ ∈ H) (hi : ∀ k ∈ H, ∀ x, v (k*x) = v x) (x : G) :
    ((𝔼 g ∈ B, tr g f x) - v x)^2 ≤ ((W:ℝ)+1) * gap (tr a f) v ^ 2 := by
  let e := fun g ↦ (g*a⁻¹)⁻¹*x
  have he : Function.Injective e := by
    intro b c h
    exact mul_right_cancel (inv_injective (mul_right_cancel h))
  have eq : (𝔼 g ∈ B, tr g f x) - v x = 𝔼 g ∈ B, (tr a f (e g) - v (e g)) := by
    rw [← expect_const (show B.Nonempty from ⟨a, ha⟩) (v x), ← expect_sub_distrib]
    apply expect_congr rfl
    intro g hg
    dsimp only [e]
    rw [hi _ (H.inv_mem (hmem g hg))]
    simp [tr, mul_assoc]
  rw [eq]
  exact dense_sample hB e he (fun y ↦ tr a f y - v y)

/-- A dense bucket of translates near the same column admits an invariant packing
with residual root mean square at most one half. -/
theorem envelope (hW : 0 < W) {B : Finset G} (hB : Fintype.card G < (W+1)*B.card)
    {f z : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hclose : ∀ g ∈ B, (𝔼 x, (tr g f x - z x)^2) ≤
      1/(64*(6*(W:ℝ))^2*((W:ℝ)+1))) :
    ∃ p, Packed W p ∧ (∀ x, p x ≤ 𝔼 g ∈ B, tr g f x) ∧
      rms (fun x ↦ (𝔼 g ∈ B, tr g f x) - p x) ≤ 1/2 := by
  have hne : B.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hB
  obtain ⟨a, ha⟩ := hne
  let s := Real.sqrt (1/(64*(6*(W:ℝ))^2*((W:ℝ)+1)))
  have hs : 0 < s := by unfold s; positivity
  have near : ∀ g ∈ B, gap (tr g f) z ≤ s :=
    fun g hg ↦ Real.sqrt_le_sqrt (hclose g hg)
  obtain ⟨H, v, hH, hmem, hi, hv⟩ := approx_orbit hB a ha hs near
  let u := fun x ↦ 𝔼 g ∈ B, tr g f x
  have close (x : G) : (u x - v x)^2 ≤ (1/4:ℝ)^2 := by
    refine (sample_error hB ha f v hmem hi x).trans ?_
    calc
      _ ≤ ((W:ℝ)+1) * (6 * (W:ℝ) * (2*s))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rms_nonneg _) hv 2) (by positivity)
      _ = _ := by
        unfold s
        rw [mul_pow, mul_pow 2, Real.sq_sqrt (by positivity)]
        field_simp
        ring
  let p := fun x ↦ max (v x - 1/4) 0
  have hp : ∀ x, p x ≤ u x := by
    intro x
    exact max_le (by nlinarith [close x]) (expect_nonneg fun _ _ ↦ hf _)
  refine ⟨p, .invariant H hH (fun _ ↦ le_max_right _ _) ?_, hp, ?_⟩
  · intro k hk x
    simp [p, hi k hk]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [rms_sq]
  apply expect_le univ_nonempty
  intro x _
  change (u x - p x)^2 ≤ _
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hp x))
    (by nlinarith [close x, show v x - 1/4 ≤ p x from le_max_left _ _]) 2

end GroupTracking.Contraction
