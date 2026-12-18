module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Timing
public import GroupTracking.Switches.Readout
public import GroupTracking.Contraction.CubeBound
import Mathlib.Tactic.Linarith

/-!
# Transfer bounds from linear sketches to causal responses

A positive-weight sketch may only produce states in the support of the
original conditional law. This preserves global correctness under the same
decoder. The residual is charged only its nonnegative loss.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction Finset
open scoped BigOperators

variable {n b k : ℕ} {Q A : Type}

private theorem supported_lower {G Y : Type} [Fintype G] [Fintype Y]
    (S : (G → Y) → Prop) (D : G → Y → Prop) (ℓ : G → Y → ℝ) (v : ℝ)
    (hl : ∀ f, S f → (∀ t, D t (f t)) → v ≤ 𝔼 t, ℓ t (f t))
    {P : CondKernel G Y} (hp : Mixture S P) (hd : ∀ t y, 0 < P t y → D t y) :
    v ≤ risk ℓ P := by
  classical
  let K := {p : CondKernel G Y | IsChannel p ∧ ((∀ t y, 0 < p t y → D t y) → v ≤ risk ℓ p)}
  have hK : Convex ℝ K := by
    rintro p ⟨hc, hu⟩ q ⟨hc', hu'⟩ a b ha hb hab
    refine ⟨channel_convex hc hc' ha hb hab, ?_⟩
    rcases ha.eq_or_lt with h | h
    · subst a
      simp only [zero_add] at hab
      simpa [hab] using hu'
    rcases hb.eq_or_lt with h' | h'
    · subst b
      simp only [add_zero] at hab
      simpa [hab] using hu
    intro hs
    have hx := hu fun t y hy ↦ hs t y
      (add_pos_of_pos_of_nonneg (mul_pos h hy) (mul_nonneg hb (hc'.1 t y)))
    have hy := hu' fun t y hy ↦ hs t y
      (add_pos_of_nonneg_of_pos (mul_nonneg ha (hc.1 t y)) (mul_pos h' hy))
    have he : risk ℓ (a • p + b • q) = a * risk ℓ p + b * risk ℓ q := by
      simp only [risk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, ← mul_sum, expect_add_distrib, ← mul_expect]
    rw [he]
    calc
      v = a * v + b * v := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hP : P ∈ K := by
    apply convexHull_min _ hK hp
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨pure_channel f, fun hs ↦ ?_⟩
    simpa [risk, pureKernel, ite_mul] using
      hl f hf (fun t ↦ hs t (f t) (by simp [pureKernel]))
  exact hP.2 hd

/-- A nonnegative loss bound on all compatible decoded linear sketches applies
to a causal response, up to the common contamination weight. Compatibility
means that each response vector is realized on a history ending at that word. -/
theorem causal_loss_lower [Fintype Q] [Nonempty Q]
    {p : Cube n → Masks n k → Q → A}
    (hp : Stream.Causal (sweeps n k Q) (fun _ ↦ 2 ^ b) (onTape p))
    (ℓ : Cube n → Q → A → ℝ) (hn : ∀ t q a, 0 ≤ ℓ t q a)
    {v : ℝ} (hv : 0 ≤ v)
    (hl : ∀ f : Cube n → Q → A, LinearSketch b f →
      (∀ t, ∃ x m, final x m = t ∧ f t = p x m) → v ≤ 𝔼 t, 𝔼 q, ℓ t q (f t q)) :
    (1 - min 1 (cubeCap b k)) * v ≤
      𝔼 x, 𝔼 m, 𝔼 q, ℓ (final x m) q (p x m q) := by
  obtain ⟨s, d, hs, he⟩ := sweeps_to_controlled hp
  obtain ⟨δ, hd, U, R, hu, hr, hmix⟩ := linear_contamination hs
  let L (t : Cube n) (j : Fin (2 ^ b)) := 𝔼 q, ℓ t q (d j q)
  have hn' (t j) : 0 ≤ L t j := expect_nonneg fun _ _ ↦ hn _ _ _
  have hδ := hd.2.trans (min_le_left _ _)
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hd.2 1) hv).trans ?_
  rcases hδ.eq_or_lt with h | h
  · rw [h, sub_self, zero_mul]
    exact expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ hn _ _ _
  have hdom (t j) : (1 - δ) * U t j ≤ stateKernel s t j := by
    rw [hmix]
    exact le_add_of_nonneg_right (mul_nonneg hd.1 (hr.1 t j))
  have hU : v ≤ risk L U := by
    apply supported_lower (LinearSketch b) (fun t j ↦ 0 < stateKernel s t j) L v _ hu
    · exact fun t j hj ↦ (mul_pos (sub_pos.mpr h) hj).trans_le (hdom t j)
    rintro f ⟨M, r, hf⟩ hpos
    apply hl (fun t ↦ d (f t))
    · exact ⟨M, d ∘ r, fun t ↦ congrArg d (hf t)⟩
    intro t
    obtain ⟨x, m, hx, hj⟩ := (stateKernel_pos_iff s _ _).mp (hpos t)
    exact ⟨x, m, hx, funext fun q ↦ by rw [he, hj]⟩
  simp_rw [he]
  rw [real_readout_eq]
  refine (mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hδ)).trans ?_
  change (1 - δ) * risk L U ≤ risk L (stateKernel s)
  rw [risk, risk, mul_expect]
  refine expect_le_expect fun t _ ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ ↦ by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom t j) (hn' t j)

/-- A uniform initial word stays uniform after averaging over sweeps. -/
theorem final_expect (k : ℕ) (f : Cube n → ℝ) :
    (𝔼 x, 𝔼 m : Masks n k, f (final x m)) = 𝔼 t, f t := by
  rw [expect_comm]
  conv_rhs => rw [← Fintype.expect_const (ι := Masks n k) (𝔼 t, f t)]
  exact expect_congr rfl fun m _ ↦ Fintype.expect_equiv (Equiv.mulLeft (∏ i, m i)) _ _
    fun _ ↦ rfl

/-- Finite independent mixtures do not improve the infimum of an average score. -/
theorem seed_inf {S : Set ℝ} (hs : S.Nonempty) (hb : BddBelow S) :
    sInf (convexHull ℝ S) = sInf S := by
  have h : convexHull ℝ S ⊆ Set.Ici (sInf S) :=
    convexHull_min (fun _ hx ↦ csInf_le hb hx) (convex_Ici _)
  exact le_antisymm
    (le_csInf hs fun _ hx ↦ csInf_le ⟨_, h⟩ (subset_convexHull ℝ S hx))
    (le_csInf (hs.mono (subset_convexHull ℝ S)) fun _ hx ↦ h hx)

/-- Finite independent mixtures do not improve the supremum of average coverage. -/
theorem seed_sup {S : Set ℝ} (hs : S.Nonempty) (hb : BddAbove S) :
    sSup (convexHull ℝ S) = sSup S := by
  have h : convexHull ℝ S ⊆ Set.Iic (sSup S) :=
    convexHull_min (fun _ hx ↦ le_csSup hb hx) (convex_Iic _)
  exact le_antisymm
    (csSup_le (hs.mono (subset_convexHull ℝ S)) fun _ hx ↦ h hx)
    (csSup_le hs fun _ hx ↦ le_csSup ⟨_, h⟩ (subset_convexHull ℝ S hx))

open scoped Classical in
/-- Zero probability of a wrong answer on every input forces global safety
for every seed with positive weight. -/
theorem safe_positive_seed {I X : Type} [Fintype I] (μ : Law I)
    (F : X → Q → A) (p : I → X → Q → Option A)
    (hz : ∀ x q, (∑ i, if p i x q = none ∨ p i x q = some (F x q) then 0 else μ.w i) = 0)
    (i : I) (hi : 0 < μ.w i) : Safety.Safe F (p i) := by
  intro x q a ha
  have h := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun j _ ↦ by split <;> first | exact le_rfl | exact μ.nonneg j)).mp (hz x q) i (mem_univ i)
  by_contra hne
  simp [ha, Ne.symm hne, hi.ne'] at h

end GroupTracking.Switches
