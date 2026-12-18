module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.Mixture
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Decoding with one last uniform multiplier

The representative of the coset of `t*x⁻¹` modulo `K` is available from
`tJ` with `J = x⁻¹ K x`. Right multiplication by a fresh uniform `k : K`
restores the conditional multiplier. All choices form one public mixture.
-/

@[expose] public noncomputable section
namespace GroupTracking.Contraction
open Finset
open scoped BigOperators Classical

variable {G Y : Type} {W : ℕ}
variable [Group G]

theorem sketch_const (hW : 0 < W) (y : Y) : Sketch W (fun _ : G ↦ y) :=
  ⟨⊤, by rw [Subgroup.index_top]; exact hW, fun _ _ _ ↦ rfl⟩

/-- The subgroup seen at the terminal product for an orbit `Kx`. -/
def suffix (K : Subgroup G) (x : G) : Subgroup G := K.map (MulAut.conj x⁻¹).toMonoidHom

/-- The quotient used by the readout has the right stabilizer after conjugation. -/
theorem suffix_eq (K : Subgroup G) (x t j : G) (hj : j ∈ suffix K x) :
    ((t*j*x⁻¹ : G) : G ⧸ K) = ((t*x⁻¹ : G) : G ⧸ K) := by
  obtain ⟨k, hk, rfl⟩ := hj
  change ((t*(x⁻¹*k*(x⁻¹)⁻¹)*x⁻¹ : G) : G ⧸ K) = _
  rw [show t*(x⁻¹*k*(x⁻¹)⁻¹)*x⁻¹ = t*x⁻¹*k by group]
  exact QuotientGroup.mk_mul_of_mem _ hk

private def draw (K : Subgroup G) (r : G → Y) (x : G) (k : K) (t : G) : Y :=
  r (((t*x⁻¹ : G) : G ⧸ K).out * k)

private theorem draw_sketch {K : Subgroup G} (hK : K.index ≤ W) (r : G → Y) (x : G)
    (k : K) : Sketch W (draw K r x k) := by
  refine ⟨suffix K x, ((K.index_map_equiv (MulAut.conj x⁻¹)).le.trans hK), ?_⟩
  intro t j hj
  unfold draw
  rw [suffix_eq K x t j hj]

variable [Fintype G]

private theorem draw_avg (K : Subgroup G) (r : G → Y) (x t : G) (y : Y) :
    (𝔼 k : K, pureKernel (draw K r x k) t y) =
      𝔼 k : K, pureKernel r (t*x⁻¹*k) y := by
  obtain ⟨k₀, h⟩ := QuotientGroup.mk_out_eq_mul K (t*x⁻¹)
  refine Fintype.expect_equiv (Equiv.mulLeft k₀) _ _ fun k ↦ ?_
  change pureKernel r (((t*x⁻¹ : G) : G ⧸ K).out * k) y =
    pureKernel r (t*x⁻¹*(k₀.val*k.val)) y
  rw [h, mul_assoc]

private def response (f : G → ℝ) (r : G → Y) : CondKernel G Y :=
  fun t y ↦ 𝔼 x, f x * pureKernel r (t*x⁻¹) y

private theorem response_eq (K : Subgroup G) (f : G → ℝ) (r : G → Y)
    (hi : ∀ k ∈ K, ∀ x, f (k*x) = f x) :
    response f r = fun t y ↦ 𝔼 x, f x * 𝔼 k : K, pureKernel (draw K r x k) t y := by
  funext t y
  simp only [response, draw_avg, mul_expect]
  rw [expect_comm (univ : Finset G) (univ : Finset K)]
  conv_lhs => rw [← Fintype.expect_const (ι := K) (𝔼 x, f x * pureKernel r (t*x⁻¹) y)]
  refine expect_congr rfl fun k _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.mulLeft k.val) _ _ fun x ↦ ?_
  change _ = f (k.val*x) * pureKernel r (t*(k.val*x)⁻¹*k.val) y
  rw [hi _ k.property, show t*(k.val*x)⁻¹*k.val = t*x⁻¹ by group]

private theorem response_weighted (hW : 0 < W) {f : G → ℝ} (hf : Packed W f)
    (r : G → Y) : Weighted (Sketch W) (response f r) := by
  have hs : ∃ f : G → Y, Sketch W f := ⟨_, sketch_const hW (r 1)⟩
  induction hf with
  | zero =>
    have hz : response 0 r = 0 := by ext; simp [response]
    rw [hz]
    exact Weighted.zero hs
  | @add f g _ _ ih ig =>
    have ha : response (f + g) r = response f r + response g r := by
      ext
      simp [response, add_mul, expect_add_distrib]
    rw [ha]
    exact ih.add ig
  | @invariant K hk f hn hi =>
    rw [response_eq K f r hi]
    exact Weighted.expect hs (fun x t y ↦ f x * 𝔼 k : K, pureKernel (draw K r x k) t y)
      fun x ↦ (Weighted.expect hs (fun k : K ↦ pureKernel (draw K r x k))
        (fun k ↦ Weighted.pure (draw_sketch hk r x k))).scale (hn x)

variable {E c : CondKernel G (Fin W)}

theorem finish_weighted (hW : 0 < W) (hc : Fits W E c) (r : Fin W → G → Y) :
    Weighted (Sketch W) (finish c r) := by
  have he : finish c r = fun t y ↦ ∑ s, response (fun x ↦ c x s) (r s) t y := by
    ext t y
    simp only [finish, response, pureKernel, mul_ite, mul_one, mul_zero, expect_sum_comm]
  rw [he]
  exact Weighted.sum ⟨_, sketch_const hW (r ⟨0,hW⟩ 1)⟩ univ
    (fun s ↦ response (fun x ↦ c x s) (r s)) (fun s _ ↦ response_weighted hW (hc s).1 _)

theorem remMass_nonneg (hc : Fits W E c) : 0 ≤ remMass E c :=
  sum_nonneg fun s _ ↦ expect_nonneg fun x _ ↦ sub_nonneg.mpr ((hc s).2 x)

private theorem finish_total [Fintype Y] (hE : IsChannel E) (c : CondKernel G (Fin W))
    (r : Fin W → G → Y) (t : G) :
    ∑ y, finish c r t y = 1 - remMass E c := by
  unfold finish remMass
  rw [← expect_sum_comm, ← expect_sum_comm]
  simp only [sum_sub_distrib, hE.2, expect_sub_distrib, Fintype.expect_one, sub_sub_cancel]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  simp

/-- Decode a packing at unchanged width, with the exact residual probability.
Both endpoints are included. The public seed is shared by every terminal product. -/
theorem decode [Fintype Y] (hW : 0 < W) (hE : IsChannel E) (hc : Fits W E c)
    (r : Fin W → G → Y) :
    remMass E c ∈ Set.Icc (0:ℝ) 1 ∧ Split (Sketch W) (finish E r) (remMass E c) := by
  obtain ⟨a, ha, Q, hQ, eq⟩ := finish_weighted hW hc r
  have hm := finish_total hE c r 1
  simp only [eq, ← mul_sum, hQ.channel.2, mul_one] at hm
  have h0 := remMass_nonneg hc
  refine ⟨⟨h0, by linarith⟩, split_of_le (finish_channel r hE) hQ h0 fun t y ↦ ?_⟩
  rw [← hm, ← eq]
  refine expect_le_expect fun x _ ↦ sum_le_sum fun s _ ↦ ?_
  split
  · exact (hc s).2 x
  · exact le_rfl

end GroupTracking.Contraction
