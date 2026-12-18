module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.GroupBound
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Linarith

/-!
# Tracking a transitive action by lifting the initial point

The product starts uniformly. With origin `o`, the world at product `t` is
`t • o`. A table observing only the initial world must initialize identically
on products that give the same point. Its subsequent inputs are the actual
group multipliers. A uniform lift removes this restriction in average risk.
-/

@[expose] public noncomputable section
namespace GroupTracking.Tracking
open GroupTracking.Contraction Finset MulAction Filter Topology
open scoped BigOperators Classical

variable {G X Y : Type} [Group G] [Fintype G] [MulAction G X] {W : ℕ}

section Lift
variable {o : X} {s : X → G}

/-- Lifting a uniform point with an independent uniform stabilizer element
gives a uniform group element. -/
theorem uniform_lift [Fintype X] (hs : ∀ x, s x • o = x) (f : G → ℝ) :
    (𝔼 x, 𝔼 h : stabilizer G o, f (s x * h)) = 𝔼 g, f g := by
  let φ (p : X × stabilizer G o) : G := s p.1 * p.2
  have hφ (p : X × stabilizer G o) : φ p • o = p.1 := by
    rw [show φ p = s p.1 * p.2 by rfl, mul_smul, mem_stabilizer_iff.mp p.2.property, hs]
  have hb : Function.Bijective φ := by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ he
      have hxy : x = y := (hφ (x,a)).symm.trans ((congrArg (· • o) he).trans (hφ (y,b)))
      subst y
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro g
      have hh : (s (g • o))⁻¹ * g ∈ stabilizer G o := by
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hs]
      exact ⟨(g • o, ⟨_, hh⟩), mul_inv_cancel_left _ _⟩
  rw [← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (Equiv.ofBijective φ hb) _ _ fun _ ↦ rfl

/-- A fixed left update carries the uniform law on one lift fiber to that
on the updated fiber, for every test function. -/
theorem lift_update (hs : ∀ x, s x • o = x) (a : G) (x : X) (f : G → ℝ) :
    (𝔼 h : stabilizer G o, f (a * (s x * h))) =
      𝔼 h : stabilizer G o, f (s (a • x) * h) := by
  let b : stabilizer G o := ⟨(s (a • x))⁻¹ * (a * s x), by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, hs, hs]⟩
  refine Fintype.expect_equiv (Equiv.mulLeft b) _ _ fun h ↦ ?_
  change f _ = f (s (a • x) * ((s (a • x))⁻¹ * (a * s x) * h))
  rw [← mul_assoc (s (a • x)), mul_inv_cancel_left, mul_assoc]

private theorem fiber_average (hs : ∀ x, s x • o = x) (t : G) (f : G → ℝ) :
    (𝔼 h : stabilizer G o, f (s (t • o) * h)) = 𝔼 h : stabilizer G o, f (t * h) := by
  rw [← lift_update hs t o]
  let a : stabilizer G o := ⟨s o, mem_stabilizer_iff.mpr (hs o)⟩
  exact Fintype.expect_equiv (Equiv.mulLeft a) _ _ fun _ ↦ rfl

/-- Feed the table a lift chosen from the observed point using one fixed seed. -/
private def lifted (C : Tables G Y W) (s : X → G) (h : stabilizer G o) : Tables G Y W :=
  { C with init := fun t ↦ C.init (s (t • o) * h) }

private theorem boundary_average (hs : ∀ x, s x • o = x) (C : Tables G Y W)
    (k : ℕ) (t : G) (j : Fin W) :
    (𝔼 h : stabilizer G o, boundary (lifted C s h) k t j) =
      𝔼 h : stabilizer G o, boundary C k (t * h) j := by
  induction k generalizing t j with
  | zero => exact fiber_average hs t (fun g ↦ pureKernel C.init g j)
  | succ k ih =>
    simp only [boundary, step, lifted]
    rw [expect_comm, expect_comm (univ : Finset (stabilizer G o)) (univ : Finset G)]
    refine expect_congr rfl fun g _ ↦ ?_
    rw [expect_sum_comm, expect_sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases he : C.update k i g = j
    · simp only [he, ↓reduceIte, ← mul_assoc]
      exact ih _ _
    · simp [he]

private theorem terminal_average (hs : ∀ x, s x • o = x) (C : Tables G Y W)
    (k : ℕ) (t : G) (y : Y) :
    (𝔼 h : stabilizer G o, terminal (lifted C s h) k t y) =
      𝔼 h : stabilizer G o, terminal C k (t * h) y := by
  let r (h : stabilizer G o) (x : G) :=
    ∑ i, if C.read i (t*x⁻¹) = y then boundary C k (x * h) i else 0
  calc
    _ = 𝔼 h : stabilizer G o, 𝔼 x, r h x := by
      simp only [terminal, finish, r]
      rw [expect_comm, expect_comm (univ : Finset (stabilizer G o)) (univ : Finset G)]
      refine expect_congr rfl fun x _ ↦ ?_
      rw [expect_sum_comm, expect_sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases he : C.read i (t*x⁻¹) = y
      · simp only [lifted, he, ↓reduceIte]
        exact boundary_average hs C k x i
      · simp [lifted, he]
    _ = _ := by
      refine expect_congr rfl fun h _ ↦ ?_
      refine Fintype.expect_equiv (Equiv.mulRight h.val) _ _ fun x ↦ ?_
      change _ = ∑ i, if C.read i (t*h.val*(x*h.val)⁻¹) = y then
        boundary C k (x*h.val) i else 0
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

variable [Fintype Y]

/-- Averaging the initial lift over one public seed recovers the original
risk at each horizon. The seed is fixed for all subsequent updates. -/
theorem risk_uniform_lift (hs : ∀ x, s x • o = x) (C : Tables G Y W)
    (k : ℕ) (ℓ : X → Y → ℝ) :
    (𝔼 h : stabilizer G o, risk (fun t ↦ ℓ (t • o))
      (terminal { C with init := fun t ↦ C.init (s (t • o) * h) } k)) =
      risk (fun t ↦ ℓ (t • o)) (terminal C k) := by
  change (𝔼 h : stabilizer G o, risk (fun t ↦ ℓ (t • o)) (terminal (lifted C s h) k)) = _
  unfold risk
  rw [expect_comm]
  simp_rw [expect_sum_comm, ← expect_mul, terminal_average hs, expect_mul,
    ← expect_sum_comm]
  rw [expect_comm]
  conv_rhs => rw [← Fintype.expect_const (ι := stabilizer G o)
    (𝔼 t, ∑ y, terminal C k t y * ℓ (t • o) y)]
  refine expect_congr rfl fun h _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.mulRight h.val) _ _ fun t ↦ ?_
  simp [mul_smul, mem_stabilizer_iff.mp h.property]

end Lift

variable [Fintype Y] [Fintype X] [Nonempty Y]

/-- Both optimization sets contain a constant tracker and are bounded below
by a common lower bound on the finite loss table. -/
theorem action_bounds (o : X) (hW : 0 < W) (k : ℕ) (ℓ : X → Y → ℝ) :
    let S := {v | ∃ C : Tables G Y W, (∀ g h, g • o = h • o → C.init g = C.init h) ∧
      v = risk (fun g ↦ ℓ (g • o)) (terminal C k)}
    let T := {v | ∃ P : CondKernel G Y, Controlled W k P ∧ v = risk (fun g ↦ ℓ (g • o)) P}
    S.Nonempty ∧ T.Nonempty ∧ ∃ m, m ∈ lowerBounds S ∧ m ∈ lowerBounds T := by
  intro S T
  have hsub : S ⊆ T := by
    rintro v ⟨C, _, rfl⟩
    exact ⟨_, controlled_tables C k, rfl⟩
  let C : Tables G Y W := ⟨fun _ ↦ ⟨0,hW⟩, fun _ i _ ↦ i, fun _ _ ↦ Classical.arbitrary Y⟩
  have hs : S.Nonempty := ⟨_, C, fun _ _ _ ↦ rfl, rfl⟩
  obtain ⟨m, hm⟩ := (Set.finite_range (Function.uncurry ℓ)).bddBelow
  have ht : m ∈ lowerBounds T := by
    rintro _ ⟨P, hp, rfl⟩
    have hc : IsChannel P := by
      apply convexHull_min _ channel_convex hp
      rintro _ ⟨B, rfl⟩
      exact finish_channel _ (boundary_channel B k)
    unfold risk
    conv_lhs => rw [← Fintype.expect_const (ι := G) m]
    refine expect_le_expect fun g _ ↦ ?_
    calc
      m = ∑ y, P g y * m := by rw [← sum_mul, hc.2, one_mul]
      _ ≤ _ := sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hm ⟨(g • o, y), rfl⟩) (hc.1 g y)
  exact ⟨hs, hs.mono hsub, m, fun _ hv ↦ ht (hsub hv), ht⟩

variable [IsPretransitive G X]

/-- The optimum with an observed initial point equals the group optimum at
each horizon of `k + 1` uniform multipliers with a free last read. A fixed
choice of lift is sufficient for the infimum, since a uniform choice recovers
the original average and mixtures of fixed choices cannot improve it. -/
theorem action_optimum (o : X) (hW : 0 < W) (k : ℕ) (ℓ : X → Y → ℝ) :
    sInf {v | ∃ C : Tables G Y W, (∀ g h, g • o = h • o → C.init g = C.init h) ∧
        v = risk (fun g ↦ ℓ (g • o)) (terminal C k)} =
      optimalRisk W k (fun g : G ↦ ℓ (g • o)) := by
  obtain ⟨hs, ht, m, hms, hmt⟩ := action_bounds (G := G) o hW k ℓ
  let S := {v | ∃ C : Tables G Y W, (∀ g h, g • o = h • o → C.init g = C.init h) ∧
    v = risk (fun g ↦ ℓ (g • o)) (terminal C k)}
  let L (g : G) := ℓ (g • o)
  choose s hsec using fun x : X ↦ exists_smul_eq G o x
  apply le_antisymm
  · refine le_csInf ht ?_
    rintro v ⟨P, hp, rfl⟩
    have hconv : Convex ℝ {A : CondKernel G Y | sInf S ≤ risk L A} := by
      intro A ha B hb a b h₁ h₂ hab
      change sInf S ≤ risk L (a • A + b • B)
      have he : risk L (a • A + b • B) = a * risk L A + b * risk L B := by
        simp only [risk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          sum_add_distrib, ← mul_sum, expect_add_distrib, ← mul_expect]
      rw [he]
      calc
        sInf S = a * sInf S + b * sInf S := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha h₁) (mul_le_mul_of_nonneg_left hb h₂)
    apply convexHull_min _ hconv hp
    rintro _ ⟨C, rfl⟩
    change sInf S ≤ risk (fun g ↦ ℓ (g • o)) (terminal C k)
    rw [← risk_uniform_lift hsec C k ℓ]
    conv_lhs => rw [← Fintype.expect_const (ι := stabilizer G o) (sInf S)]
    refine expect_le_expect fun h _ ↦ ?_
    exact csInf_le ⟨m, hms⟩ ⟨lifted C s h, fun g g' hgg ↦ by simp [lifted, hgg], rfl⟩
  · refine le_csInf hs ?_
    rintro v ⟨C, _, rfl⟩
    exact csInf_le ⟨m, hmt⟩ ⟨_, controlled_tables C k, rfl⟩

/-- The limiting average risk on the transitive world is the single-sketch
benchmark for the lifted loss. -/
theorem action_limit (o : X) (hW : 0 < W) (ℓ : X → Y → ℝ)
    (hℓ : ∀ x y, ℓ x y ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k ↦ sInf {v | ∃ C : Tables G Y W,
      (∀ g h, g • o = h • o → C.init g = C.init h) ∧
      v = risk (fun g ↦ ℓ (g • o)) (terminal C k)}) atTop
      (𝓝 (sketchRisk W (fun g : G ↦ ℓ (g • o)))) := by
  simp_rw [action_optimum o hW]
  exact limiting_risk hW _ (fun g ↦ hℓ (g • o))

end GroupTracking.Tracking
