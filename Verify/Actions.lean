import GroupTracking.Tracking.Actions
import GroupTracking.Tracking.Witness
import Mathlib.Data.Fintype.Perm

/-! ## Headlines -/

#print axioms GroupTracking.Tracking.uniform_lift
#print axioms GroupTracking.Tracking.lift_update
#print axioms GroupTracking.Tracking.action_optimum
#print axioms GroupTracking.Tracking.action_limit
#print axioms GroupTracking.Tracking.five_states
#print axioms GroupTracking.Tracking.five_states_run
#print axioms GroupTracking.Tracking.quotient_constant
#print axioms GroupTracking.Tracking.no_decoder

/-! ## Supporting -/

#print axioms GroupTracking.Tracking.risk_uniform_lift
#print axioms GroupTracking.Tracking.action_bounds
#print axioms GroupTracking.Tracking.Pairs
#print axioms GroupTracking.Tracking.permute
#print axioms GroupTracking.Tracking.card_pairs

namespace GroupTracking.Tracking.Examples
open GroupTracking.Contraction MulAction
open scoped BigOperators Classical

/-! ## Non-vacuity -/

/-- A cyclic action on three points with three outputs and two states. -/
theorem cyclic_optimum (k : ℕ) :
    let G := Multiplicative (ZMod 3)
    let ℓ := fun x y : G ↦ if x = y then (0 : ℝ) else 1
    sInf {v | ∃ C : Tables G G 2, (∀ g h, g • (1:G) = h • (1:G) → C.init g = C.init h) ∧
      v = risk (fun g ↦ ℓ (g • (1:G))) (terminal C k)} =
      optimalRisk 2 k (fun g : G ↦ ℓ (g • (1:G))) := by
  intro G ℓ
  exact action_optimum (G := Multiplicative (ZMod 3)) (1 : G) (by decide : 0 < 2) k ℓ

/-- Two states and zero-one loss for the action on three points. The
stabilizer of zero contains both the identity and the swap of one and two. -/
theorem permutation_optimum (k : ℕ) :
    let G := Equiv.Perm (Fin 3)
    let ℓ := fun x y : Fin 3 ↦ if x = y then (0 : ℝ) else 1
    sInf {v | ∃ C : Tables G (Fin 3) 2,
      (∀ g h, g • (0 : Fin 3) = h • (0 : Fin 3) → C.init g = C.init h) ∧
      v = risk (fun g ↦ ℓ (g • (0 : Fin 3))) (terminal C k)} =
      optimalRisk 2 k (fun g : G ↦ ℓ (g • (0 : Fin 3))) := by
  intro G ℓ
  exact action_optimum (G := Equiv.Perm (Fin 3)) (0 : Fin 3) (by decide : 0 < 2) k ℓ

/-- The fiber need not be a singleton. A transposition gives a section of
the action of the permutation group on three points. -/
theorem permutation_lift (f : Equiv.Perm (Fin 3) → ℝ) :
    (𝔼 x : Fin 3, 𝔼 h : stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3),
      f (Equiv.swap 0 x * h)) = 𝔼 g, f g := by
  convert uniform_lift (G := Equiv.Perm (Fin 3)) (X := Fin 3)
    (s := fun x ↦ Equiv.swap 0 x) (o := 0) (fun x ↦ Equiv.swap_apply_left 0 x) f using 1
  congr 3
  funext x
  congr 2
  exact Subsingleton.elim _ _

/-- Keeping the entire pair does give an autonomous ten-state statistic. -/
theorem ten_state_decoder :
    ∃ f : Pairs → Fin 10,
      (∀ g, ∃ u : Fin 10 → Fin 10, ∀ p, f (permute g p) = u (f p)) ∧
      ∃ d : Fin 10 → Fin 5, ∀ p, d (f p) ∈ p.val := by
  let e := Fintype.equivFinOfCardEq card_pairs
  obtain ⟨init, hi, _⟩ := five_states
  refine ⟨e, fun g ↦ ⟨fun j ↦ e (permute g (e.symm j)), fun p ↦ ?_⟩,
    init ∘ e.symm, fun p ↦ ?_⟩
  · simp
  · simpa using hi p

/-! ## Controls -/

/-- Tracking one member cannot be implemented by an equivariant choice
of a representative from the current pair. -/
theorem no_equivariant_choice :
    ¬ ∃ f : Pairs → Fin 5, (∀ p, f p ∈ p.val) ∧
      ∀ (g : Equiv.Perm (Fin 5)) p, f (permute g p) = g (f p) := by
  rintro ⟨f, hf, hu⟩
  exact no_decoder (by decide : 5 < 10) f (fun g ↦ ⟨g, hu g⟩) ⟨id, hf⟩

/-- Distinct initial products can represent the same observed point. -/
theorem different_lifts :
    ∃ g h : Equiv.Perm (Fin 3), g ≠ h ∧ g • (0 : Fin 3) = h • (0 : Fin 3) := by
  exact ⟨1, Equiv.swap 1 2, by decide, by decide⟩

end GroupTracking.Tracking.Examples
#print axioms GroupTracking.Tracking.Examples.cyclic_optimum
#print axioms GroupTracking.Tracking.Examples.permutation_optimum
#print axioms GroupTracking.Tracking.Examples.permutation_lift
#print axioms GroupTracking.Tracking.Examples.ten_state_decoder
#print axioms GroupTracking.Tracking.Examples.no_equivariant_choice
#print axioms GroupTracking.Tracking.Examples.different_lifts
