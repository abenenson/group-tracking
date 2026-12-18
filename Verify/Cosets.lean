import GroupTracking.Tracking.Variation
import Mathlib.Data.Fintype.Perm

/-!
# Coset sketches on three letters

The image of zero under a permutation identifies one of three left cosets.
Its stabilizer fails the normality test. A separate one-state controller
looks only at the last multiplier.
-/

namespace GroupTracking.Tracking.Examples
open GroupTracking.Contraction
open scoped BigOperators
noncomputable section

/-- The permutation group on three symbols. -/
abbrev S₃ := Equiv.Perm (Fin 3)

/-- The subgroup of permutations fixing zero. -/
def fixesZero : Subgroup S₃ := MulAction.stabilizer S₃ (0 : Fin 3)

/-- The action of the running product on the distinguished symbol. -/
def imageZero (g : S₃) : Fin 3 := g 0

/-- The sole state carries no information. The last multiplier acts on zero. -/
def lastOnly : Tables S₃ (Fin 3) 1 where
  init _ := 0
  update _ _ _ := 0
  read _ g := imageZero g

/-- The three possible images are the three states of the coset sketch. -/
theorem fixesZero_index : fixesZero.index = 3 := by
  rw [fixesZero, MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Two transpositions give different results in opposite orders. -/
theorem swaps_do_not_commute :
    (Equiv.swap 0 1 : S₃) * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  intro h
  have he := congrArg imageZero h
  exact (by decide : imageZero ((Equiv.swap 0 1 : S₃) * Equiv.swap 1 2) ≠
    imageZero (Equiv.swap 1 2 * Equiv.swap 0 1)) he

/-- Conjugating the swap of one and two by the swap of zero and one
produces a permutation moving zero. -/
theorem fixesZero_not_normal : ¬ fixesZero.Normal := by
  intro hn
  have hm : (Equiv.swap 1 2 : S₃) ∈ fixesZero := by
    change (Equiv.swap 1 2 : S₃) 0 = 0
    decide
  have hc := hn.conj_mem _ hm (Equiv.swap 0 1)
  have hmove : (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ : S₃) 0 ≠ 0 := by
    decide
  exact hmove hc

/-- A new left multiplier acts directly on the stored symbol. -/
theorem imageZero_update (g t : S₃) : imageZero (g * t) = g (imageZero t) := by
  rfl

/-- The fibers are exactly the left cosets of the non-normal stabilizer. -/
theorem imageZero_eq_iff (t u : S₃) : imageZero t = imageZero u ↔ t⁻¹ * u ∈ fixesZero := by
  change t 0 = u 0 ↔ t.symm (u 0) = 0
  rw [Equiv.symm_apply_eq, eq_comm]

/-- The sketch uses the stabilizer of zero, of index three. -/
theorem imageZero_sketch : Sketch 3 imageZero := by
  refine ⟨fixesZero, fixesZero_index.le, fun t j hj ↦ ?_⟩
  exact congrArg t (show j 0 = 0 from hj)

/-- The same three symbols suffice at every horizon. -/
theorem imageZero_controlled (k : ℕ) : Controlled 3 k (pureKernel imageZero) := by
  exact sketch_attainable imageZero_sketch k

/-- The contamination bound gives one mixture valid at all six permutations. -/
theorem imageZero_tv (k : ℕ) :
    ∃ δ ∈ Set.Icc (0 : ℝ) (min 1 (Real.sqrt 3 * rate 3 ^ k)),
      ∃ Q R, Mixture (Sketch 3) Q ∧ IsChannel R ∧
        (∀ t y, pureKernel imageZero t y = (1-δ) * Q t y + δ * R t y) ∧
        ∀ t, (∑ y, |pureKernel imageZero t y - Q t y|) / 2 ≤ δ := by
  simpa using coset_tv_of_contamination (by decide : 0 < 3) (imageZero_controlled k)

/-- Even with one state the final read can produce all three outputs. -/
theorem lastOnly_surjective : Function.Surjective (lastOnly.read 0) := by
  intro y
  exact ⟨Equiv.swap 0 y, Equiv.swap_apply_left 0 y⟩

/-- The last-multiplier rule is an actual one-state channel. -/
theorem lastOnly_controlled (k : ℕ) : Controlled 1 k (terminal lastOnly k) := by
  exact controlled_tables lastOnly k

/-- Width one admits an exact public mixture, including at a single update. -/
theorem lastOnly_mixture (k : ℕ) : Mixture (Sketch 1) (terminal lastOnly k) := by
  exact one_state_mixture (lastOnly_controlled k)

end
end GroupTracking.Tracking.Examples

#print axioms GroupTracking.Tracking.Examples.fixesZero
#print axioms GroupTracking.Tracking.Examples.imageZero
#print axioms GroupTracking.Tracking.Examples.lastOnly
#print axioms GroupTracking.Tracking.Examples.fixesZero_index
#print axioms GroupTracking.Tracking.Examples.swaps_do_not_commute
#print axioms GroupTracking.Tracking.Examples.fixesZero_not_normal
#print axioms GroupTracking.Tracking.Examples.imageZero_update
#print axioms GroupTracking.Tracking.Examples.imageZero_eq_iff
#print axioms GroupTracking.Tracking.Examples.imageZero_sketch
#print axioms GroupTracking.Tracking.Examples.imageZero_controlled
#print axioms GroupTracking.Tracking.Examples.imageZero_tv
#print axioms GroupTracking.Tracking.Examples.lastOnly_surjective
#print axioms GroupTracking.Tracking.Examples.lastOnly_controlled
#print axioms GroupTracking.Tracking.Examples.lastOnly_mixture
