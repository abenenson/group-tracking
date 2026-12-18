import GroupTracking

/-! ## Headlines -/

#print axioms GroupTracking.Switches.squared_tally_limit
#print axioms GroupTracking.Switches.named_error_limit
#print axioms GroupTracking.Switches.named_lookup_limit
#print axioms GroupTracking.Switches.tally_coverage_limit
#print axioms GroupTracking.Switches.full_tally_iff

/-! ## Supporting -/

#print axioms GroupTracking.Switches.anonymous_count_update
#print axioms GroupTracking.Switches.tally
#print axioms GroupTracking.Switches.timeline
#print axioms GroupTracking.Switches.stateKernel
#print axioms GroupTracking.Switches.squaredScores
#print axioms GroupTracking.Switches.namedErrors
#print axioms GroupTracking.Switches.namedLookups
#print axioms GroupTracking.Switches.tallyCoverages
#print axioms GroupTracking.Switches.causal_const
#print axioms GroupTracking.Switches.squared_nonempty
#print axioms GroupTracking.Switches.named_nonempty
#print axioms GroupTracking.Switches.squared_bdd
#print axioms GroupTracking.Switches.named_bdd
#print axioms GroupTracking.Switches.stateKernel_row
#print axioms GroupTracking.Switches.stateKernel_joint
#print axioms GroupTracking.Switches.stateKernel_pos_iff
#print axioms GroupTracking.Switches.stateKernel_channel
#print axioms GroupTracking.Switches.real_readout_eq
#print axioms GroupTracking.Switches.safe_iff_state_support
#print axioms GroupTracking.Switches.tallyCoverages_iff
#print axioms GroupTracking.Switches.named_lookup_eq
#print axioms GroupTracking.Switches.causal_state_terminal
#print axioms GroupTracking.Switches.sweeps_to_controlled
#print axioms GroupTracking.Switches.linear_to_sweeps
#print axioms GroupTracking.Switches.causal_loss_lower
#print axioms GroupTracking.Switches.final_expect
#print axioms GroupTracking.Switches.seed_inf
#print axioms GroupTracking.Switches.seed_sup
#print axioms GroupTracking.Switches.safe_positive_seed
#print axioms GroupTracking.Switches.linear_squared_bound
#print axioms GroupTracking.Switches.linear_squared_attained
#print axioms GroupTracking.Switches.linear_named_error_bound
#print axioms GroupTracking.Switches.linear_named_error_attained
#print axioms GroupTracking.Switches.linear_named_lookup_bound
#print axioms GroupTracking.Switches.linear_named_lookup_attained
#print axioms GroupTracking.Switches.linear_tally_bound
#print axioms GroupTracking.Switches.linear_tally_attained
#print axioms GroupTracking.Switches.squared_tally_bounds
#print axioms GroupTracking.Switches.named_error_bounds
#print axioms GroupTracking.Switches.named_lookup_bounds
#print axioms GroupTracking.Switches.tally_coverage_bounds
#print axioms GroupTracking.Switches.residual_limit

#print axioms GroupTracking.Switches.lookups_nonempty
#print axioms GroupTracking.Switches.coverages_nonempty
#print axioms GroupTracking.Switches.lookups_bdd
#print axioms GroupTracking.Switches.coverages_bdd

namespace GroupTracking.Switches.Examples
open GroupTracking.Contraction.Stream GroupTracking.Contraction Finset
open scoped BigOperators

/-! ## Non-vacuity -/

/-- One bit can store the initial word and then the updated tally. -/
theorem zero_squared_full : (0 : ℝ) ∈ squaredScores 1 1 0 := by
  let e : Cube 1 ≃ Fin (2 ^ 1) := Fintype.equivFinOfCardEq (by
    simp [Cube, Bits, ZMod.card])
  let p : Cube 1 → Masks 1 0 → Unit → ℝ := fun x u _ ↦ (tally (final x u)).val
  let f (x : Cube 1) (a : ZMod 2) :=
    tally (final x ((timeline 1 0 Unit).symm (a, ())).1)
  refine ⟨p, ?_, by simp [p]⟩
  refine ⟨e, fun z _ ↦ ((f (e.symm z.1) z.2).val : ℝ), ?_, ?_⟩
  · exact ⟨fun z ↦ f (e.symm z.1) z.2, fun i _ ↦ (i.val : ℝ), fun _ _ ↦ rfl⟩
  · intro x a y
    change Unit at y
    cases y
    simp [onTape, Function.uncurry, p, f]

/-- With one bit a safe answer is available at every history. -/
theorem one_coverage_full : (1 : ℝ) ∈ tallyCoverages 1 1 0 := by
  let f : Cube 1 → Unit → Option (Fin 2) := fun x _ ↦ some (tally x)
  have hf : LinearSketch 1 f :=
    ⟨LinearMap.id, fun x ↦ f (Multiplicative.ofAdd x), fun _ ↦ rfl⟩
  refine ⟨_, linear_to_sweeps hf, ?_, ?_⟩
  · exact fun _ _ _ h ↦ Option.some.inj h
  · simp [f]

open Filter Topology

/-- Below half memory the limiting coverage vanishes. -/
theorem four_one :
    Tendsto (fun k ↦ sSup (tallyCoverages 4 1 k)) atTop (𝓝 0) := by
  simpa using tally_coverage_limit (show 1 ≤ 4 by decide)

/-- At exactly half memory, the two pair parities cover a quarter of the words. -/
theorem four_two :
    Tendsto (fun k ↦ sSup (tallyCoverages 4 2 k)) atTop (𝓝 (1/4)) := by
  convert tally_coverage_limit (show 2 ≤ 4 by decide) using 2
  norm_num

/-- One remaining pair gives coverage one half. -/
theorem four_three :
    Tendsto (fun k ↦ sSup (tallyCoverages 4 3 k)) atTop (𝓝 (1/2)) := by
  convert tally_coverage_limit (show 3 ≤ 4 by decide) using 2
  norm_num

/-- Empty sweeps still permit the exact empty tally. -/
theorem empty_full (k : ℕ) : (1 : ℝ) ∈ tallyCoverages 0 0 k :=
  (full_tally_iff 0 0 k).2 le_rfl

/-- Without any stored bit, the uniform named value has limiting error one half. -/
theorem no_memory :
    Tendsto (fun k ↦ sInf (namedErrors 4 0 k)) atTop (𝓝 (1/2)) := by
  convert named_error_limit (show 0 ≤ 4 by decide) using 2
  norm_num

/-! ## Controls -/

/-- Correctness at a single history cannot replace global safety. A constant
zero answer has no lookups and is correct on the unchanged zero word. -/
theorem pointwise_control :
    ∃ p : Cube 1 → Masks 1 0 → Fin 1 → Option (ZMod 2),
      Causal (sweeps 1 0 (Fin 1)) (fun _ ↦ 1) (onTape p) ∧
      (∀ x m i, p x m i ≠ none) ∧
      p 1 1 0 = some ((final (1 : Cube 1) (1 : Masks 1 0)).toAdd 0) ∧
      ¬ GroupTracking.Contraction.Safety.Safe (fun (h : Cube 1 × Masks 1 0) i ↦ (final h.1 h.2).toAdd i)
        (fun h i ↦ p h.1 h.2 i) := by
  refine ⟨fun _ _ _ ↦ some 0, causal_const _ _ (fun _ ↦ one_pos) _,
    fun _ _ _ ↦ by simp, by decide, ?_⟩
  intro h
  have hf := h (Multiplicative.ofAdd (fun _ ↦ 1), 1) 0 0 rfl
  exact (by decide : (final (Multiplicative.ofAdd fun _ ↦ 1 : Cube 1)
    (1 : Masks 1 0)).toAdd 0 ≠ 0) hf

private theorem one_state {Q A : Type} [Fintype Q] [Nonempty Q]
    {p : Cube 1 → Masks 1 0 → Q → A}
    (hp : Causal (sweeps 1 0 Q) (fun _ ↦ 2^0) (onTape p)) (x : Cube 1) (m : Masks 1 0)
    (q : Q) : p x m q = p 1 1 q := by
  obtain ⟨s, d, _, h⟩ := sweeps_to_controlled hp
  have : Subsingleton (Fin (2^0)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [h, h, Subsingleton.elim (s x m) (s 1 1)]

/-- With one state the final count cannot always be recovered after one flip. -/
theorem zero_not_squared : (0 : ℝ) ∉ squaredScores 1 0 0 := by
  rintro ⟨p, hp, hv⟩
  have hc (x m) := one_state hp x m ()
  have hz := (expect_eq_zero_iff_of_nonneg (s := univ) fun _ _ ↦
      expect_nonneg fun _ _ ↦ sq_nonneg _).1 hv.symm
  have h0 := (expect_eq_zero_iff_of_nonneg (s := univ) fun _ _ ↦ sq_nonneg _).1
    (hz 1 (mem_univ _)) 1 (mem_univ _)
  have h1 := (expect_eq_zero_iff_of_nonneg (s := univ) fun _ _ ↦ sq_nonneg _).1
    (hz (Multiplicative.ofAdd fun _ ↦ 1) (mem_univ _)) 1 (mem_univ _)
  have t0 : (tally (final (1 : Cube 1) (1 : Masks 1 0))).val = 0 := by decide
  have t1 : (tally (final (Multiplicative.ofAdd fun _ ↦ (1 : ZMod 2) : Cube 1)
      (1 : Masks 1 0))).val = 1 := by decide
  rw [t0, hc] at h0
  rw [t1, hc] at h1
  have a := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  have b := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  push_cast at a b
  linarith

/-- A safe one-state rule cannot avoid all named lookups. -/
theorem zero_not_lookups : (0 : ℝ) ∉ namedLookups 1 0 0 := by
  rintro ⟨p, hp, hs, hv⟩
  have hc (x m i) : p x m i = p 1 1 0 :=
    (one_state hp x m i).trans (congrArg _ (Subsingleton.elim i 0))
  cases ha : p 1 1 0 with
  | none =>
    have h (x m i) := (hc x m i).trans ha
    simp [h] at hv
  | some a =>
    have h (x : Cube 1) := hs (x,1) 0 a ((hc x 1 0).trans ha)
    have he := (h 1).trans (h (Multiplicative.ofAdd fun _ ↦ 1)).symm
    exact (by decide : (final (1 : Cube 1) (1 : Masks 1 0)).toAdd 0 ≠
      (final (Multiplicative.ofAdd fun _ ↦ 1 : Cube 1) (1 : Masks 1 0)).toAdd 0) he

/-- A safe one-state rule cannot always answer the tally. -/
theorem one_not_coverage : (1 : ℝ) ∉ tallyCoverages 1 0 0 := by
  rintro ⟨p, hp, hs, hv⟩
  cases ha : p 1 1 () with
  | none =>
    have h (x m) := (one_state hp x m ()).trans ha
    simp [h] at hv
  | some a =>
    have h (x : Cube 1) := hs (x,1) () a ((one_state hp x 1 ()).trans ha)
    have he := (h 1).trans (h (Multiplicative.ofAdd fun _ ↦ 1)).symm
    exact (by decide : tally (final (1 : Cube 1) (1 : Masks 1 0)) ≠
      tally (final (Multiplicative.ofAdd fun _ ↦ 1 : Cube 1) (1 : Masks 1 0))) he

end GroupTracking.Switches.Examples

#print axioms GroupTracking.Switches.Examples.zero_squared_full
#print axioms GroupTracking.Switches.Examples.zero_not_squared
#print axioms GroupTracking.Switches.Examples.one_coverage_full
#print axioms GroupTracking.Switches.Examples.zero_not_lookups
#print axioms GroupTracking.Switches.Examples.one_not_coverage
#print axioms GroupTracking.Switches.Examples.four_one
#print axioms GroupTracking.Switches.Examples.four_two
#print axioms GroupTracking.Switches.Examples.four_three
#print axioms GroupTracking.Switches.Examples.empty_full
#print axioms GroupTracking.Switches.Examples.no_memory
#print axioms GroupTracking.Switches.Examples.pointwise_control
