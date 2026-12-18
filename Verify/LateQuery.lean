import GroupTracking.Switches.Timing

/-!
# The timing of a named query matters

Two switches undergo one complete sweep. A two-state controller can track
either switch chosen in advance. Revealing the query at the end requires
distinguishing all four initial words, even on the sweep with no flips.
-/

namespace GroupTracking.Switches.Examples
open GroupTracking.Contraction.Stream GroupTracking.Contraction

/-- A preselected coordinate needs only one stored bit throughout the sweep. -/
theorem fixed_query_causal (i : Fin 2) :
    Causal (sweeps 2 0 Unit) (fun _ ↦ 2)
      (onTape fun x m (_ : Unit) ↦ (final x m).toAdd i) := by
  let L : Bits 2 →ₗ[ZMod 2] Bits 1 := LinearMap.pi fun _ ↦ LinearMap.proj i
  have h : LinearSketch 1 (fun (t : Cube 2) (_ : Unit) ↦ t.toAdd i) :=
    ⟨L, fun v _ ↦ v 0, fun _ ↦ rfl⟩
  exact linear_to_sweeps (k := 0) h

/-- One stored bit cannot answer every coordinate query revealed after the sweep. -/
theorem late_query_not_causal :
    ¬ Causal (sweeps 2 0 (Fin 2)) (fun _ ↦ 2)
      (onTape fun x m (i : Fin 2) ↦ (final x m).toAdd i) := by
  intro hp
  have hc := causal_all_cuts hp
  obtain ⟨e, d, hd⟩ := hc.1
  have hinj : Function.Injective e := by
    intro x y he
    apply Multiplicative.toAdd.injective
    funext i
    let tape := timeline 2 0 (Fin 2) (1, i)
    have heq := (hd x tape).trans ((congrArg (fun j ↦ d j tape) he).trans (hd y tape).symm)
    simpa [tape, onTape, final] using heq
  have hcard := Fintype.card_le_of_injective e hinj
  norm_num [Cube, Bits, Fintype.card_fun, ZMod.card] at hcard

end GroupTracking.Switches.Examples

#print axioms GroupTracking.Switches.Examples.fixed_query_causal
#print axioms GroupTracking.Switches.Examples.late_query_not_causal
