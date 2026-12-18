module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Switches.Timing

/-!
# Exact tally tracking with full coverage

`full_tally_iff` shows that named flips require memory for the whole initial
word if every tally must be returned. The input in `anonymous_count_update`
instead reports the signed change in the tally itself.
-/

@[expose] public noncomputable section
namespace GroupTracking.Switches
open GroupTracking.Contraction Finset
open scoped BigOperators

variable {n b : ℕ}
open GroupTracking.Contraction.Stream

variable {k : ℕ}

private theorem full_answers {p : Cube n → Masks n k → Unit → Option (Fin (n + 1))}
    (hs : Safety.Safe (fun (h : Cube n × Masks n k) _ ↦ tally (final h.1 h.2))
      (fun h q ↦ p h.1 h.2 q))
    (hc : (1 : ℝ) = 𝔼 x, 𝔼 u, if (p x u ()).isSome then (1 : ℝ) else 0)
    (x : Cube n) (u : Masks n k) : p x u () = some (tally (final x u)) := by
  cases he : p x u () with
  | some a => exact congrArg some (hs (x, u) () a he).symm
  | none =>
    have hle (y : Cube n) (v : Masks n k) :
        (if (p y v ()).isSome then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
    exfalso
    apply (not_lt_of_ge hc.le)
    refine expect_lt (fun y _ ↦ expect_le univ_nonempty fun v _ ↦ hle y v)
      ⟨x, mem_univ _, ?_⟩
    exact expect_lt (fun v _ ↦ hle x v) ⟨u, mem_univ _, by simp [he]⟩

private theorem tally_one_iff (x : Cube n) : tally x = tally (1 : Cube n) ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg tally h⟩
  have he := congrArg Fin.val h
  have hz : (1 : Cube n).toAdd = (0 : Bits n) := rfl
  simp only [tally, hz, Pi.zero_apply, zero_ne_one, filter_false, card_empty,
    card_eq_zero, filter_eq_empty_iff] at he
  apply Multiplicative.toAdd.injective
  funext i
  exact ((by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ (he (mem_univ i)))

private theorem initial_cut {T : Tape} {A X : Type} {p : X → T.Input → A}
    (hp : Causal T (fun _ ↦ 2 ^ b) p) : OneCut (2 ^ b) p := by
  have h := causal_all_cuts hp
  cases T with
  | last C => exact h
  | more B T => exact h.1

private theorem full_lower (h : (1 : ℝ) ∈ tallyCoverages n b k) : n ≤ b := by
  obtain ⟨p, hp, hs, hc⟩ := h
  obtain ⟨e, d, hd⟩ := initial_cut hp
  have hinj : Function.Injective e := by
    intro x y he
    let u : Masks n k := fun j ↦ if 0 = j then x⁻¹ else 1
    have hu : (∏ j, u j) = x⁻¹ := by simp [u]
    have hxy : onTape p x (timeline n k Unit (u, ())) =
        onTape p y (timeline n k Unit (u, ())) := by rw [hd, hd, he]
    simp only [onTape, Equiv.symm_apply_apply, Function.uncurry_apply_pair] at hxy
    rw [full_answers hs hc x u, full_answers hs hc y u, Option.some.injEq,
      final, final, hu, inv_mul_cancel] at hxy
    exact (inv_mul_eq_one.mp ((tally_one_iff _).mp hxy.symm))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [Cube, Bits, Fintype.card_fun, ZMod.card] using Fintype.card_le_of_injective e hinj

private theorem padded_tally (hb : n ≤ b) :
    LinearSketch b (fun (x : Cube n) (_ : Unit) ↦ some (tally x)) := by
  let L : Bits n →ₗ[ZMod 2] Bits b := LinearMap.pi fun j ↦
    if h : j.val < n then LinearMap.proj (⟨j.val, h⟩ : Fin n) else 0
  let read (v : Bits b) : Cube n := Multiplicative.ofAdd fun i ↦ v (Fin.castLE hb i)
  have hid (x : Cube n) : read (L x.toAdd) = x := by
    apply Multiplicative.toAdd.injective
    funext i
    change L x.toAdd (Fin.castLE hb i) = x.toAdd i
    simp [L, i.isLt]
  exact ⟨L, fun v _ ↦ some (tally (read v)), fun x ↦ by simp [hid]⟩

/-- At any positive number of complete sweeps, safe coverage one is possible
exactly when the state budget can store all `n` bits. -/
theorem full_tally_iff (n b k : ℕ) : (1 : ℝ) ∈ tallyCoverages n b k ↔ n ≤ b := by
  refine ⟨full_lower, fun hb ↦ ?_⟩
  refine ⟨fun x u _ ↦ some (tally (final x u)), linear_to_sweeps (padded_tally hb), ?_, ?_⟩
  · exact fun _ _ _ ha ↦ Option.some.inj ha
  · simp

/-- Given the signed count change, the tally itself suffices as the state. -/
theorem anonymous_count_update (n : ℕ) :
    ∃ update : Fin (n+1) → ℤ → Fin (n+1),
      ∀ x y : Cube n, update (tally x) ((tally y).val - ((tally x).val : ℤ)) = tally y := by
  refine ⟨fun z d ↦ Fin.ofNat (n + 1) ((z.val : ℤ) + d).toNat, ?_⟩
  intro x y
  apply Fin.ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt (tally y).isLt]

end GroupTracking.Switches
