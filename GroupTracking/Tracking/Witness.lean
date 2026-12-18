module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-!
# Following a member of an unordered pair

A tracker can store one member and follow its image under each permutation.
The stored member can depend on the history even when the current pair is fixed.
Five states suffice for this strategy. We make no claim of optimality at five.
-/

@[expose] public section
namespace GroupTracking.Tracking

/-- The possible worlds are the two-element subsets of five symbols. -/
abbrev Pairs := {p : Finset (Fin 5) // p.card = 2}

/-- Apply the same permutation to both members. -/
def permute (g : Equiv.Perm (Fin 5)) (p : Pairs) : Pairs :=
  ⟨p.val.map g.toEmbedding, (Finset.card_map _).trans p.property⟩

/-- There are ten possible current pairs. -/
theorem card_pairs : Fintype.card Pairs = 10 := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Set.powersetCard (Fin 5) 2) = 10
  rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- Start with either member and follow it. This gives a five-state strategy
without asserting that five is optimal. -/
theorem five_states : ∃ init : Pairs → Fin 5, (∀ p, init p ∈ p.val) ∧
    ∀ (g : Equiv.Perm (Fin 5)) p i, i ∈ p.val → g i ∈ (permute g p).val := by
  have h (p : Pairs) : p.val.Nonempty := Finset.card_pos.mp (by rw [p.property]; decide)
  exact ⟨fun p ↦ (h p).choose, fun p ↦ (h p).choose_spec,
    fun g _ _ hi ↦ Finset.mem_map_of_mem g.toEmbedding hi⟩

/-- One initialization works for every horizon. Reading the permutations
from left to right, the stored symbol stays in the current pair. -/
theorem five_states_run : ∃ init : Pairs → Fin 5,
    ∀ (p : Pairs) (w : List (Equiv.Perm (Fin 5))),
      w.foldl (fun i g ↦ g i) (init p) ∈ (w.foldl (fun q g ↦ permute g q) p).val := by
  obtain ⟨init, hi, step⟩ := five_states
  have run (p : Pairs) (i : Fin 5) (h : i ∈ p.val) (w : List (Equiv.Perm (Fin 5))) :
      w.foldl (fun j g ↦ g j) i ∈ (w.foldl (fun q g ↦ permute g q) p).val := by
    induction w generalizing p i with
    | nil => exact h
    | cons g w ih => exact ih _ _ (step g p i h)
  exact ⟨init, fun p w ↦ run p _ (hi p) w⟩

private theorem permute_eq_smul (g : Equiv.Perm (Fin 5)) (p : Set.powersetCard (Fin 5) 2) :
    permute g p = g • p := by
  apply Subtype.ext
  exact Finset.map_eq_image g.toEmbedding p.val

open scoped Pointwise in
/-- A deterministic statistic updated from its old value and the permutation
is constant if it has fewer than ten values. By Rudio's theorem, translates
of any nonempty proper fiber would separate two pairs with the same value. -/
theorem quotient_constant {m : ℕ} (hm : m < 10) (f : Pairs → Fin m)
    (hf : ∀ g, ∃ u : Fin m → Fin m, ∀ p, f (permute g p) = u (f p)) :
    ∀ p q, f p = f q := by
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [card_pairs, Fintype.card_fin]; exact hm)
  have : MulAction.IsPreprimitive (Equiv.Perm (Fin 5)) (Set.powersetCard (Fin 5) 2) :=
    Set.powersetCard.isPreprimitive_perm (by decide) (by simp) (by simp)
  intro p q
  by_contra hpq
  let A : Set (Set.powersetCard (Fin 5) 2) := {x | f x = f q}
  have hA : A ≠ Set.univ := by
    intro h
    apply hpq
    change (p : Set.powersetCard (Fin 5) 2) ∈ A
    rw [h]
    exact Set.mem_univ _
  obtain ⟨g, ha, hb⟩ := MulAction.IsPreprimitive.exists_mem_smul_and_notMem_smul
    (G := Equiv.Perm (Fin 5)) (Set.toFinite A) ⟨q, rfl⟩ hA hab
  obtain ⟨u, hu⟩ := hf g⁻¹
  have h (x : Set.powersetCard (Fin 5) 2) : x ∈ g • A ↔ u (f x) = f q := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change f (g⁻¹ • x) = f q ↔ _
    have hx : f (g⁻¹ • x) = u (f x) :=
      (congrArg f (permute_eq_smul g⁻¹ x)).symm.trans (hu x)
    rw [hx]
  apply hb
  apply (h b).mpr
  rw [← he]
  exact (h a).mp ha

/-- No decoder of such a statistic can always name a member. In particular
it would have to name the same member for two disjoint pairs. -/
theorem no_decoder {m : ℕ} (hm : m < 10) (f : Pairs → Fin m)
    (hf : ∀ g, ∃ u : Fin m → Fin m, ∀ p, f (permute g p) = u (f p)) :
    ¬ ∃ d : Fin m → Fin 5, ∀ p, d (f p) ∈ p.val := by
  rintro ⟨d, hd⟩
  let p : Pairs := ⟨{0, 1}, by decide⟩
  let q : Pairs := ⟨{2, 3}, by decide⟩
  have h : Disjoint p.val q.val := by decide
  have hp := hd p
  rw [quotient_constant hm f hf p q] at hp
  exact Finset.disjoint_left.mp h hp (hd q)

end GroupTracking.Tracking
