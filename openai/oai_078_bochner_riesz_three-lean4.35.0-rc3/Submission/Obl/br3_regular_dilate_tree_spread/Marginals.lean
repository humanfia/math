import Mathlib

namespace Submission.Obl.br3_regular_dilate_tree_spread

open scoped BigOperators

/-- Counting an event on a finite product by the slices at one coordinate. -/
theorem card_event_eq_sum_slices {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] (i : I) (P : (I → X) → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) =
      ∑ w : {j : I // j ≠ i} → X,
        ((Finset.univ.filter (fun x : X =>
          P ((Equiv.funSplitAt i X).symm (x, w)))).card : ℝ) := by
  classical
  calc
    _ = ∑ y : I → X, if P y then (1 : ℝ) else 0 := by simp
    _ = ∑ p : X × ({j : I // j ≠ i} → X),
        if P ((Equiv.funSplitAt i X).symm p) then (1 : ℝ) else 0 := by
      apply Fintype.sum_equiv (Equiv.funSplitAt i X)
      intro y
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp

/-- An event of product probability at least `q` has a slice of density at least `q`
at every prescribed coordinate. -/
theorem exists_slice_of_mass {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [Nonempty X] (i : I) (P : (I → X) → Prop) [DecidablePred P] (q : ℝ)
    (h : q * Fintype.card (I → X) ≤ ((Finset.univ.filter P).card : ℝ)) :
    ∃ w : {j : I // j ≠ i} → X,
      q * Fintype.card X ≤
        ((Finset.univ.filter (fun x : X =>
          P ((Equiv.funSplitAt i X).symm (x, w)))).card : ℝ) := by
  classical
  have hcard : (Fintype.card (I → X) : ℝ) =
      (Fintype.card X : ℝ) * Fintype.card ({j : I // j ≠ i} → X) := by
    exact_mod_cast (Fintype.card_congr (Equiv.funSplitAt i X)).trans
      (Fintype.card_prod _ _)
  rw [card_event_eq_sum_slices i P, hcard] at h
  have havg : (∑ _w : {j : I // j ≠ i} → X, q * Fintype.card X) ≤
      ∑ w : {j : I // j ≠ i} → X,
        ((Finset.univ.filter (fun x : X =>
          P ((Equiv.funSplitAt i X).symm (x, w)))).card : ℝ) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  obtain ⟨w, _, hw⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty havg
  exact ⟨w, hw⟩

/-- A large event for a sum of independent uniform variables gives a large
translate of each summand separately. -/
theorem exists_translate_of_sum_mass {I X G : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [Nonempty X] [AddCommMonoid G] [DecidableEq G]
    (f : I → X → G) (T : Finset G) (i : I) (q : ℝ)
    (h : q * Fintype.card (I → X) ≤
      ((Finset.univ.filter (fun y : I → X => (∑ j, f j (y j)) ∈ T)).card : ℝ)) :
    ∃ t : G, q * Fintype.card X ≤
      ((Finset.univ.filter (fun x : X => f i x + t ∈ T)).card : ℝ) := by
  classical
  obtain ⟨w, hw⟩ := exists_slice_of_mass i
    (fun y : I → X => (∑ j, f j (y j)) ∈ T) q h
  let y₀ := (Equiv.funSplitAt i X).symm (Classical.arbitrary X, w)
  let t : G := ∑ j ∈ Finset.univ.erase i, f j (y₀ j)
  refine ⟨t, ?_⟩
  have heq (x : X) :
      (∑ j, f j ((Equiv.funSplitAt i X).symm (x, w) j)) = f i x + t := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have htail : (∑ j ∈ Finset.univ.erase i,
        f j ((Equiv.funSplitAt i X).symm (x, w) j)) = t := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [y₀, Equiv.funSplitAt_symm_apply, hji]
    rw [htail]
    simp [Equiv.funSplitAt_symm_apply, add_comm]
  simpa only [heq] using hw

/-- The exact normalized counting law has the same mass as its preimage event. -/
theorem mass_of_counting_law {X G : Type*} [Fintype X] [DecidableEq G]
    (F : X → G) (ν : G → ℝ) (N : ℝ)
    (hν : ∀ z, ν z = ((Finset.univ.filter (fun x : X => F x = z)).card : ℝ) / N)
    (T : Finset G) :
    (∑ z ∈ T, ν z) = ((Finset.univ.filter (fun x : X => F x ∈ T)).card : ℝ) / N := by
  classical
  simp_rw [hν]
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter Finset.univ T F

/-- The marginal translate needed for the rounded-dilate sum law in o178. -/
theorem exists_translate_of_sum_law {K : ℕ} (B : Finset ℝ) (hB : B.Nonempty)
    (f : Fin K → ℝ → ℤ) (ν : ℤ → ℝ)
    (hν : ∀ z : ℤ, ν z =
      ((Finset.univ.filter (fun y : Fin K → ↥B => (∑ j, f j (y j)) = z)).card : ℝ) /
        (B.card : ℝ)^K)
    (T : Finset ℤ) (i : Fin K) (q : ℝ) (hq : q ≤ ∑ z ∈ T, ν z) :
    ∃ t : ℤ, q * B.card ≤ ((B.filter (fun x => f i x + t ∈ T)).card : ℝ) := by
  classical
  have : Nonempty ↥B := hB.to_subtype
  have hN : 0 < (B.card : ℝ)^K := pow_pos (Nat.cast_pos.mpr hB.card_pos) _
  rw [mass_of_counting_law _ ν _ hν T] at hq
  have hcount : q * Fintype.card (Fin K → ↥B) ≤
      ((Finset.univ.filter (fun y : Fin K → ↥B => (∑ j, f j (y j)) ∈ T)).card : ℝ) := by
    simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using
      (le_div_iff₀ hN).mp hq
  obtain ⟨t, ht⟩ := exists_translate_of_sum_mass (fun j (x : ↥B) => f j x) T i q hcount
  refine ⟨t, ?_⟩
  have hc : (Finset.univ.filter (fun x : ↥B => f i x + t ∈ T)).card =
      (B.filter (fun x => f i x + t ∈ T)).card := by
    apply Finset.card_bij (fun (x : ↥B) _ => (x : ℝ))
    · intro x hx
      exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
    · intro x hx y hy hxy
      exact Subtype.ext hxy
    · intro x hx
      exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  simpa only [Fintype.card_coe, hc] using ht

end Submission.Obl.br3_regular_dilate_tree_spread
