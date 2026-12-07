import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p3.base_edges`

Two cyclic arrangements of a finite set of at most three elements have the same set of
unordered adjacent pairs.

The proof describes, for each cardinality `n = #S ≤ 3`, the set of unordered adjacent
pairs of an arbitrary cyclic arrangement `p : Fin n ≃ S` of `S` without reference to `p`:

* `n = 0`: the edge set is empty;
* `n = 1`: the edge set is `{S}` (the unique loop at the single element);
* `n = 2, 3`: the edge set is `S.powersetCard 2`, the set of all two-element subsets of `S`
  (for `n = 3` this uses that the three edges of a triangle are distinct, and there are
  `choose 3 2 = 3` two-element subsets).

Hence any two arrangements of the same `S` have the same edge set.
-/

namespace Submission.Obl.p3__base_edges

open Finset

/-- The set of unordered adjacent pairs of a cyclic arrangement `p`. -/
def edgesOf {n : ℕ} {S : Finset ℕ} (p : Fin n ≃ ↥S) : Finset (Finset ℕ) :=
  Finset.univ.image (fun j : Fin n => ({((p j : ℕ)), ((p (finRotate n j) : ℕ))} : Finset ℕ))

/-- The values of a bijection `Fin n ≃ ↥S` are exactly the elements of `S`. -/
lemma val_image_univ {n : ℕ} {S : Finset ℕ} (p : Fin n ≃ ↥S) :
    (Finset.univ.image (fun j : Fin n => (p j : ℕ))) = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact (p j).2
  · intro hx
    exact ⟨p.symm ⟨x, hx⟩, by simp⟩

/-- A bijection `Fin n ≃ ↥S` gives distinct values at distinct indices. -/
lemma val_injective {n : ℕ} {S : Finset ℕ} (p : Fin n ≃ ↥S) :
    Function.Injective (fun j : Fin n => (p j : ℕ)) := by
  intro a b hab
  exact p.injective (Subtype.ext hab)

lemma edgesOf_eq_empty {n : ℕ} {S : Finset ℕ} (hn : n = 0) (p : Fin n ≃ ↥S) :
    edgesOf p = ∅ := by
  subst hn
  simp [edgesOf]

lemma edgesOf_eq_singleton {n : ℕ} {S : Finset ℕ} (hn : n = 1) (hS : S.card = 1)
    (p : Fin n ≃ ↥S) : edgesOf p = {S} := by
  subst hn
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hE : edgesOf p = ({({((p 0 : ℕ))} : Finset ℕ)} : Finset (Finset ℕ)) := by
    rw [edgesOf, huniv]
    simp
  have hp0 : ({((p 0 : ℕ))} : Finset ℕ) = S := by
    ext x
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact (p 0).2
    · intro hx
      exact Finset.card_le_one.mp (by omega) x hx (p 0) (p 0).2
  rw [hE]
  ext T
  rw [Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · rintro rfl
    exact hp0
  · rintro rfl
    exact hp0.symm

lemma edgesOf_eq_two {n : ℕ} {S : Finset ℕ} (hn : n = 2) (hS : S.card = 2)
    (p : Fin n ≃ ↥S) : edgesOf p = S.powersetCard 2 := by
  subst hn
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h0 : finRotate 2 (0 : Fin 2) = 1 := by decide
  have h1 : finRotate 2 (1 : Fin 2) = 0 := by decide
  have hS_eq : ({((p 0 : ℕ)), ((p 1 : ℕ))} : Finset ℕ) = S := by
    ext x
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact (p 0).2
      · exact (p 1).2
    · intro hx
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, (p j : ℕ) = x := ⟨p.symm ⟨x, hx⟩, by simp⟩
      fin_cases j
      · left; exact hj.symm
      · right; exact hj.symm
  have hab : ((p 0 : ℕ)) ≠ ((p 1 : ℕ)) := by
    intro h
    have h01 : (0 : Fin 2) = 1 := p.injective (Subtype.ext h)
    exact absurd h01 (by decide)
  have hE : edgesOf p = ({({((p 0 : ℕ)), ((p 1 : ℕ))} : Finset ℕ)} : Finset (Finset ℕ)) := by
    rw [edgesOf, huniv]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [h0, h1, Finset.pair_comm ((p 1 : ℕ)) ((p 0 : ℕ))]
    simp
  rw [hE]
  ext T
  rw [Finset.mem_singleton, Finset.mem_powersetCard]
  constructor
  · rintro rfl
    refine ⟨?_, Finset.card_pair_eq_two_iff.mpr hab⟩
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (p 0).2
    · exact (p 1).2
  · rintro ⟨hTS, hT2⟩
    have hTS_eq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    exact hTS_eq.trans hS_eq.symm

/-- In `Fin 3` the cyclic successor has no fixed point. -/
lemma finRotate_three_ne (j : Fin 3) : j ≠ finRotate 3 j := by
  fin_cases j <;> decide

/-- In `Fin 3`, the unordered pair `{j, j + 1}` determines `j`. -/
lemma pair_inj_three (a b : Fin 3)
    (h : ({a, finRotate 3 a} : Finset (Fin 3)) = {b, finRotate 3 b}) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all <;> (exfalso; revert h; decide)

lemma edgesOf_eq_three {n : ℕ} {S : Finset ℕ} (hn : n = 3) (hS : S.card = 3)
    (p : Fin n ≃ ↥S) : edgesOf p = S.powersetCard 2 := by
  subst hn
  have hpval : Function.Injective (fun i : Fin 3 => (p i : ℕ)) := val_injective p
  have hf_inj : Function.Injective
      (fun j : Fin 3 => ({((p j : ℕ)), ((p (finRotate 3 j) : ℕ))} : Finset ℕ)) := by
    intro a b hab
    apply pair_inj_three a b
    apply Finset.image_injective hpval
    simpa using hab
  rw [edgesOf]
  apply Finset.eq_of_subset_of_card_le
  · intro T hT
    rw [Finset.mem_image] at hT
    rcases hT with ⟨j, -, rfl⟩
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (p j).2
      · exact (p (finRotate 3 j)).2
    · have hcard : ({((p j : ℕ)), ((p (finRotate 3 j) : ℕ))} : Finset ℕ)
          = ({j, finRotate 3 j} : Finset (Fin 3)).image (fun i => (p i : ℕ)) := by simp
      rw [hcard, Finset.card_image_of_injective _ hpval, Finset.card_pair_eq_two_iff]
      exact finRotate_three_ne j
  · have hcardE : (Finset.univ.image
        (fun j : Fin 3 => ({((p j : ℕ)), ((p (finRotate 3 j) : ℕ))} : Finset ℕ))).card = 3 := by
      rw [Finset.card_image_of_injective _ hf_inj]
      simp
    rw [Finset.card_powersetCard, hS, hcardE]
    decide

end Submission.Obl.p3__base_edges

theorem Submission.p3.base_edges : ∀ (S : Finset ℕ) (p₁ p₂ : Fin S.card ≃ ↥S), S.card ≤ 3 → (Finset.univ.image (fun j : Fin S.card => ({((p₁ j : ℕ)), ((p₁ (finRotate S.card j) : ℕ))} : Finset ℕ))) = (Finset.univ.image (fun j : Fin S.card => ({((p₂ j : ℕ)), ((p₂ (finRotate S.card j) : ℕ))} : Finset ℕ))) := by
  intro S p₁ p₂ hS
  change Submission.Obl.p3__base_edges.edgesOf p₁ = Submission.Obl.p3__base_edges.edgesOf p₂
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h | h | h | h
  · rw [Submission.Obl.p3__base_edges.edgesOf_eq_empty h p₁,
        Submission.Obl.p3__base_edges.edgesOf_eq_empty h p₂]
  · rw [Submission.Obl.p3__base_edges.edgesOf_eq_singleton h h p₁,
        Submission.Obl.p3__base_edges.edgesOf_eq_singleton h h p₂]
  · rw [Submission.Obl.p3__base_edges.edgesOf_eq_two h h p₁,
        Submission.Obl.p3__base_edges.edgesOf_eq_two h h p₂]
  · rw [Submission.Obl.p3__base_edges.edgesOf_eq_three h h p₁,
        Submission.Obl.p3__base_edges.edgesOf_eq_three h h p₂]
