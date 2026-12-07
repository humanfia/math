import Submission.Obl.k4_matched_pair_representative_realization.Instance

namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Obl.k4_quadratic_atlas_normalization

/-- An atlas on any finite label type can be enumerated by the `Fin` labels
of the frozen statement without changing its geometry, lists, or mass. -/
theorem roughAt_of_finite {ι : Type*} [Fintype ι]
    {N L a κ : ℝ} {W M D T : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Traj}
    {E : Fin W → Set (Traj × ℝ)} {B : Fin W → ℝ}
    (γ : ι → Fin W) (j : ι → Fin (2 ^ T))
    (c u : ι → EuclideanSpace ℝ (Fin 2))
    (Q : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (R : ι → MvPolynomial (Fin 4) ℝ) (A : ι → Set Traj) (F : ι → Set (Traj × ℝ))
    (lst : Fin W → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset ι)
    (hcard : (Fintype.card ι : ℝ) ≤ N ^ M)
    (hdisj : ∀ b b', b ≠ b' → γ b = γ b' → j b = j b' → Disjoint (A b) (A b'))
    (hlst : ∀ w o, ((lst w o).card : ℝ) ≤ κ)
    (hrough : ∀ b, rough N M D κ T ((j b : ℕ) : ℝ) L a (B (γ b)) (E (γ b))
      (c b) (u b) (Q b) (R b) (A b) (F b)
      (∀ p ∈ F b, b ∈ lst (γ b) (obs (B (γ b)) (δ N L) p)))
    (hcover : ENNReal.ofReal κ⁻¹ ≤
      ∑ b, ENNReal.ofReal (ω (γ b)) * ((ν (γ b)).prod MeasureTheory.volume) (F b)) :
    RoughAt N W ω ν E B L a M D κ T := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let lst' := fun w o => (lst w o).map e.symm.toEmbedding
  refine ⟨Fintype.card ι, γ ∘ e, j ∘ e, c ∘ e, u ∘ e, Q ∘ e,
    R ∘ e, A ∘ e, F ∘ e, lst', hcard, ?_, ?_, ?_, ?_⟩
  · intro b b' hne hw hj
    exact hdisj (e b) (e b') (fun he => hne (e.injective he)) hw hj
  · intro w o
    simpa only [lst', Finset.card_map] using hlst w o
  · intro b
    simpa only [Function.comp_apply, lst', Finset.mem_map_equiv,
      Equiv.symm_symm] using hrough (e b)
  · exact hcover.trans_eq (e.sum_comp
      (fun b => ENNReal.ofReal (ω (γ b)) * ((ν (γ b)).prod MeasureTheory.volume) (F b))).symm

end Submission.Obl.k4_matched_pair_representative_realization
