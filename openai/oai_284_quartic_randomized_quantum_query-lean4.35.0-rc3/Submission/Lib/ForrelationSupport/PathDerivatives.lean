/-
Adapted from: here:o001
Own finite combinatorial proofs by session x0011.
-/
import Submission.Lib.ForrelationSupport.Restriction

namespace Submission.Lib.ForrelationSupport

/-- The input-coordinate set of a path choosing one coordinate from each block. -/
def pathSet {r m : ℕ} (p : Fin r → Fin m) : Finset (Fin (r * m)) :=
  Finset.univ.image (fun h => finProdFinEquiv (h, p h))

theorem pathSet_card {r m : ℕ} (p : Fin r → Fin m) : (pathSet p).card = r := by
  have hi : Function.Injective (fun h : Fin r => finProdFinEquiv (h, p h)) := by
    intro h j hhj
    exact congrArg Prod.fst (finProdFinEquiv.injective hhj)
  simp only [pathSet, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

theorem pathSet_injective {r m : ℕ} :
    Function.Injective (pathSet : (Fin r → Fin m) → Finset (Fin (r * m))) := by
  intro p q hpq
  funext h
  have hm : finProdFinEquiv (h, p h) ∈ pathSet p :=
    Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩
  rw [hpq] at hm
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  have hpair := finProdFinEquiv.injective hj
  have hfirst : j = h := congrArg Prod.fst hpair
  subst j
  exact (congrArg Prod.snd hpair).symm

/-- Summing over paths costs no coordinatewise supremum in a Fourier derivative bound. -/
theorem sum_path_derivatives_le_level {r m : ℕ}
    (f : (Fin (r * m) → Bool) → ℝ) (y : Fin (r * m) → ℝ) :
    (∑ p : Fin r → Fin m, |extensionDerivative f y (pathSet p)|) ≤
      derivativeLevel r f y := by
  classical
  calc
    _ = ∑ S ∈ (Finset.univ : Finset (Fin r → Fin m)).image pathSet,
        |extensionDerivative f y S| :=
      (Finset.sum_image (fun p _ q _ hpq => pathSet_injective hpq)).symm
    _ ≤ derivativeLevel r f y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, pathSet_card p⟩
      · intro S _ _
        exact abs_nonneg _

end Submission.Lib.ForrelationSupport
