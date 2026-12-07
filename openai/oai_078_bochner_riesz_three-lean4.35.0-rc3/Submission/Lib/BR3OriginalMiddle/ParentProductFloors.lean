/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/ParentProductFloors.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.NormalizedFiniteCore

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω S B : Type*} [Fintype Ω] [DecidableEq S] [DecidableEq B]

/-- The product of two named marginals is a valid floor reference,
even when both observation alphabets are infinite. -/
theorem finite_marginal_product_sum_le_one (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (X : Ω → S) (N : Ω → B) (E : Finset (S × B)) :
    (∑ a ∈ E, fiberIn p univ X a.1 * fiberIn p univ N a.2) ≤ 1 := by
  have hsub : E ⊆ (E.image Prod.fst) ×ˢ (E.image Prod.snd) := by
    intro a ha
    exact mem_product.mpr ⟨mem_image_of_mem Prod.fst ha, mem_image_of_mem Prod.snd ha⟩
  calc
    _ ≤ ∑ a ∈ (E.image Prod.fst) ×ˢ (E.image Prod.snd),
        fiberIn p univ X a.1 * fiberIn p univ N a.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ =>
        mul_nonneg (fiberIn_nonneg hp _ _ _) (fiberIn_nonneg hp _ _ _))
    _ = (∑ a ∈ E.image Prod.fst, fiberIn p univ X a) *
        (∑ b ∈ E.image Prod.snd, fiberIn p univ N b) := by rw [sum_product, sum_mul_sum]
    _ ≤ 1 * 1 := mul_le_mul
      (finiteCore_marginal_sum_le p hp hp1 X _) (finiteCore_marginal_sum_le p hp hp1 N _)
      (sum_nonneg fun b _ => fiberIn_nonneg hp _ _ _) zero_le_one
    _ = 1 := one_mul 1

/-- Including the original independent-parent reference in the ONE
point core controls the final parent ratio on every surviving parent.
The exact loss is the inverse total mass times the inverse floor. -/
theorem finiteCoreNormalizedLaw_parent_product_ratio
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (E : Finset Ω) (hM : 0 < setMass p E)
    (X : Ω → S) (N : Ω → B) {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ a b, fiberIn p E (fun ω => (X ω, N ω)) (a, b) = 0 ∨
      δ * (fiberIn p univ X a * fiberIn p univ N b) ≤
        fiberIn p E (fun ω => (X ω, N ω)) (a, b))
    (a : S) (b : B) (hparent : 0 < fiberIn p E (fun ω => (X ω, N ω)) (a, b)) :
    fiberIn (finiteCoreNormalizedLaw p E) univ X a *
        fiberIn (finiteCoreNormalizedLaw p E) univ N b ≤
      ((setMass p E)⁻¹ / δ) *
        fiberIn (finiteCoreNormalizedLaw p E) univ (fun ω => (X ω, N ω)) (a, b) := by
  have hX := fiberIn_mono hp (subset_univ E) X a
  have hN := fiberIn_mono hp (subset_univ E) N b
  have hprod := mul_le_mul hX hN (fiberIn_nonneg hp _ _ _) (fiberIn_nonneg hp _ _ _)
  have hret : δ * (fiberIn p E X a * fiberIn p E N b) ≤
      fiberIn p E (fun ω => (X ω, N ω)) (a, b) :=
    (mul_le_mul_of_nonneg_left hprod hδ.le).trans ((hfloor a b).resolve_left hparent.ne')
  simp_rw [finiteCoreNormalizedLaw_fiber]
  calc
    _ = (fiberIn p E X a * fiberIn p E N b) / (setMass p E * setMass p E) := by ring
    _ ≤ (fiberIn p E (fun ω => (X ω, N ω)) (a, b) / δ) / (setMass p E * setMass p E) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hM.le hM.le)
      apply (le_div_iff₀ hδ).mpr
      simpa only [mul_comm δ] using hret
    _ = _ := by field_simp

/-- With a half-mass point core, one additional parent floor gives
loss `2/δ` on all its positive parents, with no further selection. -/
theorem finiteCoreNormalizedLaw_parent_product_ratio_half
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (E : Finset Ω) (hM : 1 / 2 ≤ setMass p E)
    (X : Ω → S) (N : Ω → B) {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ a b, fiberIn p E (fun ω => (X ω, N ω)) (a, b) = 0 ∨
      δ * (fiberIn p univ X a * fiberIn p univ N b) ≤
        fiberIn p E (fun ω => (X ω, N ω)) (a, b))
    (a : S) (b : B) (hparent : 0 < fiberIn p E (fun ω => (X ω, N ω)) (a, b)) :
    fiberIn (finiteCoreNormalizedLaw p E) univ X a *
        fiberIn (finiteCoreNormalizedLaw p E) univ N b ≤
      (2 / δ) * fiberIn (finiteCoreNormalizedLaw p E) univ (fun ω => (X ω, N ω)) (a, b) := by
  have hMpos : 0 < setMass p E := lt_of_lt_of_le (by norm_num) hM
  have hinv : (setMass p E)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀' hMpos).mpr (by linarith only [hM])
  exact (finiteCoreNormalizedLaw_parent_product_ratio p hp E hMpos X N hδ hfloor a b hparent).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hinv hδ.le)
      (fiberIn_nonneg (finiteCoreNormalizedLaw_nonneg p hp E hMpos) _ _ _))

end Submission.Lib.BR3OriginalMiddle
