-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/AffineSimplexModels.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.SphereModel
import Submission.Lib.HS304TestTopology.BallPolyhedron

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open Set Metric Topology
open Submission.Lib.HS304TestTopology

noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {m N : ℕ}

/-- The unique affine interpolation of a finite vertex family on an affine basis. -/
def simplexAffineMap (b : AffineBasis ι ℝ (Fin m → ℝ))
    (v : ι → (Fin N → ℝ)) : (Fin m → ℝ) →ᵃ[ℝ] (Fin N → ℝ) :=
  (Fintype.linearCombination ℝ v).toAffineMap.comp b.coords

lemma simplexAffineMap_apply (b : AffineBasis ι ℝ (Fin m → ℝ))
    (v : ι → (Fin N → ℝ)) (x : Fin m → ℝ) :
    simplexAffineMap b v x = ∑ i, (b.coord i) x • v i := rfl

lemma simplexAffineMap_vertex (b : AffineBasis ι ℝ (Fin m → ℝ))
    (v : ι → (Fin N → ℝ)) (i : ι) : simplexAffineMap b v (b i) = v i := by
  classical
  rw [simplexAffineMap_apply]
  simp [b.coord_apply, ite_smul]

lemma simplexAffineMap_injective (b : AffineBasis ι ℝ (Fin m → ℝ))
    (v : ι → (Fin N → ℝ)) (hv : AffineIndependent ℝ v) :
    Function.Injective (simplexAffineMap b v) := by
  intro x y hxy
  have he : Finset.univ.affineCombination ℝ v (fun i => (b.coord i) x) =
      Finset.univ.affineCombination ℝ v (fun i => (b.coord i) y) := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ (b.sum_coord_apply_eq_one x),
      Finset.univ.affineCombination_eq_linear_combination _ _ (b.sum_coord_apply_eq_one y)]
    exact hxy
  apply b.ext_elem
  intro i
  exact (hv.affineCombination_eq_iff_eq (b.sum_coord_apply_eq_one x)
    (b.sum_coord_apply_eq_one y)).mp he i (Finset.mem_univ i)

lemma simplexAffineMap_isEmbedding (b : AffineBasis ι ℝ (Fin m → ℝ))
    (v : ι → (Fin N → ℝ)) (hv : AffineIndependent ℝ v) :
    IsEmbedding (simplexAffineMap b v) := by
  apply AffineMap.isEmbedding_linear_iff.mp
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr ((simplexAffineMap b v).linear_injective_iff.mpr
      (simplexAffineMap_injective b v hv)))).isEmbedding

lemma simplexAffineMap_image (b : AffineBasis ι ℝ (Fin m → ℝ))
    (v : ι → (Fin N → ℝ)) :
    simplexAffineMap b v '' (fullSimplexComplex b).space = convexHull ℝ (Set.range v) := by
  rw [fullSimplexComplex_space, (simplexAffineMap b v).image_convexHull,
    ← Set.range_comp]
  congr 1
  exact congrArg Set.range (funext (simplexAffineMap_vertex b v))

/-- An affinely independent simplex is a literal affine image of a
full-dimensional finite simplex, with an actual homeomorphism on the hulls. -/
def simplexHullHomeomorph (b : AffineBasis ι ℝ (Fin m → ℝ))
    (v : ι → (Fin N → ℝ)) (hv : AffineIndependent ℝ v) :
    ↥(fullSimplexComplex b).space ≃ₜ convexHull ℝ (Set.range v) :=
  ((simplexAffineMap_isEmbedding b v hv).homeomorphImage _).trans
    (Homeomorph.setCongr (simplexAffineMap_image b v))

lemma simplexHullHomeomorph_apply (b : AffineBasis ι ℝ (Fin m → ℝ))
    (v : ι → (Fin N → ℝ)) (hv : AffineIndependent ℝ v)
    (x : ↥(fullSimplexComplex b).space) :
    (simplexHullHomeomorph b v hv x).val = simplexAffineMap b v x.val := rfl

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
