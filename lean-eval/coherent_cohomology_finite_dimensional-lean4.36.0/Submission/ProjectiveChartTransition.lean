import Submission.ProjectiveChartTransitionCore

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum

namespace Submission.ProjectiveSegre

noncomputable section

open Submission.ProjectiveSpace
open Submission.ProjectiveBaseChange

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R]

local instance chartRingAlgebraPublic {N : ℕ} (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  Submission.ProjectiveSegre.chartRingAlgebra R j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma reverseChartMap_eq_awayMap {N : ℕ}
    (p q : Fin (N + 1)) :
    reverseChartCompositeMap R p q =
      homogeneousOverlapMap R p q := by
  apply (RingHom.cancel_right
    (f := (chartPolynomialRingEquiv R q).toRingHom)
    (chartPolynomialRingEquiv R q).surjective).mp
  apply MvPolynomial.ringHom_ext
  · intro r
    exact reverseChartMaps_comp_C R p q r
  · intro v
    exact reverseChartMaps_comp_X R p q v

lemma awayMap_standardAffineMap
    {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {f g : A} {d e : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
    (hd : 0 < d) (he : 0 < e) :
    Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap 𝒜 hg rfl)) ≫
        Proj.awayι 𝒜 f hf hd =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap 𝒜 hf (mul_comm f g))) ≫
        Proj.awayι 𝒜 g hg he := by
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  rfl

end

end Submission.ProjectiveSegre
