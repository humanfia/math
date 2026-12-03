-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/TranslationOrientation.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.RelativeLocal
public import Submission.Seed.HSPort.hs_newman.RelativeDegree
import all Submission.Seed.HSPort.hs_newman.BallCollapse
import all Submission.Seed.HSPort.hs_newman.RelativeLocal
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

/-!
# Translation and the local orientation convention

Positive translations and dilations act trivially on the top homology of
one-point compactifications. Translation also preserves the local orientation
coordinates used in the relative-homology calculation.
-/

public section

open Set Function Mathoverflow1973 SingularMayerVietoris

noncomputable section

namespace Submission.Seed.HSPort.hs_newman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma ballNormalizingHomeomorph_zero_one :
    ballNormalizingHomeomorph (0 : E) 1 one_ne_zero = Homeomorph.refl E := by
  ext x
  simp [ballNormalizingHomeomorph]

lemma compactBallCollapse_zero_one :
    compactBallCollapse (0 : E) 1 one_ne_zero = compactUnitBallCollapse := by
  unfold compactBallCollapse
  rw [ballNormalizingHomeomorph_zero_one]
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => rfl

/-- Positive affine normalizations act by degree one on the compactification. -/
theorem homologicalDegree_ballNormalizingHomeomorph (c : E) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2)) :
    homologicalDegree e e ((ballNormalizingHomeomorph c r hr.ne').onePointCongr : C(_, _)) = 1 := by
  have hu : IsUnit (homologicalDegree e e (compactUnitBallCollapse : C(OnePoint E, _))) := by
    simpa only [compactBallCollapse_zero_one] using
      isUnit_homologicalDegree_compactBallCollapse (0 : E) 1 one_ne_zero k e
  apply mul_left_cancel₀ hu.ne_zero
  rw [mul_one, ← homologicalDegree_comp e e e]
  change homologicalDegree e e (compactBallCollapse c r hr.ne') = _
  rw [homologicalDegree_compactBallCollapse_eq c 0 r 1 hr zero_lt_one (k + 2) e,
    compactBallCollapse_zero_one]

/-- The induced map fixes every absolute top-dimensional homology class. -/
theorem homologyMap_ballNormalizingHomeomorph (c : E) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2))
    (a : SingularHomology (OnePoint E) (k + 2)) :
    singularHomologyMap ((ballNormalizingHomeomorph c r hr.ne').onePointCongr : C(_, _))
      (k + 2) a = a := by
  apply e.injective
  rw [coordinate_homologyMap e e, homologicalDegree_ballNormalizingHomeomorph c r hr k e,
    one_mul]

namespace Relative

/-- Translation to the origin takes the punctured source to the punctured target. -/
theorem subRight_point_mapsTo (x : E) :
    MapsTo (Homeomorph.subRight x : C(E, E)) ({x}ᶜ) ({(0 : E)}ᶜ) := by
  intro y hy
  change y - x ≠ 0
  exact sub_ne_zero.mpr hy

/-- The Euclidean local coordinates are unchanged by translation to the origin. -/
theorem pointEquiv_subRight (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2)))
    (a : homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2)) :
    pointEquiv n 0 (homologyMap (Homeomorph.subRight x : C(_, _)) ({x}ᶜ) ({0}ᶜ)
      (subRight_point_mapsTo x) (n + 2) a) = pointEquiv n x a := by
  have hn := congrArg (fun L => L a)
    (boundary_naturality (Homeomorph.subRight x : C(EuclideanSpace ℝ (Fin (n + 2)), EuclideanSpace ℝ (Fin (n + 2)))) ({x}ᶜ) ({0}ᶜ)
      (subRight_point_mapsTo x) (n + 1))
  simp only [LinearMap.comp_apply] at hn
  unfold pointEquiv
  simp only [LinearEquiv.trans_apply, boundaryEquiv_apply]
  rw [← hn]
  congr 2
  simp only [PeriodTorusHigherHomology.homeomorphHomologyEquiv_apply]
  rw [← LinearMap.comp_apply, ← PeriodTorusHigherHomology.singularHomologyMap_comp]
  congr 1
  apply congrArg (fun f => singularHomologyMap f (n + 1))
  ext y
  simp [punctureCenter, restrict]

end Relative
end Submission.Seed.HSPort.hs_newman
