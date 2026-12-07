-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/EuclideanOrientation.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.CompactSupportClass
import all Submission.Seed.HSPort.hs_newman.BallCollapse
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

/-!
# Compact relative classes in the Euclidean orientation

A coordinate on the absolute top homology is chosen to agree with the
Euclidean local coordinate at the origin. Translation then identifies its
localizations with the chosen point class at every point.
-/

public section

set_option backward.isDefEq.respectTransparency.types false

open Set Function Mathoverflow1973 SingularMayerVietoris

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compactTranslation_mapsTo (x : E) :
    MapsTo ((ballNormalizingHomeomorph x 1 one_ne_zero).onePointCongr : C(_, _))
      ({(x : OnePoint E)}ᶜ) ({((0 : E) : OnePoint E)}ᶜ) := by
  intro z hz hz0
  apply hz
  apply (ballNormalizingHomeomorph x 1 one_ne_zero).onePointCongr.injective
  have hx0 : (ballNormalizingHomeomorph x 1 one_ne_zero).onePointCongr (x : OnePoint E) =
      ((0 : E) : OnePoint E) := by
    change (((1 : ℝ)⁻¹ • (x - x) : E) : OnePoint E) = _
    simp
  exact hz0.trans hx0.symm

/-- The finite-chart relative comparison commutes with translation. -/
theorem finitePointEquiv_subRight (x : E) (n : ℕ) (a : homology ({x}ᶜ : Set E) n) :
    finitePointEquiv 0 n (homologyMap (Homeomorph.subRight x : C(E, E)) ({x}ᶜ) ({0}ᶜ)
      (subRight_point_mapsTo x) n a) =
    homologyMap ((ballNormalizingHomeomorph x 1 one_ne_zero).onePointCongr : C(_, _))
      ({(x : OnePoint E)}ᶜ) ({((0 : E) : OnePoint E)}ᶜ)
      (compactTranslation_mapsTo x) n (finitePointEquiv x n a) := by
  rw [finitePointEquiv_apply, finitePointEquiv_apply]
  rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
  have heq : (finiteInclusion : C(E, OnePoint E)).comp (Homeomorph.subRight x : C(E, E)) =
      ((ballNormalizingHomeomorph x 1 one_ne_zero).onePointCongr : C(_, _)).comp finiteInclusion := by
    ext y
    change ((y - x : E) : OnePoint E) = (((1 : ℝ)⁻¹ • (y - x) : E) : OnePoint E)
    simp
  simp only [heq]

/-- Translation preserves the local class obtained from any absolute class. -/
theorem euclideanAbsoluteEquiv_subRight (x : E) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 2))
    (a : SingularHomology (OnePoint E) (k + 2)) :
    homologyMap (Homeomorph.subRight x : C(E, E)) ({x}ᶜ) ({0}ᶜ)
      (subRight_point_mapsTo x) (k + 2) (euclideanAbsoluteEquiv x k a) =
        euclideanAbsoluteEquiv 0 k a := by
  apply (finitePointEquiv 0 (k + 2)).injective
  rw [finitePointEquiv_subRight, euclideanAbsoluteEquiv_push, euclideanAbsoluteEquiv_push]
  have hnat := congrArg (fun L => L a)
    (toRelative_naturality
      ((ballNormalizingHomeomorph x 1 one_ne_zero).onePointCongr : C(OnePoint E, OnePoint E))
      ({(x : OnePoint E)}ᶜ) ({((0 : E) : OnePoint E)}ᶜ)
      (compactTranslation_mapsTo x) (k + 2))
  simp only [LinearMap.comp_apply] at hnat
  rw [hnat, homologyMap_ballNormalizingHomeomorph x 1 zero_lt_one k e]

/-- The standard relative coordinate has the same value at all finite points
when applied to localizations of one absolute class. -/
theorem pointEquiv_euclideanAbsoluteEquiv (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 2)))
    (a : SingularHomology (OnePoint (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2)) :
    pointEquiv n x (euclideanAbsoluteEquiv x n a) =
      pointEquiv n 0 (euclideanAbsoluteEquiv 0 n a) := by
  rw [← pointEquiv_subRight n x]
  rw [euclideanAbsoluteEquiv_subRight x n (euclideanHomologyCoordinate (n + 1))]

/-- Absolute coordinates aligned with the Euclidean local orientation. -/
@[expose] def orientedEuclideanCoordinate (n : ℕ) :
    HomologyCoordinate (OnePoint (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) :=
  (euclideanAbsoluteEquiv 0 n).trans (pointEquiv n 0)

/-- The aligned absolute generator localizes to the standard point class. -/
theorem euclideanAbsoluteEquiv_generator (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    euclideanAbsoluteEquiv x n ((orientedEuclideanCoordinate n).symm 1) = pointClass n x := by
  apply (pointEquiv n x).injective
  rw [pointEquiv_euclideanAbsoluteEquiv, pointEquiv_pointClass]
  exact (orientedEuclideanCoordinate n).apply_symm_apply 1

theorem complement_point_mapsTo (K : Set E) (x : E) (hx : x ∈ K) :
    MapsTo (ContinuousMap.id E) Kᶜ ({x}ᶜ) := by
  intro y hy hyx
  change y = x at hyx
  exact hy (hyx ▸ hx)

/-- Localizing a compact-support class gives the corresponding absolute local class. -/
theorem compactSupportClass_localize (K : Set E) (hK : IsCompact K) (x : E) (hx : x ∈ K)
    (k : ℕ) (a : SingularHomology (OnePoint E) (k + 2)) :
    homologyMap (ContinuousMap.id E) Kᶜ ({x}ᶜ)
      (complement_point_mapsTo K x hx) (k + 2) (compactSupportClass K hK (k + 2) a) =
        euclideanAbsoluteEquiv x k a := by
  apply (finitePointEquiv x (k + 2)).injective
  rw [finitePointEquiv_apply, euclideanAbsoluteEquiv_push]
  have hU : MapsTo (ContinuousMap.id (OnePoint E)) ((OnePoint.some '' K)ᶜ)
      ({(x : OnePoint E)}ᶜ) := by
    intro z hz hzx
    change z = (x : OnePoint E) at hzx
    exact hz (hzx ▸ mem_image_of_mem OnePoint.some hx)
  have hnat := congrArg (fun L => L a)
    (toRelative_naturality (ContinuousMap.id (OnePoint E)) ((OnePoint.some '' K)ᶜ)
      ({(x : OnePoint E)}ᶜ) hU (k + 2))
  simp only [LinearMap.comp_apply, PeriodTorusHigherHomology.singularHomologyMap_id,
    LinearMap.id_apply] at hnat
  rw [← hnat, ← compactSupportClass_push K hK (k + 2) a]
  rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
  rfl

/-- Compact Euclidean sets carry a relative class with the standard local generators. -/
theorem compactSupportClass_oriented (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin (n + 2))))
    (hK : IsCompact K) (x : EuclideanSpace ℝ (Fin (n + 2))) (hx : x ∈ K) :
    homologyMap (ContinuousMap.id _) Kᶜ ({x}ᶜ)
      (complement_point_mapsTo K x hx) (n + 2)
      (compactSupportClass K hK (n + 2) ((orientedEuclideanCoordinate n).symm 1)) =
        pointClass n x := by
  rw [compactSupportClass_localize K hK x hx, euclideanAbsoluteEquiv_generator]

end Submission.Seed.HSPort.hs_newman.Relative
