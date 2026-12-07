-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticCylinderNecks.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardCylinderNecks.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedBackwardNecks.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedQuotientTubeChains.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylindricalComparisonRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderScalarFromConnection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalModelChain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckModel
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NonroundShrinkerFlow
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardDiagonalChain

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticCylinderNecks.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.DifferentialGeometry.Manifold Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance asymptoticCylinderSourceC1
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval) : IsManifold I3 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance asymptoticCylinderLimitC1
    (L : PointedRiemannianManifold.{u, 0, 0} (I := I3)) : IsManifold I3 1 L.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance asymptoticCylinderBufferSigma (epsilon : ℝ) :
    SigmaCompactSpace (spatialNeckBuffer epsilon) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen SpatialNeckCylinderModel (spatialNeckBuffer epsilon).isOpen)


theorem backwardCylinderLimit_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} (I := I3)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I3) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I3) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hscalar : metricScalarAt L.metric L.basepoint = 1)
    (h : ℝ → SmoothRiemannianMetric I3 L.M)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (yStar : SpatialNeckSphere) (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e =
        scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1) :
    ∀ᶠ i in atTop,
      ∃ W : StrongNeckWitness F.S yStar (q (phi i)) (-tau (phi i)) epsilon,
        ∀ x : spatialNeckBuffer epsilon, W.embedding x = Phi.map i (e (x : SpatialNeckCylinder)) := by
  let U := spatialNeckBuffer epsilon
  let Kbuffer : Set SpatialNeckCylinder :=
    (univ : Set SpatialNeckSphere) ×ˢ Icc (-epsilon⁻¹ - 1) (epsilon⁻¹ + 1)
  have hbuffer : IsCompact Kbuffer := isCompact_univ.prod isCompact_Icc
  have hUbuffer : (U : Set SpatialNeckCylinder) ⊆ Kbuffer := by
    intro x hx
    exact ⟨mem_univ _, hx.1.le, hx.2.le⟩
  have hcompact : IsCompact (e '' Kbuffer) := hbuffer.image e.continuous
  obtain ⟨i0, hi0⟩ := Phi.source_subset hcompact
  have hsource : ∀ᶠ i in atTop, e '' Kbuffer ⊆ Phi.source i :=
    eventually_atTop.2 ⟨i0, hi0⟩
  have hlocalMetric (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) :
      strongNeckBackgroundMetric epsilon (1 - theta) =
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e).restrictOpen U := by
    rw [strongNeckBackgroundMetric_of_nonpos epsilon (1 - theta) (sub_nonpos.mpr htheta.1),
      hmetric theta htheta]
  apply canonicalBackwardMetricComparisons_eventually_strongNeckWitness F tau htau q Phi C
    hcanonical hscalar e yStar hmarked epsilon hepsilon hepsilon_one
  intro eta heta
  filter_upwards [hsource, hconvergence (e '' Kbuffer) hcompact (Nat.ceil epsilon⁻¹) eta heta]
    with i hsource_i hcomparison_i
  obtain ⟨B⟩ := hcomparison_i
  exact ⟨backwardMetricComparisonCylindricalRestriction F tau htau q Phi e epsilon i B
    ((image_mono hUbuffer).trans hsource_i)
    (fun x => ⟨x, hUbuffer x.property, rfl⟩) hlocalMetric⟩


theorem asymptoticCylinder_eventually_isStrongNeckCenter
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} (I := I3)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I3) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I3) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (h : ℝ → SmoothRiemannianMetric I3 L.M) (htimeOne : h 1 = L.metric)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (yStar : SpatialNeckSphere) (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e =
        scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1) :
    ∀ᶠ i in atTop, IsStrongNeckCenter F.S yStar (q (phi i)) (-tau (phi i)) epsilon := by
  have hzero : DifferentialGeometry.Diffeomorph.pullbackMetricCross L.metric e =
      doubleSphereCylinderMetric := by
    simpa only [htimeOne, sub_self, scalarOneShrinkingCylinderMetric_zero] using
      hmetric 1 (by norm_num)
  have hscalar : metricScalarAt L.metric L.basepoint = 1 := by
    have hcross := metricScalar_cross L.metric e (yStar, 0)
    rw [hzero, hmarked, doubleSphereCylinderMetric_scalar_native] at hcross
    exact hcross.symm
  filter_upwards [backwardCylinderLimit_eventually_strongNeckWitness F tau htau q Phi C
    hcanonical hscalar h hconvergence e yStar hmarked hmetric epsilon hepsilon hepsilon_one]
    with i hi
  exact ⟨hi.choose⟩


theorem cylindricalAsymptoticLimit_eventually_strongNecks
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} (I := I3)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I3) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I3) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (h : ℝ → SmoothRiemannianMetric I3 L.M) (htimeOne : h 1 = L.metric)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) d =
        scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1))) :
    ∃ yStar : SpatialNeckSphere, ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 →
      ∀ᶠ i in atTop, IsStrongNeckCenter F.S yStar (q (phi i)) (-tau (phi i)) epsilon := by
  let pStar := d.symm L.basepoint
  let e := (cylinderLineTranslation pStar.2).trans d
  have hmarked : e (pStar.1, 0) = L.basepoint := by
    change d (pStar.1, (0 : ℝ) + pStar.2) = L.basepoint
    rw [zero_add]
    exact d.apply_symm_apply L.basepoint
  have hd (y : SpatialNeckSphere) (z : ℝ) (v : TangentSpace (𝓡 2) y) (a : ℝ) :
      mfderiv SpatialNeckCylinderModel I3 e (y, z) (v, a) =
        mfderiv SpatialNeckCylinderModel I3 d (y, z + pStar.2) (v, a) := by
    change mfderiv SpatialNeckCylinderModel I3
      ((d : SpatialNeckCylinder → L.M) ∘ cylinderLineTranslation pStar.2) (y, z) (v, a) = _
    have hcomp := mfderiv_comp_apply (y, z)
      (d.mdifferentiable (by decide) (cylinderLineTranslation pStar.2 (y, z)))
      ((cylinderLineTranslation pStar.2).mdifferentiable (by decide) (y, z)) (v, a)
    rw [mfderiv_cylinderLineTranslation, cylinderLineTranslation_apply] at hcomp
    exact hcomp
  have hmetric_e (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) :
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e =
        scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)) := by
    apply SmoothRiemannianMetric.ext_inner
    rintro ⟨y, z⟩ ⟨v, a⟩ ⟨w, b⟩
    have hh := congrArg (fun g : SmoothRiemannianMetric SpatialNeckCylinderModel
        SpatialNeckCylinder => g.inner (y, z + pStar.2) (v, a) (w, b)) (hmetric theta htheta)
    have htime : 1 - theta < 1 :=
      sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)
    have hpull_d := DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner
      (h theta) d (y, z + pStar.2) (v, a) (w, b)
    have hmodel_d := scalarOneShrinkingCylinderMetric_inner
      (1 - theta) htime y (z + pStar.2) v w a b
    have hform := hpull_d.symm.trans (hh.trans hmodel_d)
    have hpull_e := DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner
      (h theta) e (y, z) (v, a) (w, b)
    have hmodel_e := scalarOneShrinkingCylinderMetric_inner
      (1 - theta) htime y z v w a b
    have hderivs := congrArg₂
      (fun V W : TangentSpace I3 (d (y, z + pStar.2)) =>
        (h theta).inner (d (y, z + pStar.2)) V W)
      (hd y z v a) (hd y z w b)
    exact hpull_e.trans (hderivs.trans (hform.trans hmodel_e.symm))
  refine ⟨pStar.1, ?_⟩
  intro epsilon hepsilon hepsilon_one
  exact asymptoticCylinder_eventually_isStrongNeckCenter F tau htau q Phi C hcanonical
    h htimeOne hconvergence e pStar.1 hmarked hmetric_e epsilon hepsilon hepsilon_one

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticCylinderNecks.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardCylinderNecks.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem backwardCylinderLimit_eventually_strongNeck_with_map
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} I3} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (h : ℝ → SmoothRiemannianMetric I3 L.M) (hzero : h 0 = L.metric)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (MetricComparisonOn (fun theta => h (1 - theta))
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Diffeomorph.pullbackMetricCross (h t) d =
      scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) :
    let z := d.symm L.basepoint
    let e := (cylinderLineTranslation z.2).trans d
    e (z.1, 0) = L.basepoint ∧
      (∀ y : SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
      ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
        ∃ nk : StrongNeck F.S eps (q (phi i)) (-tau (phi i)),
          nk.map.source = spatialNeckBuffer eps ∧
          nk.map.target = (Phi.map i ∘ e) '' (spatialNeckBuffer eps : Set SpatialNeckCylinder) ∧
          nk.center = z.1 ∧
          (∀ y : spatialNeckBuffer eps, nk.map y.val = Phi.map i (e (y : SpatialNeckCylinder))) ∧
          nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
            (Phi.map i ∘ e) '' (univ ×ˢ ({0} : Set ℝ)) := by
  let z := d.symm L.basepoint
  let e := (cylinderLineTranslation z.2).trans d
  obtain ⟨hmarked, hmap, hemetric⟩ := cylinderLineTranslation_centered_pullback h d hmetric L.basepoint
  have hterminal : DifferentialGeometry.Diffeomorph.pullbackMetricCross L.metric e =
      doubleSphereCylinderMetric := by
    simpa only [hzero, scalarOneShrinkingCylinderMetric_zero] using hemetric 0 le_rfl
  have hscalar : metricScalarAt L.metric L.basepoint = 1 := by
    have hh := metricScalar_cross L.metric e (z.1, 0)
    rw [hterminal, hmarked, doubleSphereCylinderMetric_scalar_native] at hh
    exact hh.symm
  refine ⟨hmarked, hmap, ?_⟩
  intro eps heps hsmall
  have hepsone : eps < 1 := hsmall.trans (by norm_num)
  have htmetric : ∀ theta : ℝ, ∀ ht : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h (1 - theta)) e =
        scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one ht.1)) :=
    fun theta ht => hemetric _ (sub_nonpos.mpr ht.1)
  filter_upwards [backwardCylinderLimit_eventually_strongNeckWitness F tau htau q Phi C
    hcanonical hscalar (fun theta => h (1 - theta)) hconvergence e z.1 hmarked htmetric
    eps heps hepsone] with i hi
  obtain ⟨W, hW⟩ := hi
  obtain ⟨nk, hsource, htarget, hcenter, hnk, hcentral⟩ := W.exists_strongNeck hsmall
  refine ⟨nk, hsource, ?_, hcenter, fun y => (hnk y).trans (hW y), ?_⟩
  · rw [htarget]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, (hW y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, hW ⟨y, hy⟩⟩
  · rw [hcentral]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, ⟨mem_univ _, hy⟩, (hW y).symm⟩
    · rintro ⟨⟨y, s⟩, ⟨_, hs⟩, rfl⟩
      have hs0 : s = 0 := hs
      let y0 := spatialNeckCentralPoint eps heps y
      refine ⟨y0, ?_, ?_⟩
      · change (y0 : SpatialNeckCylinder).2 = 0
        rfl
      · rw [hW y0]
        change Phi.map i (e (y, 0)) = Phi.map i (e (y, s))
        rw [hs0]

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardCylinderNecks.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedBackwardNecks.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_strongNecks_or_quotient_models_of_not_round
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} I3) (phi : ℕ → ℕ)
      (Phi : PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric I3 P.M) (bf : BumpFamily Phi)
      (hsrc : SourceIsSigmaCompact Phi) (htgt : TargetIsSigmaCompact Phi)
      (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold I3)) ∧
      IsSolutionOn ({ base := { metric := co.gInf } } :
        SolutionOn (I := I3) (M := P.M) ancientTimeInterval) ∧
      (∃ f : C^∞⟮I3, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold I3) (co.gInf 0) f ∧
        ((∃ d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, Diffeomorph.pullbackMetricCross (co.gInf t) d =
        scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∧
      let z := d.symm P.basepoint
      let e := (cylinderLineTranslation z.2).trans d
      e (z.1, 0) = P.basepoint ∧
        (∀ y : SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
        (∀ y : SpatialNeckCylinder, f (e y) = 1 + (y.2 + z.2) ^ 2 / 4) ∧
        ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
          ∃ nk : StrongNeck F.S eps (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
            nk.map.source = spatialNeckBuffer eps ∧
            nk.map.target = (Phi.map (co.φ i) ∘ e) '' (spatialNeckBuffer eps : Set SpatialNeckCylinder) ∧
            nk.center = z.1 ∧
            (∀ y : spatialNeckBuffer eps, nk.map y.val = Phi.map (co.φ i) (e (y : SpatialNeckCylinder))) ∧
            nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
              (Phi.map (co.φ i) ∘ e) '' (univ ×ˢ ({0} : Set ℝ))) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (co.gInf t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) cylinderAntipodalQuotientMap
          cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Geometry.CylinderDiagonalQuotient ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (co.gInf t) d) cylinderDiagonalQuotientMap
          cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.Geometry.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x))) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      IsAncientKappaSolution kappa (co.pointedFlow Phi rfl Subset.rfl) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace I3 x,
        (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
          2 * t * ricciTensor (co.gInf 0) x v w) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.base.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold I3)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
      hphi, hRP, hR, hconn, hcomplete, hsolution, hf, hscalar, hG, hflow, hcomparison, hback,
      Psi, hPsi, C, hC, href⟩ :=
    exists_poleEndpoint_cylindrical_flow_limit_of_not_round F hF hnotround p tau htau hescape
  obtain ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, hcases⟩ := hf
  have hmapeq (i : ℕ) : Psi.map i = Phi.map (co.φ i) := by
    funext y
    exact congrArg (fun e => e y) (hPsi i)
  have hbackPsi : ∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      Nonempty (MetricComparisonOn (fun theta => co.gInf (1 - theta))
        (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
        (Psi.map i) K (Icc (1 : ℝ) 3) order eps) := by
    intro K hK order eps heps
    simpa only [hmapeq] using hback K hK order eps heps
  refine ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
    hphi, hRP, hR, hconn, hcomplete, hsolution,
    ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, ?_⟩,
    hscalar, hG, hflow, hcomparison, hback, Psi, hPsi, C, hC, href⟩
  rcases hcases with ⟨d, hd, hf⟩ | hantipodal | hdiagonal
  · have hn := backwardCylinderLimit_eventually_strongNeck_with_map F tau htau q Psi C hC
      co.gInf rfl hbackPsi d hd
    dsimp only at hn
    obtain ⟨hmark, hmap, hnecks⟩ := hn
    refine Or.inl ⟨d, hd, hf, hmark, hmap, ?_, ?_⟩
    · intro y
      exact hf (y.1, y.2 + (d.symm P.basepoint).2)
    · intro eps heps hsmall
      filter_upwards [hnecks eps heps hsmall] with i hi
      obtain ⟨nk, hsource, htarget, hcenter, hnk, hcentral⟩ := hi
      refine ⟨nk, hsource, ?_, hcenter, ?_, ?_⟩
      · apply htarget.trans
        apply image_congr
        intro y _hy
        exact congrFun (hmapeq i) (((cylinderLineTranslation (d.symm P.basepoint).2).trans d) y)
      · intro y
        exact (hnk y).trans (congrFun (hmapeq i)
          (((cylinderLineTranslation (d.symm P.basepoint).2).trans d) y.val))
      · apply hcentral.trans
        apply image_congr
        intro y _hy
        exact congrFun (hmapeq i) (((cylinderLineTranslation (d.symm P.basepoint).2).trans d) y)
  · exact Or.inr (Or.inl hantipodal)
  · exact Or.inr (Or.inr hdiagonal)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedBackwardNecks.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedQuotientTubeChains.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_strongNecks_or_quotient_tube_chains_of_not_round
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} I3) (phi : ℕ → ℕ)
      (Phi : PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric I3 P.M) (bf : BumpFamily Phi)
      (hsrc : SourceIsSigmaCompact Phi) (htgt : TargetIsSigmaCompact Phi)
      (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold I3)) ∧
      IsSolutionOn ({ base := { metric := co.gInf } } :
        SolutionOn (I := I3) (M := P.M) ancientTimeInterval) ∧
      (∃ f : C^∞⟮I3, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold I3) (co.gInf 0) f ∧
        ((∃ d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, Diffeomorph.pullbackMetricCross (co.gInf t) d =
        scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∧
      let z := d.symm P.basepoint
      let e := (cylinderLineTranslation z.2).trans d
      e (z.1, 0) = P.basepoint ∧
        (∀ y : SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
        (∀ y : SpatialNeckCylinder, f (e y) = 1 + (y.2 + z.2) ^ 2 / 4) ∧
        ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
          ∃ nk : StrongNeck F.S eps (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
            nk.map.source = spatialNeckBuffer eps ∧
            nk.map.target = (Phi.map (co.φ i) ∘ e) '' (spatialNeckBuffer eps : Set SpatialNeckCylinder) ∧
            nk.center = z.1 ∧
            (∀ y : spatialNeckBuffer eps, nk.map y.val = Phi.map (co.φ i) (e (y : SpatialNeckCylinder))) ∧
            nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
              (Phi.map (co.φ i) ∘ e) '' (univ ×ˢ ({0} : Set ℝ))) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (co.gInf t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) cylinderAntipodalQuotientMap
          cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Geometry.CylinderDiagonalQuotient ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (co.gInf t) d) cylinderDiagonalQuotientMap
          cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : DifferentialGeometry.Geometry.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x) ∧
      ∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ y : Surgery.Topology.Sphere 2,
        ∀ L R : ℝ, (neckModelTolerance alpha)⁻¹ < L → L < R → R - L < (2 * alpha)⁻¹ →
        ∃ nk : StrongNeck (co.pointedFlow Phi rfl Subset.rfl).S (neckModelTolerance alpha)
            (d (cylinderDiagonalQuotientMap (y, L))) 0,
          nk.map.source = univ ×ˢ Ioi (-L) ∧
          (∀ z : Cylinder, nk.map z = d (cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
          ∀ᶠ i in atTop, ∃ ns : StrongNeck F.S (2 * alpha)
              (Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (y, L)))) (-tau (phi (co.φ i) + N)),
            ns.map = nk.map.trans (Phi.partialDiffeomorph (co.φ i)) ∧
            univ ×ˢ Icc (0 : ℝ) (R - L) ⊆ ns.map.source ∧
            ∃ chain : OrderedNeckChain F.S (2 * alpha) (-tau (phi (co.φ i) + N))
                (Phi.map (co.φ i) '' (d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)))),
              chain.count = 1 ∧ ∀ j, chain.centers j = Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (y, L))) ∧
                (chain.necks j).map = ns.map ∧
                chain.lo j = 0 ∧ chain.hi j = R - L))) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      IsAncientKappaSolution kappa (co.pointedFlow Phi rfl Subset.rfl) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace I3 x,
        (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
          2 * t * ricciTensor (co.gInf 0) x v w) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.base.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold I3)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
      hphi, hRP, hR, hconn, hcomplete, hsolution, hf, hscalar, hG, hflow, hcomparison, hback,
      Psi, hPsi, C, hC, href⟩ :=
    exists_poleEndpoint_strongNecks_or_quotient_models_of_not_round F hF hnotround p tau htau hescape
  obtain ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, hcases⟩ := hf
  have hmapeq (i : ℕ) : Psi.map i = Phi.map (co.φ i) := by
    funext y
    exact congrArg (fun e => e y) (hPsi i)
  have hcompPsi : ∀ K : Set P.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn co.gInf
          (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
            (inv_pos.mpr (hsigma (phi (co.φ i))))
            (F.S.base.metric (-tau (phi (co.φ i) + N) + (tau (phi (co.φ i) + N) + b) * s)))
          (Psi.map i) K (Icc (-A) 0) order delta) := by
    intro K hK A hA order delta hdelta
    simpa only [hmapeq] using hcomparison (-A) 0 (by linarith) le_rfl K hK order delta hdelta
  refine ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
    hphi, hRP, hR, hconn, hcomplete, hsolution,
    ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, ?_⟩,
    hscalar, hG, hflow, hcomparison, hback, Psi, hPsi, C, hC, href⟩
  rcases hcases with hunquotiented | hantipodal | ⟨d, hd, hf⟩
  · exact Or.inl hunquotiented
  · exact Or.inr (Or.inl hantipodal)
  · refine Or.inr (Or.inr ⟨d, hd, hf, ?_⟩)
    intro alpha ha hsmall y L R hL hLR hwidth
    have hh := exists_diagonal_tube_chain_of_backward_comparisons F tau htau q Psi
      (co.pointedFlow Phi rfl Subset.rfl).S hsolution d hd b
      (fun i => hsigma (phi (co.φ i))) hcompPsi ha hsmall y L R hL hLR hwidth
    obtain ⟨nk, hsource, hmap, hchains⟩ := hh
    refine ⟨nk, hsource, hmap, ?_⟩
    filter_upwards [hchains] with i hi
    have hm := hmapeq i
    rw [hm] at hi
    obtain ⟨ns, hns, hinside, chain, hcount, hchain⟩ := hi
    refine ⟨ns, ?_, hinside, chain, hcount, hchain⟩
    exact hns.trans (congrArg (fun e => nk.map.trans e) (hPsi i))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedQuotientTubeChains.lean ======
