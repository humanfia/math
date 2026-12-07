-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/ProjectiveSpace.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PositiveComponentSpaceForm.lean, DifferentialGeometry/Geometry/Neck/CompactCapClassification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.ProjectiveSpace
import Submission.DG.Geometry.Curvature.Sphere.ConstCurvature
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalCross
import Submission.DG.Geometry.Curvature.Metric.Conditions
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.PoincareStandardGeometricFrontier
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCoverClassification
import Submission.DG.Geometry.Neck.CompactCapCover
import Submission.DG.Geometry.Neck.CompactClassification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/ProjectiveSpace.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

theorem roundProjectiveMetric_sec_value (x : RealProjectiveSpace E)
    (X Y : TangentSpace (𝓡 n) x) :
    metricRm04StandardAt (roundProjectiveMetric (E := E) (n := n)) x X Y Y X =
      (roundProjectiveMetric (E := E) (n := n)).inner x X X *
          (roundProjectiveMetric (E := E) (n := n)).inner x Y Y -
        (roundProjectiveMetric (E := E) (n := n)).inner x X Y *
          (roundProjectiveMetric (E := E) (n := n)).inner x X Y := by
  obtain ⟨y, rfl⟩ := realProjectiveSpaceQuotientMap_surjective x
  let f := realProjectiveSpaceQuotientMap (E := E)
  have hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f :=
    realProjectiveSpaceQuotientMap_isLocalDiffeomorph
  let L := hf.mfderivToContinuousLinearEquiv (by simp) y
  obtain ⟨V, hV⟩ := L.surjective X
  obtain ⟨W, hW⟩ := L.surjective Y
  have hV' : mfderiv (𝓡 n) (𝓡 n) f y V = X := hV
  have hW' : mfderiv (𝓡 n) (𝓡 n) f y W = Y := hW
  have hcurv := metricRm04StandardAt_localPullMetric
    (roundProjectiveMetric (E := E) (n := n)) f hf y V W W V
  have hinner (A B : TangentSpace (𝓡 n) y) := localPullMetric_inner
    (roundProjectiveMetric (E := E) (n := n)) f hf y A B
  rw [localPullMetric_roundProjectiveMetric, roundMetric_sec_value] at hcurv
  simp only [hV', hW'] at hcurv
  rw [localPullMetric_roundProjectiveMetric] at hinner
  rw [← hcurv, hinner V V, hinner W W, hinner V W, hV', hW']

theorem constantPositiveSectionalCurvatureMetric_roundProjectiveMetric :
    constantPositiveSectionalCurvatureMetric (roundProjectiveMetric (E := E) (n := n)) :=
  ⟨1, one_pos, fun x X Y => by rw [one_mul]; exact roundProjectiveMetric_sec_value x X Y⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/ProjectiveSpace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PositiveComponentSpaceForm.lean ======
section


open private diffeomorphOfPartialDiffeomorphUniv from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.PoincareStandardGeometricFrontier

noncomputable section

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

theorem admitsConstantPositiveSectionalCurvature_of_positiveComponent
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (R : PositiveComponent (M := M.Carrier) Set.univ) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) := by
  cases R with
  | sphere F hs ht =>
    exact admitsConstantPositiveSectionalCurvature_of_positiveComponent_sphere M hs ht
  | projective Z presentation F hs ht =>
    obtain ⟨e, he⟩ := presentation.exists_realProjectiveThree_diffeomorph
    let d := e.trans (diffeomorphOfPartialDiffeomorphUniv F hs ht)
    exact ⟨Diffeomorph.pullbackMetric roundProjectiveMetric d.symm,
      constantPositiveSectionalCurvatureMetric_pullback roundProjectiveMetric
        constantPositiveSectionalCurvatureMetric_roundProjectiveMetric d.symm⟩

theorem MetricCutCapEvent.poincareStandardDiscarded_of_componentwisePositiveOrRoundComponent
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    (h : ∀ C : ConnectedComponents E.discarded.Carrier,
      Nonempty (PositiveComponent
        (M := (E.discarded.toClosedOrientedManifold.component C).Carrier) Set.univ) ∨
      ∃ (D' : RealTimeInterval)
        (S : SolutionOn (I := ThreeModel)
          (M := (E.discarded.toClosedOrientedManifold.component C).Carrier) D')
        (ε : ℝ) (x : (E.discarded.toClosedOrientedManifold.component C).Carrier) (t : ℝ),
        Nonempty (RoundComponent S ε x t Set.univ)) : E.poincareStandardDiscarded := by
  apply MetricCutCapEvent.poincareStandardDiscarded_of_componentwisePositiveCurvatureOrSphereProduct
    E
  intro C
  refine ⟨[E.discarded.toClosedOrientedManifold.component C], ?_,
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
  intro F hF
  rw [List.mem_singleton] at hF
  subst F
  apply Or.inl
  rcases h C with hpositive | hround
  · obtain ⟨R⟩ := hpositive
    exact admitsConstantPositiveSectionalCurvature_of_positiveComponent _ R
  · obtain ⟨D', S, ε, x, t, ⟨R⟩⟩ := hround
    exact admitsConstantPositiveSectionalCurvature_of_roundComponent _ R

open Set in
theorem isPoincareStandard_of_ball_cap_cover
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {K : Set M.Carrier} (B : PartialDiffeomorph I3 I3 ThreeSpace M.Carrier ∞)
    (hB : Metric.closedBall (0 : ThreeSpace) 1 ⊆ B.source)
    (cap : CapCore K)
    (hcover : B '' Metric.closedBall (0 : ThreeSpace) 1 ∪ K = univ) :
    isPoincareStandard M.Carrier := by
  obtain ⟨W⟩ := nonempty_positiveComponent_of_ball_cap_cover B hB cap hcover
  exact isPoincareStandard_of_standard_factor M
    (isStandardFactor_of_admitsConstantPositiveSectionalCurvature (M := M)
      (admitsConstantPositiveSectionalCurvature_of_positiveComponent M W))


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PositiveComponentSpaceForm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/CompactCapClassification.lean ======
section


noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_compact_spatial_poincareStandard_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : ConnectedClosedOrientedManifold.{u} 3)
        (g : SmoothRiemannianMetric I3 M.Carrier),
        (∀ x : M.Carrier, ¬ Nonempty (SpatialNeck g eps x) →
          Nonempty (PositiveComponent (M := M.Carrier) univ) ∨
          admitsConstantPositiveSectionalCurvature (I := I3) (M := M.Carrier) ∨
          ∃ (K : CompactDomain M.Carrier) (v : M.Carrier) (nk : SpatialNeck g eps v) (a : ℝ),
            0 < metricScalarAt g x ∧ Nonempty (CapCore K.carrier) ∧ |a| ≤ 4 ∧
            frontier K.carrier = range (fun q : Sphere 2 => nk.map (q, a)) ∧
            riemannianBallOf g x (1000 / Real.sqrt (metricScalarAt g x)) ⊆ interior K.carrier) →
        isPoincareStandard M.Carrier := by
  obtain ⟨eta₀, hη₀, hcover⟩ := exists_compact_spatial_neck_cap_cover_alternatives_tolerance.{u}
  obtain ⟨eta₁, hη₁, hneck⟩ := exists_spatial_neck_standard_factor_tolerance.{u}
  refine ⟨min eta₀ eta₁, lt_min hη₀ hη₁, ?_⟩
  intro eps heps M g hmodels
  classical
  by_cases hpositive : Nonempty (PositiveComponent (M := M.Carrier) univ)
  · exact isPoincareStandard_of_positiveComponent hpositive.some
  by_cases hround : admitsConstantPositiveSectionalCurvature (I := I3) (M := M.Carrier)
  · exact isPoincareStandard_of_standard_factor M
      (isStandardFactor_of_admitsConstantPositiveSectionalCurvature (M := M) hround)
  have hcap : ∀ x : M.Carrier, ¬ Nonempty (SpatialNeck g eps x) →
      ∃ (K : CompactDomain M.Carrier) (v : M.Carrier) (nk : SpatialNeck g eps v) (a : ℝ),
        0 < metricScalarAt g x ∧ Nonempty (CapCore K.carrier) ∧ |a| ≤ 4 ∧
        frontier K.carrier = range (fun q : Sphere 2 => nk.map (q, a)) ∧
        riemannianBallOf g x (1000 / Real.sqrt (metricScalarAt g x)) ⊆ interior K.carrier := by
    intro x hx
    exact ((hmodels x hx).resolve_left hpositive).resolve_left hround
  rcases hcover eps (heps.trans (min_le_left _ _)) M.Carrier g hcap with
    hall | ⟨K, L, _, _, _, hcK, hcL, _, _, hinter, _, htotal⟩
  · exact isPoincareStandard_of_standard_factor M
      (hneck eps (heps.trans (min_le_right _ _)) M g hall)
  · exact isPoincareStandard_of_capCore_cover hcK.some hcL.some hinter htotal

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/CompactCapClassification.lean ======
