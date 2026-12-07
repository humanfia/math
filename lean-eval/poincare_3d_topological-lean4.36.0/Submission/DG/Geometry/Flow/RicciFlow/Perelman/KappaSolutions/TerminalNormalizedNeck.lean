-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckScaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderSmoothModels.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedCylinder.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedNeck.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeck
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceEntropyBasic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCylinderTopologicalModels
import Submission.DG.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Descent
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalNormalizedLine
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.CylinderExclusion
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderScalarNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedScalarConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckDetection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckScaling.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance spatialNeckScalingC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

namespace SpatialNeckWitness

def ofScaleMetric {h : SmoothRiemannianMetric I M}
    {yStar : SpatialNeckSphere} {p : M} {epsilon : ℝ}
    (c : ℝ) (hc : 0 < c)
    (W : SpatialNeckWitness (scaleMetric c hc h) yStar p epsilon) :
    SpatialNeckWitness h yStar p epsilon := by
  have hR : 0 < metricScalarAt (I := I) h p := by
    have hpos := W.scalar_pos
    rw [metricScalarAt_scaleMetric] at hpos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc)).mp hpos
  have hcomplete : RiemannianMetricComplete (I := I) h :=
    W.complete.of_lower (inv_pos.mpr hc) (fun x v => by
      rw [scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  refine {
    dimension_three := W.dimension_three
    complete := hcomplete
    epsilon_pos := W.epsilon_pos
    scalar_pos := hR
    embedding := W.embedding
    smooth_embedding := W.smooth_embedding
    marked := W.marked
    normalizedMetric := W.normalizedMetric
    normalized_inner := ?_
    closeness := W.closeness }
  intro x V Z
  rw [W.normalized_inner, spatialNeckScale_inv_sq _ _ W.scalar_pos,
    spatialNeckScale_inv_sq _ _ hR, scaleMetric_inner, metricScalarAt_scaleMetric]
  field_simp [hc.ne']

theorem ofScaleMetric_embedding {h : SmoothRiemannianMetric I M}
    {yStar : SpatialNeckSphere} {p : M} {epsilon : ℝ}
    (c : ℝ) (hc : 0 < c)
    (W : SpatialNeckWitness (scaleMetric c hc h) yStar p epsilon) :
    (W.ofScaleMetric c hc).embedding = W.embedding := rfl

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckScaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderSmoothModels.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

private local instance ancientCylinderSmoothSphereDimension :
    Fact (Module.finrank ℝ SphereAmbient = 2 + 1) := ⟨by simp⟩

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientCylinderSmoothTopology : TopologicalSpace F.M := F.topology
local instance ancientCylinderSmoothCharted : ChartedSpace H F.M := F.charted
local instance ancientCylinderSmoothManifold : IsManifold I ∞ F.M := F.smooth
local instance ancientCylinderSmoothT2 : T2Space F.M := F.t2

theorem ancientKappa_null_plane_cylinder_smooth_models {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    ∃ T : ℝ, 0 < T ∧ ∃ pi : Cylinder → F.M,
      IsLocalDiffeomorph CylinderI I ∞ pi ∧ Function.Surjective pi ∧
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (F.S.family.metric t).inner (pi (x, s))
            (mfderiv CylinderI I pi (x, s) (v, a))
            (mfderiv CylinderI I pi (x, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner x v w + a * b) ∧
      ((∃ d : Cylinder ≃ₘ⟮CylinderI, I⟯ F.M, ∀ p : Cylinder, d p = pi p) ∨
        (∃ d : (SphereAntipodalQuotient × ℝ) ≃ₘ⟮CylinderI, I⟯ F.M,
          ∀ p : Cylinder, d (SphereAntipodalQuotient.productProjection p) = pi p) ∨
        ∃ d : CylinderDiagonalQuotient ≃ₘ⟮CylinderI, I⟯ F.M,
          ∀ p : Cylinder, d (CylinderDiagonalQuotient.proj p) = pi p) := by
  obtain ⟨T, hT, pi, hlocal, hsurj, hmetric, hcases⟩ :=
    ancientKappa_null_plane_cylinder_topological_models F hF hdim
      t₀ ht₀ x₀ v₀ w₀ hplane hnull
  refine ⟨T, hT, pi, hlocal, hsurj, hmetric, ?_⟩
  rcases hcases with htrivial | ⟨d, hd⟩ | ⟨d, hd⟩
  · exact Or.inl htrivial
  · have hq : IsLocalDiffeomorph CylinderI CylinderI ∞
        SphereAntipodalQuotient.productProjection :=
      isLocalDiffeomorph_prod_real SphereAntipodalQuotient.proj
        SphereAntipodalQuotient.isLocalDiffeomorph_proj
    obtain ⟨D, hD⟩ := exists_diffeomorph_of_homeomorph_comp_localDiffeomorph
      SphereAntipodalQuotient.productProjection hq
      SphereAntipodalQuotient.surjective_productProjection pi hlocal d hd
    refine Or.inr (Or.inl ⟨D, ?_⟩)
    intro p
    rw [hD]
    exact hd p
  · obtain ⟨D, hD⟩ := exists_diffeomorph_of_homeomorph_comp_localDiffeomorph
      CylinderDiagonalQuotient.proj CylinderDiagonalQuotient.isLocalDiffeomorph_proj
      CylinderDiagonalQuotient.surjective_proj pi hlocal d hd
    refine Or.inr (Or.inr ⟨D, ?_⟩)
    intro p
    rw [hD]
    exact hd p

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderSmoothModels.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedCylinder.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

private local instance terminalCylinderSphereDimension :
    Fact (Module.finrank ℝ SphereAmbient = 2 + 1) := ⟨by simp⟩

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (G : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance terminalCylinderSourceTopology : TopologicalSpace F.M := F.topology
local instance terminalCylinderSourceCharted : ChartedSpace H F.M := F.charted
local instance terminalCylinderSourceSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalCylinderLimitTopology : TopologicalSpace G.M := G.topology
local instance terminalCylinderLimitCharted : ChartedSpace H G.M := G.charted
local instance terminalCylinderLimitSmooth : IsManifold I ∞ G.M := G.smooth
local instance terminalCylinderLimitT2 : T2Space G.M := G.t2

theorem exists_cylinder_of_terminalCurvatureNormalizedFlowSeq_limit
    {kappa : ℝ} (hK : KLim kappa F) (hG : IsAncientKappaSolution (I := I) kappa G)
    (hdim : Module.finrank ℝ E = 3)
    (p : F.M) (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hescape : Tendsto
      (fun i => (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : PointedRiemannianConvergenceMaps (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)) (G.atTime 0) psi)
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k =
      CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k)
    (hEuclidean : Nonempty (F.M ≃ₘ⟮I, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))) :
    ∃ T : ℝ, 0 < T ∧ ∃ d : Cylinder ≃ₘ⟮CylinderI, I⟯ G.M,
      ∀ t : ℝ, t ≤ 0 → ∀ (y : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
        (G.S.family.metric t).inner (d (y, s))
            (mfderiv CylinderI I d (y, s) (v, a))
            (mfderiv CylinderI I d (y, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner y v w + a * b := by
  have hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    intro k
    rw [hcanonical k]
    rfl
  obtain ⟨v, w, hplane, hnull⟩ :=
    exists_null_plane_of_terminalCurvatureNormalizedFlowSeq_limit
      F hK (by omega : 2 ≤ Module.finrank ℝ E) p x hQ hescape hscaled hpsi Phi C
      hcanonical hreference (hG.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
      hG.connected G.basepoint
  have hnull' : G.S.base.rm04 0 G.basepoint (vec4 (I := I) v w w v) = 0 := by
    change metricRm04StandardAt (I := I) (G.S.base.metric 0) G.basepoint v w w v = 0 at hnull
    exact hnull
  obtain ⟨T, hT, pi, _, _, hmetric, hcases⟩ :=
    ancientKappa_null_plane_cylinder_smooth_models G hG hdim 0 le_rfl G.basepoint v w
      hplane hnull'
  obtain ⟨eSource⟩ := hEuclidean
  have hexclude := pointedLimit_not_nontrivialCylinderQuotient_diffeomorph
    Phi (fun _ => eSource)
  rcases hcases with ⟨d, hd⟩ | ⟨d, _⟩ | ⟨d, _⟩
  · refine ⟨T, hT, d, ?_⟩
    have hfun : (d : Cylinder → G.M) = pi := funext hd
    rw [hfun]
    exact hmetric
  · exact False.elim (hexclude.1 ⟨d⟩)
  · exact False.elim (hexclude.2 ⟨d⟩)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedCylinder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedNeck.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (G : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance terminalNeckSourceTopology : TopologicalSpace F.M := F.topology
private local instance terminalNeckSourceCharted : ChartedSpace H F.M := F.charted
private local instance terminalNeckSourceSmooth : IsManifold I ∞ F.M := F.smooth
private local instance terminalNeckSourceT2 : T2Space F.M := F.t2
private local instance terminalNeckSourceSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance terminalNeckLimitTopology : TopologicalSpace G.M := G.topology
private local instance terminalNeckLimitCharted : ChartedSpace H G.M := G.charted
private local instance terminalNeckLimitSmooth : IsManifold I ∞ G.M := G.smooth
private local instance terminalNeckLimitT2 : T2Space G.M := G.t2
private local instance terminalNeckLimitSigma : SigmaCompactSpace G.M := G.sigmaCompact

theorem terminalCurvatureNormalizedFlowSeq_limit_eventually_spatialNeckWitness
    {kappa : ℝ} (hK : KLim kappa F) (hG : IsAncientKappaSolution (I := I) kappa G)
    (hdim : Module.finrank ℝ E = 3)
    (p : F.M) (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hescape : Tendsto
      (fun i => (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : PointedRiemannianConvergenceMaps (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)) (G.atTime 0) psi)
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k =
      CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k)
    (hEuclidean : Nonempty (F.M ≃ₘ⟮I, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))) :
    ∃ (yStar : SpatialNeckSphere)
      (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I⟯ G.M),
      e (yStar, 0) = G.basepoint ∧
      Diffeomorph.pullbackMetricCross (G.S.family.metric 0) e = doubleSphereCylinderMetric ∧
      ∀ epsilon : ℝ, 0 < epsilon → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
        ∃ W : SpatialNeckWitness (F.S.base.metric 0) yStar (x (psi k)) epsilon,
          ∀ z : spatialNeckBuffer epsilon,
            W.embedding z = Phi.map k
              (e (cylinderAxialScale (Real.sqrt 2) (by positivity)
                (z : SpatialNeckCylinder))) := by
  obtain ⟨T, hT, d, hproduct⟩ :=
    exists_cylinder_of_terminalCurvatureNormalizedFlowSeq_limit
      F G hK hG hdim p x hQ hescape hscaled hpsi Phi C hcanonical hEuclidean
  have hscalar :=
    terminalCurvatureNormalizedFlowSeq_limit_scalar_base_one F hK x hQ Phi C hcanonical
  change metricScalarAt (I := I) (G.S.family.metric 0) G.basepoint = 1 at hscalar
  obtain ⟨yStar, e, hmarked, hmetric, _⟩ := exists_marked_normalized_cylinder
    G.S.family.metric T hT d hproduct G.basepoint hscalar
  refine ⟨yStar, e, hmarked, hmetric, ?_⟩
  intro epsilon hepsilon
  obtain ⟨k0, hk0⟩ := pointedCylinderLimit_eventually_spatialNeckWitness
    Phi C hcanonical hdim
    (fun k => (terminalCurvatureNormalizedFlowSeq_complete F hK x hQ).complete_on
      k 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
    (terminalCurvatureNormalizedFlowSeq_scalar_base F hK x hQ)
    yStar e hmarked hmetric epsilon hepsilon
  refine ⟨k0, fun k hk => ?_⟩
  have hscaledWitness :
      ∃ W : SpatialNeckWitness
          (scaleMetric (F.S.scalar 0 (x (psi k))) (hQ (psi k)) (F.S.base.metric 0))
          yStar (x (psi k)) epsilon,
        ∀ z : spatialNeckBuffer epsilon,
          W.embedding z = Phi.map k
            (e (cylinderAxialScale (Real.sqrt 2) (by positivity)
              (z : SpatialNeckCylinder))) := by
    rw [← terminalCurvatureNormalizedFlowSeq_metric F hK x hQ (psi k)]
    exact hk0 k hk
  obtain ⟨W, hW⟩ := hscaledWitness
  exact ⟨W.ofScaleMetric (F.S.scalar 0 (x (psi k))) (hQ (psi k)), hW⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedNeck.lean ======
