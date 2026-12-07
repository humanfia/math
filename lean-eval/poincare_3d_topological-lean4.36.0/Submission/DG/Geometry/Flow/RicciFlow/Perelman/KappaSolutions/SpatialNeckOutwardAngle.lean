-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompleteMetricUnitArm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckAmbientTopology.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckPositiveTopology.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckReflection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOrientedSides.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOrderedSides.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardAngle.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckBandBounds
import Submission.DG.Geometry.Comparison.Toponogov.CompleteShortening
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeck
import Submission.DG.Geometry.Comparison.Soul.PositiveSoulDiffeomorph
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckTopology
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckMetric
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderAxialNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.EqualDimensionImmersion
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphEmbedding
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import Submission.DG.Topology.Manifold.OpenSubtype
import Submission.DG.Topology.SphereSeparation.FiniteBicollarOrder
import Submission.DG.Geometry.Comparison.Toponogov.ComparisonTriangleLimit

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompleteMetricUnitArm.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance completeUnitArmC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]

theorem completeMetric_compatible_completeSpace
    [IsRiemannianManifold I N]
    (g : SmoothRiemannianMetric I N) (hEnorm : IsMetricNorm (I := I) g)
    (hcomplete : RiemannianMetricComplete (I := I) g) : CompleteSpace N := by
  let m : PseudoEMetricSpace N := inferInstance
  have hdist (x y : N) : riemannianEDistOf (I := I) g x y = @edist N m.toEDist x y :=
    (riemannianEDistOf_eq_riemannianEDist g hEnorm x y).trans
      (IsRiemannianManifold.out (I := I) x y).symm
  let _ : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  let _ : T3Space N := inferInstance
  let _ : RiemannianBundle (fun x : N => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let mG : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  have hcanonical : @CompleteSpace N mG.toPseudoEMetricSpace.toUniformSpace := hcomplete.complete
  have heq : mG.toPseudoEMetricSpace = m := by
    apply PseudoEMetricSpace.ext
    ext x y
    change riemannianEDistOf (I := I) g x y = @edist N m.toEDist x y
    exact hdist x y
  change @CompleteSpace N m.toUniformSpace
  rw [← heq]
  exact hcanonical

theorem completeMetric_compatible_properSpace [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [IsRiemannianManifold I N]
    (g : SmoothRiemannianMetric I N) (hEnorm : IsMetricNorm (I := I) g)
    (hcomplete : RiemannianMetricComplete (I := I) g) : ProperSpace N := by
  refine ProperSpace.of_isCompact_closedBall_of_le (α := N) 0 ?_
  intro x R hR
  have hc := hcomplete.closedEBall_isCompact x R
  have heq : {y : N | riemannianEDistOf (I := I) g x y ≤ ENNReal.ofReal R} =
      Metric.closedBall x R := by
    ext y
    simp only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_le_ofReal hR, Metric.mem_closedBall,
      dist_comm y x]
  rwa [heq] at hc

theorem completeMetric_exists_unit_arm [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [IsRiemannianManifold I N] [CompleteSpace N]
    (g : SmoothRiemannianMetric I N) (hEnorm : IsMetricNorm (I := I) g)
    (x y : N) (hxy : x ≠ y) :
    ∃ u : TangentSpace I x, g.inner x u u = 1 ∧
      intrinsicGeodesic (I := I) g hEnorm x u (dist x y) = y ∧
      ∀ t ∈ Icc (0 : ℝ) (dist x y),
        (riemannianEDist I x (intrinsicGeodesic (I := I) g hEnorm x u t)).toReal = t := by
  have hfin : riemannianEDist I x y ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top x y
  have hdist : (riemannianEDist I x y).toReal = dist x y := by
    rw [← IsRiemannianManifold.out (I := I), ← dist_edist]
  obtain ⟨v, hvexp, hvnorm⟩ := minExp_of_ne_top g hEnorm x y hfin
  have hdpos : 0 < dist x y := dist_pos.mpr hxy
  let u : TangentSpace I x := (dist x y)⁻¹ • v
  have hvinner : g.inner x v v = (dist x y) ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) g x v), hvnorm, hdist]
  have hu : g.inner x u u = 1 := by
    dsimp only [u]
    rw [gInner_smul_self (I := I) g x (dist x y)⁻¹ v, hvinner,
      ← mul_pow, inv_mul_cancel₀ hdpos.ne', one_pow]
  have hsmul : dist x y • u = v := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
  have hend : intrinsicGeodesic (I := I) g hEnorm x u (dist x y) = y := by
    calc
      _ = expMapIntrinsic (I := I) g hEnorm x (dist x y • u) :=
        (intrinsicGeodesic_smul (I := I) g hEnorm x u (dist x y)).symm
      _ = y := by rw [hsmul]; exact hvexp
  have hmin :
      (riemannianEDist I x (intrinsicGeodesic (I := I) g hEnorm x u (dist x y))).toReal =
        dist x y := by rw [hend]; exact hdist
  refine ⟨u, hu, hend, ?_⟩
  intro t ht
  exact unit_intrinsic_subsegment_dist g hEnorm x u hu (dist x y) t hdpos ht.1 ht.2 hmin

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompleteMetricUnitArm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckAmbientTopology.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [NoncompactSpace N]

private local instance ambientTopologyC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace SpatialNeckWitness

theorem nonempty_ambient_homeomorph
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h) :
    Nonempty (N ≃ₜ E) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W.dimension_three]; norm_num⟩
  let _ : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  let _ : T3Space N := inferInstance
  let _ : RiemannianBundle (fun x : N => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x) :=
    ⟨⟨h.inner, h.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  let _ : CompleteSpace N := W.complete.complete
  have hEnorm : IsMetricNorm (I := I) h := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) h x v
  let _ : MetricSpace N := riemMetricSpace (I := I) (M := N)
  let _ : ProperSpace N := properSpace_riemMetric (I := I) W.complete.complete h hEnorm
  let _ : IsRiemannianManifold I N := ⟨fun x y => by
    rw [edist_dist, riemMetric_dist_eq (I := I)]
    exact ENNReal.ofReal_toReal (Exponential.riemannianEDist_ne_top (I := I) x y)⟩
  obtain ⟨_S, _s, _hs, _hne, _hcompact, _hconv, _hboundary, _hdim, e, _he⟩ :=
    DifferentialGeometry.Geometry.Topology.exists_point_soul_diffeomorph h hEnorm hsec p
  exact ⟨e.toHomeomorph⟩

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckAmbientTopology.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckPositiveTopology.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [T2Space (TangentBundle I N)] [SigmaCompactSpace N]
  [ConnectedSpace N] [NoncompactSpace N]

private local instance spatialPositiveC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

namespace SpatialNeckWitness

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem compact_end_sides
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h) :
    ∃ B U : Set N,
      IsConnected B ∧ IsConnected U ∧ IsOpen B ∧ IsOpen U ∧ Disjoint B U ∧
      B ∪ U = W.centralSphereᶜ ∧
      IsCompact (closure B) ∧ ¬ IsCompact (closure U) ∧
      closure B = B ∪ W.centralSphere ∧ interior (closure B) = B ∧
      frontier (closure B) = W.centralSphere ∧ frontier U = W.centralSphere ∧
      (((∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ B) ∧
        (∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W.embedding x ∈ U)) ∨
       ((∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ U) ∧
        (∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W.embedding x ∈ B))) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W.dimension_three]; norm_num⟩
  let _ : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  let _ : T3Space N := inferInstance
  let _ : RiemannianBundle (fun x : N => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x) :=
    ⟨⟨h.inner, h.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  let _ : CompleteSpace N := W.complete.complete
  have hEnorm : IsMetricNorm (I := I) (M := N) h := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) h x v
  let _ : MetricSpace N := riemMetricSpace (I := I) (M := N)
  let _ : ProperSpace N := properSpace_riemMetric (I := I) W.complete.complete h hEnorm
  let _ : IsRiemannianManifold I N := ⟨fun x y => by
    rw [edist_dist, riemMetric_dist_eq (I := I)]
    exact ENNReal.ofReal_toReal (Exponential.riemannianEDist_ne_top (I := I) x y)⟩
  obtain ⟨_S, _s, _hs, _hne, _hcompact, _hconv, _hboundary, _hdim, e, _he⟩ :=
    DifferentialGeometry.Geometry.Topology.exists_point_soul_diffeomorph h hEnorm hsec p
  exact W.compact_end_sides_of_homeomorph e.toHomeomorph

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckPositiveTopology.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckReflection.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance reflectionSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private def neckReflectionMap (epsilon : ℝ) (x : spatialNeckBuffer epsilon) :
    spatialNeckBuffer epsilon :=
  ⟨cylinderAxialScale (-1) (by norm_num) x.val, by
    obtain ⟨hlo, hhi⟩ := x.property
    change -epsilon⁻¹ - 1 < -1 * x.val.2 ∧ -1 * x.val.2 < epsilon⁻¹ + 1
    constructor <;> linarith⟩

private theorem neckReflectionMap_involutive (epsilon : ℝ) :
    Function.Involutive (neckReflectionMap epsilon) := by
  intro x
  apply Subtype.ext
  change (x.val.1, -1 * (-1 * x.val.2)) = x.val
  simp only [neg_one_mul, neg_neg, Prod.mk.eta]

private theorem neckReflectionMap_smooth (epsilon : ℝ) :
    ContMDiff SpatialNeckCylinderModel SpatialNeckCylinderModel ∞
      (neckReflectionMap epsilon) := by
  apply (ContMDiff.subtypeVal_comp_iff (spatialNeckBuffer epsilon) _).mp
  exact (cylinderAxialScale (-1) (by norm_num)).contMDiff.comp
    (contMDiff_subtype_val (I := SpatialNeckCylinderModel))


def spatialNeckReflection (epsilon : ℝ) :
    spatialNeckBuffer epsilon ≃ₘ⟮SpatialNeckCylinderModel, SpatialNeckCylinderModel⟯
      spatialNeckBuffer epsilon where
  toEquiv :=
    { toFun := neckReflectionMap epsilon
      invFun := neckReflectionMap epsilon
      left_inv := neckReflectionMap_involutive epsilon
      right_inv := neckReflectionMap_involutive epsilon }
  contMDiff_toFun := neckReflectionMap_smooth epsilon
  contMDiff_invFun := neckReflectionMap_smooth epsilon

@[simp] theorem spatialNeckReflection_val (epsilon : ℝ)
    (x : spatialNeckBuffer epsilon) :
    (spatialNeckReflection epsilon x).val = (x.val.1, -x.val.2) := by
  change (x.val.1, -1 * x.val.2) = _
  rw [neg_one_mul]

@[simp] theorem spatialNeckReflection_involutive (epsilon : ℝ)
    (x : spatialNeckBuffer epsilon) :
    spatialNeckReflection epsilon (spatialNeckReflection epsilon x) = x :=
  neckReflectionMap_involutive epsilon x

@[simp] theorem spatialNeckReflection_central (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (y : SpatialNeckSphere) :
    spatialNeckReflection epsilon (spatialNeckCentralPoint epsilon hepsilon y) =
      spatialNeckCentralPoint epsilon hepsilon y := by
  apply Subtype.ext
  rw [spatialNeckReflection_val]
  simp only [spatialNeckCentralPoint, neg_zero]

theorem spatialNeckReflection_core_iff (epsilon : ℝ) (x : spatialNeckBuffer epsilon) :
    spatialNeckReflection epsilon x ∈ spatialNeckClosedCore epsilon ↔
      x ∈ spatialNeckClosedCore epsilon := by
  change (-epsilon⁻¹ ≤ (spatialNeckReflection epsilon x).val.2 ∧
      (spatialNeckReflection epsilon x).val.2 ≤ epsilon⁻¹) ↔
    (-epsilon⁻¹ ≤ x.val.2 ∧ x.val.2 ≤ epsilon⁻¹)
  rw [spatialNeckReflection_val]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith

theorem spatialNeckReflection_image_core (epsilon : ℝ) :
    spatialNeckReflection epsilon '' spatialNeckClosedCore epsilon =
      spatialNeckClosedCore epsilon := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (spatialNeckReflection_core_iff epsilon y).mpr hy
  · intro hx
    exact ⟨spatialNeckReflection epsilon x,
      (spatialNeckReflection_core_iff epsilon x).mpr hx,
      spatialNeckReflection_involutive epsilon x⟩


theorem spatialNeckReflection_mfderiv (epsilon : ℝ) (x : spatialNeckBuffer epsilon)
    (V : TangentSpace SpatialNeckCylinderModel x) :
    mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel
      (spatialNeckReflection epsilon) x V = (V.1, -V.2) := by
  let ρ := spatialNeckReflection epsilon
  let ψ := cylinderAxialScale (-1) (by norm_num)
  have hv : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel
      (Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) x :=
    (contMDiff_subtype_val (I := SpatialNeckCylinderModel) (n := ∞)).mdifferentiableAt (by decide)
  have hvρ : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel
      (Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) (ρ x) :=
    (contMDiff_subtype_val (I := SpatialNeckCylinderModel) (n := ∞)).mdifferentiableAt (by decide)
  have hρ := ρ.contMDiff.mdifferentiableAt (x := x) (by decide)
  have hψ := ψ.contMDiff.mdifferentiableAt (x := x.val) (by decide)
  have hchain : mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel
      (ψ ∘ (Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder)) x =
      (mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel
        (Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) (ρ x)).comp
        (mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel ρ x) :=
    mfderiv_comp x hvρ hρ
  rw [mfderiv_comp x hψ hv, mfderiv_subtype_val, mfderiv_subtype_val] at hchain
  have hvalue := congrArg
    (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) => L V)
    hchain
  change mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel ψ x.val V =
    mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel ρ x V at hvalue
  have hscale := cylinderAxialScale_mfderiv (-1) (by norm_num) x.val V
  change (mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel ψ x.val V :
    EuclideanSpace ℝ (Fin 2) × ℝ) = (V.1, -1 * V.2) at hscale
  simp only [neg_one_mul] at hscale
  exact hvalue.symm.trans hscale


theorem spatialNeckReflection_pullback_reference (epsilon : ℝ) :
    DifferentialGeometry.Diffeomorph.pullbackMetric
      (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon))
      (spatialNeckReflection epsilon) =
      unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  let ρ := spatialNeckReflection epsilon
  have hpull := DifferentialGeometry.Diffeomorph.pullbackMetric_inner
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) ρ x v w
  have hrestrict := SmoothRiemannianMetric.restrictOpen_inner unitCylinderMetric
    (spatialNeckBuffer epsilon) (ρ x)
    (mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel ρ x v)
    (mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel ρ x w)
  have hd := congrArg₂
    (fun V Z : EuclideanSpace ℝ (Fin 2) × ℝ => unitCylinderMetric.inner (ρ x).val V Z)
    (spatialNeckReflection_mfderiv epsilon x v) (spatialNeckReflection_mfderiv epsilon x w)
  have hpoint := congrArg
    (fun q : SpatialNeckCylinder => unitCylinderMetric.inner q (v.1, -v.2) (w.1, -w.2))
    (spatialNeckReflection_val epsilon x)
  have hneg := unitCylinderMetric_inner x.val.1 (-x.val.2) v.1 w.1 (-v.2) (-w.2)
  simp only [neg_mul_neg] at hneg
  have hpos := unitCylinderMetric_inner x.val.1 x.val.2 v.1 w.1 v.2 w.2
  have hright := SmoothRiemannianMetric.restrictOpen_inner unitCylinderMetric
    (spatialNeckBuffer epsilon) x v w
  exact (((hpull.trans hrestrict).trans hd).trans hpoint).trans
    ((hneg.trans hpos.symm).trans hright.symm)


theorem spatialNeckReflection_metricDerivNormSupOn (epsilon : ℝ) (p : ℕ)
    (g : SmoothRiemannianMetric SpatialNeckCylinderModel (spatialNeckBuffer epsilon)) :
    let gRef := unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)
    metricDerivNormSupOn (I := SpatialNeckCylinderModel) (spatialNeckClosedCore epsilon) p
      (DifferentialGeometry.Diffeomorph.pullbackMetric g (spatialNeckReflection epsilon))
      gRef gRef =
      metricDerivNormSupOn (I := SpatialNeckCylinderModel) (spatialNeckClosedCore epsilon) p
        g gRef gRef := by
  have : IsManifold SpatialNeckCylinderModel 1 (spatialNeckBuffer epsilon) :=
    IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold SpatialNeckCylinderModel 2 (spatialNeckBuffer epsilon) :=
    IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold SpatialNeckCylinderModel ((∞ : WithTop ℕ∞) + 1)
      (spatialNeckBuffer epsilon) := by
    change IsManifold SpatialNeckCylinderModel ∞ (spatialNeckBuffer epsilon)
    infer_instance
  have hnorm := metricDerivNormSupOn_pullback_image (I := SpatialNeckCylinderModel)
    (spatialNeckClosedCore epsilon) p g
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon))
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon))
    (spatialNeckReflection epsilon)
  simp only [spatialNeckReflection_pullback_reference, spatialNeckReflection_image_core] at hnorm
  exact hnorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

def reflect : SpatialNeckWitness h yStar p epsilon where
  dimension_three := W.dimension_three
  complete := W.complete
  epsilon_pos := W.epsilon_pos
  scalar_pos := W.scalar_pos
  embedding := W.embedding.comp ⟨spatialNeckReflection epsilon,
    (spatialNeckReflection epsilon).continuous⟩
  smooth_embedding := by
    have hW : IsLocalDiffeomorph SpatialNeckCylinderModel I ∞ W.embedding := fun x =>
      immersionAt_isLocalDiffeomorphAt_of_finrank_eq
        (by simpa [Module.finrank_prod] using W.dimension_three.symm)
        (W.smooth_embedding.isImmersion.isImmersionAt x)
    apply localDiffeomorph_isSmoothEmbedding_of_injective
    · intro x
      exact ((spatialNeckReflection epsilon).isLocalDiffeomorph x).comp (K := I) N
        (hW (spatialNeckReflection epsilon x))
    · exact W.smooth_embedding.isEmbedding.injective.comp
        (spatialNeckReflection epsilon).injective
  marked := by
    change W.embedding (spatialNeckReflection epsilon
      (spatialNeckCentralPoint epsilon W.epsilon_pos yStar)) = p
    rw [spatialNeckReflection_central]
    exact W.marked
  normalizedMetric := DifferentialGeometry.Diffeomorph.pullbackMetric
    W.normalizedMetric (spatialNeckReflection epsilon)
  normalized_inner := by
    intro x v w
    rw [DifferentialGeometry.Diffeomorph.pullbackMetric_inner, W.normalized_inner]
    have hd := mfderiv_comp x
      (W.smooth_embedding.contMDiff.mdifferentiableAt (by decide))
      ((spatialNeckReflection epsilon).contMDiff.mdifferentiableAt (by decide))
    have hv := congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] E => L v) hd
    have hw := congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] E => L w) hd
    change _ = ((spatialNeckScale h p) ^ 2)⁻¹ *
      h.inner (W.embedding (spatialNeckReflection epsilon x))
        (mfderiv SpatialNeckCylinderModel I (W.embedding ∘ spatialNeckReflection epsilon) x v)
        (mfderiv SpatialNeckCylinderModel I (W.embedding ∘ spatialNeckReflection epsilon) x w)
    exact congrArg (fun z : ℝ => ((spatialNeckScale h p) ^ 2)⁻¹ * z)
      (congrArg₂ (fun V Z : E =>
        h.inner (W.embedding (spatialNeckReflection epsilon x)) V Z) hv hw).symm
  closeness := by
    rw [spatialNeckReflection_metricDerivNormSupOn]
    exact W.closeness

@[simp] theorem reflect_embedding (x : spatialNeckBuffer epsilon) :
    W.reflect.embedding x = W.embedding (spatialNeckReflection epsilon x) := rfl

@[simp] theorem reflect_centralMap (y : SpatialNeckSphere) :
    W.reflect.centralMap y = W.centralMap y := by
  change W.embedding (spatialNeckReflection epsilon
    (spatialNeckCentralPoint epsilon W.epsilon_pos y)) = W.centralMap y
  rw [spatialNeckReflection_central]
  rfl

@[simp] theorem reflect_centralSphere : W.reflect.centralSphere = W.centralSphere := by
  rw [W.reflect.centralSphere_eq_range, W.centralSphere_eq_range]
  congr 1
  funext y
  exact W.reflect_centralMap y

@[simp] theorem reflect_core : W.reflect.core = W.core := by
  change (W.embedding ∘ spatialNeckReflection epsilon) '' spatialNeckClosedCore epsilon = _
  calc
    _ = W.embedding '' (spatialNeckReflection epsilon '' spatialNeckClosedCore epsilon) :=
      (Set.image_image W.embedding (spatialNeckReflection epsilon) _).symm
    _ = W.core := congrArg (fun K => W.embedding '' K) (spatialNeckReflection_image_core epsilon)

@[simp] theorem reflect_image : W.reflect.image = W.image := by
  ext q
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨spatialNeckReflection epsilon x, hx⟩
  · rintro ⟨x, rfl⟩
    refine ⟨spatialNeckReflection epsilon x, ?_⟩
    rw [W.reflect_embedding, spatialNeckReflection_involutive]

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckReflection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOrientedSides.lean ======
section


set_option autoImplicit false

noncomputable section

open Manifold Set
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [T2Space (TangentBundle I N)] [SigmaCompactSpace N]
  [ConnectedSpace N] [NoncompactSpace N]

namespace SpatialNeckWitness

theorem exists_oriented_compact_end_sides
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h) :
    ∃ W' : SpatialNeckWitness h yStar p epsilon,
      (W' = W ∨ W' = W.reflect) ∧ W'.centralSphere = W.centralSphere ∧
      W'.core = W.core ∧ W'.image = W.image ∧
      ∃ B U : Set N,
        IsConnected B ∧ IsConnected U ∧ IsOpen B ∧ IsOpen U ∧ Disjoint B U ∧
        B ∪ U = W.centralSphereᶜ ∧
        IsCompact (closure B) ∧ ¬ IsCompact (closure U) ∧
        closure B = B ∪ W.centralSphere ∧ interior (closure B) = B ∧
        frontier (closure B) = W.centralSphere ∧ frontier U = W.centralSphere ∧
        (∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W'.embedding x ∈ B) ∧
        (∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W'.embedding x ∈ U) := by
  obtain ⟨B, U, hB, hU, hBop, hUop, hBU, hcover, hBc, hUnc, hcl, hint, hfr, hUfr,
    hsides⟩ := W.compact_end_sides hsec
  rcases hsides with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · exact ⟨W, Or.inl rfl, rfl, rfl, rfl, B, U, hB, hU, hBop, hUop, hBU,
      hcover, hBc, hUnc, hcl, hint, hfr, hUfr, hn, hp⟩
  · refine ⟨W.reflect, Or.inr rfl, W.reflect_centralSphere, W.reflect_core,
      W.reflect_image, B, U, hB, hU, hBop, hUop, hBU, hcover, hBc, hUnc,
      hcl, hint, hfr, hUfr, ?_, ?_⟩
    · intro x hx
      rw [W.reflect_embedding]
      apply hp
      rw [spatialNeckReflection_val]
      exact neg_pos.mpr hx
    · intro x hx
      rw [W.reflect_embedding]
      apply hn
      rw [spatialNeckReflection_val]
      exact neg_neg_of_pos hx

omit [T2Space (TangentBundle I N)] in
theorem exists_oriented_compact_end_sides_of_homotopic_disjoint
    [LocallyConnectedSpace N]
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (r : C(N, N)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id N))
    (hdisjoint : Disjoint (range r) W.centralSphere)
    (hends : ¬ DifferentialGeometry.Geometry.Topology.HasAtLeastEnds N 2) :
    ∃ W' : SpatialNeckWitness h yStar p epsilon,
      (W' = W ∨ W' = W.reflect) ∧ W'.centralSphere = W.centralSphere ∧
      W'.core = W.core ∧ W'.image = W.image ∧
      ∃ B U : Set N,
        IsConnected B ∧ IsConnected U ∧ IsOpen B ∧ IsOpen U ∧ Disjoint B U ∧
        B ∪ U = W.centralSphereᶜ ∧
        IsCompact (closure B) ∧ ¬ IsCompact (closure U) ∧
        closure B = B ∪ W.centralSphere ∧ interior (closure B) = B ∧
        frontier (closure B) = W.centralSphere ∧ frontier U = W.centralSphere ∧
        (∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W'.embedding x ∈ B) ∧
        (∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W'.embedding x ∈ U) := by
  obtain ⟨B, U, hB, hU, hBop, hUop, hBU, hcover, hBc, hUnc, hcl, hint, hfr, hUfr,
    hsides⟩ := W.compact_end_sides_of_homotopic_disjoint r hr hdisjoint hends
  rcases hsides with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · exact ⟨W, Or.inl rfl, rfl, rfl, rfl, B, U, hB, hU, hBop, hUop, hBU,
      hcover, hBc, hUnc, hcl, hint, hfr, hUfr, hn, hp⟩
  · refine ⟨W.reflect, Or.inr rfl, W.reflect_centralSphere, W.reflect_core,
      W.reflect_image, B, U, hB, hU, hBop, hUop, hBU, hcover, hBc, hUnc,
      hcl, hint, hfr, hUfr, ?_, ?_⟩
    · intro x hx
      rw [W.reflect_embedding]
      apply hp
      rw [spatialNeckReflection_val]
      exact neg_pos.mpr hx
    · intro x hx
      rw [W.reflect_embedding]
      apply hn
      rw [spatialNeckReflection_val]
      exact neg_neg_of_pos hx

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOrientedSides.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOrderedSides.lean ======
section


set_option autoImplicit false

noncomputable section

open Manifold Set Topology
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance orderedSidesSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private local instance orderedSidesSphereConnected : ConnectedSpace SpatialNeckSphere := by
  apply Subtype.connectedSpace
  apply isConnected_sphere
  · exact Module.one_lt_rank_of_one_lt_finrank (by simp)
  · norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance orderedSidesC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

structure SpatialNeckSideData {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon) where
  lower : ℝ → Set N
  upper : ℝ → Set N
  slice_spec : ∀ s : ℝ, |s| < epsilon⁻¹ + 1 →
    IsConnected (lower s) ∧ IsConnected (upper s) ∧
      IsOpen (lower s) ∧ IsOpen (upper s) ∧ Disjoint (lower s) (upper s) ∧
      lower s ∪ upper s = (W.embedding '' {x : spatialNeckBuffer epsilon | x.val.2 = s})ᶜ ∧
      IsCompact (closure (lower s)) ∧ ¬ IsCompact (closure (upper s)) ∧
      closure (lower s) = lower s ∪ W.embedding '' {x : spatialNeckBuffer epsilon | x.val.2 = s} ∧
      interior (closure (lower s)) = lower s ∧
      frontier (lower s) = W.embedding '' {x : spatialNeckBuffer epsilon | x.val.2 = s} ∧
      frontier (upper s) = W.embedding '' {x : spatialNeckBuffer epsilon | x.val.2 = s}
  negative : ∀ s : ℝ, |s| < epsilon⁻¹ + 1 →
    ∀ x : spatialNeckBuffer epsilon, x.val.2 < s → W.embedding x ∈ lower s
  positive : ∀ s : ℝ, |s| < epsilon⁻¹ + 1 →
    ∀ x : spatialNeckBuffer epsilon, s < x.val.2 → W.embedding x ∈ upper s
  ordered_band : ∀ s t : ℝ, |s| < epsilon⁻¹ + 1 → |t| < epsilon⁻¹ + 1 → s < t →
    closure (lower s) ⊆ lower t ∧
      closure (lower t) = closure (lower s) ∪
        W.embedding '' {x : spatialNeckBuffer epsilon | s ≤ x.val.2 ∧ x.val.2 ≤ t} ∧
      (W.embedding '' {x : spatialNeckBuffer epsilon | s ≤ x.val.2 ∧ x.val.2 ≤ t})ᶜ =
        lower s ∪ upper t

namespace SpatialNeckSideData

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} {W : SpatialNeckWitness h yStar p epsilon}
  (D : SpatialNeckSideData W)

theorem path_crosses_slice (s : ℝ) (hs : |s| < epsilon⁻¹ + 1)
    {x y : N} (hx : x ∈ D.lower s) (hy : y ∈ D.upper s) (γ : Path x y) :
    ∃ u, γ u ∈ W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s} := by
  by_contra! havoid
  obtain ⟨_hB, _hU, hBop, hUop, hBU, hcover, _hc, _hnc, _hcl, _hint, _hBfr, _hUfr⟩ :=
    D.slice_spec s hs
  have hsub : range γ ⊆ D.lower s ∪ D.upper s := by
    rw [hcover]
    rintro q ⟨u, rfl⟩
    exact havoid u
  have hleft : range γ ⊆ D.lower s :=
    (isConnected_range γ.continuous).isPreconnected.subset_left_of_subset_union
      hBop hUop hBU hsub ⟨x, ⟨0, γ.source⟩, hx⟩
  exact Set.disjoint_left.mp hBU (hleft ⟨1, γ.target⟩) hy

theorem continuous_curve_crosses_slice (s : ℝ) (hs : |s| < epsilon⁻¹ + 1)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → N} (hγ : ContinuousOn γ (Icc a b))
    (ha : γ a ∈ D.lower s) (hb : γ b ∈ D.upper s) :
    ∃ u ∈ Icc a b, γ u ∈ W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s} := by
  by_contra! havoid
  obtain ⟨_hB, _hU, hBop, hUop, hBU, hcover, _hc, _hnc, _hcl, _hint, _hBfr, _hUfr⟩ :=
    D.slice_spec s hs
  have hsub : γ '' Icc a b ⊆ D.lower s ∪ D.upper s := by
    rw [hcover]
    rintro q ⟨u, hu, rfl⟩
    exact havoid u hu
  have hleft : γ '' Icc a b ⊆ D.lower s :=
    (isPreconnected_Icc.image γ hγ).subset_left_of_subset_union hBop hUop hBU hsub
      ⟨γ a, ⟨a, ⟨le_rfl, hab⟩, rfl⟩, ha⟩
  exact Set.disjoint_left.mp hBU (hleft ⟨b, ⟨hab, le_rfl⟩, rfl⟩) hb


theorem closure_lower_eq_compl_upper (s : ℝ) (hs : |s| < epsilon⁻¹ + 1) :
    closure (D.lower s) = (D.upper s)ᶜ := by
  classical
  obtain ⟨_hB, _hU, _hBop, _hUop, hBU, hcover, _hc, _hnc, hcl, _hint, _hBfr, _hUfr⟩ :=
    D.slice_spec s hs
  rw [hcl]
  ext x
  have hu : (x ∈ D.lower s ∨ x ∈ D.upper s) ↔
      x ∉ W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s} :=
    Iff.of_eq (congrArg (fun U : Set N => x ∈ U) hcover)
  have hd : ¬ (x ∈ D.lower s ∧ x ∈ D.upper s) :=
    fun hx => Set.disjoint_left.mp hBU hx.1 hx.2
  change (x ∈ D.lower s ∨ x ∈ W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s}) ↔
    x ∉ D.upper s
  tauto


theorem marked_mem_lower (s : ℝ) (hs : |s| < epsilon⁻¹ + 1) (hspos : 0 < s) :
    p ∈ D.lower s := by
  have hmem := D.negative s hs (spatialNeckCentralPoint epsilon W.epsilon_pos yStar) hspos
  rwa [W.marked] at hmem


theorem marked_mem_upper (s : ℝ) (hs : |s| < epsilon⁻¹ + 1) (hsneg : s < 0) :
    p ∈ D.upper s := by
  have hmem := D.positive s hs (spatialNeckCentralPoint epsilon W.epsilon_pos yStar) hsneg
  rwa [W.marked] at hmem

end SpatialNeckSideData

namespace SpatialNeckWitness

private theorem side_data_of_oriented [I.Boundaryless]
    [ConnectedSpace N] [LocallyConnectedSpace N] [NoncompactSpace N]
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (ρ : C(N, N)) (hρ : ContinuousMap.Homotopic ρ (ContinuousMap.id N))
    (hdisjoint : Disjoint (range ρ) W.centralSphere)
    (B0 : Set N) (hB0 : IsConnected B0) (hB0op : IsOpen B0)
    (hB0c : IsCompact (closure B0)) (hB0fr : frontier B0 = W.centralSphere)
    (hn0 : ∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ B0) :
    Nonempty (SpatialNeckSideData W) := by
  let r := epsilon⁻¹ + 1
  have hepsilon : 0 < epsilon := W.epsilon_pos
  have hr : 0 < r := by dsimp only [r]; positivity
  let ξ : {q : SpatialNeckCylinder // -r < q.2 ∧ q.2 < r} ≃ₜ spatialNeckBuffer epsilon :=
    Homeomorph.setCongr (s := {q : SpatialNeckCylinder | -r < q.2 ∧ q.2 < r})
      (t := (spatialNeckBuffer epsilon : Set SpatialNeckCylinder)) (by
      ext q
      change (-(epsilon⁻¹ + 1) < q.2 ∧ q.2 < epsilon⁻¹ + 1) ↔
        (-epsilon⁻¹ - 1 < q.2 ∧ q.2 < epsilon⁻¹ + 1)
      simp only [neg_add, sub_eq_add_neg])
  let η0 := bicollarLineHomeomorph (A := SpatialNeckSphere) r hr
  let η : SpatialNeckCylinder ≃ₜ spatialNeckBuffer epsilon := η0.trans ξ
  let φ0 : {q : SpatialNeckCylinder // -r < q.2 ∧ q.2 < r} → N := W.embedding ∘ ξ
  let φ : SpatialNeckCylinder → N := W.embedding ∘ η
  have hφ0 : IsOpenEmbedding φ0 := W.embedding_isOpenEmbedding.comp ξ.isOpenEmbedding
  have hφ : IsOpenEmbedding φ := W.embedding_isOpenEmbedding.comp η.isOpenEmbedding
  let f := OpenPartialHomeomorph.univBall (0 : ℝ) r
  let σ : ℝ → ℝ := f.symm
  have hcenter : range (fun y => φ (y, 0)) = W.centralSphere := by
    rw [W.centralSphere_eq_range]
    congr 1
    funext y
    apply congrArg W.embedding
    apply Subtype.ext
    exact bicollarLineHomeomorph_center r hr y
  have hdisjointφ : Disjoint (range ρ) (range (fun y => φ (y, 0))) := by
    rwa [hcenter]
  have hdisjointφ0 : Disjoint (range ρ)
      (range (fun y => φ0 ⟨(y, 0), by constructor <;> linarith⟩)) := by
    have hcenter0 : range (fun y => φ0 ⟨(y, 0), by constructor <;> linarith⟩) =
        W.centralSphere := by
      rw [W.centralSphere_eq_range]
      rfl
    rwa [hcenter0]
  have hpoint : φ (yStar, 0 - 1) ∈ B0 := by
    apply hn0
    exact (bicollarLineHomeomorph_negative_iff r hr yStar (0 - 1)).mpr (by norm_num)
  have hzeroEq := connectedComponentIn_compl_frontier_eq hB0 hB0op hpoint
  rw [hB0fr, ← hcenter] at hzeroEq
  have hzero : IsCompact (closure (bicollarLowerSide φ yStar 0)) := by
    change IsCompact (closure (connectedComponentIn (range (fun y => φ (y, 0)))ᶜ
      (φ (yStar, 0 - 1))))
    rwa [hzeroEq]
  have hslice (s : ℝ) (hs : |s| < r) :
      range (fun y => φ (y, σ s)) =
        W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s} := by
    have hfs : f (σ s) = s := bicollar_axial_apply_inverse r hr s (abs_lt.mp hs)
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨η (y, σ s), hfs, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.val.1, congrArg W.embedding ?_⟩
      exact Subtype.ext (Prod.ext rfl (hfs.trans hx.symm))
  have hξimage (P : ℝ → Prop) :
      ξ '' {q : {q : SpatialNeckCylinder // -r < q.2 ∧ q.2 < r} | P q.val.2} =
        {q : spatialNeckBuffer epsilon | P q.val.2} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨ξ.symm x, hx, ξ.apply_symm_apply x⟩
  let B : ℝ → Set N := fun s => bicollarLowerSide φ yStar (σ s)
  let U : ℝ → Set N := fun s => bicollarUpperSide φ yStar (σ s)
  refine ⟨⟨B, U, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    obtain ⟨hB, hU, hBop, hUop, hBU, hcover, hBfr, hUfr, hBcl, _hUcl, _hn, _hp⟩ :=
      bicollar_slice_components_of_homotopic_disjoint
        φ hφ ρ hρ hdisjointφ yStar (σ s)
    rw [hslice s hs] at hcover hBfr hUfr hBcl
    exact ⟨hB, hU, hBop, hUop, hBU, hcover,
      bicollar_lower_compact_of_zero_of_homotopic_disjoint
        φ hφ ρ hρ hdisjointφ yStar hzero (σ s),
      bicollar_upper_noncompact_of_homotopic_disjoint
        φ hφ ρ hρ hdisjointφ yStar hzero (σ s), hBcl,
      bicollar_lower_regular_open_of_homotopic_disjoint
        φ hφ ρ hρ hdisjointφ yStar (σ s), hBfr, hUfr⟩
  · intro s hs x hx
    obtain ⟨_hB, _hU, _hBop, _hUop, _hBU, _hcover, _hBfr, _hUfr, _hBcl, _hUcl, hn, _hp⟩ :=
      bicollar_slice_components_of_homotopic_disjoint
        φ hφ ρ hρ hdisjointφ yStar (σ s)
    have hrecover : f (η.symm x).2 = x.val.2 :=
      congrArg (fun q : spatialNeckBuffer epsilon => q.val.2) (η.apply_symm_apply x)
    have hfs : f (σ s) = s := bicollar_axial_apply_inverse r hr s (abs_lt.mp hs)
    have hparam : (η.symm x).2 < σ s := by
      apply (bicollar_axial_strictMono r hr).lt_iff_lt.mp
      rw [hrecover, hfs]
      exact hx
    have hmem := hn (η.symm x).1 (η.symm x).2 hparam
    change W.embedding (η (η.symm x)) ∈ B s at hmem
    rwa [η.apply_symm_apply] at hmem
  · intro s hs x hx
    obtain ⟨_hB, _hU, _hBop, _hUop, _hBU, _hcover, _hBfr, _hUfr, _hBcl, _hUcl, _hn, hp⟩ :=
      bicollar_slice_components_of_homotopic_disjoint
        φ hφ ρ hρ hdisjointφ yStar (σ s)
    have hrecover : f (η.symm x).2 = x.val.2 :=
      congrArg (fun q : spatialNeckBuffer epsilon => q.val.2) (η.apply_symm_apply x)
    have hfs : f (σ s) = s := bicollar_axial_apply_inverse r hr s (abs_lt.mp hs)
    have hparam : σ s < (η.symm x).2 := by
      apply (bicollar_axial_strictMono r hr).lt_iff_lt.mp
      rw [hrecover, hfs]
      exact hx
    have hmem := hp (η.symm x).1 (η.symm x).2 hparam
    change W.embedding (η (η.symm x)) ∈ U s at hmem
    rwa [η.apply_symm_apply] at hmem
  · intro s t hs ht hst
    obtain ⟨hnest, hcl, hcompl⟩ :=
      finite_bicollar_ordered_band_of_homotopic_disjoint r hr φ0 hφ0 yStar
      ρ hρ hdisjointφ0 hzero s t (abs_lt.mp hs) (abs_lt.mp ht) hst
    have hband : φ0 '' {q | s ≤ q.val.2 ∧ q.val.2 ≤ t} =
        W.embedding '' {q : spatialNeckBuffer epsilon | s ≤ q.val.2 ∧ q.val.2 ≤ t} := by
      change (W.embedding ∘ ξ) '' _ = _
      rw [image_comp, hξimage (fun z => s ≤ z ∧ z ≤ t)]
    rw [hband] at hcl hcompl
    exact ⟨hnest, hcl, hcompl⟩

theorem exists_ordered_compact_end_sides [I.Boundaryless] [ConnectedSpace N] [NoncompactSpace N]
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h) :
    ∃ W' : SpatialNeckWitness h yStar p epsilon,
      (W' = W ∨ W' = W.reflect) ∧ W'.centralSphere = W.centralSphere ∧
      W'.core = W.core ∧ W'.image = W.image ∧ Nonempty (SpatialNeckSideData W') := by
  obtain ⟨W', hchoice, hsphere, hcore, himage, B, U, hB, hU, hBop, _hUop, _hBU,
    hcover, hBc, _hUnc, _hcl, hint, hfr, _hUfr, hn, _hp⟩ :=
      W.exists_oriented_compact_end_sides hsec
  obtain ⟨e⟩ := W'.nonempty_ambient_homeomorph hsec
  let _ : LocallyPathConnectedSpace N := e.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨q, hqU⟩ := hU.nonempty
  let ρ : C(N, N) := ContinuousMap.const N q
  have hρ : ContinuousMap.Homotopic ρ (ContinuousMap.id N) := by
    refine ⟨{
      toFun := fun z => e.symm ((1 - (z.1 : ℝ)) • e q + (z.1 : ℝ) • e z.2)
      continuous_toFun := e.symm.continuous.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (e.continuous.comp continuous_snd)))
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      simp [ρ]
    · intro x
      simp
  have hdisjoint : Disjoint (range ρ) W'.centralSphere := by
    rw [Set.disjoint_left]
    rintro x ⟨y, rfl⟩ hx
    have hq : q ∈ B ∪ U := Or.inr hqU
    rw [hcover] at hq
    exact hq (hsphere ▸ hx)
  have hfront : frontier B = W'.centralSphere := by
    have hsame : frontier B = frontier (closure B) := by
      rw [frontier, frontier, closure_closure, hBop.interior_eq, hint]
    exact hsame.trans (hfr.trans hsphere.symm)
  exact ⟨W', hchoice, hsphere, hcore, himage,
    side_data_of_oriented W' ρ hρ hdisjoint B hB hBop hBc hfront hn⟩


theorem exists_ordered_compact_end_sides_of_homotopic_disjoint [I.Boundaryless]
    [ConnectedSpace N] [LocallyConnectedSpace N] [NoncompactSpace N]
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (ρ : C(N, N)) (hρ : ContinuousMap.Homotopic ρ (ContinuousMap.id N))
    (hdisjoint : Disjoint (range ρ) W.centralSphere)
    (hends : ¬ DifferentialGeometry.Geometry.Topology.HasAtLeastEnds N 2) :
    ∃ W' : SpatialNeckWitness h yStar p epsilon,
      (W' = W ∨ W' = W.reflect) ∧ W'.centralSphere = W.centralSphere ∧
      W'.core = W.core ∧ W'.image = W.image ∧ Nonempty (SpatialNeckSideData W') := by
  obtain ⟨W', hchoice, hsphere, hcore, himage, B, U, hB, _hU, hBop, _hUop, _hBU,
    _hcover, hBc, _hUnc, _hcl, hint, hfr, _hUfr, hn, _hp⟩ :=
      W.exists_oriented_compact_end_sides_of_homotopic_disjoint ρ hρ hdisjoint hends
  have hfront : frontier B = W'.centralSphere := by
    have hsame : frontier B = frontier (closure B) := by
      rw [frontier, frontier, closure_closure, hBop.interior_eq, hint]
    exact hsame.trans (hfr.trans hsphere.symm)
  have hdisjoint' : Disjoint (range ρ) W'.centralSphere := by rwa [hsphere]
  exact ⟨W', hchoice, hsphere, hcore, himage,
    side_data_of_oriented W' ρ hρ hdisjoint' B hB hBop hBc hfront hn⟩

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOrderedSides.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardAngle.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

namespace SpatialNeckSideData

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} {W : SpatialNeckWitness h yStar p epsilon}
  (D : SpatialNeckSideData W)

private theorem marked_ne_outward (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    {x : N} (hx : x ∈ D.upper (5 * Real.pi)) : p ≠ x := by
  have hgap := spatialNeckControlEpsilon_inverse_gap W.epsilon_pos hsmall
  have hs : |5 * Real.pi| < epsilon⁻¹ + 1 := by
    rw [abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hp := D.marked_mem_lower (5 * Real.pi) hs (by positivity)
  have hdisjoint := (D.slice_spec (5 * Real.pi) hs).2.2.2.2.1
  intro hpx
  have hxlower : x ∈ D.lower (5 * Real.pi) :=
    (congrArg (fun z : N => z ∈ D.lower (5 * Real.pi)) hpx).mp hp
  exact Set.disjoint_left.mp hdisjoint hxlower hx

section CompatibleMetric

variable [I.Boundaryless] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

private local instance outwardAngleC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

theorem outward_comparisonAngle_le (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {x y : N} (hx : x ∈ D.upper (5 * Real.pi)) (hy : y ∈ D.upper (5 * Real.pi)) :
    comparisonAngle (dist p x) (dist p y) (dist x y) ≤ Real.pi / 6 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W.dimension_three]; norm_num⟩
  let _ : CompleteSpace N := completeMetric_compatible_completeSpace h hEnorm W.complete
  have hgap := spatialNeckControlEpsilon_inverse_gap W.epsilon_pos hsmall
  have hs : |5 * Real.pi| < epsilon⁻¹ + 1 := by
    rw [abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hp := D.marked_mem_lower (5 * Real.pi) hs (by positivity)
  have hpavoid : p ∉ W.embedding '' {z : spatialNeckBuffer epsilon | z.val.2 = 5 * Real.pi} := by
    change p ∈ (W.embedding '' {z : spatialNeckBuffer epsilon | z.val.2 = 5 * Real.pi})ᶜ
    rw [← (D.slice_spec (5 * Real.pi) hs).2.2.2.2.2.1]
    exact Or.inl hp
  obtain ⟨u, hu, huend, hurad⟩ := completeMetric_exists_unit_arm h hEnorm p x
    (D.marked_ne_outward hsmall hx)
  obtain ⟨v, hv, hvend, hvrad⟩ := completeMetric_exists_unit_arm h hEnorm p y
    (D.marked_ne_outward hsmall hy)
  have hu0 : intrinsicGeodesic (I := I) h hEnorm p u 0 ∈ D.lower (5 * Real.pi) := by
    rw [intrinsicGeodesic_zero]
    exact hp
  have hv0 : intrinsicGeodesic (I := I) h hEnorm p v 0 ∈ D.lower (5 * Real.pi) := by
    rw [intrinsicGeodesic_zero]
    exact hp
  have huX : intrinsicGeodesic (I := I) h hEnorm p u (dist p x) ∈ D.upper (5 * Real.pi) := by
    rw [huend]
    exact hx
  have hvY : intrinsicGeodesic (I := I) h hEnorm p v (dist p y) ∈ D.upper (5 * Real.pi) := by
    rw [hvend]
    exact hy
  obtain ⟨a, ha, hsa⟩ := D.continuous_curve_crosses_slice (5 * Real.pi) hs dist_nonneg
    (intrinsicGeodesic_continuous (I := I) h hEnorm p u).continuousOn hu0 huX
  obtain ⟨b, hb, hsb⟩ := D.continuous_curve_crosses_slice (5 * Real.pi) hs dist_nonneg
    (intrinsicGeodesic_continuous (I := I) h hEnorm p v).continuousOn hv0 hvY
  have hapos : 0 < a := by
    by_contra! hn
    have ha0 : a = 0 := le_antisymm hn ha.1
    apply hpavoid
    simpa only [ha0, intrinsicGeodesic_zero] using hsa
  have hbpos : 0 < b := by
    by_contra! hn
    have hb0 : b = 0 := le_antisymm hn hb.1
    apply hpavoid
    simpa only [hb0, intrinsicGeodesic_zero] using hsb
  obtain ⟨za, hza, heqa⟩ := hsa
  obtain ⟨zb, hzb, heqb⟩ := hsb
  have hangle := W.outward_slice_comparisonAngle_lt hsmall za zb hza hzb
  simp only [riemannianEDistOf_eq_riemannianEDist h hEnorm, heqa, heqb,
    hurad a ha, hvrad b hb] at hangle
  have hshort := complete_comparisonAngle_shortening h hEnorm hsec p u v
    a (dist p x) b (dist p y) hapos ha.2 hbpos hb.2 hu hv
    (hurad (dist p x) ⟨dist_nonneg, le_rfl⟩)
    (hvrad (dist p y) ⟨dist_nonneg, le_rfl⟩)
  have hfull := hshort.trans hangle.le
  simpa only [huend, hvend, ← IsRiemannianManifold.out (I := I), ← dist_edist] using hfull

theorem outward_distance_loss (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {x y : N} (hx : x ∈ D.upper (5 * Real.pi)) (hy : y ∈ D.upper (5 * Real.pi))
    (hlarge : 2 * dist p y ≤ dist p x) : dist x y ≤ dist p x - dist p y / 4 := by
  have hangle := D.outward_comparisonAngle_le hEnorm hsmall hsec hx hy
  have hlower : |dist p x - dist p y| ≤ dist x y := by
    simpa only [dist_comm x p, dist_comm y p] using abs_dist_sub_le x y p
  have hupper : dist x y ≤ dist p x + dist p y := by
    simpa only [dist_comm x p] using dist_triangle x p y
  apply comparisonAngle_linear_side_loss
    (dist_pos.mpr (D.marked_ne_outward hsmall hx))
    (dist_pos.mpr (D.marked_ne_outward hsmall hy)) hlower hupper _ hlarge
  linarith [Real.pi_pos]

end CompatibleMetric

end SpatialNeckSideData

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardAngle.lean ======
