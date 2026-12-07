-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompleteMetricMinimizingCurve.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereAntipodalLength.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderSphereLength.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckAmbientDistance.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBandBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Geometry.Comparison.DistanceHessianLocal
import Submission.DG.Bundle.FiberBundleHausdorff
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UnitCylinderMetric
import Submission.DG.Geometry.Metric.Sphere.Round.Intrinsic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckExitLength
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckCoreCurves
import Mathlib.Topology.EMetricSpace.Diam

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompleteMetricMinimizingCurve.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem completeMetric_exists_minimizing_curve
    (g : SmoothRiemannianMetric I N) (hcomplete : RiemannianMetricComplete (I := I) g)
    (p q : N) (hfin : riemannianEDistOf (I := I) g p q ≠ ⊤) :
    ∃ γ : ℝ → N, ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
      γ 0 = p ∧ γ 1 = q ∧
      metricPathELength (I := I) g γ 0 1 = riemannianEDistOf (I := I) g p q := by
  let _ : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  let _ : T3Space N := inferInstance
  let _ : RiemannianBundle (fun x : N => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  let _ : PseudoEMetricSpace N := (EMetricSpace.ofRiemannianMetric I N).toPseudoEMetricSpace
  let _ : CompleteSpace N := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hfin' : riemannianEDist I p q ≠ ⊤ := by
    simpa [riemannianEDistOf] using hfin
  obtain ⟨v, hvexp, hvnorm⟩ := minExp_of_ne_top g hEnorm p q hfin'
  let γ : ℝ → N := intrinsicGeodesic (I := I) g hEnorm p v
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p v).mono (subset_univ _)
  have hγ0 : γ 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p v
  have hγ1 : γ 1 = q := by
    change intrinsicGeodesic (I := I) g hEnorm p v 1 = q
    rw [← expMapIntrinsic_def]
    exact hvexp
  refine ⟨γ, hγ, hγ0, hγ1, ?_⟩
  rw [metricPathELength_eq]
  calc
    _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      exact congrArg (fun z : ℝ => ENNReal.ofReal (Real.sqrt z))
        (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v t)
    _ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
      rw [setLIntegral_const, Real.volume_Ioo]
      norm_num
    _ = riemannianEDist I p q := by
      rw [hvnorm]
      exact ENNReal.ofReal_toReal hfin'
    _ = riemannianEDistOf (I := I) g p q :=
      (riemannianEDistOf_eq_riemannianEDist g hEnorm p q).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompleteMetricMinimizingCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereAntipodalLength.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff _root_.Topology ENNReal RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance antipodalSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem sphere2_antipodal_riemannianEDist_lower (p : SpatialNeckSphere) :
    ENNReal.ofReal Real.pi ≤ riemannianEDistOf (I := 𝓡 2)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p (-p) := by
  let g := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let _ : IsManifold (𝓡 2) 1 SpatialNeckSphere := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace SpatialNeckSphere :=
    Manifold.metrizableSpace (𝓡 2) SpatialNeckSphere
  let _ : T3Space SpatialNeckSphere := inferInstance
  let _ : RiemannianBundle (fun q : SpatialNeckSphere => TangentSpace (𝓡 2) q) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : SpatialNeckSphere => TangentSpace (𝓡 2) q) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro q v w; rfl⟩⟩
  let _ : EMetricSpace SpatialNeckSphere := EMetricSpace.ofRiemannianMetric (𝓡 2) SpatialNeckSphere
  let _ : PseudoEMetricSpace SpatialNeckSphere :=
    (EMetricSpace.ofRiemannianMetric (𝓡 2) SpatialNeckSphere).toPseudoEMetricSpace
  let _ : @CompleteSpace SpatialNeckSphere
      (@PseudoEMetricSpace.toUniformSpace _ ‹PseudoEMetricSpace SpatialNeckSphere›) :=
    (RiemannianMetricComplete.of_compact g).complete
  let _ : ConnectedSpace SpatialNeckSphere := by
    apply Subtype.connectedSpace
    apply isConnected_sphere
    · exact Module.one_lt_rank_of_one_lt_finrank (by simp)
    · norm_num
  have hEnorm : IsMetricNorm (I := 𝓡 2) g :=
    fun q v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g q v
  have hpp : ⟪(p : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  have hpne : p ≠ -p := by
    intro heq
    have hh := congrArg
      (fun q : SpatialNeckSphere => ⟪(p : EuclideanSpace ℝ (Fin 3)),
        (q : EuclideanSpace ℝ (Fin 3))⟫) heq
    change ⟪(p : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫ =
      ⟪(p : EuclideanSpace ℝ (Fin 3)), -(p : EuclideanSpace ℝ (Fin 3))⟫ at hh
    rw [inner_neg_right, hpp] at hh
    norm_num at hh
  have hfin : riemannianEDist (𝓡 2) p (-p) ≠ ⊤ := riemannianEDist_ne_top p (-p)
  have hdne : riemannianEDist (𝓡 2) p (-p) ≠ 0 :=
    fun hzero => hpne (riemannianEDist_eq_zero_imp_eq p (-p) hzero)
  let r : ℝ := (riemannianEDist (𝓡 2) p (-p)).toReal
  have hrpos : 0 < r := ENNReal.toReal_pos hdne hfin
  obtain ⟨v, hvexp, hvnorm⟩ := minExp_of_ne_top g hEnorm p (-p) hfin
  have hinner_v : g.inner p v v = r ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg g p v), hvnorm]
  let w : TangentSpace (𝓡 2) p := r⁻¹ • v
  have hinner_w : g.inner p w w = 1 := by
    dsimp only [w]
    rw [gInner_smul_self, hinner_v, ← mul_pow, inv_mul_cancel₀ hrpos.ne', one_pow]
  have hw : ‖dIncl (n := 2) p w‖ = 1 := by
    have hsq : ‖dIncl (n := 2) p w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← roundMetric_inner]
      exact hinner_w
    nlinarith [norm_nonneg (dIncl (n := 2) p w)]
  have hsmul : r • w = v := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  have hval := round_exp_val hEnorm p w hw r
  rw [hsmul, hvexp] at hval
  have hdot := congrArg
    (fun q : EuclideanSpace ℝ (Fin 3) => ⟪(p : EuclideanSpace ℝ (Fin 3)), q⟫) hval
  change ⟪(p : EuclideanSpace ℝ (Fin 3)), -(p : EuclideanSpace ℝ (Fin 3))⟫ =
    ⟪(p : EuclideanSpace ℝ (Fin 3)),
      Real.cos r • (p : EuclideanSpace ℝ (Fin 3)) + Real.sin r • dIncl (n := 2) p w⟫ at hdot
  simp only [inner_neg_right, inner_add_right, real_inner_smul_right, hpp,
    dIncl_orth, mul_one, mul_zero, add_zero] at hdot
  have hcos : Real.cos r = -1 := hdot.symm
  have hpi : Real.pi ≤ r := by
    by_contra hnot
    have hlt : r < Real.pi := lt_of_not_ge hnot
    have hc := Real.strictAntiOn_cos ⟨hrpos.le, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
    rw [Real.cos_pi, hcos] at hc
    exact (lt_irrefl (-1 : ℝ)) hc
  calc
    ENNReal.ofReal Real.pi ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hpi
    _ = riemannianEDist (𝓡 2) p (-p) := ENNReal.ofReal_toReal hfin
    _ = riemannianEDistOf (I := 𝓡 2) g p (-p) :=
      (riemannianEDistOf_eq_riemannianEDist g hEnorm p (-p)).symm

theorem sphere2_antipodal_length_lower {γ : ℝ → SpatialNeckSphere} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 γ (Icc a b))
    (hanti : γ b = -γ a) :
    ENNReal.ofReal Real.pi ≤ metricPathELength (I := 𝓡 2)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) γ a b := by
  let g := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let _ : RiemannianBundle (fun q : SpatialNeckSphere => TangentSpace (𝓡 2) q) :=
    ⟨g.toRiemannianMetric⟩
  have hdist : riemannianEDistOf (I := 𝓡 2) g (γ a) (γ b) ≤
      metricPathELength (I := 𝓡 2) g γ a b :=
    Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab
  have hend := congrArg (fun q => riemannianEDistOf (I := 𝓡 2) g (γ a) q) hanti
  exact ((sphere2_antipodal_riemannianEDist_lower (γ a)).trans_eq hend.symm).trans hdist

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereAntipodalLength.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderSphereLength.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance cylinderSphereLengthDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem cylinder_sphere_speed_le (q : SpatialNeckCylinder)
    (v : TangentSpace SpatialNeckCylinderModel q) :
    Real.sqrt ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner q.1 v.1 v.1) ≤
      Real.sqrt (unitCylinderMetric.inner q v v) := by
  apply Real.sqrt_le_sqrt
  change (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner q.1 v.1 v.1 ≤
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner q.1 v.1 v.1 + v.2 * v.2
  nlinarith [sq_nonneg v.2]

theorem unitCylinder_sphere_projection_length_le {γ : ℝ → SpatialNeckCylinder} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b)) :
    metricPathELength (I := 𝓡 2)
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) (Prod.fst ∘ γ) a b ≤
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ a b := by
  rw [metricPathELength_eq, metricPathELength_eq]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have hγd := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
    (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hfst : MDifferentiableAt SpatialNeckCylinderModel (𝓡 2)
      (Prod.fst : SpatialNeckCylinder → SpatialNeckSphere) (γ t) := mdifferentiableAt_fst
  have hd : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Prod.fst ∘ γ) t 1 : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1).1 := by
    rw [mfderiv_comp_apply t hfst hγd, mfderiv_fst]
    rfl
  have hi := congrArg₂ (fun V Z : EuclideanSpace ℝ (Fin 2) =>
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner (γ t).1 V Z) hd hd
  calc
    _ = ENNReal.ofReal (Real.sqrt
        ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner (γ t).1
          (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1).1
          (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1).1)) :=
      congrArg (fun z : ℝ => ENNReal.ofReal (Real.sqrt z)) hi
    _ ≤ _ := ENNReal.ofReal_le_ofReal (cylinder_sphere_speed_le (γ t) _)

theorem unitCylinder_antipodal_length_lower {γ : ℝ → SpatialNeckCylinder} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b))
    (hanti : (γ b).1 = -(γ a).1) :
    ENNReal.ofReal Real.pi ≤
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ a b := by
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 (Prod.fst ∘ γ) (Icc a b) :=
    contMDiff_fst.comp_contMDiffOn hγ
  exact (sphere2_antipodal_length_lower hab hc hanti).trans
    (unitCylinder_sphere_projection_length_le hγ)

theorem unitCylinder_antipodal_length_lower_on_open
    (U : TopologicalSpace.Opens SpatialNeckCylinder) {γ : ℝ → U} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b))
    (hanti : (γ b).val.1 = -(γ a).val.1) :
    ENNReal.ofReal Real.pi ≤ metricPathELength (I := SpatialNeckCylinderModel)
      (unitCylinderMetric.restrictOpen U) γ a b := by
  have hval : ContMDiff SpatialNeckCylinderModel SpatialNeckCylinderModel 1
      (Subtype.val : U → SpatialNeckCylinder) := contMDiff_subtype_val
  have hcomp := hval.comp_contMDiffOn hγ
  exact (unitCylinder_antipodal_length_lower hab hcomp hanti).trans_eq
    (unitCylinder_metricPathELength_restrict_open U hγ).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderSphereLength.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckAmbientDistance.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance ambientNeckSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance ambientNeckC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

theorem exists_minimizing_core_lift (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi) :
    ∃ β : ℝ → spatialNeckBuffer epsilon,
      ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 β (Icc 0 1) ∧
      β 0 = x ∧ β 1 = y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, β t ∈ spatialNeckClosedCore epsilon) ∧
      metricPathELength (I := I) h ((W.embedding : spatialNeckBuffer epsilon → N) ∘ β) 0 1 =
        riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W.dimension_three]; norm_num⟩
  have hfin : riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) ≠ ⊤ :=
    ne_of_lt ((W.band_edist_lt hsmall x y hx hy).trans_le le_top)
  obtain ⟨γ, hγ, hγ0, hγ1, hlength⟩ :=
    completeMetric_exists_minimizing_curve h W.complete (W.embedding x) (W.embedding y) hfin
  have hcore := W.minimizing_curve_stays_core hsmall x y hx hy hγ hγ0 hlength
  obtain ⟨β, hβ, hβcore, hβeq⟩ := W.lift_core_curve hγ hcore
  have hβ0 : β 0 = x := W.smooth_embedding.isEmbedding.injective
    ((hβeq 0 ⟨le_rfl, zero_le_one⟩).trans hγ0)
  have hβ1 : β 1 = y := W.smooth_embedding.isEmbedding.injective
    ((hβeq 1 ⟨zero_le_one, le_rfl⟩).trans hγ1)
  have hsame : metricPathELength (I := I) h
      ((W.embedding : spatialNeckBuffer epsilon → N) ∘ β) 0 1 =
      metricPathELength (I := I) h γ 0 1 := by
    let _ : RiemannianBundle (fun q : N => TangentSpace I q) := ⟨h.toRiemannianMetric⟩
    exact Manifold.pathELength_congr hβeq
  exact ⟨β, hβ, hβ0, hβ1, hβcore, hsame.trans hlength⟩

theorem band_axial_edist_lower (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * |y.val.2 - x.val.2|) ≤
      riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) := by
  obtain ⟨β, hβ, hβ0, hβ1, hcore, hlength⟩ := W.exists_minimizing_core_lift hsmall x y hx hy
  have hlower := W.axial_displacement_le_pathELength hsmall zero_le_one hβ hcore
  rw [hβ0, hβ1, hlength] at hlower
  exact hlower

theorem band_antipodal_edist_lower (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi)
    (hanti : y.val.1 = -x.val.1) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * Real.pi) ≤
      riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) := by
  obtain ⟨β, hβ, hβ0, hβ1, hcore, hlength⟩ := W.exists_minimizing_core_lift hsmall x y hx hy
  have hanti' : (β 1).val.1 = -(β 0).val.1 := by rw [hβ0, hβ1]; exact hanti
  have hsphere := unitCylinder_antipodal_length_lower_on_open
    (spatialNeckBuffer epsilon) zero_le_one hβ hanti'
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hlower := (mul_le_mul_of_nonneg_left hsphere
    (zero_le : 0 ≤ ENNReal.ofReal (11 / 12 * spatialNeckScale h p))).trans
      (W.pathELength_bilipschitz hsmall hβ hcore).1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 11 / 12 * spatialNeckScale h p),
    hlength] at hlower
  exact hlower

omit [I.Boundaryless] in
theorem slice_edist_upper (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : x ∈ spatialNeckClosedCore epsilon) (hy : y ∈ spatialNeckClosedCore epsilon)
    (hslice : y.val.2 = x.val.2) :
    riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) ≤
      ENNReal.ofReal (13 / 12 * spatialNeckScale h p * Real.pi) := by
  have hupper := W.core_edist_upper hsmall x y hx hy
  simpa only [hslice, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_sq Real.pi_pos.le] using hupper

theorem band_axial_length_lower (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi)
    {γ : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hγa : γ a = W.embedding x) (hγb : γ b = W.embedding y) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * |y.val.2 - x.val.2|) ≤
      metricPathELength (I := I) h γ a b := by
  let _ : RiemannianBundle (fun q : N => TangentSpace I q) := ⟨h.toRiemannianMetric⟩
  exact (W.band_axial_edist_lower hsmall x y hx hy).trans
    (Manifold.riemannianEDist_le_pathELength hγ hγa hγb hab)

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckAmbientDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBandBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance bandBoundsSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance bandBoundsC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

private theorem band_point_mem_core (hepsilon : 0 < epsilon)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x : spatialNeckBuffer epsilon) (hx : |x.val.2| ≤ 5 * Real.pi) :
    x ∈ spatialNeckClosedCore epsilon := by
  have hgap := spatialNeckControlEpsilon_inverse_gap hepsilon hsmall
  have hbounds := abs_le.mp hx
  change -epsilon⁻¹ ≤ x.val.2 ∧ x.val.2 ≤ epsilon⁻¹
  constructor <;> linarith [Real.pi_pos]

theorem marked_antipodal_edist_lower (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (z : spatialNeckBuffer epsilon) (hz : |z.val.2| ≤ 5 * Real.pi)
    (hanti : z.val.1 = -yStar) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * Real.pi) ≤
      riemannianEDistOf (I := I) h p (W.embedding z) := by
  let c := spatialNeckCentralPoint epsilon W.epsilon_pos yStar
  have hc : |c.val.2| ≤ 5 * Real.pi := by
    change |(0 : ℝ)| ≤ 5 * Real.pi
    rw [abs_zero]
    positivity
  have hlower := W.band_antipodal_edist_lower hsmall c z hc hz hanti
  change ENNReal.ofReal (11 / 12 * spatialNeckScale h p * Real.pi) ≤
    riemannianEDistOf (I := I) h
      (W.embedding (spatialNeckCentralPoint epsilon W.epsilon_pos yStar)) (W.embedding z) at hlower
  rwa [W.marked] at hlower

theorem outward_slice_comparisonAngle_lt (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : x.val.2 = 5 * Real.pi) (hy : y.val.2 = 5 * Real.pi) :
    comparisonAngle
      (riemannianEDistOf (I := I) h p (W.embedding x)).toReal
      (riemannianEDistOf (I := I) h p (W.embedding y)).toReal
      (riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y)).toReal < Real.pi / 6 := by
  let c := spatialNeckCentralPoint epsilon W.epsilon_pos yStar
  have hc : |c.val.2| ≤ 5 * Real.pi := by
    change |(0 : ℝ)| ≤ 5 * Real.pi
    rw [abs_zero]
    positivity
  have hxb : |x.val.2| ≤ 5 * Real.pi := by rw [hx, abs_of_pos (by positivity)]
  have hyb : |y.val.2| ≤ 5 * Real.pi := by rw [hy, abs_of_pos (by positivity)]
  have hcmark : W.embedding c = p := W.marked
  have hlower (z : spatialNeckBuffer epsilon) (hz : z.val.2 = 5 * Real.pi)
      (hzb : |z.val.2| ≤ 5 * Real.pi) :
      (11 / 12 : ℝ) * (5 * Real.pi) * spatialNeckScale h p ≤
        (riemannianEDistOf (I := I) h p (W.embedding z)).toReal := by
    have hedist := W.band_axial_edist_lower hsmall c z hc hzb
    have hfin : riemannianEDistOf (I := I) h (W.embedding c) (W.embedding z) ≠ ⊤ :=
      ne_of_lt ((W.band_edist_lt hsmall c z hc hzb).trans_le le_top)
    have hr := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hedist
    change 11 / 12 * spatialNeckScale h p * |z.val.2 - 0| ≤
      (riemannianEDistOf (I := I) h (W.embedding c) (W.embedding z)).toReal at hr
    rw [sub_zero, hz, abs_of_pos (by positivity), hcmark] at hr
    nlinarith
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hpair := W.slice_edist_upper hsmall x y (band_point_mem_core W.epsilon_pos hsmall x hxb)
    (band_point_mem_core W.epsilon_pos hsmall y hyb) (hy.trans hx.symm)
  have hpairReal := ENNReal.toReal_le_of_le_ofReal
    (by positivity : 0 ≤ 13 / 12 * spatialNeckScale h p * Real.pi) hpair
  apply bufferedNeck_comparisonAngle_lt_pi_div_six hscale
    (hlower x hx hxb) (hlower y hy hyb) ENNReal.toReal_nonneg
  nlinarith

section CompatibleMetric

variable [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [PseudoEMetricSpace N] [IsRiemannianManifold I N]

omit [I.Boundaryless] in
theorem band_ediam_le (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon) :
    Metric.ediam (W.embedding '' {x : spatialNeckBuffer epsilon | |x.val.2| ≤ 5 * Real.pi}) ≤
      ENNReal.ofReal (11 * Real.pi * spatialNeckScale h p) := by
  apply (@Metric.ediam_image_le_iff _ N
    PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance _ _ _).mpr
  intro x hx y hy
  rw [IsRiemannianManifold.out (I := I),
    ← riemannianEDistOf_eq_riemannianEDist h hEnorm]
  exact (W.band_edist_lt hsmall x y hx hy).le

omit [I.Boundaryless] in
theorem slice_ediam_le (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon) (s : ℝ) (hs : |s| ≤ 5 * Real.pi) :
    Metric.ediam (W.embedding '' {x : spatialNeckBuffer epsilon | x.val.2 = s}) ≤
      ENNReal.ofReal (13 / 12 * spatialNeckScale h p * Real.pi) := by
  apply (@Metric.ediam_image_le_iff _ N
    PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance _ _ _).mpr
  intro x hx y hy
  have hxb : |x.val.2| ≤ 5 * Real.pi := by rw [hx]; exact hs
  have hyb : |y.val.2| ≤ 5 * Real.pi := by rw [hy]; exact hs
  rw [IsRiemannianManifold.out (I := I),
    ← riemannianEDistOf_eq_riemannianEDist h hEnorm]
  exact W.slice_edist_upper hsmall x y (band_point_mem_core W.epsilon_pos hsmall x hxb)
    (band_point_mem_core W.epsilon_pos hsmall y hyb) (hy.trans hx.symm)

end CompatibleMetric

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBandBounds.lean ======
