-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SphereLinearIsometry.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/FiniteLaws.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Submission.DG.Topology.Manifold.SphereOrientation
import Submission.DG.Topology.ThreeManifold.StandardSphere
import Submission.DG.Topology.Manifold.ULift
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OrientedChartPullback
import Submission.DG.Topology.Manifold.OrientationDiffeomorphTransport

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereLinearIsometry.lean ======
section


noncomputable section

universe u

open Manifold Metric Module Set
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Topology

private abbrev W4 := EuclideanSpace ℝ (Fin 4)
private abbrev T3 := Metric.sphere (0 : W4) 1

private local instance instSphereFact : Fact (Module.finrank ℝ W4 = 3 + 1) := ⟨by simp⟩

noncomputable def sphereLinearIsometryDiffeomorph (A : W4 ≃ₗᵢ[ℝ] W4) :
    T3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ T3 where
  toFun x := ⟨A x, by
    have hx : ‖(x : W4)‖ = 1 := by
      rw [← dist_zero_right (x : W4)]
      exact Metric.mem_sphere.mp x.2
    rw [Metric.mem_sphere, dist_zero_right, A.norm_map, hx]⟩
  invFun y := ⟨A.symm y, by
    have hy : ‖(y : W4)‖ = 1 := by
      rw [← dist_zero_right (y : W4)]
      exact Metric.mem_sphere.mp y.2
    rw [Metric.mem_sphere, dist_zero_right, A.symm.norm_map, hy]⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  contMDiff_toFun := by
    apply ContMDiff.codRestrict_sphere
    exact (A.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff).comp contMDiff_coe_sphere
  contMDiff_invFun := by
    apply ContMDiff.codRestrict_sphere
    exact (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff).comp contMDiff_coe_sphere

theorem mfderiv_coe_sphereLinearIsometryDiffeomorph (A : W4 ≃ₗᵢ[ℝ] W4) (x : T3)
    (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, W4) (Subtype.val : T3 → W4)
        (sphereLinearIsometryDiffeomorph A x)
        (mfderiv (𝓡 3) (𝓡 3) (sphereLinearIsometryDiffeomorph A) x v) =
      (A.toContinuousLinearEquiv.toContinuousLinearMap : W4 → W4)
        (mfderiv (𝓡 3) 𝓘(ℝ, W4) (Subtype.val : T3 → W4) x v) := by
  set f := sphereLinearIsometryDiffeomorph A with hf
  have hc := mfderiv_comp_apply (x := x)
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp)) v
  have hfun : (Subtype.val : T3 → W4) ∘ f =
      (A.toContinuousLinearEquiv.toContinuousLinearMap : W4 →L[ℝ] W4) ∘ (Subtype.val : T3 → W4) := by
    funext y
    rfl
  rw [hfun] at hc
  have h2 := mfderiv_comp_apply (x := x)
    ((A.toContinuousLinearEquiv.toContinuousLinearMap).mdifferentiableAt)
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp)) v
  rw [ContinuousLinearMap.mfderiv_eq] at h2
  rw [h2] at hc
  exact hc.symm

theorem sphereOutwardDeterminant_sphereLinearIsometryDiffeomorph
    (A : W4 ≃ₗᵢ[ℝ] W4) (x : T3) (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) :
    sphereOutwardDeterminant 3 (sphereLinearIsometryDiffeomorph A x)
        (b.map ((sphereLinearIsometryDiffeomorph A).mfderivToContinuousLinearEquiv
          (by simp) x).toLinearEquiv) =
      LinearMap.det (A.toContinuousLinearEquiv.toContinuousLinearMap : W4 →ₗ[ℝ] W4) *
        sphereOutwardDeterminant 3 x b := by
  classical
  set f := sphereLinearIsometryDiffeomorph A with hf
  let B : Basis (Fin 4) ℝ W4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) (f x) :=
    (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let c : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f x)) := b.map D
  have hc : ∀ k, c k = mfderiv (𝓡 3) (𝓡 3) f x (b k) := by
    intro k
    have hck : c k = D (b k) := Basis.map_apply b D k
    rw [hck]
    exact congrArg (fun (L : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) (f x)) => L (b k))
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe f (by simp))
  let xframe : Fin 4 → W4 := fun j => Fin.cases (x : W4)
    (fun k => NormedSpace.fromTangentSpace (x : W4)
      (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : T3 → W4) x (b k))) j
  let rframe : Fin 4 → W4 := fun j => Fin.cases ((f x : T3) : W4)
    (fun k => NormedSpace.fromTangentSpace ((f x : T3) : W4)
      (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : T3 → W4) (f x) (c k))) j
  have hxdet : sphereOutwardDeterminant 3 x b = B.det xframe := by
    rw [Module.Basis.det_apply]
    rfl
  have hrdet : sphereOutwardDeterminant 3 (f x) c = B.det rframe := by
    rw [Module.Basis.det_apply]
    rfl
  have hframe : (A.toContinuousLinearEquiv.toContinuousLinearMap : W4 →ₗ[ℝ] W4) ∘ xframe = rframe := by
    funext j
    refine Fin.cases ?_ ?_ j
    · simp only [Function.comp_apply, xframe, rframe, Fin.cases_zero]
      rfl
    · intro k
      simp only [Function.comp_apply, xframe, rframe, Fin.cases_succ]
      rw [hc k, mfderiv_coe_sphereLinearIsometryDiffeomorph A x (b k)]
      rfl
  rw [hxdet, hrdet, ← Module.Basis.det_comp B
    (A.toContinuousLinearEquiv.toContinuousLinearMap : W4 →ₗ[ℝ] W4) xframe, hframe]

theorem sphereReflectionDiffeomorph_preservesOrientation_opposite (v : W4) (hv : v ≠ 0) :
    (sphereLinearIsometryDiffeomorph ((ℝ ∙ v)ᗮ.reflection)).preservesOrientation
      (sphereOrientation 3 (by decide)) (sphereOrientation 3 (by decide)).opposite := by
  intro x
  set o : ManifoldOrientation (𝓡 3) T3 3 := sphereOrientation 3 (by decide) with ho
  have hfin : Module.Finite ℝ (TangentSpace (𝓡 3) x) := by
    change Module.Finite ℝ (EuclideanSpace ℝ (Fin 3))
    infer_instance
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace (𝓡 3) x) := by
    change Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp
  let b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := Orientation.someBasis (o.orientation x) hcard
  have hb : b.orientation = o.orientation x := Orientation.someBasis_orientation _ _
  let D := ((sphereLinearIsometryDiffeomorph ((ℝ ∙ v)ᗮ.reflection)).mfderivToContinuousLinearEquiv
      (by simp) x).toLinearEquiv
  let c := b.map D
  have hpos : 0 < sphereOutwardDeterminant 3 x b :=
    (sphereOrientation_characterization 3 (by decide) x b).mp hb
  have hdet : LinearMap.det
      ((((ℝ ∙ v)ᗮ.reflection).toContinuousLinearEquiv.toContinuousLinearMap :
        W4 →L[ℝ] W4) : W4 →ₗ[ℝ] W4) = -1 := by
    have h := Submodule.det_reflection (𝕜 := ℝ) (K := (ℝ ∙ v)ᗮ)
    have hcoe : ((((ℝ ∙ v)ᗮ.reflection).toContinuousLinearEquiv.toContinuousLinearMap :
        W4 →L[ℝ] W4) : W4 →ₗ[ℝ] W4) = ((ℝ ∙ v)ᗮ.reflection).toLinearMap := rfl
    rw [hcoe]
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv] at h
    simpa using h
  have hneg : sphereOutwardDeterminant 3 (sphereLinearIsometryDiffeomorph ((ℝ ∙ v)ᗮ.reflection) x) c < 0 := by
    rw [sphereOutwardDeterminant_sphereLinearIsometryDiffeomorph ((ℝ ∙ v)ᗮ.reflection) x b, hdet]
    linarith
  have hne : c.orientation ≠ o.orientation (sphereLinearIsometryDiffeomorph ((ℝ ∙ v)ᗮ.reflection) x) := by
    intro h
    have hlt := (sphereOrientation_characterization 3 (by decide)
      (sphereLinearIsometryDiffeomorph ((ℝ ∙ v)ᗮ.reflection) x) c).mp h
    exact absurd hlt (not_lt.mpr (le_of_lt hneg))
  have hmap : Orientation.map (Fin 3) D (o.orientation x) = c.orientation := by
    rw [← hb]
    exact (Module.Basis.orientation_map b D).symm
  rcases Basis.orientation_eq_or_eq_neg c
    (o.orientation (sphereLinearIsometryDiffeomorph ((ℝ ∙ v)ᗮ.reflection) x)) with h | h
  · exact absurd h.symm hne
  · rw [hmap, ManifoldOrientation.opposite_orientation, h]
    exact (neg_neg c.orientation).symm

theorem standardThreeSphere_orientationReversing_diffeomorph :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      standardThreeSphere.opposite.toClosedOrientedManifold
      standardThreeSphere.toClosedOrientedManifold) := by
  let v : W4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 0
  have hv : v ≠ 0 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ne_zero 0
  refine ⟨⟨(sphereLinearIsometryDiffeomorph ((ℝ ∙ v)ᗮ.reflection)).symm, ?_⟩⟩
  have h := Diffeomorph.preservesOrientation_symm
    (sphereReflectionDiffeomorph_preservesOrientation_opposite v hv)
  have h1 : (standardThreeSphere.opposite.toClosedOrientedManifold).orientation =
      (sphereOrientation 3 (by decide)).opposite := rfl
  have h2 : (standardThreeSphere.toClosedOrientedManifold).orientation =
      sphereOrientation 3 (by decide) := rfl
  rw [h1, h2]
  exact h

theorem standardThreeSphereLift_orientationReversing_diffeomorph :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      standardThreeSphereLift.{u}.opposite.toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
  obtain ⟨r⟩ := standardThreeSphere_orientationReversing_diffeomorph
  let F : ClosedOrientedManifold.OrientedDiffeomorph
      standardThreeSphere.toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold :=
    ClosedOrientedManifold.uliftOrientedDiffeomorph standardThreeSphere.toClosedOrientedManifold
  let Fop : ClosedOrientedManifold.OrientedDiffeomorph
      standardThreeSphere.opposite.toClosedOrientedManifold
      standardThreeSphereLift.{u}.opposite.toClosedOrientedManifold :=
    ⟨F.1, Diffeomorph.preservesOrientation_opposite F.2⟩
  exact ⟨Fop.symm.trans (r.trans F)⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereLinearIsometry.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/FiniteLaws.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

def connectedBallChartTransport : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3)
    (c c' : OrientedBallChart M.toClosedOrientedManifold),
    Manifold.BallChartTransport c.toBallChart c'.toBallChart

theorem orientedBallChartTransport_of_ballChartTransport
    {M : ConnectedClosedOrientedManifold.{u} 3}
    {M' : ConnectedClosedOrientedManifold.{v} 3}
    (c : OrientedBallChart M.toClosedOrientedManifold)
    (c' : OrientedBallChart M'.toClosedOrientedManifold)
    (h : Manifold.BallChartTransport c.toBallChart c'.toBallChart) :
    OrientedBallChartTransport c c' := by
  obtain ⟨Φ, hΦ⟩ := h
  have h0c : (0 : E3) ∈ c.toBallChart.chart.source :=
    c.toBallChart.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have h0c' : (0 : E3) ∈ c'.toBallChart.chart.source :=
    c'.toBallChart.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hEq : (fun x : E3 => Φ (c.toBallChart.chart x)) =ᶠ[𝓝 (0 : E3)]
      (fun x : E3 => c'.toBallChart.chart x) :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds (0 : E3) (by norm_num)) hΦ
  have hchain : mfderiv (𝓡 3) (𝓡 3) (fun x : E3 => Φ (c.toBallChart.chart x)) 0
      = mfderiv (𝓡 3) (𝓡 3) (⇑Φ) (c.toBallChart.chart 0)
        ∘L mfderiv (𝓡 3) (𝓡 3) (fun x : E3 => c.toBallChart.chart x) 0 :=
    mfderiv_comp (x := (0 : E3)) (f := fun x : E3 => c.toBallChart.chart x) (g := ⇑Φ)
      (Φ.mdifferentiable (by simp) _)
      (PartialDiffeomorph.mdifferentiableAt c.toBallChart.chart (by simp) h0c)
  have hkey : mfderiv (𝓡 3) (𝓡 3) (⇑Φ) (c.toBallChart.chart 0)
      ∘L mfderiv (𝓡 3) (𝓡 3) (fun x : E3 => c.toBallChart.chart x) 0
      = mfderiv (𝓡 3) (𝓡 3) (fun x : E3 => c'.toBallChart.chart x) 0 := by
    rw [← hchain, Filter.EventuallyEq.mfderiv_eq hEq]
    rfl
  have h3 : (OrientationAssembly.chartTangentEquiv c h0c).toLinearEquiv.trans
      ((Φ.mfderivToContinuousLinearEquiv (by simp) (c.toBallChart.chart 0)).toLinearEquiv)
      = (OrientationAssembly.chartTangentEquiv c' h0c').toLinearEquiv := by
    refine LinearEquiv.ext fun v => ?_
    simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact DFunLike.congr_fun hkey v
  refine ⟨Φ, ?_, hΦ⟩
  refine Diffeomorph.preservesOrientation_of_eq_at Φ M.orientation M'.orientation
    (c.toBallChart.chart 0) ?_
  rw [hΦ 0 (Metric.mem_closedBall_self (by norm_num))]
  erw [OrientationAssembly.orientation_eq_map_chartTangentEquiv c h0c,
    OrientationAssembly.orientation_map_map_trans
      (OrientationAssembly.chartTangentEquiv c h0c).toLinearEquiv
      ((Φ.mfderivToContinuousLinearEquiv (by simp) (c.toBallChart.chart 0)).toLinearEquiv)
      (OrientationAssembly.stdOrientation 0),
    h3]
  exact (OrientationAssembly.orientation_eq_map_chartTangentEquiv c' h0c').symm

theorem selfTransport_of_connectedBallChartTransport (h : connectedBallChartTransport.{u}) :
    SelfTransport.{u} :=
  fun {M} c c' => orientedBallChartTransport_of_ballChartTransport c c' (h M c c')

def connectedSumUnorientedTransport : Prop :=
  ∀ (X X' Y Y' : ConnectedClosedOrientedManifold.{u} 3),
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      X.toClosedOrientedManifold X'.toClosedOrientedManifold) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      Y.toClosedOrientedManifold Y'.toClosedOrientedManifold) →
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (connectedSum X Y).Carrier
      (connectedSum X' Y').Carrier ∞)

def connectedSumOrientedTransport : Prop :=
  ∀ (X X' Y Y' : ConnectedClosedOrientedManifold.{u} 3),
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      X.toClosedOrientedManifold X'.toClosedOrientedManifold) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      Y.toClosedOrientedManifold Y'.toClosedOrientedManifold) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum X Y).toClosedOrientedManifold
      (connectedSum X' Y').toClosedOrientedManifold)

def connectedSumOrientedChartTransport : Prop :=
  ∀ (X X' Y Y' : ConnectedClosedOrientedManifold.{u} 3)
    (c : OrientedBallChart X.toClosedOrientedManifold)
    (c' : OrientedBallChart X'.toClosedOrientedManifold)
    (d : OrientedBallChart Y.toClosedOrientedManifold)
    (d' : OrientedBallChart Y'.toClosedOrientedManifold)
    (a : BoundaryAttachment)
    (Φ : X.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.Carrier)
    (Ψ : Y.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.Carrier),
    Φ.preservesOrientation X.orientation X'.orientation →
    Ψ.preservesOrientation Y.orientation Y'.orientation →
    (∀ x ∈ Metric.closedBall (0 : E3) 2,
      Φ (c.toBallChart.chart x) = c'.toBallChart.chart x) →
    (∀ x ∈ Metric.closedBall (0 : E3) 2,
      Ψ (d.toBallChart.chart x) = d'.toBallChart.chart x) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (smoothConnectedSum X Y c d a).toConnectedClosedOrientedManifold.toClosedOrientedManifold
      (smoothConnectedSum X' Y' c' d' a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)

def sphereUnitLaws : Prop :=
  (∀ X : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum standardThreeSphereLift.{u} X).toClosedOrientedManifold
      X.toClosedOrientedManifold)) ∧
  (∀ X : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum X standardThreeSphereLift.{u}).toClosedOrientedManifold
      X.toClosedOrientedManifold))

def connectedSumCommutative : Prop :=
  ∀ X Y : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum X Y).toClosedOrientedManifold
      (connectedSum Y X).toClosedOrientedManifold)

def connectedSumAssociative : Prop :=
  ∀ X Y Z : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum (connectedSum X Y) Z).toClosedOrientedManifold
      (connectedSum X (connectedSum Y Z)).toClosedOrientedManifold)

def connectedSumOpposite : Prop :=
  ∀ X Y : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum X Y).opposite.toClosedOrientedManifold
      (connectedSum X.opposite Y.opposite).toClosedOrientedManifold)

theorem connectedSum_unorientedTransport_of_selfTransport
    (h : SelfTransport.{u}) : connectedSumUnorientedTransport.{u} := by
  intro X X' Y Y' hX hY
  obtain ⟨Φ, hΦo⟩ := hX
  obtain ⟨Ψ, hΨo⟩ := hY
  obtain ⟨c, hc⟩ := orientedBallChartPullback Φ (orientedBallChart X') hΦo
  obtain ⟨d, hd⟩ := orientedBallChartPullback Ψ (orientedBallChart Y') hΨo
  obtain ⟨f⟩ := connectedSum_diffeomorph_of_ballChartTransport_left Y X X' c
    (orientedBallChart X') (h (orientedBallChart X) c).toBallChartTransport
    (Manifold.BallChartTransport.refl _) Φ hc
  obtain ⟨g⟩ := connectedSum_diffeomorph_of_ballChartTransport X' Y Y' d
    (orientedBallChart Y') (h (orientedBallChart Y) d).toBallChartTransport
    (Manifold.BallChartTransport.refl _) Ψ hd
  exact ⟨f.trans g⟩

theorem connectedSum_orientedTransport_of_selfTransport_and_orientedChartTransport
    (hself : SelfTransport.{u}) (h : connectedSumOrientedChartTransport.{u}) :
    connectedSumOrientedTransport.{u} := by
  intro X X' Y Y' hX hY
  obtain ⟨Φ, hΦo⟩ := hX
  obtain ⟨Ψ, hΨo⟩ := hY
  obtain ⟨c, hc⟩ := orientedBallChartPullback Φ (orientedBallChart X') hΦo
  obtain ⟨d, hd⟩ := orientedBallChartPullback Ψ (orientedBallChart Y') hΨo
  obtain ⟨Φc, hΦco, hΦc⟩ := hself (orientedBallChart X) c
  obtain ⟨Φd, hΦdo, hΦd⟩ := hself (orientedBallChart Y) d
  obtain ⟨f⟩ := h X X Y Y (orientedBallChart X) c (orientedBallChart Y) (orientedBallChart Y)
    boundaryAttachment Φc (Diffeomorph.refl (𝓡 3) Y.Carrier ∞) hΦco
    (Diffeomorph.preservesOrientation_refl Y.orientation) hΦc (fun _ _ => rfl)
  obtain ⟨f'⟩ := h X X Y Y c c (orientedBallChart Y) d boundaryAttachment
    (Diffeomorph.refl (𝓡 3) X.Carrier ∞) Φd
    (Diffeomorph.preservesOrientation_refl X.orientation) hΦdo (fun _ _ => rfl) hΦd
  obtain ⟨g⟩ := h X X' Y Y' c (orientedBallChart X') d (orientedBallChart Y')
    boundaryAttachment Φ Ψ hΦo hΨo hc hd
  exact ⟨f.trans (f'.trans g)⟩

theorem binaryConnectedSumLaws_of_unit_assoc_comm_transport (hunit : sphereUnitLaws.{u})
    (hcomm : connectedSumCommutative.{u}) (hassoc : connectedSumAssociative.{u})
    (htransport : connectedSumOrientedTransport.{u}) : binaryConnectedSumLaws.{u} :=
  ⟨hunit.1, hunit.2, hcomm, hassoc, htransport⟩

theorem connectedSum_sphere_left_of_binaryConnectedSumLaws
    (h : binaryConnectedSumLaws.{u}) (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum standardThreeSphereLift.{u} M).toClosedOrientedManifold
      M.toClosedOrientedManifold) :=
  (connectedSumLaws_of_binaryConnectedSumLaws h).2.1 M

theorem connectedSum_sphere_right_of_binaryConnectedSumLaws
    (h : binaryConnectedSumLaws.{u}) (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum M standardThreeSphereLift.{u}).toClosedOrientedManifold
      M.toClosedOrientedManifold) :=
  (connectedSumLaws_of_binaryConnectedSumLaws h).1 M

theorem finiteConnectedSum_append_of_binaryConnectedSumLaws (h : binaryConnectedSumLaws.{u})
    (L K : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (L ++ K)).toClosedOrientedManifold
      (connectedSum (finiteConnectedSum L) (finiteConnectedSum K)).toClosedOrientedManifold) :=
  finiteConnectedSum_append_of_connectedSumLaws (connectedSumLaws_of_binaryConnectedSumLaws h) L K

theorem finiteConnectedSum_perm_of_binaryConnectedSumLaws (h : binaryConnectedSumLaws.{u})
    {L K : List (ConnectedClosedOrientedManifold.{u} 3)} (hp : L.Perm K) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold
      (finiteConnectedSum K).toClosedOrientedManifold) :=
  finiteConnectedSum_perm_of_connectedSumLaws (connectedSumLaws_of_binaryConnectedSumLaws h) hp

theorem finiteConnectedSum_opposite_of_binaryConnectedSumLaws (h : binaryConnectedSumLaws.{u})
    (hopp : connectedSumOpposite.{u}) (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).opposite.toClosedOrientedManifold
      (finiteConnectedSum
        (L.map ConnectedClosedOrientedManifold.opposite)).toClosedOrientedManifold) :=
  finiteConnectedSum_opposite_of_connectedSumLaws
    (connectedSumLaws_of_binaryConnectedSumLaws h) hopp
    standardThreeSphereLift_orientationReversing_diffeomorph L

theorem finiteConnectedSum_congr_of_relativeConnectedSumTransport
    (h : connectedSumTransport.{u, v, u, v})
    {L : List (ConnectedClosedOrientedManifold.{u} 3)}
    {K : List (ConnectedClosedOrientedManifold.{v} 3)}
    (hf : List.Forall₂ (fun (M : ConnectedClosedOrientedManifold.{u} 3)
      (N : ConnectedClosedOrientedManifold.{v} 3) =>
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          M.toClosedOrientedManifold N.toClosedOrientedManifold)) L K) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold
      (finiteConnectedSum K).toClosedOrientedManifold) :=
  finiteConnectedSum_congr_of_connectedSumTransport h hf

theorem finiteConnectedSum_laws_of_unit_assoc_comm_transport (hunit : sphereUnitLaws.{u})
    (hcomm : connectedSumCommutative.{u}) (hassoc : connectedSumAssociative.{u})
    (htransport : connectedSumOrientedTransport.{u}) (hopp : connectedSumOpposite.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {L K : List (ConnectedClosedOrientedManifold.{u} 3)} (hp : L.Perm K) :
    (Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (connectedSum M standardThreeSphereLift.{u}).toClosedOrientedManifold
        M.toClosedOrientedManifold) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (connectedSum standardThreeSphereLift.{u} M).toClosedOrientedManifold
        M.toClosedOrientedManifold) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum (L ++ K)).toClosedOrientedManifold
        (connectedSum (finiteConnectedSum L) (finiteConnectedSum K)).toClosedOrientedManifold) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum L).toClosedOrientedManifold
        (finiteConnectedSum K).toClosedOrientedManifold) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum L).opposite.toClosedOrientedManifold
        (finiteConnectedSum
          (L.map ConnectedClosedOrientedManifold.opposite)).toClosedOrientedManifold)) :=
  ⟨connectedSum_sphere_right_of_binaryConnectedSumLaws hbin M,
    connectedSum_sphere_left_of_binaryConnectedSumLaws hbin M,
    finiteConnectedSum_append_of_binaryConnectedSumLaws hbin L K,
    finiteConnectedSum_perm_of_binaryConnectedSumLaws hbin hp,
    finiteConnectedSum_opposite_of_binaryConnectedSumLaws hbin hopp L⟩
where hbin := binaryConnectedSumLaws_of_unit_assoc_comm_transport hunit hcomm hassoc htransport

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/FiniteLaws.lean ======
