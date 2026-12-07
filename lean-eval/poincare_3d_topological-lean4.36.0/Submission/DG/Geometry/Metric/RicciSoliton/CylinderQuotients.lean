-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ProperlyDiscontinuousAction.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderIsometry.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderQuotients.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Algebra.ConstMulAction
import Submission.DG.Geometry.Metric.RicciSoliton.Models
import Submission.DG.Geometry.Geodesic.Naturality.LocalIsometry.Rigidity
import Submission.DG.Geometry.Metric.Pullback.Euclidean
import Submission.DG.Geometry.Metric.Pullback.Product
import Submission.DG.Geometry.Metric.Quotient
import Submission.DG.Geometry.Metric.Sphere.FreeOrthogonalAction
import Submission.DG.Geometry.Metric.Sphere.Isometry.Representation
import Submission.DG.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import Submission.DG.Topology.ProjectiveSpace.CylinderQuotient
import Submission.DG.Topology.ProjectiveSpace.PuncturedThree

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ProperlyDiscontinuousAction.lean ======
section


set_option autoImplicit false

open Set

variable {Γ T : Type*} [TopologicalSpace T] [SMul Γ T]

@[to_additive]
theorem ProperlyDiscontinuousSMul.finite_of_isCompact_mapsTo
    [ProperlyDiscontinuousSMul Γ T] {K : Set T}
    (hK : IsCompact K) (hK_nonempty : K.Nonempty)
    (hK_mapsTo : ∀ γ : Γ, MapsTo (γ • ·) K K) :
    Finite Γ := by
  apply Finite.of_finite_univ
  refine (finite_disjoint_inter_image hK hK).subset ?_
  intro γ _
  obtain ⟨x, hx⟩ := hK_nonempty
  exact ⟨γ • x, ⟨x, hx, rfl⟩, hK_mapsTo γ hx⟩
end
-- ====== end DifferentialGeometry/Topology/ProperlyDiscontinuousAction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderIsometry.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

private abbrev RoundThreeCylinder :=
  Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real

private theorem roundThreeCylinderPotential_preserving_symm
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (x : RoundThreeCylinder) :
    roundThreeCylinderShrinkerPotential (Φ.symm x) =
      roundThreeCylinderShrinkerPotential x := by
  have h := hpotential (Φ.symm x)
  rw [Φ.apply_symm_apply] at h
  exact h.symm

private theorem roundThreeCylinderPotential_preserving_line_eq_zero
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
    (Φ (y, 0)).2 = 0 := by
  have hmem : Φ (y, 0) ∈ roundThreeCylinderCentralSlice := by
    rw [← roundThreeCylinderShrinkerPotential_eq_one_iff]
    rw [hpotential]
    exact (roundThreeCylinderShrinkerPotential_eq_one_iff (y, 0)).mpr rfl
  exact hmem

noncomputable def roundThreeCylinderCentralSliceDiffeomorph
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x) :
    Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
      ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 where
  toFun y := (Φ (y, 0)).1
  invFun y := (Φ.symm (y, 0)).1
  left_inv y := by
    have hline := roundThreeCylinderPotential_preserving_line_eq_zero
      Φ hpotential y
    have hpair : ((Φ (y, 0)).1, (0 : Real)) = Φ (y, 0) := by
      exact Prod.ext rfl hline.symm
    change (Φ.symm ((Φ (y, 0)).1, 0)).1 = y
    rw [hpair, Φ.symm_apply_apply]
  right_inv y := by
    have hline := roundThreeCylinderPotential_preserving_line_eq_zero
      Φ.symm (roundThreeCylinderPotential_preserving_symm Φ hpotential) y
    have hpair : ((Φ.symm (y, 0)).1, (0 : Real)) = Φ.symm (y, 0) := by
      exact Prod.ext rfl hline.symm
    change (Φ ((Φ.symm (y, 0)).1, 0)).1 = y
    rw [hpair, Φ.apply_symm_apply]
  contMDiff_toFun := by
    exact (contMDiff_fst.comp
      (Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
  contMDiff_invFun := by
    exact (contMDiff_fst.comp
      (Φ.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))

theorem roundThreeCylinderCentralSliceDiffeomorph_apply
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
    Φ (y, 0) =
      (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y, 0) := by
  apply Prod.ext
  · rfl
  · exact roundThreeCylinderPotential_preserving_line_eq_zero Φ hpotential y

private def roundThreeCylinderHorizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s) :=
  show TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s) from
    (v, (0 : TangentSpace 𝓘(Real, Real) s))

@[simp] private theorem roundThreeCylinderHorizontal_fst
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    (ContinuousLinearMap.fst Real
      (TangentSpace (𝓡 2) y) (TangentSpace 𝓘(Real, Real) s))
        (roundThreeCylinderHorizontal y s v) = v := by
  rfl

@[simp] private theorem roundThreeCylinderHorizontal_snd
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    (ContinuousLinearMap.snd Real
      (TangentSpace (𝓡 2) y) (TangentSpace 𝓘(Real, Real) s))
        (roundThreeCylinderHorizontal y s v) = 0 := by
  rfl

private theorem mfderiv_fst_roundThreeCylinderHorizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2) Prod.fst (y, s)
        (roundThreeCylinderHorizontal y s v) =
      v := by
  rw [mfderiv_fst]
  exact roundThreeCylinderHorizontal_fst y s v

private theorem mfderiv_snd_roundThreeCylinderHorizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real) Prod.snd (y, s)
        (roundThreeCylinderHorizontal y s v) =
      0 := by
  rw [mfderiv_snd]
  exact roundThreeCylinderHorizontal_snd y s v

private theorem mfderiv_roundThreeCylinderCentralSliceInclusion
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(Real, Real))
        (fun z : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 =>
          (z, (0 : Real))) y v =
      roundThreeCylinderHorizontal y 0 v := by
  have hid : MDifferentiableAt (𝓡 2) (𝓡 2)
      (fun z : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 => z) y :=
    mdifferentiableAt_id
  have hc : MDifferentiableAt (𝓡 2) 𝓘(Real, Real)
      (fun _ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 =>
        (0 : Real)) y :=
    mdifferentiableAt_const
  have hprod := mfderiv_prodMk (hf := hid) (hg := hc)
  rw [hprod]
  change
    (mfderiv (𝓡 2) (𝓡 2) id y v,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun _ => (0 : Real)) y v) =
        (v, (0 : TangentSpace 𝓘(Real, Real) (0 : Real)))
  rw [mfderiv_id, mfderiv_const]
  rfl

private theorem mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal_aux
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
          (roundThreeCylinderHorizontal y 0 v) =
      roundThreeCylinderHorizontal
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0
        (mfderiv (𝓡 2) (𝓡 2)
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential) y v) := by
  let ι : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 →
      RoundThreeCylinder := fun z => (z, 0)
  let φ := roundThreeCylinderCentralSliceDiffeomorph Φ hpotential
  have hι (z : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
      MDifferentiableAt (𝓡 2)
        ((𝓡 2).prod 𝓘(Real, Real)) ι z :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ y :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt
      ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) Φ (ι y) :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  have hcomp : (Φ : RoundThreeCylinder → RoundThreeCylinder) ∘ ι =
      ι ∘ (φ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 →
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) := by
    funext z
    exact roundThreeCylinderCentralSliceDiffeomorph_apply Φ hpotential z
  have hleft := mfderiv_comp_apply y hΦ (hι y) v
  have hright := mfderiv_comp_apply y (hι (φ y)) hφ v
  rw [hcomp] at hleft
  rw [mfderiv_roundThreeCylinderCentralSliceInclusion] at hleft hright
  exact hleft.symm.trans hright

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
private theorem roundThreeCylinderShrinkerMetric_inner_horizontal_horizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v w : TangentSpace (𝓡 2) y) :
    roundThreeCylinderShrinkerMetric.inner (y, s)
        (roundThreeCylinderHorizontal y s v)
        (roundThreeCylinderHorizontal y s w) =
      roundTwoSphereShrinkerMetric.inner y v w := by
  rw [roundThreeCylinderShrinkerMetric,
    SmoothRiemannianMetric.prod_inner_mfderiv,
    mfderiv_fst_roundThreeCylinderHorizontal,
    mfderiv_fst_roundThreeCylinderHorizontal,
    mfderiv_snd_roundThreeCylinderHorizontal,
    mfderiv_snd_roundThreeCylinderHorizontal,
    DifferentialGeometry.euclideanMetric_inner]
  rw [inner_zero_left, add_zero]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem roundThreeCylinderCentralSliceDiffeomorph_pullbackMetric
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric) :
    Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential) =
      roundTwoSphereShrinkerMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [Diffeomorph.pullbackMetric_inner]
  have hinner := congrArg
    (fun g : SmoothRiemannianMetric
        ((𝓡 2).prod 𝓘(Real, Real)) RoundThreeCylinder =>
      g.inner (y, 0)
        (roundThreeCylinderHorizontal y 0 v)
        (roundThreeCylinderHorizontal y 0 w)) hmetric
  rw [Diffeomorph.pullbackMetric_inner,
    mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal_aux,
    mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal_aux,
    roundThreeCylinderCentralSliceDiffeomorph_apply,
    roundThreeCylinderShrinkerMetric_inner_horizontal_horizontal,
    roundThreeCylinderShrinkerMetric_inner_horizontal_horizontal] at hinner
  exact hinner

private def roundThreeCylinderVertical
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s) :
    TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s) :=
  show TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s) from
    ((0 : TangentSpace (𝓡 2) y), a)

private theorem mfderiv_fst_roundThreeCylinderVertical
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2) Prod.fst (y, s)
        (roundThreeCylinderVertical y s a) =
      0 := by
  rw [mfderiv_fst]
  rfl

private theorem mfderiv_snd_roundThreeCylinderVertical
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real) Prod.snd (y, s)
        (roundThreeCylinderVertical y s a) =
      a := by
  rw [mfderiv_snd]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem roundThreeCylinderShrinkerMetric_inner_horizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (z : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s))
    (v : TangentSpace (𝓡 2) y) :
    roundThreeCylinderShrinkerMetric.inner (y, s) z
        (roundThreeCylinderHorizontal y s v) =
      roundTwoSphereShrinkerMetric.inner y
        (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2)
          Prod.fst (y, s) z) v := by
  rw [roundThreeCylinderShrinkerMetric,
    SmoothRiemannianMetric.prod_inner_mfderiv,
    mfderiv_fst_roundThreeCylinderHorizontal,
    mfderiv_snd_roundThreeCylinderHorizontal,
    DifferentialGeometry.euclideanMetric_inner,
    inner_zero_right, add_zero]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem roundThreeCylinderShrinkerMetric_inner_vertical_vertical
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a b : TangentSpace 𝓘(Real, Real) s) :
    roundThreeCylinderShrinkerMetric.inner (y, s)
        (roundThreeCylinderVertical y s a)
        (roundThreeCylinderVertical y s b) =
      inner Real a b := by
  rw [roundThreeCylinderShrinkerMetric,
    SmoothRiemannianMetric.prod_inner_mfderiv,
    mfderiv_fst_roundThreeCylinderVertical,
    mfderiv_fst_roundThreeCylinderVertical,
    mfderiv_snd_roundThreeCylinderVertical,
    mfderiv_snd_roundThreeCylinderVertical,
    DifferentialGeometry.euclideanMetric_inner]
  simp only [map_zero, zero_add]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem roundThreeCylinderShrinkerMetric_inner_vertical_horizontal
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s)
    (v : TangentSpace (𝓡 2) y) :
    roundThreeCylinderShrinkerMetric.inner (y, s)
        (roundThreeCylinderVertical y s a)
        (roundThreeCylinderHorizontal y s v) =
      0 := by
  rw [roundThreeCylinderShrinkerMetric_inner_horizontal,
    mfderiv_fst_roundThreeCylinderVertical]
  have hzero := map_zero (roundTwoSphereShrinkerMetric.inner y)
  exact congrArg (fun L => L v) hzero

private theorem mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
          (roundThreeCylinderHorizontal y 0 v) =
      roundThreeCylinderHorizontal
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0
        (mfderiv (𝓡 2) (𝓡 2)
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential) y v) := by
  exact mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal_aux
    Φ hpotential y v

private def roundThreeCylinderLineUnit :
    TangentSpace 𝓘(Real, Real) (0 : Real) :=
  show TangentSpace 𝓘(Real, Real) (0 : Real) from (1 : Real)

private theorem roundThreeCylinderTangent_decompose
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (z : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) (y, s)) :
    z =
      roundThreeCylinderHorizontal y s
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2)
            Prod.fst (y, s) z) +
        roundThreeCylinderVertical y s
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real)
            Prod.snd (y, s) z) := by
  rw [mfderiv_fst, mfderiv_snd]
  apply Prod.ext
  · change z.1 = z.1 + 0
    rw [add_zero]
  · change z.2 = 0 + z.2
    rw [zero_add]

private theorem roundThreeCylinderVertical_eq_smul_lineUnit
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
    roundThreeCylinderVertical y 0 a =
      (show Real from a) •
        roundThreeCylinderVertical y 0 roundThreeCylinderLineUnit := by
  apply Prod.ext
  · change (0 : TangentSpace (𝓡 2) y) =
      (show Real from a) • (0 : TangentSpace (𝓡 2) y)
    rw [smul_zero]
  · change (show Real from a) = (show Real from a) * 1
    rw [mul_one]

private theorem mfderiv_prodCongr_roundThreeCylinderHorizontal
    (φ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
      ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (ψ : Real ≃ₘ⟮𝓘(Real, Real), 𝓘(Real, Real)⟯ Real)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (v : TangentSpace (𝓡 2) y) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) (φ.prodCongr ψ) (y, s)
          (roundThreeCylinderHorizontal y s v) =
      roundThreeCylinderHorizontal (φ y) (ψ s)
        (mfderiv (𝓡 2) (𝓡 2) φ y v) := by
  have hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ y :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, Real) ψ s :=
    ψ.contMDiff.mdifferentiableAt (by simp)
  rw [Diffeomorph.coe_prodCongr, mfderiv_prodMap hφ hψ]
  change
    (mfderiv (𝓡 2) (𝓡 2) φ y v,
      mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψ s 0) =
        (mfderiv (𝓡 2) (𝓡 2) φ y v,
          (0 : TangentSpace 𝓘(Real, Real) (ψ s)))
  rw [map_zero]

private theorem mfderiv_prodCongr_roundThreeCylinderVertical
    (φ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
      ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (ψ : Real ≃ₘ⟮𝓘(Real, Real), 𝓘(Real, Real)⟯ Real)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real)
    (a : TangentSpace 𝓘(Real, Real) s) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) (φ.prodCongr ψ) (y, s)
          (roundThreeCylinderVertical y s a) =
      roundThreeCylinderVertical (φ y) (ψ s)
        (mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψ s a) := by
  have hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ y :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, Real) ψ s :=
    ψ.contMDiff.mdifferentiableAt (by simp)
  rw [Diffeomorph.coe_prodCongr, mfderiv_prodMap hφ hψ]
  change
    (mfderiv (𝓡 2) (𝓡 2) φ y 0,
      mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψ s a) =
        ((0 : TangentSpace (𝓡 2) (φ y)),
          mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψ s a)
  rw [map_zero]

private theorem mfderiv_roundThreeCylinderDiffeomorph_vertical_of_unit
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (ε : Real)
    (hunit :
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
            (roundThreeCylinderVertical y 0 roundThreeCylinderLineUnit) =
        roundThreeCylinderVertical
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0 ε)
    (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
        ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
          (roundThreeCylinderVertical y 0 a) =
      roundThreeCylinderVertical
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0
        ((show Real from a) * ε) := by
  rw [roundThreeCylinderVertical_eq_smul_lineUnit]
  rw [map_smul, hunit]
  apply Prod.ext
  · change (show Real from a) •
        (0 : TangentSpace (𝓡 2)
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y)) = 0
    rw [smul_zero]
  · rfl

private theorem mfderiv_realNegDiffeomorph_zero
    (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
    mfderiv 𝓘(Real, Real) 𝓘(Real, Real)
        (ContinuousLinearEquiv.neg Real).toDiffeomorph 0 a =
      show TangentSpace 𝓘(Real, Real) (0 : Real) from
        -(show Real from a) := by
  rw [mfderiv_eq_fderiv]
  change (fderiv Real (fun q : Real => -q) 0 (show Real from a)) =
    -(show Real from a)
  rw [show (fun q : Real => -q) = -(id : Real → Real) by rfl,
    fderiv_neg, fderiv_id]
  rfl

private theorem mfderiv_realReflDiffeomorph_zero
    (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
    mfderiv 𝓘(Real, Real) 𝓘(Real, Real)
        (Diffeomorph.refl 𝓘(Real, Real) Real ∞) 0 a = a := by
  rw [Diffeomorph.coe_refl, mfderiv_id]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem roundThreeCylinderDiffeomorph_eq_of_point_mfderiv
    (Φ Ψ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hΦmetric :
      Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
        roundThreeCylinderShrinkerMetric)
    (hΨmetric :
      Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Ψ =
        roundThreeCylinderShrinkerMetric)
    (p : RoundThreeCylinder)
    (hpoint : Φ p = Ψ p)
    (hmfderiv :
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ p =
        mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Ψ p) :
    Φ = Ψ := by
  have hfinrank :
      1 < Module.finrank Real (EuclideanSpace Real (Fin 3)) := by
    simp
  let : PreconnectedSpace
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :=
    Subtype.preconnectedSpace
      (isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank hfinrank)
        (0 : EuclideanSpace Real (Fin 3)) 1)
  have hΦpres
      (x : RoundThreeCylinder)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
      roundThreeCylinderShrinkerMetric.inner x v w =
        roundThreeCylinderShrinkerMetric.inner (Φ x)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ x v)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ x w) := by
    calc
      _ = (Diffeomorph.pullbackMetric
          roundThreeCylinderShrinkerMetric Φ).inner x v w := by
            rw [hΦmetric]
      _ = _ := Diffeomorph.pullbackMetric_inner _ _ _ _ _
  have hΨpres
      (x : RoundThreeCylinder)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
      roundThreeCylinderShrinkerMetric.inner x v w =
        roundThreeCylinderShrinkerMetric.inner (Ψ x)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Ψ x v)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Ψ x w) := by
    calc
      _ = (Diffeomorph.pullbackMetric
          roundThreeCylinderShrinkerMetric Ψ).inner x v w := by
            rw [hΨmetric]
      _ = _ := Diffeomorph.pullbackMetric_inner _ _ _ _ _
  have hfun :
      (Φ : RoundThreeCylinder → RoundThreeCylinder) =
        (Ψ : RoundThreeCylinder → RoundThreeCylinder) :=
    Riemannian.localIso_rigid
      roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerMetric
      Φ.isLocalDiffeomorph Ψ.isLocalDiffeomorph
      hΦpres hΨpres p hpoint hmfderiv
  apply Diffeomorph.ext
  exact congrFun hfun

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem mfderiv_roundThreeCylinderDiffeomorph_vertical_unit
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric)
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
    ∃ ε : Real, (ε = 1 ∨ ε = -1) ∧
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
            (roundThreeCylinderVertical y 0 roundThreeCylinderLineUnit) =
        roundThreeCylinderVertical
          (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential y) 0 ε := by
  let φ := roundThreeCylinderCentralSliceDiffeomorph Φ hpotential
  let p : RoundThreeCylinder := (y, 0)
  let q : RoundThreeCylinder := (φ y, 0)
  let vin := roundThreeCylinderVertical y 0 roundThreeCylinderLineUnit
  let z : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) q :=
    mfderiv ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) Φ p vin
  let a : TangentSpace (𝓡 2) (φ y) :=
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2)
      Prod.fst q z
  let b : TangentSpace 𝓘(Real, Real) (0 : Real) :=
    mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real)
      Prod.snd q z
  let L : TangentSpace (𝓡 2) y ≃L[Real] TangentSpace (𝓡 2) (φ y) :=
    φ.mfderivToContinuousLinearEquiv (by decide) y
  let u : TangentSpace (𝓡 2) y := L.symm a
  have hLu : mfderiv (𝓡 2) (𝓡 2) φ y u = a := by
    rw [← φ.mfderivToContinuousLinearEquiv_coe (by decide)]
    exact L.apply_symm_apply a
  have hhorizontal :
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ p
            (roundThreeCylinderHorizontal y 0 u) =
        roundThreeCylinderHorizontal (φ y) 0 a := by
    simpa only [p, φ, hLu] using
      mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal
        Φ hpotential y u
  have hbase : Φ p = q := by
    simpa only [p, q, φ] using
      roundThreeCylinderCentralSliceDiffeomorph_apply Φ hpotential y
  have hisometry
      (v w : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) p) :
      roundThreeCylinderShrinkerMetric.inner p v w =
        roundThreeCylinderShrinkerMetric.inner (Φ p)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ p v)
          (mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ p w) := by
    calc
      _ = (Diffeomorph.pullbackMetric
          roundThreeCylinderShrinkerMetric Φ).inner p v w := by
            rw [hmetric]
      _ = _ := Diffeomorph.pullbackMetric_inner _ _ _ _ _
  have hcross := hisometry vin (roundThreeCylinderHorizontal y 0 u)
  dsimp only [vin] at hcross
  rw [hhorizontal, hbase, show p = (y, 0) from rfl,
    roundThreeCylinderShrinkerMetric_inner_vertical_horizontal] at hcross
  have haa : roundTwoSphereShrinkerMetric.inner (φ y) a a = 0 := by
    rw [roundThreeCylinderShrinkerMetric_inner_horizontal] at hcross
    exact hcross.symm
  have ha : a = 0 := by
    by_contra hne
    have hpos := roundTwoSphereShrinkerMetric.pos (φ y) a hne
    rw [haa] at hpos
    exact lt_irrefl 0 hpos
  have hz : z = roundThreeCylinderVertical (φ y) 0 b := by
    apply Prod.ext
    · change z.1 = 0
      dsimp only [a] at ha
      rw [mfderiv_fst] at ha
      exact ha
    · change z.2 = b
      dsimp only [b]
      rw [mfderiv_snd]
      rfl
  have hnorm := hisometry vin vin
  rw [show p = (y, 0) from rfl,
    roundThreeCylinderShrinkerMetric_inner_vertical_vertical,
    hbase] at hnorm
  dsimp only [roundThreeCylinderLineUnit] at hnorm
  change inner Real (1 : Real) 1 =
    roundThreeCylinderShrinkerMetric.inner q z z at hnorm
  rw [hz, show q = (φ y, 0) from rfl,
    roundThreeCylinderShrinkerMetric_inner_vertical_vertical] at hnorm
  let ε : Real := show Real from b
  have hnorm_real : (1 : Real) * 1 = ε * ε := by
    rw [← Real.inner_apply, ← Real.inner_apply]
    exact hnorm
  have hε : ε ^ 2 = 1 := by
    simpa only [pow_two, one_mul] using hnorm_real.symm
  have hε_sign : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε
  refine ⟨ε, hε_sign, ?_⟩
  have hz' := hbase.symm ▸ hz
  simpa only [p, q, φ, vin, z, ε] using hz'

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem roundThreeCylinderDiffeomorph_eq_prodCongr_refl_or_neg
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric) :
    Φ =
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential).prodCongr
          (Diffeomorph.refl 𝓘(Real, Real) Real ∞) ∨
      Φ =
        (roundThreeCylinderCentralSliceDiffeomorph Φ hpotential).prodCongr
          (ContinuousLinearEquiv.neg Real).toDiffeomorph := by
  let φ := roundThreeCylinderCentralSliceDiffeomorph Φ hpotential
  let ψneg : Real ≃ₘ⟮𝓘(Real, Real), 𝓘(Real, Real)⟯ Real :=
    (ContinuousLinearEquiv.neg Real).toDiffeomorph
  have hφmetric :
      Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric φ =
        roundTwoSphereShrinkerMetric := by
    simpa only [φ] using
      roundThreeCylinderCentralSliceDiffeomorph_pullbackMetric
        Φ hpotential hmetric
  have hnegmetric :
      Diffeomorph.pullbackMetric (euclideanMetric (E := Real))
          ψneg =
        euclideanMetric := by
    have hdiffeo :
        ψneg =
          (LinearIsometryEquiv.neg Real : Real ≃ₗᵢ[Real] Real).toContinuousLinearEquiv.toDiffeomorph := by
      dsimp only [ψneg]
      apply Diffeomorph.ext
      intro x
      rfl
    rw [hdiffeo]
    exact
      LinearIsometryEquiv.pullbackMetric_euclidean
        (E := Real) (LinearIsometryEquiv.neg Real)
  have hreflmetric :
      Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
          (φ.prodCongr (Diffeomorph.refl 𝓘(Real, Real) Real ∞)) =
        roundThreeCylinderShrinkerMetric := by
    rw [roundThreeCylinderShrinkerMetric,
      Diffeomorph.pullbackMetric_prodCongr,
      hφmetric, Diffeomorph.pullbackMetric_refl]
  have hprodnegmetric :
      Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
          (φ.prodCongr ψneg) =
        roundThreeCylinderShrinkerMetric := by
    rw [roundThreeCylinderShrinkerMetric,
      Diffeomorph.pullbackMetric_prodCongr,
      hφmetric, hnegmetric]
  let y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
  obtain ⟨ε, hε, hunit⟩ :=
    mfderiv_roundThreeCylinderDiffeomorph_vertical_unit
      Φ hpotential hmetric y
  have hhorizontal
      (v : TangentSpace (𝓡 2) y) :
      mfderiv ((𝓡 2).prod 𝓘(Real, Real))
          ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
            (roundThreeCylinderHorizontal y 0 v) =
        roundThreeCylinderHorizontal (φ y) 0
          (mfderiv (𝓡 2) (𝓡 2) φ y v) := by
    simpa only [φ] using
      mfderiv_roundThreeCylinderCentralSliceDiffeomorph_horizontal
        Φ hpotential y v
  rcases hε with rfl | rfl
  · left
    have hvertical
        (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
        mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
              (roundThreeCylinderVertical y 0 a) =
          roundThreeCylinderVertical (φ y) 0
            (show Real from a) := by
      have hraw :=
        mfderiv_roundThreeCylinderDiffeomorph_vertical_of_unit
          Φ hpotential y 1 hunit a
      have hcoef : (show Real from a) * 1 = (show Real from a) :=
        mul_one _
      with_unfolding_all
        exact hraw.trans (congrArg
          (fun b : Real => roundThreeCylinderVertical (φ y) 0 b) hcoef)
    have hpoint :
        Φ (y, 0) =
          (φ.prodCongr (Diffeomorph.refl 𝓘(Real, Real) Real ∞)) (y, 0) := by
      change Φ (y, 0) = (φ y, 0)
      simpa only [φ] using
        roundThreeCylinderCentralSliceDiffeomorph_apply Φ hpotential y
    have hmfderiv :
        mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0) =
          mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real))
              (φ.prodCongr (Diffeomorph.refl 𝓘(Real, Real) Real ∞))
              (y, 0) := by
      apply ContinuousLinearMap.ext
      intro z
      let u : TangentSpace (𝓡 2) y :=
        mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2)
          Prod.fst (y, 0) z
      let a : TangentSpace 𝓘(Real, Real) (0 : Real) :=
        mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real)
          Prod.snd (y, 0) z
      have hz : z = roundThreeCylinderHorizontal y 0 u +
          roundThreeCylinderVertical y 0 a := by
        simpa only [u, a] using roundThreeCylinderTangent_decompose y 0 z
      have hΦapply :
          mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0) z =
            roundThreeCylinderHorizontal (φ y) 0
                (mfderiv (𝓡 2) (𝓡 2) φ y u) +
              roundThreeCylinderVertical (φ y) 0 (show Real from a) := by
        calc
          _ = mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
                (roundThreeCylinderHorizontal y 0 u +
                  roundThreeCylinderVertical y 0 a) :=
            congrArg _ hz
          _ = _ := by
            rw [map_add, hhorizontal, hvertical]
            rfl
      have hprodapply :
          mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real))
                (φ.prodCongr (Diffeomorph.refl 𝓘(Real, Real) Real ∞))
                (y, 0) z =
            roundThreeCylinderHorizontal (φ y) 0
                (mfderiv (𝓡 2) (𝓡 2) φ y u) +
              roundThreeCylinderVertical (φ y) 0 (show Real from a) := by
        calc
          _ = mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real))
                (φ.prodCongr (Diffeomorph.refl 𝓘(Real, Real) Real ∞))
                (y, 0)
                (roundThreeCylinderHorizontal y 0 u +
                  roundThreeCylinderVertical y 0 a) :=
            congrArg _ hz
          _ = _ := by
            with_unfolding_all
              rw [map_add,
                mfderiv_prodCongr_roundThreeCylinderHorizontal,
                mfderiv_prodCongr_roundThreeCylinderVertical,
                mfderiv_realReflDiffeomorph_zero]
              rfl
      with_unfolding_all exact hΦapply.trans hprodapply.symm
    exact roundThreeCylinderDiffeomorph_eq_of_point_mfderiv
      Φ (φ.prodCongr (Diffeomorph.refl 𝓘(Real, Real) Real ∞))
      hmetric hreflmetric (y, 0) hpoint hmfderiv
  · right
    have hvertical
        (a : TangentSpace 𝓘(Real, Real) (0 : Real)) :
        mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
              (roundThreeCylinderVertical y 0 a) =
          roundThreeCylinderVertical (φ y) 0
            (-(show Real from a)) := by
      have hraw :=
        mfderiv_roundThreeCylinderDiffeomorph_vertical_of_unit
          Φ hpotential y (-1) hunit a
      have hcoef : (show Real from a) * (-1) = -(show Real from a) := by
        rw [mul_neg, mul_one]
      with_unfolding_all
        exact hraw.trans (congrArg
          (fun b : Real => roundThreeCylinderVertical (φ y) 0 b) hcoef)
    have hpoint :
        Φ (y, 0) =
          (φ.prodCongr ψneg) (y, 0) := by
      calc
        Φ (y, 0) = (φ y, 0) := by
          simpa only [φ] using
            roundThreeCylinderCentralSliceDiffeomorph_apply Φ hpotential y
        _ = (φ.prodCongr ψneg) (y, 0) := by
          dsimp only [ψneg]
          apply Prod.ext
          · rfl
          · simp
    have hmfderiv :
        mfderiv ((𝓡 2).prod 𝓘(Real, Real))
            ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0) =
          mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real))
              (φ.prodCongr ψneg)
              (y, 0) := by
      apply ContinuousLinearMap.ext
      intro z
      let u : TangentSpace (𝓡 2) y :=
        mfderiv ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2)
          Prod.fst (y, 0) z
      let a : TangentSpace 𝓘(Real, Real) (0 : Real) :=
        mfderiv ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real)
          Prod.snd (y, 0) z
      have hz : z = roundThreeCylinderHorizontal y 0 u +
          roundThreeCylinderVertical y 0 a := by
        simpa only [u, a] using roundThreeCylinderTangent_decompose y 0 z
      have hΦapply :
          mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0) z =
            roundThreeCylinderHorizontal (φ y) 0
                (mfderiv (𝓡 2) (𝓡 2) φ y u) +
              roundThreeCylinderVertical (φ y) 0
                (-(show Real from a)) := by
        calc
          _ = mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real)) Φ (y, 0)
                (roundThreeCylinderHorizontal y 0 u +
                  roundThreeCylinderVertical y 0 a) :=
            congrArg _ hz
          _ = _ := by
            rw [map_add, hhorizontal, hvertical]
            rfl
      have hprodpoint : (φ.prodCongr ψneg) (y, 0) = (φ y, 0) := by
        change (φ y, ψneg 0) = (φ y, 0)
        apply Prod.ext
        · rfl
        · simp [ψneg]
      have hprodapply :
          mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real))
                (φ.prodCongr ψneg) (y, 0) z =
            roundThreeCylinderHorizontal (φ y) 0
                (mfderiv (𝓡 2) (𝓡 2) φ y u) +
              roundThreeCylinderVertical (φ y) 0
                (-(show Real from a)) := by
        rw [hprodpoint]
        calc
          _ = mfderiv ((𝓡 2).prod 𝓘(Real, Real))
              ((𝓡 2).prod 𝓘(Real, Real))
                (φ.prodCongr ψneg) (y, 0)
                (roundThreeCylinderHorizontal y 0 u +
                  roundThreeCylinderVertical y 0 a) :=
            congrArg _ hz
          _ = _ := by
            rw [map_add,
              mfderiv_prodCongr_roundThreeCylinderHorizontal,
              mfderiv_prodCongr_roundThreeCylinderVertical]
            have hψzero : ψneg 0 = 0 := by
              simp [ψneg]
            rw [hψzero]
            have hψderiv :
                mfderiv 𝓘(Real, Real) 𝓘(Real, Real) ψneg 0 a =
                  show TangentSpace 𝓘(Real, Real) (0 : Real) from
                    -(show Real from a) := by
              simpa only [ψneg] using mfderiv_realNegDiffeomorph_zero a
            have hsum := congrArg
              (fun b : TangentSpace 𝓘(Real, Real) (0 : Real) =>
                roundThreeCylinderHorizontal (φ y) 0
                    (mfderiv (𝓡 2) (𝓡 2) φ y u) +
                  roundThreeCylinderVertical (φ y) 0 b)
              hψderiv
            exact hprodpoint.symm ▸ hsum
      with_unfolding_all exact hΦapply.trans hprodapply.symm
    simpa only [ψneg] using
      roundThreeCylinderDiffeomorph_eq_of_point_mfderiv
        Φ (φ.prodCongr ψneg)
        hmetric hprodnegmetric (y, 0) hpoint hmfderiv

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem roundThreeCylinderSolitonAutomorphism_normal_form
    (Φ : RoundThreeCylinder
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        RoundThreeCylinder)
    (hpotential : ∀ x,
      roundThreeCylinderShrinkerPotential (Φ x) =
        roundThreeCylinderShrinkerPotential x)
    (hmetric : Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Φ =
      roundThreeCylinderShrinkerMetric) :
    ∃ φ : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
        ≃ₘ⟮𝓡 2, 𝓡 2⟯
          Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1,
      Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric φ =
        roundTwoSphereShrinkerMetric ∧
        (Φ = φ.prodCongr
            (Diffeomorph.refl 𝓘(Real, Real) Real ∞) ∨
          Φ = φ.prodCongr (ContinuousLinearEquiv.neg Real).toDiffeomorph) := by
  let φ := roundThreeCylinderCentralSliceDiffeomorph Φ hpotential
  have hφmetric :
      Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric φ =
        roundTwoSphereShrinkerMetric := by
    simpa only [φ] using
      roundThreeCylinderCentralSliceDiffeomorph_pullbackMetric
        Φ hpotential hmetric
  obtain hΦ | hΦ := roundThreeCylinderDiffeomorph_eq_prodCongr_refl_or_neg
    Φ hpotential hmetric
  · exact ⟨φ, hφmetric, Or.inl hΦ⟩
  · exact ⟨φ, hφmetric, Or.inr hΦ⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderIsometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderQuotients.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open private roundTwoSphereAntipodalDiffeomorph
  cylinderAntipodalDiffeomorph_toEquiv_ne_one cylinderDiagonalDiffeomorph_toEquiv_ne_one
  from Submission.DG.Topology.ProjectiveSpace.CylinderQuotient

theorem cylinderAntipodal_potential (x :
    Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    roundThreeCylinderShrinkerPotential (cylinderAntipodal x) =
      roundThreeCylinderShrinkerPotential x := by
  simp [cylinderAntipodal, roundThreeCylinderShrinkerPotential_apply]

theorem cylinderDiagonal_potential (x :
    Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    roundThreeCylinderShrinkerPotential (cylinderDiagonal x) =
      roundThreeCylinderShrinkerPotential x := by
  simp [cylinderDiagonal, roundThreeCylinderShrinkerPotential_apply]

theorem gaussianPotential_affine_preserving_shift_eq_zero
    (epsilon shift : Real)
    (hpreserve : ∀ s : Real,
      gaussianPotential (E := Real) (epsilon * s + shift) =
        gaussianPotential (E := Real) s) :
    shift = 0 := by
  have hzero := hpreserve 0
  simp only [gaussianPotential_apply, Real.norm_eq_abs] at hzero
  have hsq : shift ^ 2 = 0 := by
    simpa using hzero
  nlinarith

theorem roundThreeCylinderShrinkerPotential_affine_line_preserving_shift_eq_zero
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (epsilon shift : Real)
    (hpreserve : ∀ s : Real,
      roundThreeCylinderShrinkerPotential (y, epsilon * s + shift) =
        roundThreeCylinderShrinkerPotential (y, s)) :
    shift = 0 := by
  have hzero := hpreserve 0
  simp only [mul_zero, zero_add, roundThreeCylinderShrinkerPotential_apply] at hzero
  nlinarith

theorem roundThreeCylinderShrinkerPotential_affine_line_preserving_iff
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (epsilon shift : Real) :
    (∀ s : Real,
      roundThreeCylinderShrinkerPotential (y, epsilon * s + shift) =
        roundThreeCylinderShrinkerPotential (y, s)) ↔
      (epsilon = 1 ∨ epsilon = -1) ∧ shift = 0 := by
  constructor
  · intro hpreserve
    have hshift :=
      roundThreeCylinderShrinkerPotential_affine_line_preserving_shift_eq_zero
        y epsilon shift hpreserve
    subst shift
    have hone := hpreserve 1
    simp only [mul_one, add_zero, roundThreeCylinderShrinkerPotential_apply,
      one_pow] at hone
    refine ⟨sq_eq_one_iff.mp ?_, rfl⟩
    nlinarith
  · rintro ⟨hepsilon, rfl⟩ s
    rcases hepsilon with rfl | rfl <;>
      simp [roundThreeCylinderShrinkerPotential_apply]

variable {Γ : Type*}

theorem finite_of_properlyDiscontinuousSMul_of_roundThreeCylinderShrinkerPotential_invariant
    [SMul Γ (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)]
    [ProperlyDiscontinuousSMul Γ
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)]
    (hpotential : ∀ (γ : Γ) x,
      roundThreeCylinderShrinkerPotential (γ • x) =
        roundThreeCylinderShrinkerPotential x) :
    Finite Γ := by
  apply ProperlyDiscontinuousSMul.finite_of_isCompact_mapsTo
    (Γ := Γ)
    (T := Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (K := roundThreeCylinderCentralSlice)
    isCompact_roundThreeCylinderCentralSlice
  · refine ⟨(⟨EuclideanSpace.single 0 1, ?_⟩, (0 : Real)), rfl⟩
    simp [PiLp.norm_single]
  · intro γ x hx
    rw [← roundThreeCylinderShrinkerPotential_eq_one_iff] at hx ⊢
    rw [hpotential γ x]
    exact hx

private theorem roundTwoSphereAntipodalDiffeomorph_pullbackMetric :
    Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric
        roundTwoSphereAntipodalDiffeomorph =
      roundTwoSphereShrinkerMetric := by
  let : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner]
  change (roundSphereShrinkerMetric
        (A := EuclideanSpace Real (Fin 3)) (n := 2) (by decide)).inner
      (sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real) x)
        (mfderiv (𝓡 2) (𝓡 2)
          (sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real)) x v)
        (mfderiv (𝓡 2) (𝓡 2)
          (sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real)) x w) =
      (roundSphereShrinkerMetric
        (A := EuclideanSpace Real (Fin 3)) (n := 2) (by decide)).inner x v w
  rw [roundSphereShrinkerMetric, scaleMetric_inner, scaleMetric_inner]
  exact congrArg
    (fun z : Real => roundSphereShrinkerRadius 2 ^ 2 * z)
    (roundInner_sphereDiffeo (n := 2)
      (LinearIsometryEquiv.neg Real) x v w)

theorem cylinderAntipodalDiffeomorph_pullbackMetric :
    Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
        cylinderAntipodalDiffeomorph =
      roundThreeCylinderShrinkerMetric := by
  rw [roundThreeCylinderShrinkerMetric,
    cylinderAntipodalDiffeomorph,
    Diffeomorph.pullbackMetric_prodCongr,
    roundTwoSphereAntipodalDiffeomorph_pullbackMetric,
    Diffeomorph.pullbackMetric_refl]

theorem cylinderDiagonalDiffeomorph_pullbackMetric :
    Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
        cylinderDiagonalDiffeomorph =
      roundThreeCylinderShrinkerMetric := by
  have hneg :
      Diffeomorph.pullbackMetric (euclideanMetric (E := Real))
          (ContinuousLinearEquiv.neg Real).toDiffeomorph =
        euclideanMetric := by
    have hdiffeo :
        (ContinuousLinearEquiv.neg Real).toDiffeomorph =
          (LinearIsometryEquiv.neg Real :
            Real ≃ₗᵢ[Real] Real).toContinuousLinearEquiv.toDiffeomorph := by
      apply Diffeomorph.ext
      intro x
      rfl
    rw [hdiffeo]
    exact
      LinearIsometryEquiv.pullbackMetric_euclidean
        (E := Real) (LinearIsometryEquiv.neg Real)
  rw [roundThreeCylinderShrinkerMetric,
    cylinderDiagonalDiffeomorph,
    Diffeomorph.pullbackMetric_prodCongr,
    roundTwoSphereAntipodalDiffeomorph_pullbackMetric,
    hneg]

theorem cylinderAntipodalDiffeomorph_potential :
    roundThreeCylinderShrinkerPotential.comp
        cylinderAntipodalDiffeomorph.toContMDiffMap =
      roundThreeCylinderShrinkerPotential := by
  apply ContMDiffMap.ext
  intro x
  change roundThreeCylinderShrinkerPotential
      (cylinderAntipodalDiffeomorph x) =
    roundThreeCylinderShrinkerPotential x
  rw [cylinderAntipodalDiffeomorph_apply]
  exact cylinderAntipodal_potential x

theorem cylinderDiagonalDiffeomorph_potential :
    roundThreeCylinderShrinkerPotential.comp
        cylinderDiagonalDiffeomorph.toContMDiffMap =
      roundThreeCylinderShrinkerPotential := by
  apply ContMDiffMap.ext
  intro x
  change roundThreeCylinderShrinkerPotential
      (cylinderDiagonalDiffeomorph x) =
    roundThreeCylinderShrinkerPotential x
  rw [cylinderDiagonalDiffeomorph_apply]
  exact cylinderDiagonal_potential x

theorem cylinderAntipodalGroupDiffeomorph_pullbackMetric
    (psi : cylinderAntipodalGroup) :
    Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
        (cylinderAntipodalGroupDiffeomorph psi) =
      roundThreeCylinderShrinkerMetric := by
  rcases cylinderAntipodalGroup_eq_one_or_generator psi with h | h
  · simp [cylinderAntipodalGroupDiffeomorph, h,
      Diffeomorph.pullbackMetric_refl]
  · simpa [cylinderAntipodalGroupDiffeomorph, h,
      cylinderAntipodalDiffeomorph_toEquiv_ne_one] using
        cylinderAntipodalDiffeomorph_pullbackMetric

theorem cylinderDiagonalGroupDiffeomorph_pullbackMetric
    (psi : cylinderDiagonalGroup) :
    Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
        (cylinderDiagonalGroupDiffeomorph psi) =
      roundThreeCylinderShrinkerMetric := by
  rcases cylinderDiagonalGroup_eq_one_or_generator psi with h | h
  · simp [cylinderDiagonalGroupDiffeomorph, h,
      Diffeomorph.pullbackMetric_refl]
  · simpa [cylinderDiagonalGroupDiffeomorph, h,
      cylinderDiagonalDiffeomorph_toEquiv_ne_one] using
        cylinderDiagonalDiffeomorph_pullbackMetric

theorem cylinderAntipodalGroupDiffeomorph_potential
    (psi : cylinderAntipodalGroup) :
    roundThreeCylinderShrinkerPotential.comp
        (cylinderAntipodalGroupDiffeomorph psi).toContMDiffMap =
      roundThreeCylinderShrinkerPotential := by
  rcases cylinderAntipodalGroup_eq_one_or_generator psi with h | h
  · rw [show cylinderAntipodalGroupDiffeomorph psi =
        Diffeomorph.refl ((𝓡 2).prod 𝓘(Real, Real))
          (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ∞ by
      simp [cylinderAntipodalGroupDiffeomorph, h]]
    apply ContMDiffMap.ext
    intro x
    rfl
  · simpa [cylinderAntipodalGroupDiffeomorph, h,
      cylinderAntipodalDiffeomorph_toEquiv_ne_one] using
        cylinderAntipodalDiffeomorph_potential

theorem cylinderDiagonalGroupDiffeomorph_potential
    (psi : cylinderDiagonalGroup) :
    roundThreeCylinderShrinkerPotential.comp
        (cylinderDiagonalGroupDiffeomorph psi).toContMDiffMap =
      roundThreeCylinderShrinkerPotential := by
  rcases cylinderDiagonalGroup_eq_one_or_generator psi with h | h
  · rw [show cylinderDiagonalGroupDiffeomorph psi =
        Diffeomorph.refl ((𝓡 2).prod 𝓘(Real, Real))
          (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ∞ by
      simp [cylinderDiagonalGroupDiffeomorph, h]]
    apply ContMDiffMap.ext
    intro x
    rfl
  · simpa [cylinderDiagonalGroupDiffeomorph, h,
      cylinderDiagonalDiffeomorph_toEquiv_ne_one] using
        cylinderDiagonalDiffeomorph_potential

theorem cylinderAntipodalQuotientMap_metricFiberCompatible :
    metricFiberCompatible roundThreeCylinderShrinkerMetric
      cylinderAntipodalQuotientMap
      cylinderAntipodalQuotientMap_isLocalDiffeomorph := by
  intro x y hxy
  rcases cylinderAntipodalQuotientMap_eq_iff.mp hxy with h | h
  · subst x
    cases hxy
    rfl
  · subst x
    let Phi := cylinderAntipodalDiffeomorph
    have hcomp : cylinderAntipodalQuotientMap ∘
        (Phi : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → _) =
      cylinderAntipodalQuotientMap := by
      funext z
      exact cylinderAntipodalQuotientMap_eq_iff.mpr (Or.inr rfl)
    exact localPushInner_eq_of_fiber_preserving_isometry
      roundThreeCylinderShrinkerMetric cylinderAntipodalQuotientMap
      cylinderAntipodalQuotientMap_isLocalDiffeomorph Phi hcomp
      cylinderAntipodalDiffeomorph_pullbackMetric y

theorem cylinderDiagonalQuotientMap_metricFiberCompatible :
    metricFiberCompatible roundThreeCylinderShrinkerMetric
      cylinderDiagonalQuotientMap
      cylinderDiagonalQuotientMap_isLocalDiffeomorph := by
  intro x y hxy
  rcases cylinderDiagonalQuotientMap_eq_iff.mp hxy with h | h
  · subst x
    cases hxy
    rfl
  · subst x
    let Phi := cylinderDiagonalDiffeomorph
    have hcomp : cylinderDiagonalQuotientMap ∘
        (Phi : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → _) =
      cylinderDiagonalQuotientMap := by
      funext z
      exact cylinderDiagonalQuotientMap_eq_iff.mpr (Or.inr rfl)
    exact localPushInner_eq_of_fiber_preserving_isometry
      roundThreeCylinderShrinkerMetric cylinderDiagonalQuotientMap
      cylinderDiagonalQuotientMap_isLocalDiffeomorph Phi hcomp
      cylinderDiagonalDiffeomorph_pullbackMetric y

noncomputable def cylinderAntipodalQuotientMetric :
    SmoothRiemannianMetric ((𝓡 2).prod 𝓘(Real, Real))
      CylinderAntipodalQuotient :=
  descendedMetric roundThreeCylinderShrinkerMetric
    cylinderAntipodalQuotientMap
    cylinderAntipodalQuotientMap_isLocalDiffeomorph
    cylinderAntipodalQuotientMap_surjective
    cylinderAntipodalQuotientMap_metricFiberCompatible

noncomputable def cylinderDiagonalQuotientMetric :
    SmoothRiemannianMetric ((𝓡 2).prod 𝓘(Real, Real))
      CylinderDiagonalQuotient :=
  descendedMetric roundThreeCylinderShrinkerMetric
    cylinderDiagonalQuotientMap
    cylinderDiagonalQuotientMap_isLocalDiffeomorph
    cylinderDiagonalQuotientMap_surjective
    cylinderDiagonalQuotientMap_metricFiberCompatible

theorem localPullMetric_cylinderAntipodalQuotientMetric :
    localPullMetric cylinderAntipodalQuotientMetric
        cylinderAntipodalQuotientMap
        cylinderAntipodalQuotientMap_isLocalDiffeomorph =
      roundThreeCylinderShrinkerMetric :=
  localPullMetric_descendedMetric roundThreeCylinderShrinkerMetric
    cylinderAntipodalQuotientMap
    cylinderAntipodalQuotientMap_isLocalDiffeomorph
    cylinderAntipodalQuotientMap_surjective
    cylinderAntipodalQuotientMap_metricFiberCompatible

theorem localPullMetric_cylinderDiagonalQuotientMetric :
    localPullMetric cylinderDiagonalQuotientMetric
        cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph =
      roundThreeCylinderShrinkerMetric :=
  localPullMetric_descendedMetric roundThreeCylinderShrinkerMetric
    cylinderDiagonalQuotientMap
    cylinderDiagonalQuotientMap_isLocalDiffeomorph
    cylinderDiagonalQuotientMap_surjective
    cylinderDiagonalQuotientMap_metricFiberCompatible

theorem cylinderAntipodalQuotientMetric_complete :
    RiemannianMetricComplete cylinderAntipodalQuotientMetric :=
  RiemannianMetricComplete.of_coveringMap_localPullMetric
    roundThreeCylinderShrinkerMetric cylinderAntipodalQuotientMetric
    cylinderAntipodalQuotientMap_isLocalDiffeomorph
    cylinderAntipodalQuotientMap_isCoveringMap
    cylinderAntipodalQuotientMap_surjective
    localPullMetric_cylinderAntipodalQuotientMetric
    roundThreeCylinderShrinkerMetric_complete

theorem cylinderDiagonalQuotientMetric_complete :
    RiemannianMetricComplete cylinderDiagonalQuotientMetric :=
  RiemannianMetricComplete.of_coveringMap_localPullMetric
    roundThreeCylinderShrinkerMetric cylinderDiagonalQuotientMetric
    cylinderDiagonalQuotientMap_isLocalDiffeomorph
    cylinderDiagonalQuotientMap_isCoveringMap
    cylinderDiagonalQuotientMap_surjective
    localPullMetric_cylinderDiagonalQuotientMetric
    roundThreeCylinderShrinkerMetric_complete

private theorem cylinderDiagonalOrbitRel_iff_threeSphereAwayFromRealProjectivePunctureOrbitRel
    (x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    MulAction.orbitRel cylinderDiagonalGroup _ x y ↔
      MulAction.orbitRel
        (realProjectiveSpaceAntipodalGroup
          (EuclideanSpace Real (Fin 4)))
        threeSphereAwayFromRealProjectivePuncture
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x)
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture y) := by
  have hsource : MulAction.orbitRel cylinderDiagonalGroup _ x y ↔
      cylinderDiagonalQuotientMap x = cylinderDiagonalQuotientMap y :=
    ⟨Quotient.sound, Quotient.exact⟩
  have htarget :
      MulAction.orbitRel
          (realProjectiveSpaceAntipodalGroup
            (EuclideanSpace Real (Fin 4)))
          threeSphereAwayFromRealProjectivePuncture
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x)
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture y) ↔
        realProjectiveSpaceQuotientMap
            ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x :
              threeSphereAwayFromRealProjectivePuncture) :
                Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) =
          realProjectiveSpaceQuotientMap
            ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture y :
              threeSphereAwayFromRealProjectivePuncture) :
                Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) := by
    rw [SubMulAction.orbitRel_of_subMul]
    change MulAction.orbitRel
        (realProjectiveSpaceAntipodalGroup
          (EuclideanSpace Real (Fin 4)))
        (Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1)
        ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x :
          threeSphereAwayFromRealProjectivePuncture) :
            Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1)
        ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture y :
          threeSphereAwayFromRealProjectivePuncture) :
            Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) ↔ _
    exact ⟨Quotient.sound, Quotient.exact⟩
  rw [hsource, htarget, cylinderDiagonalQuotientMap_eq_iff,
    realProjectiveSpaceQuotientMap_eq_iff]
  constructor
  · rintro (rfl | hxy)
    · exact Or.inl rfl
    · right
      rw [hxy, cylinderDiagonalDiffeomorph_apply]
      exact congrArg Subtype.val
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture_diagonal y)
  · rintro (hxy | hxy)
    · left
      apply twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.injective
      exact Subtype.ext hxy
    · right
      apply twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.injective
      apply Subtype.ext
      apply Subtype.ext
      rw [cylinderDiagonalDiffeomorph_apply, cylinderDiagonal_apply,
        twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture_diagonal]
      exact hxy

private noncomputable def
    cylinderDiagonalQuotientHomeomorphThreeSphereAwayFromRealProjectivePunctureQuotient :
    CylinderDiagonalQuotient ≃ₜ
      ThreeSphereAwayFromRealProjectivePunctureQuotient :=
  Homeomorph.Quotient.congr
    twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture
    cylinderDiagonalOrbitRel_iff_threeSphereAwayFromRealProjectivePunctureOrbitRel

noncomputable def cylinderDiagonalQuotientHomeomorph :
    CylinderDiagonalQuotient ≃ₜ PuncturedRealProjectiveThreeSpace :=
  cylinderDiagonalQuotientHomeomorphThreeSphereAwayFromRealProjectivePunctureQuotient.trans
    threeSphereAwayFromRealProjectivePunctureQuotientHomeomorph

theorem cylinderDiagonalQuotientHomeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientHomeomorph (cylinderDiagonalQuotientMap x) =
      ⟨realProjectiveSpaceQuotientMap
          ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x :
            threeSphereAwayFromRealProjectivePuncture) :
              Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1),
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x).2⟩ :=
  rfl

theorem cylinderDiagonalQuotientHomeomorph_symm_apply
    (z : threeSphereAwayFromRealProjectivePuncture) :
    cylinderDiagonalQuotientHomeomorph.symm
        ⟨realProjectiveSpaceQuotientMap z.1, z.2⟩ =
      cylinderDiagonalQuotientMap
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.symm z) := by
  apply cylinderDiagonalQuotientHomeomorph.injective
  rw [Homeomorph.apply_symm_apply,
    cylinderDiagonalQuotientHomeomorph_apply,
    Homeomorph.apply_symm_apply]

private theorem cylinderAntipodalPotential_respects
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real}
    (hxy : MulAction.orbitRel cylinderAntipodalGroup _ x y) :
    roundThreeCylinderShrinkerPotential x =
      roundThreeCylinderShrinkerPotential y := by
  rcases hxy with ⟨psi, rfl⟩
  rcases cylinderAntipodalGroup_eq_one_or_generator psi with h | h
  · change roundThreeCylinderShrinkerPotential (psi.1 y) = _
    rw [h]
    rfl
  · change roundThreeCylinderShrinkerPotential (psi.1 y) = _
    rw [h]
    exact cylinderAntipodal_potential y

private theorem cylinderDiagonalPotential_respects
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real}
    (hxy : MulAction.orbitRel cylinderDiagonalGroup _ x y) :
    roundThreeCylinderShrinkerPotential x =
      roundThreeCylinderShrinkerPotential y := by
  rcases hxy with ⟨psi, rfl⟩
  rcases cylinderDiagonalGroup_eq_one_or_generator psi with h | h
  · change roundThreeCylinderShrinkerPotential (psi.1 y) = _
    rw [h]
    rfl
  · change roundThreeCylinderShrinkerPotential (psi.1 y) = _
    rw [h]
    exact cylinderDiagonal_potential y

private noncomputable def cylinderAntipodalQuotientPotentialFn :
    CylinderAntipodalQuotient → Real :=
  Quotient.lift roundThreeCylinderShrinkerPotential
    (fun _ _ h => cylinderAntipodalPotential_respects h)

private noncomputable def cylinderDiagonalQuotientPotentialFn :
    CylinderDiagonalQuotient → Real :=
  Quotient.lift roundThreeCylinderShrinkerPotential
    (fun _ _ h => cylinderDiagonalPotential_respects h)

noncomputable def cylinderAntipodalQuotientPotential :
    C^∞⟮(𝓡 2).prod 𝓘(Real, Real), CylinderAntipodalQuotient; Real⟯ :=
  ⟨cylinderAntipodalQuotientPotentialFn,
    cylinderAntipodalQuotientMap_isLocalDiffeomorph.contMDiff_of_comp_of_surjective
      cylinderAntipodalQuotientMap_surjective (by
        have heq : cylinderAntipodalQuotientPotentialFn ∘
            cylinderAntipodalQuotientMap = roundThreeCylinderShrinkerPotential := by
          funext x
          rfl
        rw [heq]
        exact roundThreeCylinderShrinkerPotential.contMDiff)⟩

noncomputable def cylinderDiagonalQuotientPotential :
    C^∞⟮(𝓡 2).prod 𝓘(Real, Real), CylinderDiagonalQuotient; Real⟯ :=
  ⟨cylinderDiagonalQuotientPotentialFn,
    cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff_of_comp_of_surjective
      cylinderDiagonalQuotientMap_surjective (by
        have heq : cylinderDiagonalQuotientPotentialFn ∘
            cylinderDiagonalQuotientMap = roundThreeCylinderShrinkerPotential := by
          funext x
          rfl
        rw [heq]
        exact roundThreeCylinderShrinkerPotential.contMDiff)⟩

theorem cylinderAntipodalQuotientPotential_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderAntipodalQuotientPotential (cylinderAntipodalQuotientMap x) =
      roundThreeCylinderShrinkerPotential x :=
  rfl

theorem cylinderDiagonalQuotientPotential_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientPotential (cylinderDiagonalQuotientMap x) =
      roundThreeCylinderShrinkerPotential x :=
  rfl

theorem cylinderAntipodalQuotientPotential_continuous :
    Continuous cylinderAntipodalQuotientPotential := by
  exact cylinderAntipodalQuotientPotential.contMDiff.continuous

theorem cylinderDiagonalQuotientPotential_continuous :
    Continuous cylinderDiagonalQuotientPotential := by
  exact cylinderDiagonalQuotientPotential.contMDiff.continuous

theorem normalizedGradientRicciSoliton_cylinderAntipodalQuotient :
    normalizedGradientRicciSoliton cylinderAntipodalQuotientMetric
      cylinderAntipodalQuotientPotential :=
  normalizedGradientRicciSoliton_of_surjective_localPullMetric
    normalizedGradientRicciSoliton_roundThreeCylinder
    cylinderAntipodalQuotientMetric_complete
    cylinderAntipodalQuotientMap_isLocalDiffeomorph
    cylinderAntipodalQuotientMap_surjective
    localPullMetric_cylinderAntipodalQuotientMetric
    (fun x ↦ (cylinderAntipodalQuotientPotential_apply x).symm)

theorem normalizedGradientRicciSoliton_cylinderDiagonalQuotient :
    normalizedGradientRicciSoliton cylinderDiagonalQuotientMetric
      cylinderDiagonalQuotientPotential :=
  normalizedGradientRicciSoliton_of_surjective_localPullMetric
    normalizedGradientRicciSoliton_roundThreeCylinder
    cylinderDiagonalQuotientMetric_complete
    cylinderDiagonalQuotientMap_isLocalDiffeomorph
    cylinderDiagonalQuotientMap_surjective
    localPullMetric_cylinderDiagonalQuotientMetric
    (fun x ↦ (cylinderDiagonalQuotientPotential_apply x).symm)

private theorem cylinderAntipodalToRealProjectivePlaneProduct_respects
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real}
    (hxy : MulAction.orbitRel cylinderAntipodalGroup _ x y) :
    (realProjectivePlaneQuotientMap x.1, x.2) =
      (realProjectivePlaneQuotientMap y.1, y.2) := by
  rcases hxy with ⟨psi, rfl⟩
  rcases cylinderAntipodalGroup_eq_one_or_generator psi with hpsi | hpsi
  · change (realProjectivePlaneQuotientMap (psi.1 y).1, (psi.1 y).2) = _
    rw [hpsi]
    rfl
  · change (realProjectivePlaneQuotientMap (psi.1 y).1, (psi.1 y).2) = _
    rw [hpsi]
    rw [Diffeomorph.coe_toEquiv, cylinderAntipodalDiffeomorph_apply]
    apply Prod.ext
    · rw [realProjectivePlaneQuotientMap_eq_iff]
      right
      exact realProjectivePlaneAntipodalHomeomorph_coe y.1
    · rfl

private def cylinderAntipodalToRealProjectivePlaneProduct :
    CylinderAntipodalQuotient → RealProjectivePlane × Real :=
  Quotient.lift
    (fun x => (realProjectivePlaneQuotientMap x.1, x.2))
    (fun _ _ hxy =>
      cylinderAntipodalToRealProjectivePlaneProduct_respects hxy)

private theorem realProjectivePlaneProductToCylinderAntipodal_respects
    (s : Real) {x y : Metric.sphere
      (0 : EuclideanSpace Real (Fin 3)) 1}
    (hxy : MulAction.orbitRel realProjectivePlaneAntipodalGroup _ x y) :
    cylinderAntipodalQuotientMap (x, s) =
      cylinderAntipodalQuotientMap (y, s) := by
  have hquotient : realProjectivePlaneQuotientMap x =
      realProjectivePlaneQuotientMap y :=
    Quotient.sound hxy
  rw [realProjectivePlaneQuotientMap_eq_iff] at hquotient
  rcases hquotient with rfl | hxy
  · rfl
  · rw [cylinderAntipodalQuotientMap_eq_iff]
    right
    rw [cylinderAntipodalDiffeomorph_apply]
    apply Prod.ext
    · exact Subtype.ext hxy
    · rfl

private def realProjectivePlaneProductToCylinderAntipodal :
    RealProjectivePlane × Real → CylinderAntipodalQuotient :=
  fun q => Quotient.lift
    (fun x => cylinderAntipodalQuotientMap (x, q.2))
    (fun _ _ hxy =>
      realProjectivePlaneProductToCylinderAntipodal_respects q.2 hxy) q.1

private noncomputable def cylinderAntipodalQuotientEquivRealProjectivePlaneProd :
    CylinderAntipodalQuotient ≃ RealProjectivePlane × Real where
  toFun := cylinderAntipodalToRealProjectivePlaneProduct
  invFun := realProjectivePlaneProductToCylinderAntipodal
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x => rfl
  right_inv q := by
    rcases q with ⟨q, s⟩
    induction q using Quotient.inductionOn with
    | _ x => rfl

private theorem cylinderAntipodalToRealProjectivePlaneProduct_continuous :
    Continuous cylinderAntipodalToRealProjectivePlaneProduct := by
  exact ((continuous_quotient_mk'.comp continuous_fst).prodMk
    continuous_snd).quotient_lift
      (fun x y hxy =>
        cylinderAntipodalToRealProjectivePlaneProduct_respects hxy)

private theorem realProjectivePlaneProductToCylinderAntipodal_continuous :
    Continuous realProjectivePlaneProductToCylinderAntipodal := by
  let qmap : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real →
      RealProjectivePlane × Real :=
    Prod.map realProjectivePlaneQuotientMap id
  have hqmap : IsOpenQuotientMap qmap :=
    realProjectivePlaneQuotientMap_isOpenQuotientMap.prodMap
      IsOpenQuotientMap.id
  rw [hqmap.isQuotientMap.continuous_iff]
  convert continuous_quotient_mk' using 1
  ext x
  rfl

noncomputable def cylinderAntipodalQuotientHomeomorph :
    CylinderAntipodalQuotient ≃ₜ RealProjectivePlane × Real where
  toEquiv := cylinderAntipodalQuotientEquivRealProjectivePlaneProd
  continuous_toFun :=
    cylinderAntipodalToRealProjectivePlaneProduct_continuous
  continuous_invFun :=
    realProjectivePlaneProductToCylinderAntipodal_continuous

theorem cylinderAntipodalQuotientHomeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderAntipodalQuotientHomeomorph
        (cylinderAntipodalQuotientMap x) =
      (realProjectivePlaneQuotientMap x.1, x.2) :=
  rfl

theorem cylinderAntipodalQuotientHomeomorph_symm_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real) :
    cylinderAntipodalQuotientHomeomorph.symm
        (realProjectivePlaneQuotientMap x, s) =
      cylinderAntipodalQuotientMap (x, s) :=
  rfl

theorem noncompactSpace_orbitRelQuotient_of_roundThreeCylinderShrinkerPotential_invariant
    {Gamma : Type*} [Group Gamma]
    [hact : MulAction Gamma
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)]
    (hpotential : ∀ (gamma : Gamma) x,
      roundThreeCylinderShrinkerPotential (SMul.smul (self := hact.toSMul) gamma x) =
        roundThreeCylinderShrinkerPotential x) :
    NoncompactSpace (MulAction.orbitRel.Quotient Gamma
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) := by
  let Fbar : MulAction.orbitRel.Quotient Gamma
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → Real :=
    Quotient.lift roundThreeCylinderShrinkerPotential (by
      intro x y hxy
      rcases hxy with ⟨gamma, rfl⟩
      exact hpotential gamma y)
  have hFbar : Continuous Fbar :=
    roundThreeCylinderShrinkerPotential.contMDiff.continuous.quotient_lift
      (by
        intro x y hxy
        rcases hxy with ⟨gamma, rfl⟩
        exact hpotential gamma y)
  refine not_compactSpace_iff.mp ?_
  intro hcompact
  let _ : CompactSpace (MulAction.orbitRel.Quotient Gamma
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) := hcompact
  obtain ⟨C, hC⟩ := (isCompact_range hFbar).bddAbove
  let y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
  have hle : Fbar (Quotient.mk'' (y, 2 * (|C| + 1))) ≤ C :=
    hC ⟨_, rfl⟩
  change roundThreeCylinderShrinkerPotential (y, 2 * (|C| + 1)) ≤ C at hle
  rw [roundThreeCylinderShrinkerPotential_apply] at hle
  nlinarith [abs_nonneg C, le_abs_self C]

def roundThreeCylinderSolitonAutomorphism
    (psi : Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) : Prop :=
  ∃ Phi :
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
        ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
          Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real,
    Phi.toEquiv = psi ∧
      Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Phi =
        roundThreeCylinderShrinkerMetric ∧
      ∀ x, roundThreeCylinderShrinkerPotential (Phi x) =
        roundThreeCylinderShrinkerPotential x

theorem noncompactSpace_orbitRelQuotient_of_roundThreeCylinderSolitonAutomorphism
    (Gamma : Subgroup (Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)))
    (hsoliton : ∀ gamma : Gamma,
      roundThreeCylinderSolitonAutomorphism gamma.1) :
    NoncompactSpace (MulAction.orbitRel.Quotient Gamma
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) := by
  apply noncompactSpace_orbitRelQuotient_of_roundThreeCylinderShrinkerPotential_invariant
  intro gamma x
  obtain ⟨Phi, hPhi, _, hpotential⟩ := hsoliton gamma
  change roundThreeCylinderShrinkerPotential (gamma.1 x) = _
  rw [← hPhi]
  exact hpotential x

private theorem roundThreeCylinderSolitonAutomorphism_mem_cases
    (Gamma : Subgroup (Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)))
    (hsoliton : ∀ gamma : Gamma,
      roundThreeCylinderSolitonAutomorphism gamma.1)
    (hfree : ∀ (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real),
      gamma.1 x = x → gamma = 1)
    (gamma : Gamma) :
    gamma.1 = 1 ∨
      gamma.1 = cylinderAntipodalDiffeomorph.toEquiv ∨
      gamma.1 = cylinderDiagonalDiffeomorph.toEquiv := by
  classical
  let : Fact
      (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  choose Phi hPhiEquiv hPhiMetric hPhiPotential using hsoliton
  have hPhiApply (gamma : Gamma) (x : Metric.sphere
      (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
      Phi gamma x = gamma.1 x := by
    change (Phi gamma).toEquiv x = gamma.1 x
    exact congrArg (fun e : Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) => e x)
      (hPhiEquiv gamma)
  let phi (gamma : Gamma) :=
    roundThreeCylinderCentralSliceDiffeomorph (Phi gamma) (hPhiPotential gamma)
  have hphiMetric (gamma : Gamma) :
      Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric (phi gamma) =
        roundTwoSphereShrinkerMetric :=
    roundThreeCylinderCentralSliceDiffeomorph_pullbackMetric
      (Phi gamma) (hPhiPotential gamma) (hPhiMetric gamma)
  have hphiOne (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
      phi 1 x = x := by
    have h := roundThreeCylinderCentralSliceDiffeomorph_apply
      (Phi 1) (hPhiPotential 1) x
    rw [hPhiApply] at h
    have h' := congrArg Prod.fst h
    simpa using h'.symm
  have hphiMul (gamma delta : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
      phi (gamma * delta) x = phi gamma (phi delta x) := by
    have hprod := roundThreeCylinderCentralSliceDiffeomorph_apply
      (Phi (gamma * delta)) (hPhiPotential (gamma * delta)) x
    have hdelta := roundThreeCylinderCentralSliceDiffeomorph_apply
      (Phi delta) (hPhiPotential delta) x
    have hgamma := roundThreeCylinderCentralSliceDiffeomorph_apply
      (Phi gamma) (hPhiPotential gamma) (phi delta x)
    rw [hPhiApply] at hprod hdelta hgamma
    change gamma.1 (delta.1 (x, 0)) = _ at hprod
    rw [hdelta, hgamma] at hprod
    exact (congrArg Prod.fst hprod).symm
  have hphiIso (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
      (v w : TangentSpace (𝓡 2) x) :
      roundTwoSphereShrinkerMetric.inner x v w =
        roundTwoSphereShrinkerMetric.inner (phi gamma x)
          (mfderiv (𝓡 2) (𝓡 2) (phi gamma) x v)
          (mfderiv (𝓡 2) (𝓡 2) (phi gamma) x w) := by
    have h := Diffeomorph.pullbackMetric_inner
      roundTwoSphereShrinkerMetric (phi gamma) x v w
    rw [hphiMetric gamma] at h
    exact h
  have hphiFree : ∀ (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1),
      phi gamma x = x → gamma = 1 := by
    intro gamma x hx
    have h := roundThreeCylinderCentralSliceDiffeomorph_apply
      (Phi gamma) (hPhiPotential gamma) x
    rw [hPhiApply] at h
    have hfix : gamma.1 (x, 0) = (x, 0) := by
      rw [h]
      exact Prod.ext hx rfl
    exact hfree gamma (x, 0) hfix
  obtain ⟨rho, hrho⟩ := orth_rep_of_iso
    (E := EuclideanSpace Real (Fin 3)) (n := 2)
    phi (by norm_num) hphiOne hphiMul (by
      intro gamma x v w
      have h := hphiIso gamma x v w
      have hscaled := h
      simp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric,
        scaleMetric_inner] at hscaled
      exact mul_left_cancel₀
        (ne_of_gt (sq_pos_of_pos (roundSphereShrinkerRadius_pos (n := 2) (by decide))))
        hscaled)
  have hphiFree' : ∀ (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1),
      sphereDiffeo (n := 2) (rho gamma) x = x → gamma = 1 := by
    intro gamma x hx
    apply hphiFree gamma x
    rw [← hrho gamma]
    exact hx
  have hcase (gamma : Gamma) :
      rho gamma = 1 ∨ rho gamma = LinearIsometryEquiv.neg Real := by
    exact orth_rep_apply_eq_one_or_neg_of_free_sphere_action rho hphiFree' gamma
  have hphiRep (gamma : Gamma) :
      sphereDiffeo (n := 2) (rho gamma) = phi gamma := hrho gamma
  have hcases (gamma : Gamma) :
      gamma.1 = 1 ∨ gamma.1 = cylinderAntipodalDiffeomorph.toEquiv ∨
        gamma.1 = cylinderDiagonalDiffeomorph.toEquiv := by
    by_cases hgamma : gamma = 1
    · left
      subst gamma
      rfl
    · have hnormal := roundThreeCylinderDiffeomorph_eq_prodCongr_refl_or_neg
        (Phi gamma) (hPhiPotential gamma) (hPhiMetric gamma)
      rcases hnormal with hnormal | hnormal
      · rcases hcase gamma with hρ | hρ
        · have hφ : ∀ x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1,
              phi gamma x = x := by
            intro x
            rw [← hphiRep gamma, hρ]
            apply Subtype.ext
            rfl
          have hmap : gamma.1 = 1 := by
            apply Equiv.ext
            intro x
            rw [← hPhiEquiv gamma, hnormal]
            change (phi gamma x.1, x.2) = x
            exact Prod.ext (hφ x.1) (by rfl)
          exact (hgamma (Subtype.ext hmap)).elim
        · right; left
          apply Equiv.ext
          intro x
          rw [← hPhiEquiv gamma, hnormal]
          rw [Diffeomorph.coe_toEquiv, Diffeomorph.coe_prodCongr]
          change (phi gamma x.1, x.2) = _
          have hφ : phi gamma x.1 = -x.1 := by
            rw [← hphiRep gamma, hρ]
            apply Subtype.ext
            rfl
          change (phi gamma x.1, x.2) = cylinderAntipodalDiffeomorph x
          rw [cylinderAntipodalDiffeomorph_apply]
          exact Prod.ext hφ (by rfl)
      · rcases hcase gamma with hρ | hρ
        · have hφ : ∀ x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1,
              phi gamma x = x := by
            intro x
            rw [← hphiRep gamma, hρ]
            apply Subtype.ext
            rfl
          have hfix : gamma.1 (⟨EuclideanSpace.single 0 1, by
              simp [PiLp.norm_single]⟩, 0) =
              (⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩, 0) := by
            rw [← hPhiEquiv gamma, hnormal]
            rw [Diffeomorph.coe_toEquiv, Diffeomorph.coe_prodCongr]
            change (phi gamma _, (ContinuousLinearEquiv.neg Real) 0) = _
            exact Prod.ext (hφ _) (by simp only [map_zero])
          exact (hgamma (hfree gamma _ hfix)).elim
        · right; right
          apply Equiv.ext
          intro x
          rw [← hPhiEquiv gamma, hnormal]
          rw [Diffeomorph.coe_toEquiv, Diffeomorph.coe_prodCongr]
          change (phi gamma x.1, (ContinuousLinearEquiv.neg Real) x.2) = _
          have hφ : phi gamma x.1 = -x.1 := by
            rw [← hphiRep gamma, hρ]
            apply Subtype.ext
            rfl
          rw [Diffeomorph.coe_toEquiv]
          change (phi gamma x.1, (ContinuousLinearEquiv.neg Real) x.2) =
            cylinderDiagonalDiffeomorph x
          rw [cylinderDiagonalDiffeomorph_apply]
          exact Prod.ext hφ (by simp [cylinderDiagonal])
  exact hcases gamma

theorem roundThreeCylinderSolitonAutomorphism_subgroup_eq_bot_or_antipodal_or_diagonal
    (Gamma : Subgroup (Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)))
    (hsoliton : ∀ gamma : Gamma,
      roundThreeCylinderSolitonAutomorphism gamma.1)
    (hfree : ∀ (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real),
      gamma.1 x = x → gamma = 1) :
    Gamma = ⊥ ∨ Gamma = cylinderAntipodalGroup ∨
      Gamma = cylinderDiagonalGroup := by
  classical
  have hnotBoth : ∀ (ha : cylinderAntipodalDiffeomorph.toEquiv ∈ Gamma)
      (hd : cylinderDiagonalDiffeomorph.toEquiv ∈ Gamma), False := by
    intro ha hd
    let ga : Gamma := ⟨cylinderAntipodalDiffeomorph.toEquiv, ha⟩
    let gd : Gamma := ⟨cylinderDiagonalDiffeomorph.toEquiv, hd⟩
    let y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    have hfix : (ga * gd).1 (y, 0) = (y, 0) := by
      change ga.1 (gd.1 (y, 0)) = (y, 0)
      change cylinderAntipodalDiffeomorph.toEquiv
          (cylinderDiagonalDiffeomorph.toEquiv (y, 0)) = (y, 0)
      rw [Diffeomorph.coe_toEquiv, Diffeomorph.coe_toEquiv,
        cylinderDiagonalDiffeomorph_apply, cylinderAntipodalDiffeomorph_apply]
      simp [cylinderAntipodal, cylinderDiagonal]
    have hprod : ga * gd = 1 := hfree (ga * gd) (y, 0) hfix
    have hact := congrArg (fun gamma : Gamma => gamma.1 (y, 1)) hprod
    change ga.1 (gd.1 (y, 1)) = (y, 1) at hact
    change cylinderAntipodalDiffeomorph.toEquiv
        (cylinderDiagonalDiffeomorph.toEquiv (y, 1)) = (y, 1) at hact
    rw [Diffeomorph.coe_toEquiv, Diffeomorph.coe_toEquiv,
      cylinderDiagonalDiffeomorph_apply, cylinderAntipodalDiffeomorph_apply] at hact
    have hsnd := congrArg Prod.snd hact
    simp [cylinderAntipodal, cylinderDiagonal] at hsnd
    norm_num at hsnd
  by_cases ha : ∃ gamma : Gamma,
      gamma.1 = cylinderAntipodalDiffeomorph.toEquiv
  · obtain ⟨gammaA, hgammaA⟩ := ha
    have ha_mem : cylinderAntipodalDiffeomorph.toEquiv ∈ Gamma := by
      simpa [hgammaA] using gammaA.property
    have hnotD : ∀ gamma : Gamma,
        gamma.1 ≠ cylinderDiagonalDiffeomorph.toEquiv := by
      intro gamma hgamma
      apply hnotBoth ha_mem
      simpa [hgamma] using gamma.property
    right; left
    apply le_antisymm
    · intro gamma hgamma
      change gamma ∈ Subgroup.zpowers cylinderAntipodalDiffeomorph.toEquiv
      rcases roundThreeCylinderSolitonAutomorphism_mem_cases
        Gamma hsoliton hfree ⟨gamma, hgamma⟩ with h1 | ha' | hd'
      · change gamma = 1 at h1
        rw [h1]
        exact Subgroup.one_mem _
      · change gamma = cylinderAntipodalDiffeomorph.toEquiv at ha'
        rw [ha']
        exact Subgroup.mem_zpowers _
      · exact (hnotD ⟨gamma, hgamma⟩ hd').elim
    · change Subgroup.zpowers cylinderAntipodalDiffeomorph.toEquiv ≤ Gamma
      exact Subgroup.zpowers_le.mpr ha_mem
  · by_cases hd : ∃ gamma : Gamma,
        gamma.1 = cylinderDiagonalDiffeomorph.toEquiv
    · obtain ⟨gammaD, hgammaD⟩ := hd
      have hd_mem : cylinderDiagonalDiffeomorph.toEquiv ∈ Gamma := by
        simpa [hgammaD] using gammaD.property
      have hnotA : ∀ gamma : Gamma,
          gamma.1 ≠ cylinderAntipodalDiffeomorph.toEquiv := by
        intro gamma hgamma
        exact ha ⟨gamma, hgamma⟩
      right; right
      apply le_antisymm
      · intro gamma hgamma
        change gamma ∈ Subgroup.zpowers cylinderDiagonalDiffeomorph.toEquiv
        rcases roundThreeCylinderSolitonAutomorphism_mem_cases
          Gamma hsoliton hfree ⟨gamma, hgamma⟩ with h1 | ha' | hd'
        · change gamma = 1 at h1
          rw [h1]
          exact Subgroup.one_mem _
        · exact (hnotA ⟨gamma, hgamma⟩ ha').elim
        · change gamma = cylinderDiagonalDiffeomorph.toEquiv at hd'
          rw [hd']
          exact Subgroup.mem_zpowers _
      · change Subgroup.zpowers cylinderDiagonalDiffeomorph.toEquiv ≤ Gamma
        exact Subgroup.zpowers_le.mpr hd_mem
    · left
      apply (Subgroup.eq_bot_iff_forall Gamma).mpr
      intro gamma hgamma
      rcases roundThreeCylinderSolitonAutomorphism_mem_cases
        Gamma hsoliton hfree ⟨gamma, hgamma⟩ with h1 | ha' | hd'
      · change gamma = 1 at h1
        exact h1
      · exact (ha ⟨⟨gamma, hgamma⟩, ha'⟩).elim
      · exact (hd ⟨⟨gamma, hgamma⟩, hd'⟩).elim

theorem roundThreeCylinderSolitonAutomorphism_subgroup_eq_trichotomy
    (Gamma : Subgroup (Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)))
    (hsoliton : ∀ gamma : Gamma,
      roundThreeCylinderSolitonAutomorphism gamma.1)
    (hfree : ∀ (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real),
      gamma.1 x = x → gamma = 1) :
    (Gamma = ⊥ ∧ Gamma ≠ cylinderAntipodalGroup ∧
      Gamma ≠ cylinderDiagonalGroup) ∨
    (Gamma = cylinderAntipodalGroup ∧ Gamma ≠ ⊥ ∧
      Gamma ≠ cylinderDiagonalGroup) ∨
    (Gamma = cylinderDiagonalGroup ∧ Gamma ≠ ⊥ ∧
      Gamma ≠ cylinderAntipodalGroup) := by
  rcases
      roundThreeCylinderSolitonAutomorphism_subgroup_eq_bot_or_antipodal_or_diagonal
        Gamma hsoliton hfree with hGamma | hGamma | hGamma
  · subst Gamma
    exact Or.inl ⟨rfl, cylinderAntipodalGroup_ne_bot.symm,
      cylinderDiagonalGroup_ne_bot.symm⟩
  · subst Gamma
    exact Or.inr (Or.inl ⟨rfl, cylinderAntipodalGroup_ne_bot,
      cylinderAntipodalGroup_ne_cylinderDiagonalGroup⟩)
  · subst Gamma
    exact Or.inr (Or.inr ⟨rfl, cylinderDiagonalGroup_ne_bot,
      cylinderAntipodalGroup_ne_cylinderDiagonalGroup.symm⟩)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderQuotients.lean ======
