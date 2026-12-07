-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/LeviCivita/Hessian/Basic.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Curvature/Identities.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Curvature/Sections.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Bochner.Scalar.Basic
import Submission.DG.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import Submission.DG.Geometry.Connection.LeviCivita.Characterization.Torsion
import Submission.DG.Geometry.Coordinates.NablaComponents.OneForm.Smoothness
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import Submission.DG.Geometry.Curvature.Components.RicciIdentity
import Submission.DG.Geometry.Curvature.Sections.Connection
import Submission.DG.Geometry.Curvature.Riemann.Bianchi
import Submission.DG.Geometry.Connection.LeviCivita.Smooth.Christoffel
import Submission.DG.Geometry.Coordinates.NablaComponents.Tensor0S
import Submission.DG.Geometry.Connection.TensorNabla.Connection.Smooth
import Submission.DG.Geometry.Connection.TensorNabla.Regularity.Derivation
import Submission.DG.Geometry.Connection.TensorNabla.Connection.OneJet
import Submission.DG.Geometry.Connection.MetricTrace.Connection
import Submission.DG.Geometry.Connection.MetricTrace.CovariantFourTensor
import Submission.DG.Geometry.Connection.MetricTrace.Higher
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Submission.DG.Geometry.Connection.MetricTrace.CovariantDerivative
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Operator.Laplacian.Rough

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Hessian/Basic.lean ======
section

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section


namespace DifferentialGeometry.Geometry.Connection

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]


omit [CompleteSpace E] in
private theorem nabla0SFun_one_eval_smooth_slots
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (α : OneFormSection (I := I) (M := M)) (x : M) :
    (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 cov X α x) (fun _ : Fin 1 => Y x) =
      mvfderiv (I := I) (fun p : M => α p (fun _ : Fin 1 => Y p)) x (X x) -
        α x (fun _ : Fin 1 => (cov (fun p : M => Y p) x) (X x)) := by
  classical
  let V : Fin 1 -> (p : M) -> TangentSpace I p := fun _ p => Y p
  let Ysec : Fin 1 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun _ => Y
  have hpair : MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M => α p (fun a : Fin 1 => V a p)) x := by
    have hEval := TensorMultilinear.contMDiff_tensor0SField_apply
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := 1)
      α Ysec
    exact (by
      simpa [V, Ysec] using hEval.contMDiffAt.mdifferentiableAt (by simp))
  have hV : ∀ a : Fin 1, MDiffAt (T% (V a)) x := by
    intro a
    exact Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hVmodel : ∀ a : Fin 1,
      DifferentiableWithinAt Real
        (TensorLieDeriv.tangentFieldModelInChart (𝕜 := Real) (I := I) x (V a))
        (Set.range I) (extChartAt I x x) := by
    intro a
    exact
      tangentFieldModelInChart_differentiableWithinAt_center_of_contMDiffAt
        (I := I) (V a) x Y.contMDiff.contMDiffAt
  have hcoord : ∀ a : Fin 1, ∀ i : Fin (Module.finrank Real E),
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          (Module.finBasis Real E).coord i
            (TensorLieDeriv.tangentFieldModelInChart (𝕜 := Real) (I := I) x (V a)
              (extChartAt I x p))) x := by
    intro a i
    exact
      tangentFieldModelInChart_coord_mdiffAt_center_of_contMDiffAt
        (I := I) (V a) x Y.contMDiff.contMDiffAt i
  have h := Tensor0SBundle.nabla0SFun_eval_coordFrame_moving
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (s := 1) cov X V α x hpair hV hVmodel hcoord
  have hupdate (w : TangentSpace I x) :
      Function.update (fun _ : Fin 1 => Y x) (0 : Fin 1) w =
        fun _ : Fin 1 => w := by
    funext q
    fin_cases q
    simp
  simpa [V, hupdate] using h


private theorem leviCivita_nablaDuSec_pointwise_symm_direct
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (u : M -> Real)
    (hu : ContMDiff I 𝓘(Real, Real) ∞ u)
    (duSec : OneFormSection (I := I) (M := M))
    (nablaDuSec : TwoTensorSection (I := I) (M := M))
    (hnabla : NablaOneFormRealizes (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) duSec nablaDuSec)
    (hdu : DuFieldRealizes (I := I) u duSec)
    (x : M) (U V : TangentSpace I x) :
    nablaDuSec x (vec2 (I := I) U V) =
      nablaDuSec x (vec2 (I := I) V U) := by
  classical
  let cov := leviCivitaConnectionOfMetric (I := I) g
  obtain ⟨X, hXx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x U
  obtain ⟨Y, hYx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x V
  have hXmd : MDiffAt (T% (fun p : M => X p)) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYmd : MDiffAt (T% (fun p : M => Y p)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hX2 :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2)
        (T% (fun p : M => X p)) x := by
    exact X.contMDiff.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hY2 :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2)
        (T% (fun p : M => Y p)) x := by
    exact Y.contMDiff.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hu2 : ContMDiffAt I 𝓘(Real, Real) (minSmoothness Real 2) u x := by
    exact hu.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  let covYX : TangentSpace I x := (cov (fun p : M => Y p) x) (X x)
  let covXY : TangentSpace I x := (cov (fun p : M => X p) x) (Y x)
  let bracket : TangentSpace I x :=
    VectorField.mlieBracket I (fun p : M => X p) (fun p : M => Y p) x
  have hleft :
      nablaDuSec x (vec2 (I := I) U V) =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          1 cov X duSec x (fun _ : Fin 1 => Y x) := by
    simpa [cov, hXx, hYx] using hnabla x X V
  have hright :
      nablaDuSec x (vec2 (I := I) V U) =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          1 cov Y duSec x (fun _ : Fin 1 => X x) := by
    simpa [cov, hXx, hYx] using hnabla x Y U
  have hleft_eval :
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov X duSec x (fun _ : Fin 1 => Y x) =
        mvfderiv (I := I) (fun p : M => duSec p (fun _ : Fin 1 => Y p)) x (X x) -
          duSec x (fun _ : Fin 1 => covYX) := by
    simpa [cov, covYX] using
      nabla0SFun_one_eval_smooth_slots (I := I) cov X Y duSec x
  have hright_eval :
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov Y duSec x (fun _ : Fin 1 => X x) =
        mvfderiv (I := I) (fun p : M => duSec p (fun _ : Fin 1 => X p)) x (Y x) -
          duSec x (fun _ : Fin 1 => covXY) := by
    simpa [cov, covXY] using
      nabla0SFun_one_eval_smooth_slots (I := I) cov Y X duSec x
  have hduY_fun :
      (fun p : M => duSec p (fun _ : Fin 1 => Y p)) =
        fun p : M => mvfderiv (I := I) u p (Y p) := by
    funext p
    rw [hdu p]
    simp [duField, differential1FormFun_apply_eq_mvfderiv]
  have hduX_fun :
      (fun p : M => duSec p (fun _ : Fin 1 => X p)) =
        fun p : M => mvfderiv (I := I) u p (X p) := by
    funext p
    rw [hdu p]
    simp [duField, differential1FormFun_apply_eq_mvfderiv]
  have hscalar :
      mvfderiv (I := I) (fun p : M => duSec p (fun _ : Fin 1 => Y p)) x (X x) -
          mvfderiv (I := I) (fun p : M => duSec p (fun _ : Fin 1 => X p)) x (Y x) =
        mvfderiv (I := I) u x bracket := by
    rw [hduY_fun, hduX_fun]
    exact (mvfderiv_apply_mlieBracket
      (I := I) (fun p : M => X p) (fun p : M => Y p) u x hX2 hY2 hu2).symm
  have htf := leviCivitaConnectionOfMetric_isTorsionFree (I := I) g
  have htorsion :
      covYX - covXY = bracket := by
    simpa [cov, covYX, covXY, bracket] using
      torsion_free_apply (I := I) htf (x := x)
        (X := fun p : M => X p) (Y := fun p : M => Y p) hXmd hYmd
  have hcorr :
      duSec x (fun _ : Fin 1 => covYX) -
          duSec x (fun _ : Fin 1 => covXY) =
        mvfderiv (I := I) u x bracket := by
    rw [hdu x]
    simp only [duField, differential1FormFun_apply_eq_mvfderiv]
    unfold mvfderiv
    rw [← map_sub, htorsion]
  rw [hleft, hright, hleft_eval, hright_eval]
  linarith

private theorem leviCivita_nablaDuSec_coordFrame_symm
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (u : M -> Real)
    (hu : ContMDiff I 𝓘(Real, Real) ∞ u)
    (duSec : OneFormSection (I := I) (M := M))
    (nablaDuSec : TwoTensorSection (I := I) (M := M))
    (hnabla : NablaOneFormRealizes (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) duSec nablaDuSec)
    (hdu : DuFieldRealizes (I := I) u duSec)
    (x : M) (i j : CoordinateIdx (𝕜 := Real) E) :
    nablaDuSec x (vec2
        (coordinateFrameAtToBasis (I := I) x i)
        (coordinateFrameAtToBasis (I := I) x j)) =
    nablaDuSec x (vec2
        (coordinateFrameAtToBasis (I := I) x j)
        (coordinateFrameAtToBasis (I := I) x i)) := by
  exact leviCivita_nablaDuSec_pointwise_symm_direct
    (I := I) g u hu duSec nablaDuSec hnabla hdu x
    (coordinateFrameAtToBasis (I := I) x i)
    (coordinateFrameAtToBasis (I := I) x j)

private theorem leviCivita_nablaDuSec_pointwise_symm
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (u : M -> Real)
    (hu : ContMDiff I 𝓘(Real, Real) ∞ u)
    (duSec : OneFormSection (I := I) (M := M))
    (nablaDuSec : TwoTensorSection (I := I) (M := M))
    (hnabla : NablaOneFormRealizes (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) duSec nablaDuSec)
    (hdu : DuFieldRealizes (I := I) u duSec)
    (x : M) :
    ∀ U V : TangentSpace I x,
      nablaDuSec x (vec2 U V) = nablaDuSec x (vec2 V U) := by
  intro U V
  have hsymm := DifferentialGeometry.Tensor.Coordinates.tensor0S_two_symm_of_coordFrame
    (I := I) (coordinateFrameAtToBasis (I := I) x) (nablaDuSec x) ?_
  · exact hsymm U V
  intro i j
  have h := leviCivita_nablaDuSec_coordFrame_symm
    (I := I) g u hu duSec nablaDuSec hnabla hdu x i j
  rw [coordinateFrameAt_toBasis_apply, coordinateFrameAt_toBasis_apply] at h
  change nablaDuSec x
      (fun q : Fin 2 => if q = 0 then coordinateFrameAt x i x else coordinateFrameAt x j x) =
    nablaDuSec x
      (fun q : Fin 2 => if q = 0 then coordinateFrameAt x j x else coordinateFrameAt x i x) at h
  rw [coordinateFrameAt_toBasis_apply, coordinateFrameAt_toBasis_apply]
  exact h

theorem hessSymm
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (u : M -> Real)
    (hu : ContMDiff I 𝓘(Real, Real) ∞ u)
    {x : M} (U V : TangentSpace I x) :
    let cov := leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Hess := hessianSec (I := I) cov hcov u hu
    Hess x (vec2 (I := I) U V) = Hess x (vec2 (I := I) V U) := by
  classical
  let cov := leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let du := duSec (I := I) u hu
  let Hess := hessianSec (I := I) cov hcov u hu
  have hnabla :
      NablaOneFormRealizes (I := I) cov du Hess := by
    simpa [cov, hcov, du, Hess] using
      hessianSec_nabla (I := I) cov hcov u hu
  have hdu : DuFieldRealizes (I := I) u du := by
    simpa [du] using duSec_realizes (I := I) u hu
  simpa [cov, hcov, du, Hess] using
    leviCivita_nablaDuSec_pointwise_symm
      (I := I) g u hu du Hess hnabla hdu x U V

theorem oneFormLastTwoSymmAt_of_leviCivita_du
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (u : M -> Real)
    (hu : ContMDiff I 𝓘(Real, Real) ∞ u)
    (duSec : OneFormSection (I := I) (M := M))
    (nablaDuSec : TwoTensorSection (I := I) (M := M))
    {x : M}
    (nabla2Du :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (hdu : DuFieldRealizes (I := I) u duSec)
    (hnabla2 : Nabla2OneFormRealizesAt (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) duSec nablaDuSec x nabla2Du) :
    OneFormLastTwoSymmAt (I := I) nabla2Du := by
  classical
  have hnabla := nabla2OneFormRealizesAt_first
    (I := I) (leviCivitaConnectionOfMetric (I := I) g)
    duSec nablaDuSec x nabla2Du hnabla2
  have hsymm : ∀ y : M, ∀ U V : TangentSpace I y,
      nablaDuSec y (vec2 (I := I) U V) =
        nablaDuSec y (vec2 (I := I) V U) :=
    fun y U V =>
      leviCivita_nablaDuSec_pointwise_symm
        (I := I) g u hu duSec nablaDuSec hnabla hdu y U V
  intro X Y Z
  let cov := leviCivitaConnectionOfMetric (I := I) g
  obtain ⟨S, hSx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  have hleft := nabla2OneFormRealizesAt_apply
    (I := I) cov duSec nablaDuSec x nabla2Du hnabla2 S Y Z
  have hright := nabla2OneFormRealizesAt_apply
    (I := I) cov duSec nablaDuSec x nabla2Du hnabla2 S Z Y
  have hs :=
    DifferentialGeometry.Tensor.Coordinates.nabla0SFun_two_symm_of_symm
      (I := I) cov S nablaDuSec x hsymm Y Z
  rw [← hSx]
  rw [hleft, hright]
  change (nabla0SFun (I := I) 2 cov S nablaDuSec x)
      (fun q : Fin 2 => if q = 0 then Y else Z) =
    (nabla0SFun (I := I) 2 cov S nablaDuSec x)
      (fun q : Fin 2 => if q = 0 then Z else Y)
  exact hs

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Hessian/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Curvature/Identities.lean ======
section


open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem directionalDeriv_congr_nhds
    {X : (p : M) -> TangentSpace I p} {f h : M -> Real} {x : M}
    (hfh : f =ᶠ[𝓝 x] h) :
    directionalDerivAlong (I := I) X f x = directionalDerivAlong (I := I) X h x := by
  have hx : f x = h x := hfh.self_of_nhds
  unfold directionalDerivAlong mvfderiv
  rw [hfh.mfderiv_eq]
  rw [hx]
  rfl

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem directionalDeriv_add_fun
    (X : (p : M) -> TangentSpace I p) {f h : M -> Real} (x : M)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hh : MDifferentiableAt I 𝓘(Real, Real) h x) :
    directionalDerivAlong (I := I) X (fun y : M => f y + h y) x =
        directionalDerivAlong (I := I) X f x +
        directionalDerivAlong (I := I) X h x := by
  unfold directionalDerivAlong
  change (mvfderiv (I := I) (f + h) x) (X x) =
    (mvfderiv (I := I) f x) (X x) + (mvfderiv (I := I) h x) (X x)
  rw [mvfderiv_add hf hh]
  rw [add_apply]

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem directionalDeriv_sub_fun
    (X : (p : M) -> TangentSpace I p) {f h : M -> Real} (x : M)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hh : MDifferentiableAt I 𝓘(Real, Real) h x) :
    directionalDerivAlong (I := I) X (fun y : M => f y - h y) x =
        directionalDerivAlong (I := I) X f x -
        directionalDerivAlong (I := I) X h x := by
  unfold directionalDerivAlong
  change (mvfderiv (I := I) (f - h) x) (X x) =
    (mvfderiv (I := I) f x) (X x) - (mvfderiv (I := I) h x) (X x)
  have hsub :
      mvfderiv (I := I) (f - h) x =
        mvfderiv (I := I) f x - mvfderiv (I := I) h x := by
    unfold mvfderiv
    ext v
    simp [mfderiv_sub hf hh, NormedSpace.fromTangentSpace]
    rfl
  rw [hsub]
  rw [sub_apply]

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem oneForm_eval_const_add {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (A B : TangentSpace I x) :
    alpha (fun _ : Fin 1 => A + B) =
      alpha (fun _ : Fin 1 => A) + alpha (fun _ : Fin 1 => B) := by
  rw [← cotangentToDual_apply (I := I) alpha (A + B)]
  rw [← cotangentToDual_apply (I := I) alpha A]
  rw [← cotangentToDual_apply (I := I) alpha B]
  exact map_add (cotangentToDual (I := I) alpha) A B

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem oneForm_eval_const_sub {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (A B : TangentSpace I x) :
    alpha (fun _ : Fin 1 => A - B) =
      alpha (fun _ : Fin 1 => A) - alpha (fun _ : Fin 1 => B) := by
  rw [← cotangentToDual_apply (I := I) alpha (A - B)]
  rw [← cotangentToDual_apply (I := I) alpha A]
  rw [← cotangentToDual_apply (I := I) alpha B]
  exact map_sub (cotangentToDual (I := I) alpha) A B

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem oneForm_eval_const_neg {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (A : TangentSpace I x) :
    alpha (fun _ : Fin 1 => -A) = -alpha (fun _ : Fin 1 => A) := by
  rw [← cotangentToDual_apply (I := I) alpha (-A)]
  rw [← cotangentToDual_apply (I := I) alpha A]
  exact map_neg (cotangentToDual (I := I) alpha) A

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem oneForm_eval_const_smul {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (c : Real) (A : TangentSpace I x) :
    alpha (fun _ : Fin 1 => c • A) = c * alpha (fun _ : Fin 1 => A) := by
  rw [← cotangentToDual_apply (I := I) alpha (c • A)]
  rw [← cotangentToDual_apply (I := I) alpha A]
  simp [smul_eq_mul]

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem oneForm_eval_const_sub_add_sub {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (A B C D : TangentSpace I x) :
    alpha (fun _ : Fin 1 => A - B + C - D) =
      alpha (fun _ : Fin 1 => A) - alpha (fun _ : Fin 1 => B) +
        alpha (fun _ : Fin 1 => C) - alpha (fun _ : Fin 1 => D) := by
  rw [oneForm_eval_const_sub (I := I) alpha (A - B + C) D]
  rw [oneForm_eval_const_add (I := I) alpha (A - B) C]
  rw [oneForm_eval_const_sub (I := I) alpha A B]

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_metric_inner
    (g : SmoothRiemannianMetric I M)
    {X Y : (p : M) -> TangentSpace I p} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y : M => g.inner y (X y) (Y y)) x := by
  have hg :
      MDifferentiableAt I
        (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real))
        (fun y : M =>
          TotalSpace.mk' (E →L[Real] E →L[Real] Real)
            (E := fun y : M =>
              TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real)
            y (g.inner y)) x :=
    g.contMDiff.mdifferentiableAt (by simp)
  have htotal :
      MDifferentiableAt I (I.prod 𝓘(Real, Real))
        (fun y : M =>
          TotalSpace.mk' Real (E := Bundle.Trivial M Real) y
            (g.inner y (X y) (Y y))) x := by
    exact MDifferentiableAt.clm_bundle_apply₂
      (F₁ := E) (F₂ := E) hg hX hY
  rw [mdifferentiableAt_totalSpace] at htotal
  exact htotal.2

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_metric_inner
    (g : SmoothRiemannianMetric I M)
    {X Y : (p : M) -> TangentSpace I p} {x : M} {n : WithTop ℕ∞}
    (hX : ContMDiffAt I (I.prod 𝓘(Real, E)) n (T% X) x)
    (hY : ContMDiffAt I (I.prod 𝓘(Real, E)) n (T% Y) x)
    (hn : n ≤ ∞) :
    ContMDiffAt I 𝓘(Real, Real) n
      (fun y : M => g.inner y (X y) (Y y)) x := by
  have hg :
      ContMDiffAt I
        (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) n
        (fun y : M =>
          TotalSpace.mk' (E →L[Real] E →L[Real] Real)
            (E := fun y : M =>
              TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real)
            y (g.inner y)) x :=
    (g.contMDiff.contMDiffAt).of_le hn
  have htotal :
      ContMDiffAt I (I.prod 𝓘(Real, Real)) n
        (fun y : M =>
          TotalSpace.mk' Real (E := Bundle.Trivial M Real) y
            (g.inner y (X y) (Y y))) x := by
    exact ContMDiffAt.clm_bundle_apply₂
      (F₁ := E) (F₂ := E) hg hX hY
  rw [contMDiffAt_totalSpace] at htotal
  exact htotal.2

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem nabla0S_two_apply
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (A : TwoTensorSection (I := I) (M := M)) (x : M) :
    (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov X A x) (vec2 (Y x) (Z x)) =
      mvfderiv (I := I)
          (fun p : M => A p (vec2 (Y p) (Z p))) x (X x) -
        (A x) (vec2 ((cov (fun p : M => Y p) x) (X x)) (Z x)) -
        (A x) (vec2 (Y x) ((cov (fun p : M => Z p) x) (X x))) := by
  classical
  let Vsec : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    fun a => if a = 0 then Y else Z
  let V : Fin 2 -> (p : M) -> TangentSpace I p := fun a p => Vsec a p
  have hslots : (fun a : Fin 2 => V a x) = vec2 (Y x) (Z x) := by
    funext a
    fin_cases a <;> simp [V, Vsec, vec2, DifferentialGeometry.Geometry.Curvature.vec2]
  have hpair : MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M => A p (fun a : Fin 2 => V a p)) x := by
    have hEval := TensorMultilinear.contMDiff_tensor0SField_apply
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := 2)
      A Vsec
    exact (by
      simpa [V] using hEval.contMDiffAt.mdifferentiableAt (by simp))
  have hV : ∀ a : Fin 2, MDiffAt (T% (V a)) x := by
    intro a
    exact (Vsec a).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hVmodel : ∀ a : Fin 2,
      DifferentiableWithinAt Real
        (TensorLieDeriv.tangentFieldModelInChart (𝕜 := Real) (I := I) x (V a))
        (Set.range I) (extChartAt I x x) := by
    intro a
    exact
      tangentFieldModelInChart_differentiableWithinAt_center_of_contMDiffAt
        (I := I) (V a) x (Vsec a).contMDiff.contMDiffAt
  have hcoord : ∀ a : Fin 2, ∀ i : Fin (Module.finrank Real E),
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          (Module.finBasis Real E).coord i
            (TensorLieDeriv.tangentFieldModelInChart (𝕜 := Real) (I := I) x (V a)
              (extChartAt I x p))) x := by
    intro a i
    exact
      tangentFieldModelInChart_coord_mdiffAt_center_of_contMDiffAt
        (I := I) (V a) x (Vsec a).contMDiff.contMDiffAt i
  have h := Tensor0SBundle.nabla0SFun_eval_coordFrame_moving
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (s := 2) cov X V A x hpair hV hVmodel hcoord
  have hsum :
      (∑ a : Fin 2,
          A x
            (Function.update (fun b : Fin 2 => V b x) a
              ((cov (V a) x) (X x)))) =
        A x (vec2 ((cov (fun p : M => Y p) x) (X x)) (Z x)) +
          A x (vec2 (Y x) ((cov (fun p : M => Z p) x) (X x))) := by
    have h0 :
        Function.update (fun b : Fin 2 => V b x) 0
            ((cov (V 0) x) (X x)) =
          vec2 ((cov (fun p : M => Y p) x) (X x)) (Z x) := by
      funext q
      fin_cases q <;> simp [V, Vsec, vec2, DifferentialGeometry.Geometry.Curvature.vec2]
    have h1 :
        Function.update (fun b : Fin 2 => V b x) 1
            ((cov (V 1) x) (X x)) =
          vec2 (Y x) ((cov (fun p : M => Z p) x) (X x)) := by
      funext q
      fin_cases q <;> simp [V, Vsec, vec2, DifferentialGeometry.Geometry.Curvature.vec2]
    rw [Fin.sum_univ_two]
    rw [h0, h1]
  have hscalar :
      (fun p : M => A p (fun a : Fin 2 => V a p)) =
        fun p : M => A p (vec2 (Y p) (Z p)) := by
    funext p
    congr 1
    funext a
    fin_cases a <;> simp [V, Vsec, vec2, DifferentialGeometry.Geometry.Curvature.vec2]
  calc
    (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov X A x) (vec2 (Y x) (Z x))
        = (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X A x) (fun a : Fin 2 => V a x) := by rw [hslots]
    _ = mvfderiv (I := I) (fun p : M => A p (fun a : Fin 2 => V a p))
          x (X x) -
        ∑ a : Fin 2,
          A x
            (Function.update (fun b : Fin 2 => V b x) a
              ((cov (V a) x) (X x))) := h
    _ = mvfderiv (I := I)
          (fun p : M => A p (vec2 (Y p) (Z p))) x (X x) -
        (A x) (vec2 ((cov (fun p : M => Y p) x) (X x)) (Z x)) -
        (A x) (vec2 (Y x) ((cov (fun p : M => Z p) x) (X x))) := by
      rw [hscalar, hsum]
      ring

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
private theorem cov_smoothSections_apply_contMDiffAt_one
    [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
      (fun p : M =>
        (⟨p, (cov (fun q : M => Y q) p) (X p)⟩ :
          TotalSpace E (TangentSpace I : M -> Type _))) x := by
  let _ : IsManifold I ((1 : WithTop ℕ∞) + 1) M := by
    have h : ((1 : WithTop ℕ∞) + 1) = (2 : WithTop ℕ∞) := by
      norm_num
    exact h.symm ▸ (inferInstance : IsManifold I 2 M)
  have hY :
      ContMDiffOn I (I.prod 𝓘(Real, E)) ((1 : WithTop ℕ∞) + 1)
        (fun p : M =>
          (⟨p, Y p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) Set.univ :=
    (Y.contMDiff.of_le
      (by
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.2 le_top)).contMDiffOn
  have hcovY :
      ContMDiffOn I (I.prod 𝓘(Real, E →L[Real] E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, cov (fun q : M => Y q) p⟩ :
            TotalSpace (E →L[Real] E)
              (fun p : M =>
                TangentSpace I p →L[Real] TangentSpace I p))) Set.univ :=
    (hcov isOpen_univ).contMDiff hY
  have hX :
      ContMDiffOn I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, X p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) Set.univ :=
    (X.contMDiff.of_le
      (by
        change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.2 le_top)).contMDiffOn
  exact (hcovY.clm_bundle_apply hX).contMDiffAt (by simp)

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem coordinateFrame_coeff_mdiffAt_of_contMDiffAt_one
    (Z : (x : M) -> TangentSpace I x) {x₀ : M}
    (hZ : ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
      (fun y : M => (⟨y, Z y⟩ :
        TotalSpace E (TangentSpace I : M -> Type _))) x₀)
    (j : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff j y (Z y)) x₀ := by
  let e := coordinateTrivializationAt (I := I) x₀
  have hx : x₀ ∈ e.baseSet := by
    simp [e, coordinateTrivializationAt]
  have hcoeff :
      ContMDiffAt I 𝓘(Real, Real) (1 : WithTop ℕ∞)
        (fun y : M =>
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff j y (Z y)) x₀ := by
    have hraw :=
      contMDiffAt_localFrameCoeff
        (I := I) (V := TangentSpace I) (e := e)
        (b := Module.finBasis Real E) (s := Z)
        (k := (1 : WithTop ℕ∞)) hx hZ j
    convert hraw using 1
    rfl
  exact hcoeff.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem oneForm_eval_moving_C1_slot_mdiffAt
    (alpha : OneFormSection (I := I) (M := M))
    (Z : (x : M) -> TangentSpace I x) {x₀ : M}
    (hZ : ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
      (fun y : M =>
        (⟨y, Z y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => alpha y (fun _ : Fin 1 => Z y)) x₀ := by
  classical
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  let zfun : CoordinateIdx (𝕜 := Real) E -> M -> Real :=
    fun j y => hframe.coeff j y (Z y)
  let afun : CoordinateIdx (𝕜 := Real) E -> M -> Real :=
    fun j y => alpha y (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ j y)
  have hsum :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M =>
          ∑ j : CoordinateIdx (𝕜 := Real) E, zfun j y * afun j y) x₀ := by
    have hraw :=
      (MDifferentiableAt.sum (t := Finset.univ)
        (f := fun j : CoordinateIdx (𝕜 := Real) E =>
          fun y : M => zfun j y * afun j y)
        (fun j _ =>
          (coordinateFrame_coeff_mdiffAt_of_contMDiffAt_one (I := I) Z hZ j).mul
            ((DifferentialGeometry.Tensor.Coordinates.oneForm_eval_coordinateFrame_contMDiffAt
              (I := I) alpha x₀ j).mdifferentiableAt (by simp))))
    have hfun :
        (fun y : M =>
          ∑ j : CoordinateIdx (𝕜 := Real) E, zfun j y * afun j y) =
        Finset.univ.sum (fun j : CoordinateIdx (𝕜 := Real) E =>
          fun y : M => zfun j y * afun j y) := by
      funext y
      simp
    rw [hfun]
    exact hraw
  refine hsum.congr_of_eventuallyEq ?_
  simpa [zfun, afun, hframe] using
    (DifferentialGeometry.Tensor.Coordinates.oneForm_pair_coordFrame_eventually
      (I := I) Z alpha x₀)

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem nablaOneFormRealizes_eval_moving_C1_slot
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (alpha : OneFormSection (I := I) (M := M))
    (nablaAlpha : TwoTensorSection (I := I) (M := M))
    (hnabla : NablaOneFormRealizes (I := I) cov alpha nablaAlpha)
    (Z : (x : M) -> TangentSpace I x)
    (x : M)
    (hZ : ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
      (fun y : M =>
        (⟨y, Z y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x) :
    nablaAlpha x (vec2 (X x) (Z x)) =
      mvfderiv (I := I) (fun y : M => alpha y (fun _ : Fin 1 => Z y)) x (X x) -
        alpha x (fun _ : Fin 1 => (cov Z x) (X x)) := by
  have hraw := nabla0SFun_one_eval_coordFrame_moving
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    cov X Z alpha x
    (modelDeriv_eq_coordDeriv0SAt (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) X x alpha)
    (fun j => coordinateFrame_coeff_mdiffAt_of_contMDiffAt_one
      (I := I) Z hZ j)
    (fun j => (DifferentialGeometry.Tensor.Coordinates.oneForm_eval_coordinateFrame_contMDiffAt
      (I := I) alpha x j).mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0))
  have hreal := hnabla x X (Z x)
  calc
    nablaAlpha x (vec2 (X x) (Z x))
        = (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            1 cov X alpha x) (fun _ : Fin 1 => Z x) := hreal
    _ = mvfderiv (I := I) (fun y : M => alpha y (fun _ : Fin 1 => Z y)) x (X x) -
        alpha x (fun _ : Fin 1 => (cov Z x) (X x)) := hraw

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_tangentConstAt_of_mem
    (x₀ : M) (v : TangentSpace I x₀) {p : M}
    (hp : p ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    MDiffAt
      (T% (tangentConstAt (I := I) x₀ v :
        (p : M) -> TangentSpace I p)) p := by
  unfold tangentConstAt
  exact TensorLieDeriv.mdifferentiableAt_tangentConstInChart_of_mem
    (𝕜 := Real) (I := I) (x₀ := x₀) (p := p)
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v) hp

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
private theorem contMDiffAt_tangentConstAt_self_minTwo
    (x₀ : M) (v : TangentSpace I x₀) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2)
      (T% (tangentConstAt (I := I) x₀ v :
        (p : M) -> TangentSpace I p)) x₀ := by
  let _ : IsManifold I (minSmoothness Real 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : IsManifold I 2 M)
  let _ : IsManifold I ((minSmoothness Real 2 : WithTop ℕ∞) + 1) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    have h : ((2 : WithTop ℕ∞) + 1) = (3 : WithTop ℕ∞) := by
      norm_num
    exact h.symm ▸ (inferInstance : IsManifold I 3 M)
  have h_on :
      ContMDiffOn I (I.prod 𝓘(Real, E)) (minSmoothness Real 2)
        (T% (tangentConstAt (I := I) x₀ v :
          (p : M) -> TangentSpace I p))
        (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa [tangentConstAt] using
      (TensorLieDeriv.tangentConstInChart_contMDiffOn_baseSet
        (𝕜 := Real) (I := I) (M := M)
        (n := minSmoothness Real 2) x₀
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v))
  exact (h_on x₀ (mem_baseSet_trivializationAt E (TangentSpace I) x₀)).contMDiffAt
    ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x₀))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem cov_tangentConstAt_apply_contMDiffOn_baseSet
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (x₀ : M) (v w : TangentSpace I x₀) :
    ContMDiffOn I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
      (T% (fun p : M =>
        (cov (tangentConstAt (I := I) x₀ w) p)
          ((tangentConstAt (I := I) x₀ v) p)))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  let e := trivializationAt E (TangentSpace I) x₀
  let _ : IsManifold I ((1 : WithTop ℕ∞) + 1) M := by
    have h : ((1 : WithTop ℕ∞) + 1) = (2 : WithTop ℕ∞) := by
      norm_num
    exact h.symm ▸ (inferInstance : IsManifold I 2 M)
  let _ : IsManifold I (((1 : WithTop ℕ∞) + 1) + 1) M := by
    have h : (((1 : WithTop ℕ∞) + 1) + 1) = (3 : WithTop ℕ∞) := by
      norm_num
    exact h.symm ▸ (inferInstance : IsManifold I 3 M)
  have hw :
      ContMDiffOn I (I.prod 𝓘(Real, E)) ((1 : WithTop ℕ∞) + 1)
        (T% (tangentConstAt (I := I) x₀ w :
          (p : M) -> TangentSpace I p)) e.baseSet := by
    simpa [e, tangentConstAt] using
      (TensorLieDeriv.tangentConstInChart_contMDiffOn_baseSet
        (𝕜 := Real) (I := I) (M := M)
        (n := (1 : WithTop ℕ∞) + 1) x₀
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ w))
  have hcovw :
      ContMDiffOn I (I.prod 𝓘(Real, E →L[Real] E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, cov (tangentConstAt (I := I) x₀ w) p⟩ :
            TotalSpace (E →L[Real] E)
              (fun p : M =>
                TangentSpace I p →L[Real] TangentSpace I p)))
        e.baseSet := by
    exact (hcov e.open_baseSet).contMDiff hw
  have hv :
      ContMDiffOn I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (T% (tangentConstAt (I := I) x₀ v :
          (p : M) -> TangentSpace I p)) e.baseSet := by
    simpa [e, tangentConstAt] using
      (TensorLieDeriv.tangentConstInChart_contMDiffOn_baseSet
        (𝕜 := Real) (I := I) (M := M)
        (n := (1 : WithTop ℕ∞)) x₀
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v))
  simpa [e] using hcovw.clm_bundle_apply hv

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem cov_tangentConstAt_apply_mdiffAt_of_mem
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (x₀ : M) (v w : TangentSpace I x₀) {p : M}
    (hp : p ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    MDiffAt
      (T% (fun q : M =>
        (cov (tangentConstAt (I := I) x₀ w) q)
          ((tangentConstAt (I := I) x₀ v) q))) p := by
  let e := trivializationAt E (TangentSpace I) x₀
  have h_on :=
    cov_tangentConstAt_apply_contMDiffOn_baseSet (I := I) cov hcov x₀ v w
  exact ((h_on p (by simpa [e] using hp)).contMDiffAt
    (e.open_baseSet.mem_nhds hp)).mdifferentiableAt
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem cov_smooth_apply_mdiffAt_one
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    MDiffAt (T% (fun p : M => (cov (fun q : M => Y q) p) (X p))) x := by
  exact (CovariantDerivative.smoothSections_cov_contMDiffAt_one
    (𝕜 := Real) (I := I) cov hcov X Y x).mdifferentiableAt
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)

omit [IsManifold I 2 M] [IsManifold I 3 M] in
omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem exists_contMDiffSection_eventuallyEq_tangentConstAt
    (x : M) (v : TangentSpace I x) :
    ∃ V : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _),
      (fun p : M => V p) =ᶠ[𝓝 x] tangentConstAt (I := I) x v ∧ V x = v := by
  classical
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis Real E
  let vModel : E := e.continuousLinearMapAt Real x v
  have he : x ∈ e.baseSet := by
    simp [e]
  have hframe := e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) b
  obtain ⟨s', hs'⟩ := hframe.exists_contMDiffSection_eqOn_nhd e.open_baseSet he
  let V : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    ∑ i, (b.repr vModel i) • s' i
  have hV : (fun p : M => V p) =ᶠ[𝓝 x] tangentConstAt (I := I) x v := by
    filter_upwards [hs', e.open_baseSet.mem_nhds he] with p hs'p hp
    have hbasis :
        (∑ i, (b.repr vModel i) • e.localFrame b i p) =
          tangentConstAt (I := I) x v p := by
      have hframe_apply (i) :
          e.localFrame b i p = e.symmL Real p (b i) := by
        rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
          (e := e) (b := b) (i := i) hp]
        exact (Bundle.Trivialization.symmL_apply e hp (b i)).symm
      calc
        (∑ i, (b.repr vModel i) • e.localFrame b i p)
            = ∑ i, (b.repr vModel i) • e.symmL Real p (b i) := by
              exact Finset.sum_congr rfl (fun i _ => by rw [hframe_apply i])
        _ = e.symmL Real p (∑ i, (b.repr vModel i) • b i) := by
              rw [map_sum]
              simp
        _ = tangentConstAt (I := I) x v p := by
              rw [show (∑ i, (b.repr vModel i) • b i) = vModel from b.sum_repr vModel]
              rfl
    calc
      V p = ∑ i, (b.repr vModel i) • s' i p := by
        simp [V, ContMDiffSection.finset_sum_apply]
      _ = ∑ i, (b.repr vModel i) • e.localFrame b i p := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hs'p i]
      _ = tangentConstAt (I := I) x v p := hbasis
  refine ⟨V, hV, ?_⟩
  exact hV.self_of_nhds.trans (tangentConstAt_self (I := I) x v)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem connectionRiemannCurvatureField_eq_smooth_of_eventuallyEq_tangentConst
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    {x : M} (X Y Z : TangentSpace I x)
    (Xs Ys Zs :
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (hX : (fun p : M => Xs p) =ᶠ[𝓝 x] tangentConstAt (I := I) x X)
    (hY : (fun p : M => Ys p) =ᶠ[𝓝 x] tangentConstAt (I := I) x Y)
    (hZ : (fun p : M => Zs p) =ᶠ[𝓝 x] tangentConstAt (I := I) x Z) :
    connectionRiemannCurvatureField (I := I) cov
        (tangentConstAt (I := I) x X) (tangentConstAt (I := I) x Y)
        (tangentConstAt (I := I) x Z) x =
      connectionRiemannCurvatureField (I := I) cov
        (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p) x := by
  classical
  let Xc : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x X
  let Yc : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x Y
  let Zc : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x Z
  have hX' : Xc =ᶠ[𝓝 x] fun p : M => Xs p := by
    simpa [Xc] using hX.symm
  have hY' : Yc =ᶠ[𝓝 x] fun p : M => Ys p := by
    simpa [Yc] using hY.symm
  have hZ' : Zc =ᶠ[𝓝 x] fun p : M => Zs p := by
    simpa [Zc] using hZ.symm
  have hXx : Xc x = Xs x := hX'.self_of_nhds
  have hYx : Yc x = Ys x := hY'.self_of_nhds
  have hbr :
      VectorField.mlieBracket I Xc Yc x =
        VectorField.mlieBracket I (fun p : M => Xs p) (fun p : M => Ys p) x := by
    exact hX'.mlieBracket_vectorField_eq (I := I) hY'
  have hZ_at :
      cov Zc x = cov (fun p : M => Zs p) x := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by simpa [Zc] using mdifferentiableAt_tangentConstAt_self (I := I) x Z)
      (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (by simp) hZ'
  let e := trivializationAt E (TangentSpace I) x
  have he : x ∈ e.baseSet := by
    simp [e]
  have hinnerY :
      (fun p : M => (cov Zc p) (Yc p)) =ᶠ[𝓝 x]
        (fun p : M => (cov (fun q : M => Zs q) p) (Ys p)) := by
    rcases mem_nhds_iff.mp (hZ' : {p : M | Zc p = Zs p} ∈ 𝓝 x) with
      ⟨U, hUsub, hUopen, hxU⟩
    filter_upwards [hUopen.mem_nhds hxU, hY', e.open_baseSet.mem_nhds he] with
      p hpU hYp hpE
    have hZp : Zc =ᶠ[𝓝 p] fun q : M => Zs q :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hpU) fun q hq => hUsub hq
    have hZc_md : MDiffAt (T% Zc) p := by
      exact mdifferentiableAt_tangentConstAt_of_mem (I := I) x Z (by simpa [e] using hpE)
    have hcovp :
        cov Zc p = cov (fun q : M => Zs q) p := by
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hZc_md (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (by simp) hZp
    rw [hcovp, hYp]
  have hinnerX :
      (fun p : M => (cov Zc p) (Xc p)) =ᶠ[𝓝 x]
        (fun p : M => (cov (fun q : M => Zs q) p) (Xs p)) := by
    rcases mem_nhds_iff.mp (hZ' : {p : M | Zc p = Zs p} ∈ 𝓝 x) with
      ⟨U, hUsub, hUopen, hxU⟩
    filter_upwards [hUopen.mem_nhds hxU, hX', e.open_baseSet.mem_nhds he] with
      p hpU hXp hpE
    have hZp : Zc =ᶠ[𝓝 p] fun q : M => Zs q :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hpU) fun q hq => hUsub hq
    have hZc_md : MDiffAt (T% Zc) p := by
      exact mdifferentiableAt_tangentConstAt_of_mem (I := I) x Z (by simpa [e] using hpE)
    have hcovp :
        cov Zc p = cov (fun q : M => Zs q) p := by
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hZc_md (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (by simp) hZp
    rw [hcovp, hXp]
  have hcovZY :
      cov (fun p : M => (cov Zc p) (Yc p)) x =
        cov (fun p : M => (cov (fun q : M => Zs q) p) (Ys p)) x := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by
        simpa [Zc, Yc] using
          cov_tangentConstAt_apply_mdiffAt_of_mem (I := I) cov hcov x Y Z he)
      (cov_smooth_apply_mdiffAt_one (I := I) cov hcov Ys Zs x)
      (by simp) hinnerY
  have hcovZX :
      cov (fun p : M => (cov Zc p) (Xc p)) x =
        cov (fun p : M => (cov (fun q : M => Zs q) p) (Xs p)) x := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by
        simpa [Zc, Xc] using
          cov_tangentConstAt_apply_mdiffAt_of_mem (I := I) cov hcov x X Z he)
      (cov_smooth_apply_mdiffAt_one (I := I) cov hcov Xs Zs x)
      (by simp) hinnerX
  have hXval : tangentConstAt (I := I) x X x = Xs x := by
    simpa [Xc] using hXx
  have hYval : tangentConstAt (I := I) x Y x = Ys x := by
    simpa [Yc] using hYx
  simp only [connectionRiemannCurvatureField,
    DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField]
  rw [hcovZY, hcovZX, hZ_at, hbr]
  rw [hXval, hYval]

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem rm04_tconst_eval
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g cov Rm04)
    {x : M} (X Y Z W : TangentSpace I x) :
    Rm04 x (vec4 X Y Z W) =
      g.inner x W
        ((connectionRiemannCurvatureField (I := I) cov
          (tangentConstAt (I := I) x X)
          (tangentConstAt (I := I) x Y)
          (tangentConstAt (I := I) x Z)) x) := by
  obtain ⟨Wsec, hWnear, hWx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x W
  obtain ⟨Xsec, hXnear, hXx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x X
  obtain ⟨Ysec, hYnear, hYx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x Y
  obtain ⟨Zsec, hZnear, hZx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x Z
  have hcurv :
      connectionRiemannCurvatureField (I := I) cov
          (tangentConstAt (I := I) x X)
          (tangentConstAt (I := I) x Y)
          (tangentConstAt (I := I) x Z) x =
        connectionRiemannCurvatureField (I := I) cov
          (fun p : M => Xsec p) (fun p : M => Ysec p) (fun p : M => Zsec p) x :=
    connectionRiemannCurvatureField_eq_smooth_of_eventuallyEq_tangentConst
      (I := I) cov hcov X Y Z Xsec Ysec Zsec hXnear hYnear hZnear
  have hRm := hRm04 Xsec Ysec Zsec Wsec x
  calc
    Rm04 x (vec4 X Y Z W)
        = Rm04 x (vec4 (Xsec x) (Ysec x) (Zsec x) (Wsec x)) := by
          simp [hWx, hXx, hYx, hZx]
    _ = g.inner x (Wsec x)
        ((connectionRiemannCurvatureField (I := I) cov
          (fun p : M => Xsec p) (fun p : M => Ysec p) (fun p : M => Zsec p)) x) := hRm
    _ = g.inner x W
        ((connectionRiemannCurvatureField (I := I) cov
          (tangentConstAt (I := I) x X)
          (tangentConstAt (I := I) x Y)
          (tangentConstAt (I := I) x Z)) x) := by
          rw [hWx, ← hcurv]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem directionalDeriv_directionalDeriv_sub_commutator
    (X Y : (p : M) -> TangentSpace I p) (f : M -> Real) (x : M)
    (hX : ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2) (T% X) x)
    (hY : ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2) (T% Y) x)
    (hf : ContMDiffAt I 𝓘(Real, Real) (minSmoothness Real 2) f x) :
    directionalDerivAlong (I := I) X (fun y : M => directionalDerivAlong (I := I) Y f y) x -
        directionalDerivAlong (I := I) Y (fun y : M => directionalDerivAlong (I := I) X f y) x -
          directionalDerivAlong (I := I) (VectorField.mlieBracket I X Y) f x = 0 := by
  have h := vderiv_mlieBracket (I := I) X Y f x hX hY hf
  unfold directionalDerivAlong
  unfold vderiv at h
  rw [h]
  ring

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] in
private theorem connectionRiemannCurvatureField_metric_skew_at_of_metricCompatible
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (hmc : IsMetricCompatible (I := I) cov g)
    {x : M} (W X Y Z : TangentSpace I x) :
    g.inner x W
        ((connectionRiemannCurvatureField (I := I) cov
          (tangentConstAt (I := I) x X)
          (tangentConstAt (I := I) x Y)
          (tangentConstAt (I := I) x Z)) x) =
      -g.inner x Z
        ((connectionRiemannCurvatureField (I := I) cov
          (tangentConstAt (I := I) x X)
          (tangentConstAt (I := I) x Y)
          (tangentConstAt (I := I) x W)) x) := by
  let Xc : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x X
  let Yc : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x Y
  let Zc : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x Z
  let Wc : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x W
  let YZc : (p : M) -> TangentSpace I p := fun p => (cov Zc p) (Yc p)
  let YWc : (p : M) -> TangentSpace I p := fun p => (cov Wc p) (Yc p)
  let XZc : (p : M) -> TangentSpace I p := fun p => (cov Zc p) (Xc p)
  let XWc : (p : M) -> TangentSpace I p := fun p => (cov Wc p) (Xc p)
  let Bc : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Xc Yc
  let f : M -> Real := fun p => g.inner p (Zc p) (Wc p)
  have hX : MDiffAt (T% Xc) x := by
    simpa [Xc] using mdifferentiableAt_tangentConstAt_self (I := I) x X
  have hY : MDiffAt (T% Yc) x := by
    simpa [Yc] using mdifferentiableAt_tangentConstAt_self (I := I) x Y
  have hZ : MDiffAt (T% Zc) x := by
    simpa [Zc] using mdifferentiableAt_tangentConstAt_self (I := I) x Z
  have hW : MDiffAt (T% Wc) x := by
    simpa [Wc] using mdifferentiableAt_tangentConstAt_self (I := I) x W
  have hX2 : ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2) (T% Xc) x := by
    simpa [Xc] using contMDiffAt_tangentConstAt_self_minTwo (I := I) x X
  have hY2 : ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2) (T% Yc) x := by
    simpa [Yc] using contMDiffAt_tangentConstAt_self_minTwo (I := I) x Y
  have hZ2 : ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2) (T% Zc) x := by
    simpa [Zc] using contMDiffAt_tangentConstAt_self_minTwo (I := I) x Z
  have hW2 : ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2) (T% Wc) x := by
    simpa [Wc] using contMDiffAt_tangentConstAt_self_minTwo (I := I) x W
  have hf2 : ContMDiffAt I 𝓘(Real, Real) (minSmoothness Real 2) f x := by
    simpa [f] using contMDiffAt_metric_inner (I := I) g hZ2 hW2
      (by simp [minSmoothness_of_isRCLikeNormedField])
  let _ : IsManifold I (minSmoothness Real 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : IsManifold I 2 M)
  have hYZ : MDiffAt (T% YZc) x := by
    simpa [YZc, Yc, Zc] using
      cov_tangentConstAt_apply_mdiffAt_of_mem (I := I) cov hcov x Y Z
        (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hYW : MDiffAt (T% YWc) x := by
    simpa [YWc, Yc, Wc] using
      cov_tangentConstAt_apply_mdiffAt_of_mem (I := I) cov hcov x Y W
        (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hXZ : MDiffAt (T% XZc) x := by
    simpa [XZc, Xc, Zc] using
      cov_tangentConstAt_apply_mdiffAt_of_mem (I := I) cov hcov x X Z
        (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hXW : MDiffAt (T% XWc) x := by
    simpa [XWc, Xc, Wc] using
      cov_tangentConstAt_apply_mdiffAt_of_mem (I := I) cov hcov x X W
        (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hX2nat : ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : ℕ∞) (T% Xc) x := by
    simpa [minSmoothness_of_isRCLikeNormedField] using hX2
  have hY2nat : ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : ℕ∞) (T% Yc) x := by
    simpa [minSmoothness_of_isRCLikeNormedField] using hY2
  let _ : IsManifold I (((2 : ℕ∞) : WithTop ℕ∞) + 1) M := by
    change IsManifold I (3 : WithTop ℕ∞) M
    exact (inferInstance : IsManifold I 3 M)
  have hB1 : ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : ℕ∞) (T% Bc) x := by
    simpa [Bc] using
      (ContMDiffAt.mlieBracket_vectorField (I := I) (m := (1 : ℕ∞)) (n := (2 : ℕ∞))
        hX2nat hY2nat (by
          rw [minSmoothness_of_isRCLikeNormedField]
          norm_num))
  have hB : MDiffAt (T% Bc) x :=
    hB1.mdifferentiableAt (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hYf_eq :
      (fun p : M => directionalDerivAlong (I := I) Yc f p) =ᶠ[𝓝 x]
        fun p => g.inner p (YZc p) (Wc p) + g.inner p (Zc p) (YWc p) := by
    let e := trivializationAt E (TangentSpace I) x
    filter_upwards [e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x)] with p hp
    have hZp : MDiffAt (T% Zc) p := by
      simpa [Zc] using mdifferentiableAt_tangentConstAt_of_mem (I := I) x Z hp
    have hWp : MDiffAt (T% Wc) p := by
      simpa [Wc] using mdifferentiableAt_tangentConstAt_of_mem (I := I) x W hp
    have hmetric := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (x := p) (Yc p) hZp hWp
    simpa [directionalDerivAlong, mvfderiv, NormedSpace.fromTangentSpace, f, YZc, YWc]
      using hmetric
  have hXf_eq :
      (fun p : M => directionalDerivAlong (I := I) Xc f p) =ᶠ[𝓝 x]
        fun p => g.inner p (XZc p) (Wc p) + g.inner p (Zc p) (XWc p) := by
    let e := trivializationAt E (TangentSpace I) x
    filter_upwards [e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x)] with p hp
    have hZp : MDiffAt (T% Zc) p := by
      simpa [Zc] using mdifferentiableAt_tangentConstAt_of_mem (I := I) x Z hp
    have hWp : MDiffAt (T% Wc) p := by
      simpa [Wc] using mdifferentiableAt_tangentConstAt_of_mem (I := I) x W hp
    have hmetric := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (x := p) (Xc p) hZp hWp
    simpa [directionalDerivAlong, mvfderiv, NormedSpace.fromTangentSpace, f, XZc, XWc]
      using hmetric
  have hYZ_W : MDiffAt (fun p : M => g.inner p (YZc p) (Wc p)) x :=
    mdifferentiableAt_metric_inner (I := I) g hYZ hW
  have hZ_YW : MDiffAt (fun p : M => g.inner p (Zc p) (YWc p)) x :=
    mdifferentiableAt_metric_inner (I := I) g hZ hYW
  have hXZ_W : MDiffAt (fun p : M => g.inner p (XZc p) (Wc p)) x :=
    mdifferentiableAt_metric_inner (I := I) g hXZ hW
  have hZ_XW : MDiffAt (fun p : M => g.inner p (Zc p) (XWc p)) x :=
    mdifferentiableAt_metric_inner (I := I) g hZ hXW
  have hXYf :
      directionalDerivAlong (I := I) Xc
          (fun y : M => directionalDerivAlong (I := I) Yc f y) x =
        (g.inner x ((cov YZc x) (Xc x)) (Wc x) +
          g.inner x (YZc x) ((cov Wc x) (Xc x))) +
        (g.inner x ((cov Zc x) (Xc x)) (YWc x) +
          g.inner x (Zc x) ((cov YWc x) (Xc x))) := by
    have h1 := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (x := x) (Xc x) hYZ hW
    have h1' :
        directionalDerivAlong (I := I) Xc (fun p : M => g.inner p (YZc p) (Wc p)) x =
          g.inner x ((cov YZc x) (Xc x)) (Wc x) +
            g.inner x (YZc x) ((cov Wc x) (Xc x)) := by
      simpa [directionalDerivAlong, mvfderiv, NormedSpace.fromTangentSpace] using h1
    have h2 := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (x := x) (Xc x) hZ hYW
    have h2' :
        directionalDerivAlong (I := I) Xc (fun p : M => g.inner p (Zc p) (YWc p)) x =
          g.inner x ((cov Zc x) (Xc x)) (YWc x) +
            g.inner x (Zc x) ((cov YWc x) (Xc x)) := by
      simpa [directionalDerivAlong, mvfderiv, NormedSpace.fromTangentSpace] using h2
    calc
      directionalDerivAlong (I := I) Xc
          (fun y : M => directionalDerivAlong (I := I) Yc f y) x
          = directionalDerivAlong (I := I) Xc
              (fun p : M => g.inner p (YZc p) (Wc p) +
                g.inner p (Zc p) (YWc p)) x :=
            directionalDeriv_congr_nhds (I := I) (X := Xc) hYf_eq
      _ = directionalDerivAlong (I := I) Xc
              (fun p : M => g.inner p (YZc p) (Wc p)) x +
            directionalDerivAlong (I := I) Xc
              (fun p : M => g.inner p (Zc p) (YWc p)) x :=
            directionalDeriv_add_fun (I := I) Xc x hYZ_W hZ_YW
      _ = _ := by rw [h1', h2']
  have hYXf :
      directionalDerivAlong (I := I) Yc
          (fun y : M => directionalDerivAlong (I := I) Xc f y) x =
        (g.inner x ((cov XZc x) (Yc x)) (Wc x) +
          g.inner x (XZc x) ((cov Wc x) (Yc x))) +
        (g.inner x ((cov Zc x) (Yc x)) (XWc x) +
          g.inner x (Zc x) ((cov XWc x) (Yc x))) := by
    have h1 := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (x := x) (Yc x) hXZ hW
    have h1' :
        directionalDerivAlong (I := I) Yc (fun p : M => g.inner p (XZc p) (Wc p)) x =
          g.inner x ((cov XZc x) (Yc x)) (Wc x) +
            g.inner x (XZc x) ((cov Wc x) (Yc x)) := by
      simpa [directionalDerivAlong, mvfderiv, NormedSpace.fromTangentSpace] using h1
    have h2 := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (x := x) (Yc x) hZ hXW
    have h2' :
        directionalDerivAlong (I := I) Yc (fun p : M => g.inner p (Zc p) (XWc p)) x =
          g.inner x ((cov Zc x) (Yc x)) (XWc x) +
            g.inner x (Zc x) ((cov XWc x) (Yc x)) := by
      simpa [directionalDerivAlong, mvfderiv, NormedSpace.fromTangentSpace] using h2
    calc
      directionalDerivAlong (I := I) Yc
          (fun y : M => directionalDerivAlong (I := I) Xc f y) x
          = directionalDerivAlong (I := I) Yc
              (fun p : M => g.inner p (XZc p) (Wc p) +
                g.inner p (Zc p) (XWc p)) x :=
            directionalDeriv_congr_nhds (I := I) (X := Yc) hXf_eq
      _ = directionalDerivAlong (I := I) Yc
              (fun p : M => g.inner p (XZc p) (Wc p)) x +
            directionalDerivAlong (I := I) Yc
              (fun p : M => g.inner p (Zc p) (XWc p)) x :=
            directionalDeriv_add_fun (I := I) Yc x hXZ_W hZ_XW
      _ = _ := by rw [h1', h2']
  have hBf :
      directionalDerivAlong (I := I) Bc f x =
        g.inner x ((cov Zc x) (Bc x)) (Wc x) +
          g.inner x (Zc x) ((cov Wc x) (Bc x)) := by
    have hmetric := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (x := x) (Bc x) hZ hW
    simpa [directionalDerivAlong, mvfderiv, NormedSpace.fromTangentSpace, f] using hmetric
  have hcomm :=
    directionalDeriv_directionalDeriv_sub_commutator
      (I := I) Xc Yc f x hX2 hY2 hf2
  rw [hXYf, hYXf, hBf] at hcomm
  have hXc_self : Xc x = X := by
    simpa [Xc] using tangentConstAt_self (I := I) x X
  have hYc_self : Yc x = Y := by
    simpa [Yc] using tangentConstAt_self (I := I) x Y
  have hZc_self : Zc x = Z := by
    simpa [Zc] using tangentConstAt_self (I := I) x Z
  have hWc_self : Wc x = W := by
    simpa [Wc] using tangentConstAt_self (I := I) x W
  have hcurv_zero :
      g.inner x ((cov YZc x) X) W +
        g.inner x Z ((cov YWc x) X) -
        g.inner x ((cov XZc x) Y) W -
        g.inner x Z ((cov XWc x) Y) -
        g.inner x ((cov Zc x) (Bc x)) W -
        g.inner x Z ((cov Wc x) (Bc x)) = 0 := by
    have h := hcomm
    dsimp [YZc, YWc, XZc, XWc] at h
    rw [hXc_self, hYc_self, hZc_self, hWc_self] at h
    ring_nf at h
    change
      g.inner x ((cov YZc x) X) W +
        g.inner x Z ((cov YWc x) X) -
        g.inner x ((cov XZc x) Y) W -
        g.inner x Z ((cov XWc x) Y) -
        g.inner x ((cov Zc x) (Bc x)) W -
        g.inner x Z ((cov Wc x) (Bc x)) = 0 at h
    exact h
  have hsum :
      g.inner x W
          ((cov YZc x) X - (cov XZc x) Y - (cov Zc x) (Bc x)) +
        g.inner x Z
          ((cov YWc x) X - (cov XWc x) Y - (cov Wc x) (Bc x)) = 0 := by
    rw [g.symm x W
      ((cov YZc x) X - (cov XZc x) Y - (cov Zc x) (Bc x))]
    simp only [map_add, map_neg, sub_eq_add_neg, add_apply,
      neg_apply]
    ring_nf at hcurv_zero ⊢
    exact hcurv_zero
  have hgoal :
      g.inner x W
          ((cov YZc x) X - (cov XZc x) Y - (cov Zc x) (Bc x)) =
        -g.inner x Z
          ((cov YWc x) X - (cov XWc x) Y - (cov Wc x) (Bc x)) := by
    linarith
  change g.inner x W ((connectionRiemannCurvatureField (I := I) cov Xc Yc Zc) x) =
      -g.inner x Z ((connectionRiemannCurvatureField (I := I) cov Xc Yc Wc) x)
  simpa [connectionRiemannCurvatureField,
    DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField, YZc, YWc, XZc, XWc,
      Bc,
    hXc_self, hYc_self] using hgoal

omit [IsManifold I 2 M] [IsManifold I 3 M] in
omit [SigmaCompactSpace M] in
theorem rm04InputSkewAt_of_leviCivita_realizes
    (g : SmoothRiemannianMetric I M)
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g) Rm04)
    {x : M} :
    ∀ X Y Z W : TangentSpace I x,
      Rm04 x (vec4 Y X Z W) = -Rm04 x (vec4 X Y Z W) := by
  intro X Y Z W
  obtain ⟨Wsec, hWsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x W
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x Y
  obtain ⟨Zsec, hZsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x Z
  have hleft := hRm04 Ysec Xsec Zsec Wsec x
  have hright := hRm04 Xsec Ysec Zsec Wsec x
  have hswap :=
    DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField_swap
      (I := I) (leviCivitaConnectionOfMetric (I := I) g)
      Xsec Ysec Zsec x
  have hinner :
      g.inner x (Wsec x)
          (connectionRiemannCurvatureField (I := I)
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun p : M => Ysec p) (fun p : M => Xsec p)
            (fun p : M => Zsec p) x) =
        -g.inner x (Wsec x)
          (connectionRiemannCurvatureField (I := I)
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun p : M => Xsec p) (fun p : M => Ysec p)
            (fun p : M => Zsec p) x) := by
    simpa using
      congrArg (fun V : TangentSpace I x => g.inner x (Wsec x) V) hswap
  simpa [hWsec, hXsec, hYsec, hZsec] using
    hleft.trans (hinner.trans (congrArg Neg.neg hright.symm))

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
theorem rm04InputSkew_ofRealizes
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g cov Rm04)
    {x : M} :
    ∀ X Y Z W : TangentSpace I x,
      Rm04 x (vec4 Y X Z W) = -Rm04 x (vec4 X Y Z W) := by
  intro X Y Z W
  obtain ⟨Wsec, hWsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x W
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x Y
  obtain ⟨Zsec, hZsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x Z
  have hleft := hRm04 Ysec Xsec Zsec Wsec x
  have hright := hRm04 Xsec Ysec Zsec Wsec x
  have hswap :=
    DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField_swap
      (I := I) cov Xsec Ysec Zsec x
  have hinner :
      g.inner x (Wsec x)
          (connectionRiemannCurvatureField (I := I) cov
            (fun p : M => Ysec p) (fun p : M => Xsec p)
            (fun p : M => Zsec p) x) =
        -g.inner x (Wsec x)
          (connectionRiemannCurvatureField (I := I) cov
            (fun p : M => Xsec p) (fun p : M => Ysec p)
            (fun p : M => Zsec p) x) := by
    simpa using
      congrArg (fun V : TangentSpace I x => g.inner x (Wsec x) V) hswap
  simpa [hWsec, hXsec, hYsec, hZsec] using
    hleft.trans (hinner.trans (congrArg Neg.neg hright.symm))

omit [SigmaCompactSpace M] in
theorem firstBianchi_ofTF
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (htf : IsTorsionFree (I := I) cov)
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g cov Rm04)
    {x : M} :
    FirstBianchiAt (I := I) (Rm04 x) := by
  intro X Y Z W
  have hXYZ := rm04_tconst_eval (I := I) g cov hcov Rm04 hRm04 X Y Z W
  have hYZX := rm04_tconst_eval (I := I) g cov hcov Rm04 hRm04 Y Z X W
  have hZXY := rm04_tconst_eval (I := I) g cov hcov Rm04 hRm04 Z X Y W
  have hBianchi :=
    connectionRiemannCurvatureField_tangentConst_first_bianchi_of_torsionFree
      (I := I) cov hcov htf x X Y Z
  have hinner := congrArg (fun V : TangentSpace I x => g.inner x W V) hBianchi
  rw [hXYZ, hYZX, hZXY]
  simpa [map_add, map_zero] using hinner

omit [IsManifold I 1 M] in
omit [SigmaCompactSpace M] in
theorem firstBianchiAt_of_leviCivita_realizes
    (g : SmoothRiemannianMetric I M)
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g) Rm04)
    {x : M} :
    FirstBianchiAt (I := I) (Rm04 x) := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnectionOfMetric (I := I) g) (1 : WithTop ℕ∞) :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one (I := I) g
  intro X Y Z W
  have hXYZ :=
    rm04_tconst_eval (I := I) g (leviCivitaConnectionOfMetric (I := I) g)
      hcov Rm04 hRm04 X Y Z W
  have hYZX :=
    rm04_tconst_eval (I := I) g (leviCivitaConnectionOfMetric (I := I) g)
      hcov Rm04 hRm04 Y Z X W
  have hZXY :=
    rm04_tconst_eval (I := I) g (leviCivitaConnectionOfMetric (I := I) g)
      hcov Rm04 hRm04 Z X Y W
  have hBianchi :=
    connectionRiemannCurvatureField_tangentConst_first_bianchi_of_torsionFree
      (I := I) (leviCivitaConnectionOfMetric (I := I) g) hcov
      (leviCivitaConnectionOfMetric_isTorsionFree (I := I) g) x X Y Z
  have hinner :=
    congrArg (fun V : TangentSpace I x => g.inner x W V) hBianchi
  rw [hXYZ, hYZX, hZXY]
  simpa [map_add, map_zero] using hinner

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] in
private theorem rm04_pair_symm_of_input_output_first
    {x : M}
    {Rm04 : Tensor04At (I := I) (M := M) x}
    (hinput : forall X Y Z W : TangentSpace I x,
      Rm04 (vec4 Y X Z W) = -Rm04 (vec4 X Y Z W))
    (houtput : Rm04OutputSkewAt (I := I) Rm04)
    (hfirst : FirstBianchiAt (I := I) Rm04) :
    forall X Y Z W : TangentSpace I x,
      Rm04 (vec4 X Y Z W) = Rm04 (vec4 Z W X Y) := by
  intro W X Y Z
  have hB0 := hfirst W X Y Z
  have hB1 := hfirst X Y Z W
  have hB2 := hfirst X Z Y W
  have hB3 := hfirst W X Z Y
  have hB4 := hfirst W Y Z X
  have hO1 := houtput X Y Z W
  have hO2 := houtput W X Z Y
  have hO3 := houtput W Y Z X
  have hO4 := houtput W Z Y X
  have hO5 := houtput X Z Y W
  have hO6 := houtput Y Z X W
  have hI1 := hinput W Y X Z
  have hI2 := hinput W Z X Y
  have hI3 := hinput W Z Y X
  have hI4 := hinput X Z Y W
  linarith

omit [IsManifold I 1 M] in
omit [SigmaCompactSpace M] in
theorem rm04OutputSkewAt_of_leviCivita_realizes
    (g : SmoothRiemannianMetric I M)
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g) Rm04)
    {x : M} :
    Rm04OutputSkewAt (I := I) (Rm04 x) := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnectionOfMetric (I := I) g) (1 : WithTop ℕ∞) :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one (I := I) g
  intro X Y Z W
  have hleft :=
    rm04_tconst_eval (I := I) g (leviCivitaConnectionOfMetric (I := I) g)
      hcov Rm04 hRm04 X Y Z W
  have hright :=
    rm04_tconst_eval (I := I) g (leviCivitaConnectionOfMetric (I := I) g)
      hcov Rm04 hRm04 X Y W Z
  have hskew :=
    connectionRiemannCurvatureField_metric_skew_at_of_metricCompatible
      (I := I) g (leviCivitaConnectionOfMetric (I := I) g) hcov
      (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g) W X Y Z
  exact hleft.trans (hskew.trans (congrArg (fun r : Real => -r) hright.symm))

omit [SigmaCompactSpace M] in
theorem rm04OutputSkew_ofMC
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (hmc : IsMetricCompatible (I := I) cov g)
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g cov Rm04)
    {x : M} :
    Rm04OutputSkewAt (I := I) (Rm04 x) := by
  intro X Y Z W
  have hleft := rm04_tconst_eval (I := I) g cov hcov Rm04 hRm04 X Y Z W
  have hright := rm04_tconst_eval (I := I) g cov hcov Rm04 hRm04 X Y W Z
  have hskew :=
    connectionRiemannCurvatureField_metric_skew_at_of_metricCompatible
      (I := I) g cov hcov hmc W X Y Z
  exact hleft.trans (hskew.trans (congrArg (fun r : Real => -r) hright.symm))

omit [SigmaCompactSpace M] in
theorem rm04PairSymm_ofLC
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (hLC : IsLeviCivita (I := I) cov g)
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g cov Rm04)
    {x : M} :
    forall X Y Z W : TangentSpace I x,
      Rm04 x (vec4 X Y Z W) = Rm04 x (vec4 Z W X Y) :=
  rm04_pair_symm_of_input_output_first (I := I)
    (rm04InputSkew_ofRealizes (I := I) g cov Rm04 hRm04)
    (rm04OutputSkew_ofMC (I := I) g cov hcov
      (metricCompatible_of_isLeviCivita (I := I) hLC) Rm04 hRm04)
    (firstBianchi_ofTF (I := I) g cov hcov
      (torsionFree_of_isLeviCivita (I := I) hLC) Rm04 hRm04)

omit [SigmaCompactSpace M] in
theorem rm04PairSymmAt_of_leviCivita_realizes
    (g : SmoothRiemannianMetric I M)
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm04 : rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g) Rm04)
    {x : M} :
    forall X Y Z W : TangentSpace I x,
      Rm04 x (vec4 X Y Z W) = Rm04 x (vec4 Z W X Y) :=
  rm04_pair_symm_of_input_output_first (I := I)
    (rm04InputSkewAt_of_leviCivita_realizes (I := I) g Rm04 hRm04)
    (rm04OutputSkewAt_of_leviCivita_realizes (I := I) g Rm04 hRm04)
    (firstBianchiAt_of_leviCivita_realizes (I := I) g Rm04 hRm04)

omit [IsManifold I 1 M] in
omit [SigmaCompactSpace M] in
theorem rm13MetricSkewAt_of_leviCivita_realizes
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm13 : rm13RealizesConnection (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) Rm13)
    (hRm04 : rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g) Rm04)
    {x : M} :
    Rm13MetricSkewAt (I := I) g x (Rm13 x) :=
  rm13MetricSkewAt_of_realizes_outputSkew (I := I) g
    (leviCivitaConnectionOfMetric (I := I) g) Rm13 Rm04 hRm13 hRm04
    (rm04OutputSkewAt_of_leviCivita_realizes (I := I) g Rm04 hRm04)

omit [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem oneFormThirdCovDerivCommAt_of_leviCivita_higherOrder
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13Section (I := I) (M := M))
    (alphaSec : OneFormSection (I := I) (M := M))
    (nablaAlphaSec : TwoTensorSection (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (hRm13 : rm13RealizesConnection (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) Rm13)
    (halpha : alphaSec x = alpha)
    (hnabla2 : Nabla2OneFormRealizesAt (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) alphaSec nablaAlphaSec x
      nabla2Alpha) :
    OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha := by
  classical
  intro X Y Z
  let cov := leviCivitaConnectionOfMetric (I := I) g
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      cov (1 : WithTop ℕ∞) := by
    simpa [cov] using
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one (I := I) g
  obtain ⟨Xsec, hXx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  obtain ⟨Zsec, hZx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Z
  let Xf : (p : M) -> TangentSpace I p := fun p => Xsec p
  let Yf : (p : M) -> TangentSpace I p := fun p => Ysec p
  let Zf : (p : M) -> TangentSpace I p := fun p => Zsec p
  let YZc : (p : M) -> TangentSpace I p := fun p => (cov Zf p) (Yf p)
  let XZc : (p : M) -> TangentSpace I p := fun p => (cov Zf p) (Xf p)
  let XYv : TangentSpace I x := (cov Yf x) (Xf x)
  let YXv : TangentSpace I x := (cov Xf x) (Yf x)
  let bracket : TangentSpace I x := VectorField.mlieBracket I Xf Yf x
  let f : M -> Real := fun p => alphaSec p (fun _ : Fin 1 => Zf p)
  let gYZ : M -> Real := fun p => alphaSec p (fun _ : Fin 1 => YZc p)
  let gXZ : M -> Real := fun p => alphaSec p (fun _ : Fin 1 => XZc p)
  have hnabla := nabla2OneFormRealizesAt_first (I := I) cov alphaSec
    nablaAlphaSec x nabla2Alpha hnabla2
  have hXmd : MDiffAt (T% Xf) x :=
    Xsec.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYmd : MDiffAt (T% Yf) x :=
    Ysec.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hX2 :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2)
        (T% Xf) x := by
    exact Xsec.contMDiff.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hY2 :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2)
        (T% Yf) x := by
    exact Ysec.contMDiff.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hZ1_at (p : M) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M =>
          (⟨y, Zf y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) p := by
    exact Zsec.contMDiff.contMDiffAt.of_le (by
      change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.2 le_top)
  have hYZc1 :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, YZc p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x := by
    simpa [YZc, cov, Yf, Zf] using
      cov_smoothSections_apply_contMDiffAt_one (I := I) cov hcov Ysec Zsec x
  have hXZc1 :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, XZc p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x := by
    simpa [XZc, cov, Xf, Zf] using
      cov_smoothSections_apply_contMDiffAt_one (I := I) cov hcov Xsec Zsec x
  have hf_smooth : ContMDiff I 𝓘(Real, Real) ∞ f := by
    let Zslot : Fin 1 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _) := fun _ => Zsec
    simpa [f, Zf, Zslot] using
      TensorMultilinear.contMDiff_tensor0SField_apply
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := 1) alphaSec Zslot
  have hf2 : ContMDiffAt I 𝓘(Real, Real) (minSmoothness Real 2) f x := by
    exact hf_smooth.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hYf_mdiff :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M => directionalDerivAlong (I := I) Yf f p) x := by
    simpa [directionalDerivAlong, Yf] using
      (mvfderiv_apply_contMDiffAt I hf_smooth.contMDiffAt Ysec).mdifferentiableAt
        (by simp)
  have hXf_mdiff :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M => directionalDerivAlong (I := I) Xf f p) x := by
    simpa [directionalDerivAlong, Xf] using
      (mvfderiv_apply_contMDiffAt I hf_smooth.contMDiffAt Xsec).mdifferentiableAt
        (by simp)
  have hgYZ_mdiff : MDifferentiableAt I 𝓘(Real, Real) gYZ x := by
    simpa [gYZ] using
      oneForm_eval_moving_C1_slot_mdiffAt (I := I) alphaSec YZc hYZc1
  have hgXZ_mdiff : MDifferentiableAt I 𝓘(Real, Real) gXZ x := by
    simpa [gXZ] using
      oneForm_eval_moving_C1_slot_mdiffAt (I := I) alphaSec XZc hXZc1
  have hFYZ :
      (fun p : M => nablaAlphaSec p (vec2 (I := I) (Yf p) (Zf p))) =
        fun p : M => directionalDerivAlong (I := I) Yf f p - gYZ p := by
    funext p
    have h := nablaOneFormRealizes_eval_moving_C1_slot
      (I := I) cov Ysec alphaSec nablaAlphaSec hnabla Zf p (hZ1_at p)
    simpa [directionalDerivAlong, f, gYZ, YZc, Yf, Zf, cov] using h
  have hFXZ :
      (fun p : M => nablaAlphaSec p (vec2 (I := I) (Xf p) (Zf p))) =
        fun p : M => directionalDerivAlong (I := I) Xf f p - gXZ p := by
    funext p
    have h := nablaOneFormRealizes_eval_moving_C1_slot
      (I := I) cov Xsec alphaSec nablaAlphaSec hnabla Zf p (hZ1_at p)
    simpa [directionalDerivAlong, f, gXZ, XZc, Xf, Zf, cov] using h
  have hDX_FYZ :
      directionalDerivAlong (I := I) Xf
          (fun p : M => nablaAlphaSec p (vec2 (I := I) (Yf p) (Zf p))) x =
        directionalDerivAlong (I := I) Xf
          (fun p : M => directionalDerivAlong (I := I) Yf f p) x -
          directionalDerivAlong (I := I) Xf gYZ x := by
    rw [hFYZ]
    exact directionalDeriv_sub_fun (I := I) Xf x hYf_mdiff hgYZ_mdiff
  have hDY_FXZ :
      directionalDerivAlong (I := I) Yf
          (fun p : M => nablaAlphaSec p (vec2 (I := I) (Xf p) (Zf p))) x =
        directionalDerivAlong (I := I) Yf
          (fun p : M => directionalDerivAlong (I := I) Xf f p) x -
          directionalDerivAlong (I := I) Yf gXZ x := by
    rw [hFXZ]
    exact directionalDeriv_sub_fun (I := I) Yf x hXf_mdiff hgXZ_mdiff
  have hA_X_YZ :
      nablaAlphaSec x (vec2 (I := I) (Xf x) (YZc x)) =
        directionalDerivAlong (I := I) Xf gYZ x -
          alphaSec x (fun _ : Fin 1 => (cov YZc x) (Xf x)) := by
    simpa [directionalDerivAlong, gYZ, Xf, cov] using
      nablaOneFormRealizes_eval_moving_C1_slot
        (I := I) cov Xsec alphaSec nablaAlphaSec hnabla YZc x hYZc1
  have hA_Y_XZ :
      nablaAlphaSec x (vec2 (I := I) (Yf x) (XZc x)) =
        directionalDerivAlong (I := I) Yf gXZ x -
          alphaSec x (fun _ : Fin 1 => (cov XZc x) (Yf x)) := by
    simpa [directionalDerivAlong, gXZ, Yf, cov] using
      nablaOneFormRealizes_eval_moving_C1_slot
        (I := I) cov Ysec alphaSec nablaAlphaSec hnabla XZc x hXZc1
  obtain ⟨XYsec, hXYsecx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x XYv
  obtain ⟨YXsec, hYXsecx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x YXv
  let XYf : (p : M) -> TangentSpace I p := fun p => XYsec p
  let YXf : (p : M) -> TangentSpace I p := fun p => YXsec p
  have hA_XY_Z :
      nablaAlphaSec x (vec2 (I := I) XYv (Zf x)) =
        directionalDerivAlong (I := I) XYf f x -
          alphaSec x (fun _ : Fin 1 => (cov Zf x) (XYf x)) := by
    have h := nablaOneFormRealizes_eval_moving_C1_slot
      (I := I) cov XYsec alphaSec nablaAlphaSec hnabla Zf x (hZ1_at x)
    simpa [directionalDerivAlong, f, XYf, Zf, cov, hXYsecx] using h
  have hA_YX_Z :
      nablaAlphaSec x (vec2 (I := I) YXv (Zf x)) =
        directionalDerivAlong (I := I) YXf f x -
          alphaSec x (fun _ : Fin 1 => (cov Zf x) (YXf x)) := by
    have h := nablaOneFormRealizes_eval_moving_C1_slot
      (I := I) cov YXsec alphaSec nablaAlphaSec hnabla Zf x (hZ1_at x)
    simpa [directionalDerivAlong, f, YXf, Zf, cov, hYXsecx] using h
  have hXYZ :
      nabla2Alpha (vec3 (I := I) X Y Z) =
        directionalDerivAlong (I := I) Xf
            (fun p : M => nablaAlphaSec p (vec2 (I := I) (Yf p) (Zf p))) x -
          nablaAlphaSec x (vec2 (I := I) XYv (Zf x)) -
          nablaAlphaSec x (vec2 (I := I) (Yf x) (XZc x)) := by
    have h2 := nabla2OneFormRealizesAt_apply (I := I) cov alphaSec
      nablaAlphaSec x nabla2Alpha hnabla2 Xsec Y Z
    have hraw := nabla0S_two_apply
      (I := I) cov Xsec Ysec Zsec nablaAlphaSec x
    calc
      nabla2Alpha (vec3 (I := I) X Y Z)
          = nabla2Alpha (vec3 (I := I) (Xsec x) Y Z) := by
              simp [hXx]
      _ = directionalDerivAlong (I := I) Xf
              (fun p : M => nablaAlphaSec p (vec2 (I := I) (Yf p) (Zf p))) x -
            nablaAlphaSec x (vec2 (I := I) XYv (Zf x)) -
            nablaAlphaSec x (vec2 (I := I) (Yf x) (XZc x)) := by
              rw [h2]
              simpa [directionalDerivAlong, Xf, Yf, Zf, XZc, XYv, hYx, hZx, cov] using hraw
  have hYXZ :
      nabla2Alpha (vec3 (I := I) Y X Z) =
        directionalDerivAlong (I := I) Yf
            (fun p : M => nablaAlphaSec p (vec2 (I := I) (Xf p) (Zf p))) x -
          nablaAlphaSec x (vec2 (I := I) YXv (Zf x)) -
          nablaAlphaSec x (vec2 (I := I) (Xf x) (YZc x)) := by
    have h2 := nabla2OneFormRealizesAt_apply (I := I) cov alphaSec
      nablaAlphaSec x nabla2Alpha hnabla2 Ysec X Z
    have hraw := nabla0S_two_apply
      (I := I) cov Ysec Xsec Zsec nablaAlphaSec x
    calc
      nabla2Alpha (vec3 (I := I) Y X Z)
          = nabla2Alpha (vec3 (I := I) (Ysec x) X Z) := by
              simp [hYx]
      _ = directionalDerivAlong (I := I) Yf
              (fun p : M => nablaAlphaSec p (vec2 (I := I) (Xf p) (Zf p))) x -
            nablaAlphaSec x (vec2 (I := I) YXv (Zf x)) -
            nablaAlphaSec x (vec2 (I := I) (Xf x) (YZc x)) := by
              rw [h2]
              simpa [directionalDerivAlong, Xf, Yf, Zf, YZc, YXv, hXx, hZx, cov] using hraw
  have hcomm :=
    directionalDeriv_directionalDeriv_sub_commutator
      (I := I) Xf Yf f x hX2 hY2 hf2
  have htf := leviCivitaConnectionOfMetric_isTorsionFree (I := I) g
  have htorsion : XYv - YXv = bracket := by
    simpa [cov, XYv, YXv, bracket, Xf, Yf] using
      torsion_free_apply (I := I) htf (x := x) (X := Xf) (Y := Yf)
        hXmd hYmd
  have hdir_XY_YX :
      directionalDerivAlong (I := I) XYf f x -
          directionalDerivAlong (I := I) YXf f x =
        directionalDerivAlong (I := I)
          (fun p : M => VectorField.mlieBracket I Xf Yf p) f x := by
    change (mvfderiv (I := I) f x) (XYf x) -
        (mvfderiv (I := I) f x) (YXf x) =
      (mvfderiv (I := I) f x) (VectorField.mlieBracket I Xf Yf x)
    change (mvfderiv (I := I) f x) (XYsec x) -
        (mvfderiv (I := I) f x) (YXsec x) =
      (mvfderiv (I := I) f x) (VectorField.mlieBracket I Xf Yf x)
    rw [hXYsecx, hYXsecx]
    rw [← map_sub (mvfderiv (I := I) f x) XYv YXv]
    rw [htorsion]
  have hcurv :
      connectionRiemannCurvatureField (I := I) cov Xf Yf Zf x =
        (cov YZc x) (Xf x) - (cov XZc x) (Yf x) - (cov Zf x) bracket := by
    rfl
  have hcurv_alpha :
      alphaSec x (fun _ : Fin 1 => (cov Zf x) (XYf x)) -
          alphaSec x (fun _ : Fin 1 => (cov Zf x) (YXf x)) +
          alphaSec x (fun _ : Fin 1 => (cov XZc x) (Yf x)) -
          alphaSec x (fun _ : Fin 1 => (cov YZc x) (Xf x)) =
        -Rm13 x alpha (vec3 (I := I) X Y Z) := by
    let A : TangentSpace I x := (cov Zf x) (XYf x)
    let B : TangentSpace I x := (cov Zf x) (YXf x)
    let C : TangentSpace I x := (cov XZc x) (Yf x)
    let D : TangentSpace I x := (cov YZc x) (Xf x)
    let R : TangentSpace I x :=
      connectionRiemannCurvatureField (I := I) cov Xf Yf Zf x
    have hfour :
        alphaSec x (fun _ : Fin 1 => A - B + C - D) =
          alphaSec x (fun _ : Fin 1 => A) - alphaSec x (fun _ : Fin 1 => B) +
            alphaSec x (fun _ : Fin 1 => C) - alphaSec x (fun _ : Fin 1 => D) := by
      rw [halpha]
      exact oneForm_eval_const_sub_add_sub (I := I) alpha A B C D
    have hAB : A - B = (cov Zf x) bracket := by
      dsimp [A, B, XYf, YXf]
      rw [hXYsecx, hYXsecx, ← map_sub, htorsion]
    have hnegR : A - B + C - D = -R := by
      dsimp [R, A, B, C, D]
      rw [hcurv]
      dsimp [A, B, C, D] at hAB
      rw [hAB]
      abel
    have hRm := hRm13 Xsec Ysec Zsec x alpha
    calc
      alphaSec x (fun _ : Fin 1 => A) - alphaSec x (fun _ : Fin 1 => B) +
          alphaSec x (fun _ : Fin 1 => C) - alphaSec x (fun _ : Fin 1 => D)
          = alphaSec x (fun _ : Fin 1 => A - B + C - D) := hfour.symm
      _ = alpha (fun _ : Fin 1 => -R) := by
            rw [hnegR]
            rw [halpha]
      _ = -cotangentToDual (I := I) alpha R := by
            rw [oneForm_eval_const_neg (I := I) alpha R]
            rw [← cotangentToDual_apply (I := I) alpha R]
      _ = -Rm13 x alpha (vec3 (I := I) X Y Z) := by
            simpa [R, cov, Xf, Yf, Zf, hXx, hYx, hZx] using
              congrArg Neg.neg hRm.symm
  rw [hXYZ, hYXZ, hDX_FYZ, hDY_FXZ, hA_XY_Z, hA_YX_Z,
    hA_Y_XZ, hA_X_YZ]
  have hcomm' :
      directionalDerivAlong (I := I) Xf
          (fun y : M => directionalDerivAlong (I := I) Yf f y) x -
        directionalDerivAlong (I := I) Yf
          (fun y : M => directionalDerivAlong (I := I) Xf f y) x =
        directionalDerivAlong (I := I)
          (fun p : M => VectorField.mlieBracket I Xf Yf p) f x := by
    linarith
  linarith

omit [IsManifold I 3 M] [SigmaCompactSpace M] in
theorem oneFormThirdCovDerivCommAt_of_leviCivita
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13Section (I := I) (M := M))
    (alphaSec : OneFormSection (I := I) (M := M))
    (nablaAlphaSec : TwoTensorSection (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (hRm13 : rm13RealizesConnection (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) Rm13)
    (halpha : alphaSec x = alpha)
    (hnabla2 : Nabla2OneFormRealizesAt (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) alphaSec nablaAlphaSec x
      nabla2Alpha) :
    OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha :=
  oneFormThirdCovDerivCommAt_of_leviCivita_higherOrder
    (I := I) g Rm13 alphaSec nablaAlphaSec alpha nabla2Alpha hRm13
    halpha hnabla2

omit [IsManifold I 3 M] in
omit [SigmaCompactSpace M] in
theorem tensor0S_ricciIdentity_of_leviCivita
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13Section (I := I) (M := M))
    {s : ℕ}
    (alphaSec : Tensor0SSection (I := I) (M := M) s)
    (nablaAlphaSec : Tensor0SSection (I := I) (M := M) (s + 1))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 1) x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (hRm13 : rm13RealizesConnection (I := I)
      (leviCivitaConnectionOfMetric (I := I) g) Rm13)
    (halpha : alphaSec x = alpha)
    (hnablaAlpha : nablaAlphaSec x = nablaAlpha)
    (hnabla2 : Nabla20SRealizesAt (I := I) s
      (leviCivitaConnectionOfMetric (I := I) g) alphaSec nablaAlphaSec x
      nabla2Alpha) :
    Tensor0SRicciIdentityAt (I := I) Rm13 alpha nabla2Alpha := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnectionOfMetric (I := I) g) (1 : WithTop ℕ∞) :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one (I := I) g
  refine tensor0S_ricciIdentity_of_torsionFree
    (I := I) (leviCivitaConnectionOfMetric (I := I) g) hcov Rm13
    alphaSec nablaAlphaSec alpha nablaAlpha nabla2Alpha hRm13 halpha
    hnablaAlpha hnabla2 ?_
  have htf := leviCivitaConnectionOfMetric_isTorsionFree (I := I) g
  simpa [IsTorsionFreeAt] using htf x

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Curvature/Identities.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Curvature/Sections.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Connection

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Topology Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] in
omit [IsManifold I 1 M] in
omit [SigmaCompactSpace M] in
theorem scalar_curvature_differential_eq_ricci_trace
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let scalar : M -> Real :=
      fun y => metricTracePair0SAt (I := I) g (Ric y)
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    let dScalar := differential1FormFun (I := I) scalar x
    DScalarTraceAt (I := I) basis gInv nablaRic dScalar := by
  classical
  dsimp [DScalarTraceAt]
  intro X
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real :=
    fun y => metricTracePair0SAt (I := I) g (Ric y)
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  let dScalar := differential1FormFun (I := I) scalar x
  simpa [cov, hcov, Ric, scalar, nablaRic, dScalar] using
    differential_metricTrace_eq_trace_totalNabla_inBasis (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) g)
      Ric basis gInv hinv X

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem scalar_curvature_hessian_trace_symmetric
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (i j : Idx) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let nablaRic :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov Ric)
    let nabla2Ric :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaRic x
    (∑ k : Idx, ∑ l : Idx,
        gInv k l * nabla2Ric (vec4 (I := I) (basis i) (basis j)
          (basis k) (basis l))) =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * nabla2Ric (vec4 (I := I) (basis j) (basis i)
          (basis k) (basis l)) := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real := fun y => metricTracePair0SAt (I := I) g (Ric y)
  let hscalar : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) scalar :=
    trace02_smooth (I := I) g Ric
  let Hess := hessianSec (I := I) cov hcov scalar hscalar
  let nablaRic :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        2 cov hcov Ric)
  let nabla2Ric :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 cov nablaRic x
  have hleft :=
    nabla2Trace02 (I := I) (M := M) cov hcov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) g)
      Ric basis gInv hinv (basis i) (basis j)
  have hright :=
    nabla2Trace02 (I := I) (M := M) cov hcov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) g)
      Ric basis gInv hinv (basis j) (basis i)
  have hsymm :=
    DifferentialGeometry.Geometry.Connection.hessSymm (I := I) (M := M) g scalar hscalar (basis i)
      (basis j)
  calc
    (∑ k : Idx, ∑ l : Idx,
        gInv k l * nabla2Ric (vec4 (I := I) (basis i) (basis j)
          (basis k) (basis l)))
        =
      Hess x (vec2 (I := I) (basis i) (basis j)) := by
        simpa [cov, hcov, Ric, scalar, hscalar, Hess, nablaRic, nabla2Ric]
          using hleft.symm
    _ =
      Hess x (vec2 (I := I) (basis j) (basis i)) := by
        simpa [cov, hcov, Ric, scalar, hscalar, Hess] using hsymm
    _ =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * nabla2Ric (vec4 (I := I) (basis j) (basis i)
          (basis k) (basis l)) := by
        simpa [cov, hcov, Ric, scalar, hscalar, Hess, nablaRic, nabla2Ric]
          using hright

private theorem update_comp_perm {s : ℕ} {β : Type*}
    (σ : Equiv.Perm (Fin s)) (base : Fin s -> β) (a : Fin s) (u : β) :
    (fun q : Fin s => Function.update base a u (σ q)) =
      Function.update (fun q : Fin s => base (σ q)) (σ.symm a) u := by
  funext q
  by_cases hq : q = σ.symm a
  · subst q
    rw [Equiv.apply_symm_apply]
    simp
  · have hne : σ q ≠ a := by
      intro h
      apply hq
      exact σ.injective (by simpa using h)
    simp [Function.update, hq, hne]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
private theorem tensor0S_update_zero {s : ℕ} {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (slots : Fin s -> TangentSpace I x) (a : Fin s) :
    A (Function.update slots a 0) = 0 := by
  exact A.map_coord_zero a (by simp)

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem nabla0SFun_perm
    {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (σ : Equiv.Perm (Fin s)) (c : Real)
    (hperm : ∀ y : M, ∀ slots : Fin s -> TangentSpace I y,
      A y slots = c * A y (fun q : Fin s => slots (σ q)))
    (slots : Fin s -> TangentSpace I x) :
    (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov X A x) slots =
      c * (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X A x) (fun q : Fin s => slots (σ q)) := by
  classical
  let V : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun a =>
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (slots a)).choose
  have hV : ∀ a : Fin s, V a x = slots a := by
    intro a
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (slots a)).choose_spec
  let Vσ : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun a => V (σ a)
  have hslots : (fun a : Fin s => V a x) = slots := by
    funext a
    exact hV a
  have hslotsσ : (fun a : Fin s => Vσ a x) =
      fun a : Fin s => slots (σ a) := by
    funext a
    exact hV (σ a)
  have hleft := nabla0SFun_eval_smooth_slots
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    cov X V A x
  have hright := nabla0SFun_eval_smooth_slots
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    cov X Vσ A x
  have hfσ : MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M => A p (fun a : Fin s => Vσ a p)) x :=
    (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      A Vσ x).mdifferentiableAt (by simp)
  have hfun :
      (fun p : M => A p (fun a : Fin s => V a p)) =
        fun p : M => c * A p (fun a : Fin s => Vσ a p) := by
    funext p
    simpa [Vσ] using hperm p (fun a : Fin s => V a p)
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin s => V a p)) x (X x) =
        c * mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin s => Vσ a p)) x (X x) := by
    rw [hfun]
    have hmul := mvfderiv_const_mul
      (I := I) c (f := fun p : M => A p (fun a : Fin s => Vσ a p))
      (x := x) hfσ
    exact congrArg (fun L : TangentSpace I x →L[Real] Real => L (X x)) hmul
  let termR : Fin s -> Real := fun a =>
    A x
      (Function.update (fun b : Fin s => Vσ b x) a
        ((cov (fun p : M => Vσ a p) x) (X x)))
  have hsum :
      (∑ a : Fin s,
        A x
          (Function.update (fun b : Fin s => V b x) a
            ((cov (fun p : M => V a p) x) (X x)))) =
        c * ∑ a : Fin s, termR a := by
    calc
      (∑ a : Fin s,
        A x
          (Function.update (fun b : Fin s => V b x) a
            ((cov (fun p : M => V a p) x) (X x)))) =
          ∑ a : Fin s,
            c * A x
              (fun q : Fin s =>
                Function.update (fun b : Fin s => V b x) a
                  ((cov (fun p : M => V a p) x) (X x)) (σ q)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hperm x
              (Function.update (fun b : Fin s => V b x) a
                ((cov (fun p : M => V a p) x) (X x)))]
      _ = c *
          ∑ a : Fin s,
            A x
              (fun q : Fin s =>
                Function.update (fun b : Fin s => V b x) a
                  ((cov (fun p : M => V a p) x) (X x)) (σ q)) := by
            rw [Finset.mul_sum]
      _ = c * ∑ a : Fin s, termR a := by
            congr 1
            calc
              (∑ a : Fin s,
                A x
                  (fun q : Fin s =>
                    Function.update (fun b : Fin s => V b x) a
                      ((cov (fun p : M => V a p) x) (X x)) (σ q))) =
                  ∑ a : Fin s, termR (σ.symm a) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    have hslots_update :=
                      update_comp_perm (s := s) σ
                        (fun b : Fin s => V b x) a
                        ((cov (fun p : M => V a p) x) (X x))
                    simpa [termR, Vσ] using
                      congrArg (fun slots : Fin s -> TangentSpace I x => A x slots)
                        hslots_update
              _ = ∑ a : Fin s, termR a := by
                    simpa using (Equiv.sum_comp σ.symm termR)
  rw [← hslots]
  change
    ((nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X A x) (fun a : Fin s => V a x)) =
      c * ((nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X A x) (fun a : Fin s => Vσ a x))
  rw [hleft, hright, hderiv, hsum]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
private theorem finCons_vec4_eq_vec5 {x : M}
    (A W X Y Z : TangentSpace I x) :
    Fin.cons A (vec4 (I := I) W X Y Z) =
      vec5 (I := I) A W X Y Z := by
  funext q
  fin_cases q <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
private theorem slots4_eq_vec4 {x : M}
    (slots : Fin 4 -> TangentSpace I x) :
    slots = vec4 (I := I) (slots 0) (slots 1) (slots 2) (slots 3) := by
  funext q
  fin_cases q <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
private theorem slots5_eq_vec5 {x : M}
    (slots : Fin 5 -> TangentSpace I x) :
    slots = vec5 (I := I) (slots 0) (slots 1) (slots 2) (slots 3) (slots 4) := by
  funext q
  fin_cases q <;> rfl

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covariant_derivative_preserves_output_skew
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (x : M)
    (hskew : ∀ y : M, Rm04OutputSkewAt (I := I) (Rm04 y)) :
    ∀ W Y Z U : TangentSpace I x,
      (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X Rm04 x) (vec4 (I := I) W Y Z U) =
        - (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov X Rm04 x) (vec4 (I := I) W Y U Z) := by
  intro W Y Z U
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hperm : ∀ y : M, ∀ slots : Fin 4 -> TangentSpace I y,
      Rm04 y slots = (-1 : Real) * Rm04 y (fun q : Fin 4 => slots (σ q)) := by
    intro y slots
    rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => slots (σ q))]
    rw [slots4_eq_vec4 (I := I) slots]
    have h := hskew y (slots 0) (slots 1) (slots 2) (slots 3)
    simpa [σ, vec4, Equiv.swap_apply_def] using h
  have h := nabla0SFun_perm (I := I)
    cov X Rm04 x σ (-1 : Real) hperm (vec4 (I := I) W Y Z U)
  rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => vec4 (I := I) W Y Z U (σ q))] at h
  simpa [σ, vec4, Equiv.swap_apply_def] using h

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covariant_derivative_preserves_input_skew
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (x : M)
    (hskew : ∀ y : M, ∀ W Y Z U : TangentSpace I y,
      Rm04 y (vec4 (I := I) Y W Z U) =
        -Rm04 y (vec4 (I := I) W Y Z U)) :
    ∀ W Y Z U : TangentSpace I x,
      (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X Rm04 x) (vec4 (I := I) Y W Z U) =
        - (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov X Rm04 x) (vec4 (I := I) W Y Z U) := by
  intro W Y Z U
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hperm : ∀ y : M, ∀ slots : Fin 4 -> TangentSpace I y,
      Rm04 y slots = (-1 : Real) * Rm04 y (fun q : Fin 4 => slots (σ q)) := by
    intro y slots
    rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => slots (σ q))]
    rw [slots4_eq_vec4 (I := I) slots]
    have h := hskew y (slots 1) (slots 0) (slots 2) (slots 3)
    simpa [σ, vec4, Equiv.swap_apply_def] using h
  have h := nabla0SFun_perm (I := I)
    cov X Rm04 x σ (-1 : Real) hperm (vec4 (I := I) Y W Z U)
  rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => vec4 (I := I) Y W Z U (σ q))] at h
  simpa [σ, vec4, Equiv.swap_apply_def] using h

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covariant_derivative_preserves_pair_symmetry
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (x : M)
    (hpair : ∀ y : M, ∀ W Y Z U : TangentSpace I y,
      Rm04 y (vec4 (I := I) W Y Z U) =
        Rm04 y (vec4 (I := I) Z U W Y)) :
    ∀ W Y Z U : TangentSpace I x,
      (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X Rm04 x) (vec4 (I := I) W Y Z U) =
        (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov X Rm04 x) (vec4 (I := I) Z U W Y) := by
  intro W Y Z U
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have hperm : ∀ y : M, ∀ slots : Fin 4 -> TangentSpace I y,
      Rm04 y slots = (1 : Real) * Rm04 y (fun q : Fin 4 => slots (σ q)) := by
    intro y slots
    rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => slots (σ q))]
    rw [slots4_eq_vec4 (I := I) slots]
    have h := hpair y (slots 0) (slots 1) (slots 2) (slots 3)
    simpa [σ, vec4, Equiv.swap_apply_def] using h
  have h := nabla0SFun_perm (I := I)
    cov X Rm04 x σ (1 : Real) hperm (vec4 (I := I) W Y Z U)
  rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => vec4 (I := I) W Y Z U (σ q))] at h
  simpa [σ, vec4, Equiv.swap_apply_def] using h

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem levi_civita_covariant_riemann_symmetries
    (g : SmoothRiemannianMetric I M)
    {x : M} :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    NablaRmSymmAt (I := I) nablaRm04 := by
  classical
  dsimp [NablaRmSymmAt]
  constructor
  · intro A W X Y Z
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let hcov1 :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have hsymm :=
      covariant_derivative_preserves_output_skew (I := I) cov Asec Rm04 x
        (fun y =>
          DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
            (I := I) g Rm04
            (DifferentialGeometry.Geometry.Curvature.rm04Section_realizes
              (I := I) g cov hcov) (x := y))
        W X Y Z
    have hleft :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) W X Y Z)
    have hright :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) W X Z Y)
    rw [← hAsec]
    rw [show vec5 (I := I) (Asec x) W X Y Z =
        Fin.cons (Asec x) (vec4 (I := I) W X Y Z) by
        rw [finCons_vec4_eq_vec5]]
    rw [show vec5 (I := I) (Asec x) W X Z Y =
        Fin.cons (Asec x) (vec4 (I := I) W X Z Y) by
        rw [finCons_vec4_eq_vec5]]
    rw [hleft, hright]
    exact hsymm
  constructor
  · intro A W X Y Z
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have hsymm :=
      covariant_derivative_preserves_input_skew (I := I) cov Asec Rm04 x
        (fun y =>
          DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
            (I := I) g Rm04
            (DifferentialGeometry.Geometry.Curvature.rm04Section_realizes
              (I := I) g cov hcov) (x := y))
        W X Y Z
    have hleft :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) X W Y Z)
    have hright :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) W X Y Z)
    rw [← hAsec]
    rw [show vec5 (I := I) (Asec x) X W Y Z =
        Fin.cons (Asec x) (vec4 (I := I) X W Y Z) by
        rw [finCons_vec4_eq_vec5]]
    rw [show vec5 (I := I) (Asec x) W X Y Z =
        Fin.cons (Asec x) (vec4 (I := I) W X Y Z) by
        rw [finCons_vec4_eq_vec5]]
    rw [hleft, hright]
    exact hsymm
  · intro A W X Y Z
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let hcov1 :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have hsymm :=
      covariant_derivative_preserves_pair_symmetry (I := I) cov Asec Rm04 x
        (fun y =>
          DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
            (I := I) g Rm04
            (DifferentialGeometry.Geometry.Curvature.rm04Section_realizes
              (I := I) g cov hcov) (x := y))
        W X Y Z
    have hleft :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) W X Y Z)
    have hright :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) Y Z W X)
    rw [← hAsec]
    rw [show vec5 (I := I) (Asec x) W X Y Z =
        Fin.cons (Asec x) (vec4 (I := I) W X Y Z) by
        rw [finCons_vec4_eq_vec5]]
    rw [show vec5 (I := I) (Asec x) Y Z W X =
        Fin.cons (Asec x) (vec4 (I := I) Y Z W X) by
        rw [finCons_vec4_eq_vec5]]
    rw [hleft, hright]
    exact hsymm

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem levi_civita_second_bianchi
    (g : SmoothRiemannianMetric I M)
    {x : M} :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    SecondBianchiAt (I := I) nablaRm04 := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let hcov1 :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  dsimp [SecondBianchiAt]
  intro A X Y Z W
  obtain ⟨Asec, hAsec, hcovA⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x A
  obtain ⟨Xsec, hXsec, hcovX⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x X
  obtain ⟨Ysec, hYsec, hcovY⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x Y
  obtain ⟨Zsec, hZsec, hcovZ⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x Z
  obtain ⟨Wsec, hWsec, hcovW⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x W
  let Rsec : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    ⟨fun p : M =>
      connectionRiemannCurvatureField (I := I) cov
        (fun q : M => Xsec q) (fun q : M => Ysec q)
        (fun q : M => Zsec q) p,
      by
        intro p
        exact DifferentialGeometry.Geometry.Curvature.CovariantDerivative.curvField_contMDiffAt
          (I := I) cov hcov Xsec Ysec Zsec p⟩
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
      (I := I) g
  have term_eq
      (D : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _))
      (D0 : TangentSpace I x) (hD : D x = D0)
      (P Q R : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _))
      (hcovP : ∀ V : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _), (cov (fun p => P p) x) (V x) = 0)
      (hcovQ : ∀ V : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _), (cov (fun p => Q p) x) (V x) = 0)
      (hcovR : ∀ V : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _), (cov (fun p => R p) x) (V x) = 0) :
      nablaRm04 (vec5 (I := I) D0 (P x) (Q x) (R x) W) =
        g.inner x W
          (curvCovDerivOpAt (I := I) cov D P Q R x) := by
    let Rcurv : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _) :=
      ⟨fun p : M =>
        connectionRiemannCurvatureField (I := I) cov
          (fun q : M => P q) (fun q : M => Q q) (fun q : M => R q) p,
        by
          intro p
          exact DifferentialGeometry.Geometry.Curvature.CovariantDerivative.curvField_contMDiffAt
            (I := I) cov hcov P Q R p⟩
    have htotal :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov D Rm04 x (vec4 (I := I) (P x) (Q x) (R x) W)
    have heval :=
      nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) cov D
        (fun a : Fin 4 =>
          match a with
          | ⟨0, _⟩ => P
          | ⟨1, _⟩ => Q
          | ⟨2, _⟩ => R
          | ⟨3, _⟩ => Wsec)
        Rm04 x
    have hderiv :
        mvfderiv (I := I)
            (fun p : M =>
              Rm04 p
                (fun a : Fin 4 =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) p))
            x (D x) =
          g.inner x W ((cov (fun p : M => Rcurv p) x) (D x)) := by
      have hfun :
          (fun p : M =>
              Rm04 p
                (fun a : Fin 4 =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) p)) =
            fun p : M => g.inner p (Wsec p) (Rcurv p) := by
        funext p
        change Rm04 p
            (vec4 (I := I) (P p) (Q p) (R p) (Wsec p)) =
          g.inner p (Wsec p)
            (connectionRiemannCurvatureField (I := I) cov
              (fun q : M => P q) (fun q : M => Q q) (fun q : M => R q) p)
        exact
          DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section_apply_smooth
            (I := I) g cov hcov P Q R Wsec p
      have hWmd : MDiffAt (T% fun p : M => Wsec p) x :=
        (Wsec.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
      have hRmd : MDiffAt (T% fun p : M => Rcurv p) x :=
        (Rcurv.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
      have hmetric :=
        DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
          (I := I) (x := x) hmc (D x) hWmd hRmd
      rw [hfun]
      rw [hmetric]
      rw [hcovW D]
      simp [hWsec]
    have hcorr :
        (∑ a : Fin 4,
          Rm04 x
            (Function.update
              (fun b : Fin 4 =>
                (match b with
                  | ⟨0, _⟩ => P
                  | ⟨1, _⟩ => Q
                  | ⟨2, _⟩ => R
                  | ⟨3, _⟩ => Wsec) x) a
              ((cov
                (fun p : M =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) p) x) (D x)))) = 0 := by
      rw [Fin.sum_univ_four]
      simp [hcovW D, hcovP D, hcovQ D, hcovR D, tensor0S_update_zero]
    have hop :
        curvCovDerivOpAt (I := I) cov D P Q R x =
          (cov (fun p : M => Rcurv p) x) (D x) := by
      let Z0 : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) := 0
      let DP : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) :=
        ⟨fun p : M => (cov (fun q : M => P q) p) (D p), by
          intro p
          exact
            CovariantDerivative.cov_smooth_apply_contMDiffAt
            (I := I) cov hcov D P p⟩
      let DQ : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) :=
        ⟨fun p : M => (cov (fun q : M => Q q) p) (D p), by
          intro p
          exact
            CovariantDerivative.cov_smooth_apply_contMDiffAt
            (I := I) cov hcov D Q p⟩
      let DR : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) :=
        ⟨fun p : M => (cov (fun q : M => R q) p) (D p), by
          intro p
          exact
            CovariantDerivative.cov_smooth_apply_contMDiffAt
            (I := I) cov hcov D R p⟩
      have hzero_first
          (U V T : ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M -> Type _)) (hU : U x = 0) :
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x = 0 := by
        let Φ : ((p : M) -> TangentSpace I p) -> TangentSpace I x := fun X =>
          connectionRiemannCurvatureField (I := I) cov
            X (fun p : M => V p) (fun p : M => T p) x
        have hTens : TensorialAt I E Φ x :=
          CovariantDerivative.connectionRiemannCurvatureField_tensorial_left
            (I := I) cov hcov V T x
        have hUmd : MDiffAt (T% fun p : M => U p) x :=
          (U.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
        have hZmd : MDiffAt (T% fun p : M => Z0 p) x :=
          (Z0.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
        calc
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x
              = Φ (fun p : M => Z0 p) := by
                exact TensorialAt.pointwise (I := I) (F := E) hTens hUmd hZmd hU
          _ = 0 := by
                have hZ0 : (fun p : M => Z0 p) =
                    (0 : (p : M) → TangentSpace I p) := by
                  funext p
                  rfl
                change Φ (fun p : M => Z0 p) = 0
                rw [hZ0]
                exact TensorialAt.zero (I := I) (F := E) hTens
      have hzero_mid
          (U V T : ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M -> Type _)) (hV : V x = 0) :
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x = 0 := by
        let Φ : ((p : M) -> TangentSpace I p) -> TangentSpace I x := fun Y =>
          connectionRiemannCurvatureField (I := I) cov
            (fun p : M => U p) Y (fun p : M => T p) x
        have hTens : TensorialAt I E Φ x :=
          CovariantDerivative.connectionRiemannCurvatureField_tensorial_middle
            (I := I) cov hcov U T x
        have hVmd : MDiffAt (T% fun p : M => V p) x :=
          (V.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
        have hZmd : MDiffAt (T% fun p : M => Z0 p) x :=
          (Z0.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
        calc
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x
              = Φ (fun p : M => Z0 p) := by
                exact TensorialAt.pointwise (I := I) (F := E) hTens hVmd hZmd hV
          _ = 0 := by
                have hZ0 : (fun p : M => Z0 p) =
                    (0 : (p : M) → TangentSpace I p) := by
                  funext p
                  rfl
                change Φ (fun p : M => Z0 p) = 0
                rw [hZ0]
                exact TensorialAt.zero (I := I) (F := E) hTens
      have hzero_right
          (U V T : ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M -> Type _)) (hT : T x = 0) :
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x = 0 := by
        have hcong :=
          CovariantDerivative.connectionRiemannCurvatureField_congr_point
            (I := I) cov hcov U U V V T Z0 rfl rfl hT
        have hz :
            connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => Z0 p) x = 0 := by
          simp only [DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField,
            DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField]
          have hV0 :
              (fun y : M => (cov (fun p : M => Z0 p) y) (V y)) =
                fun y : M => 0 := by
            funext y
            have hzeroCov :
                cov (fun p : M => Z0 p) y = 0 := by
              change cov (0 : (p : M) -> TangentSpace I p) y = 0
              exact cov.isCovariantDerivativeOnUniv.zero
            simp [hzeroCov]
          have hU0 :
              (fun y : M => (cov (fun p : M => Z0 p) y) (U y)) =
                fun y : M => 0 := by
            funext y
            have hzeroCov :
                cov (fun p : M => Z0 p) y = 0 := by
              change cov (0 : (p : M) -> TangentSpace I p) y = 0
              exact cov.isCovariantDerivativeOnUniv.zero
            simp [hzeroCov]
          rw [hV0, hU0]
          have hzeroCov :
              cov (fun y : M => (0 : TangentSpace I y)) x = 0 := by
            change cov (0 : (y : M) -> TangentSpace I y) x = 0
            exact cov.isCovariantDerivativeOnUniv.zero
          have hzeroCovZ :
              cov (fun p : M => Z0 p) x = 0 := by
            change cov (0 : (p : M) -> TangentSpace I p) x = 0
            exact cov.isCovariantDerivativeOnUniv.zero
          rw [hzeroCov]
          rw [hzeroCovZ]
          simp
        exact hcong.trans hz
      have hDPx : DP x = 0 := by
        change (cov (fun q : M => P q) x) (D x) = 0
        exact hcovP D
      have hDQx : DQ x = 0 := by
        change (cov (fun q : M => Q q) x) (D x) = 0
        exact hcovQ D
      have hDRx : DR x = 0 := by
        change (cov (fun q : M => R q) x) (D x) = 0
        exact hcovR D
      have hPterm :
          connectionRiemannCurvatureField (I := I) cov
            (fun p : M => (cov (fun q : M => P q) p) (D p))
            (fun p : M => Q p) (fun p : M => R p) x = 0 := by
        change connectionRiemannCurvatureField (I := I) cov
          (fun p : M => DP p) (fun p : M => Q p) (fun p : M => R p) x = 0
        exact hzero_first DP Q R hDPx
      have hQterm :
          connectionRiemannCurvatureField (I := I) cov
            (fun p : M => P p)
            (fun p : M => (cov (fun q : M => Q q) p) (D p))
            (fun p : M => R p) x = 0 := by
        change connectionRiemannCurvatureField (I := I) cov
          (fun p : M => P p) (fun p : M => DQ p) (fun p : M => R p) x = 0
        exact hzero_mid P DQ R hDQx
      have hRterm :
          connectionRiemannCurvatureField (I := I) cov
            (fun p : M => P p) (fun p : M => Q p)
            (fun p : M => (cov (fun q : M => R q) p) (D p)) x = 0 := by
        change connectionRiemannCurvatureField (I := I) cov
          (fun p : M => P p) (fun p : M => Q p) (fun p : M => DR p) x = 0
        exact hzero_right P Q DR hDRx
      have hRcurvFun : (fun p : M => Rcurv p) =
          fun p : M => connectionRiemannCurvatureField (I := I) cov
            (fun q : M => P q) (fun q : M => Q q) (fun q : M => R q) p := rfl
      unfold curvCovDerivOpAt
      rw [hPterm, hQterm, hRterm, sub_zero, sub_zero, sub_zero]
      exact congrArg (fun S : (p : M) → TangentSpace I p => (cov S x) (D x))
        hRcurvFun.symm
    calc
      nablaRm04 (vec5 (I := I) D0 (P x) (Q x) (R x) W)
          =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov D Rm04 x (vec4 (I := I) (P x) (Q x) (R x) W) := by
            rw [← hD]
            rw [show vec5 (I := I) (D x) (P x) (Q x) (R x) W =
                Fin.cons (D x) (vec4 (I := I) (P x) (Q x) (R x) W) by
                rw [finCons_vec4_eq_vec5]]
            exact htotal
      _ =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov D Rm04 x
            (fun a : Fin 4 =>
              (match a with
                | ⟨0, _⟩ => P
                | ⟨1, _⟩ => Q
                | ⟨2, _⟩ => R
                | ⟨3, _⟩ => Wsec) x) := by
            rw [show vec4 (I := I) (P x) (Q x) (R x) W =
                (fun a : Fin 4 =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) x) by
                funext a
                fin_cases a <;> simp [hWsec, vec4, DifferentialGeometry.Geometry.Curvature.vec4]]
      _ =
          mvfderiv (I := I)
            (fun p : M =>
              Rm04 p
                (fun a : Fin 4 =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) p))
            x (D x) -
          (∑ a : Fin 4,
            Rm04 x
              (Function.update
                (fun b : Fin 4 =>
                  (match b with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) x) a
                ((cov
                  (fun p : M =>
                    (match a with
                      | ⟨0, _⟩ => P
                      | ⟨1, _⟩ => Q
                      | ⟨2, _⟩ => R
                      | ⟨3, _⟩ => Wsec) p) x) (D x)))) := heval
      _ = g.inner x W ((cov (fun p : M => Rcurv p) x) (D x)) := by
            rw [hderiv, hcorr]
            simp
      _ = g.inner x W (curvCovDerivOpAt (I := I) cov D P Q R x) := by
            rw [hop]
  have h1 :
      nablaRm04 (vec5 (I := I) A X Y Z W) =
        g.inner x W (curvCovDerivOpAt (I := I) cov Asec Xsec Ysec Zsec x) := by
    simpa [hXsec, hYsec, hZsec] using
      term_eq Asec A hAsec Xsec Ysec Zsec hcovX hcovY hcovZ
  have h2 :
      nablaRm04 (vec5 (I := I) X Y A Z W) =
        g.inner x W (curvCovDerivOpAt (I := I) cov Xsec Ysec Asec Zsec x) := by
    simpa [hAsec, hYsec, hZsec] using
      term_eq Xsec X hXsec Ysec Asec Zsec hcovY hcovA hcovZ
  have h3 :
      nablaRm04 (vec5 (I := I) Y A X Z W) =
        g.inner x W (curvCovDerivOpAt (I := I) cov Ysec Asec Xsec Zsec x) := by
    simpa [hAsec, hXsec, hZsec] using
      term_eq Ysec Y hYsec Asec Xsec Zsec hcovA hcovX hcovZ
  have hb :=
    curvSecondBianchi (I := I) cov hcov
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isTorsionFree (I := I)
        g)
      Asec Xsec Ysec Zsec x
  have hinner :
      g.inner x W
        (curvCovDerivOpAt (I := I) cov Asec Xsec Ysec Zsec x +
          curvCovDerivOpAt (I := I) cov Xsec Ysec Asec Zsec x +
            curvCovDerivOpAt (I := I) cov Ysec Asec Xsec Zsec x) = 0 := by
    rw [hb]
    simp
  rw [h1, h2, h3]
  simpa [add_assoc] using hinner

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem levi_civita_ricci_section_eq_riemann_trace
    (g : SmoothRiemannianMetric I M) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    Ric = metricTraceCovariantFourField (I := I) (M := M) g Rm04 := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm13 : Tensor13Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm13Section (I := I) (M := M) cov
      hcov
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  have hRic13 : ricciTensorRealizesRm13Trace (I := I) Ric Rm13 := by
    intro y
    simp [Ric, Rm13,
      (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection_eq_trace
        (I := I) (M := M) cov hcov y)]
  have hRm13 : rm13RealizesConnection (I := I) cov Rm13 := by
    simpa [Rm13] using
      (rm13Section_realizes (I := I) (M := M) (cov := cov) (hcov := hcov))
  have hRm04 : rm04RealizesConnection (I := I) g cov Rm04 := by
    simpa [Rm04] using
      (rm04Section_realizes (I := I) (M := M) g (cov := cov) (hcov := hcov))
  let _ := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 2
  dsimp
  apply ContMDiffSection.ext
  intro y
  let basis := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) y
  let gInv : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent (I := I) g y k
        l (extChartAt I y y)
  have hinv :
      MetricInverseInBasis (I := I) (M := M) g y basis gInv := by
    simpa [basis, gInv] using
      (Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) g y)
  have hLower :
      Rm04LowersRm13At (I := I) g y (Rm13 y) (Rm04 y) :=
    rm04LowersRm13At_of_realizes (I := I) g cov Rm13 Rm04 hRm13 hRm04 y
  have hTrace :
      RicciRealizesRm04FirstTraceAt (I := I) (Ric y) (Rm04 y) gInv basis := by
    exact ricciFirstTraceAt_of_rm13_section (I := I) g basis gInv hinv
      Ric Rm13 Rm04 hRic13 hLower
  apply ext0S_basis (I := I) basis
  intro slots
  have hslots :
      (fun a : Fin 2 => basis (slots a)) =
        vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> simp [DifferentialGeometry.Geometry.Curvature.vec2]
  rw [component0S_apply, component0S_apply]
  rw [hslots]
  calc
    Ric y (vec2 (I := I) (basis (slots 0)) (basis (slots 1)))
        =
      ∑ i : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
        ∑ j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
          gInv i j *
            Rm04 y (vec4 (I := I) (basis i) (basis (slots 0))
              (basis (slots 1)) (basis j)) := by
        simpa using hTrace (slots 0) (slots 1)
    _ =
      metricTraceFirstTwo0SAt (I := I) g
        ((Rm04 y).domDomCongr covariantFourTracePerm)
        (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) := by
        rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        congr 1
    _ =
      metricTraceCovariantFourField (I := I) (M := M) g Rm04 y
        (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) := by
        simp [metricTraceFirstTwo0STensor_apply, metricTraceFirstTwo0SAt]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem levi_civita_covariant_ricci_eq_riemann_trace
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  dsimp
  intro A B C
  have hRicField : Ric = metricTraceCovariantFourField (I := I) (M := M) g Rm04 := by
    simpa [cov, hcov, Rm04, Ric] using
      (levi_civita_ricci_section_eq_riemann_trace (I := I) (M := M) g)
  have htrace :=
    nabla_metricTraceCovariantFourField (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) g)
      Rm04 basis gInv hinv A B C
  simpa [cov, hcov, Rm04, Ric, nablaRm04, nablaRic, hRicField,
    finCons_vec4_eq_vec5] using htrace

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem levi_civita_second_covariant_ricci_eq_riemann_trace
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B C D : TangentSpace I x) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I)
        (M := M) cov hcov
    let nablaRm04 :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          4 cov hcov Rm04)
    let nabla2Rm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        5 cov nablaRm04 x
    let nablaRic :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov Ric)
    let nabla2Ric :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaRic x
    nabla2Ric (vec4 (I := I) A B C D) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nabla2Rm04
          (Fin.cons A (vec5 (I := I) B (basis i) C D (basis j))) := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I)
      (M := M) cov hcov
  let nablaRm04 :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        4 cov hcov Rm04)
  let nabla2Rm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov nablaRm04 x
  let nablaRic :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        2 cov hcov Ric)
  let nabla2Ric :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 cov nablaRic x
  let rmPerm : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) covariantFourTracePerm Rm04
  let nablaRmPerm : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2 + 1) :=
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (frontExtendEquiv covariantFourTracePerm) nablaRm04
  let traceInput : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (3 + 2) :=
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (traceNablaShuffle 2) nablaRmPerm
  let traceNablaRm : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
    metricTraceFirstTwoField (I := I) (M := M) g traceInput
  have hRm : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov Rm04 nablaRm04 := by
    exact totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) 4 cov Rm04 _
  have hRmPerm : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov rmPerm nablaRmPerm := by
    exact totalNabla0SRealizes_domDomCongr (I := I) cov covariantFourTracePerm
      Rm04 nablaRm04 hRm
  have hTrace : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov
        (metricTraceFirstTwoField (I := I) (M := M) g rmPerm) traceNablaRm := by
    exact nablaRealizes_metricTraceFirstTwo (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) g)
      rmPerm nablaRmPerm hRmPerm
  have hTraceField :
      metricTraceFirstTwoField (I := I) (M := M) g rmPerm =
        metricTraceCovariantFourField (I := I) (M := M) g Rm04 := by
    apply ContMDiffSection.ext
    intro y
    rfl
  have hRicField : Ric = metricTraceCovariantFourField (I := I) (M := M) g Rm04 := by
    simpa [cov, hcov, Rm04, Ric] using
      (levi_civita_ricci_section_eq_riemann_trace (I := I) (M := M) g)
  have hTraceRic : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Ric traceNablaRm := by
    rw [hRicField, ← hTraceField]
    exact hTrace
  have hCanRic : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Ric nablaRic := by
    exact totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) 2 cov Ric _
  have hnablaRic : nablaRic = traceNablaRm :=
    totalNabla0SRealizes_unique (I := I) hCanRic hTraceRic
  have hmain :
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          3 cov nablaRic x (Fin.cons A (vec3 (I := I) B C D)) =
        ∑ i : Idx, ∑ j : Idx,
          gInv i j * nabla2Rm04
            (Fin.cons A (vec5 (I := I) B (basis i) C D (basis j))) := by
    rw [hnablaRic]
    rw [show traceNablaRm = metricTraceFirstTwoField (I := I) (M := M) g traceInput
      from rfl]
    rw [nabla_metricTraceFirstTwo0S (s := 3) (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) g)
      traceInput basis gInv hinv A (vec3 (I := I) B C D)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    apply congrArg (fun z : Real => gInv i j * z)
    dsimp [traceInput]
    rw [totalNabla0SFun_domDomCongr (I := I)]
    rw [Tensor0SSpace.domDomCongr_apply]
    dsimp [nablaRmPerm]
    rw [totalNabla0SFun_domDomCongr (I := I)]
    rw [Tensor0SSpace.domDomCongr_apply]
    let e : Equiv.Perm (Fin 6) :=
      (frontExtendEquiv (frontExtendEquiv covariantFourTracePerm)).trans
        (frontExtendEquiv (traceNablaShuffle 2))
    change nabla2Rm04
        ((Fin.cons A (metricTraceInput (I := I) (basis i) (basis j)
          (vec3 (I := I) B C D))) ∘ e) = _
    apply congrArg nabla2Rm04
    funext q
    fin_cases q
    · simp only [Function.comp_apply]
      change A = A
      rfl
    · simp only [Function.comp_apply]
      change B = B
      rfl
    · simp only [Function.comp_apply]
      change basis i = basis i
      rfl
    · simp only [Function.comp_apply]
      change C = C
      rfl
    · simp only [Function.comp_apply]
      change D = D
      rfl
    · simp only [Function.comp_apply]
      change basis j = basis j
      rfl
  simpa [cov, hcov, Rm04, Ric, nablaRm04, nabla2Rm04, nablaRic, nabla2Ric,
    metricTrace_finCons_vec3_eq_vec4] using hmain

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem levi_civita_second_covariant_riemann_symmetries
    (g : SmoothRiemannianMetric I M)
    {x : M} :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let nablaRm04 :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          4 cov hcov Rm04)
    let nabla2Rm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        5 cov nablaRm04 x
    (∀ A B X Y Z W : TangentSpace I x,
        nabla2Rm04 (Fin.cons A (vec5 (I := I) B X Y Z W)) =
          -nabla2Rm04 (Fin.cons A (vec5 (I := I) B X Y W Z))) ∧
      (∀ A B X Y Z W : TangentSpace I x,
        nabla2Rm04 (Fin.cons A (vec5 (I := I) B Y X Z W)) =
          -nabla2Rm04 (Fin.cons A (vec5 (I := I) B X Y Z W))) ∧
        ∀ A B X Y Z W : TangentSpace I x,
          nabla2Rm04 (Fin.cons A (vec5 (I := I) B X Y Z W)) =
            nabla2Rm04 (Fin.cons A (vec5 (I := I) B Z W X Y)) := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let nablaRm04 :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        4 cov hcov Rm04)
  let nabla2Rm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov nablaRm04 x
  dsimp
  constructor
  · intro A B X Y Z W
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective ![0, 1, 2, 4, 3] (by decide)
    have hperm : ∀ y : M, ∀ slots : Fin 5 -> TangentSpace I y,
        nablaRm04 y slots =
          (-1 : Real) * nablaRm04 y (fun q : Fin 5 => slots (σ q)) := by
      intro y slots
      rw [slots5_eq_vec5 (I := I) (fun q : Fin 5 => slots (σ q))]
      rw [slots5_eq_vec5 (I := I) slots]
      have h := (levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := y)).1
        (slots 0) (slots 1) (slots 2) (slots 3) (slots 4)
      simpa [nablaRm04, totalNabla0S_apply, σ, vec5, Equiv.ofBijective] using h
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have h := nabla0SFun_perm (I := I)
      cov Asec nablaRm04 x σ (-1 : Real) hperm
        (vec5 (I := I) B X Y Z W)
    rw [slots5_eq_vec5 (I := I)
      (fun q : Fin 5 => vec5 (I := I) B X Y Z W (σ q))] at h
    have hleft := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B X Y Z W)
    have hright := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B X Y W Z)
    rw [← hAsec]
    rw [hleft, hright]
    simpa [σ, vec5, Equiv.ofBijective] using h
  constructor
  · intro A B X Y Z W
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective ![0, 2, 1, 3, 4] (by decide)
    have hperm : ∀ y : M, ∀ slots : Fin 5 -> TangentSpace I y,
        nablaRm04 y slots =
          (-1 : Real) * nablaRm04 y (fun q : Fin 5 => slots (σ q)) := by
      intro y slots
      rw [slots5_eq_vec5 (I := I) (fun q : Fin 5 => slots (σ q))]
      rw [slots5_eq_vec5 (I := I) slots]
      have h := (levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := y)).2.1
        (slots 0) (slots 2) (slots 1) (slots 3) (slots 4)
      simpa [nablaRm04, totalNabla0S_apply, σ, vec5, Equiv.ofBijective] using h
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have h := nabla0SFun_perm (I := I)
      cov Asec nablaRm04 x σ (-1 : Real) hperm
        (vec5 (I := I) B Y X Z W)
    rw [slots5_eq_vec5 (I := I)
      (fun q : Fin 5 => vec5 (I := I) B Y X Z W (σ q))] at h
    have hleft := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B Y X Z W)
    have hright := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B X Y Z W)
    rw [← hAsec]
    rw [hleft, hright]
    simpa [σ, vec5, Equiv.ofBijective] using h
  · intro A B X Y Z W
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective ![0, 3, 4, 1, 2] (by decide)
    have hperm : ∀ y : M, ∀ slots : Fin 5 -> TangentSpace I y,
        nablaRm04 y slots =
          (1 : Real) * nablaRm04 y (fun q : Fin 5 => slots (σ q)) := by
      intro y slots
      rw [slots5_eq_vec5 (I := I) (fun q : Fin 5 => slots (σ q))]
      rw [slots5_eq_vec5 (I := I) slots]
      have h := (levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := y)).2.2
        (slots 0) (slots 1) (slots 2) (slots 3) (slots 4)
      simpa [nablaRm04, totalNabla0S_apply, σ, vec5, Equiv.ofBijective] using h
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have h := nabla0SFun_perm (I := I)
      cov Asec nablaRm04 x σ (1 : Real) hperm
        (vec5 (I := I) B X Y Z W)
    rw [slots5_eq_vec5 (I := I)
      (fun q : Fin 5 => vec5 (I := I) B X Y Z W (σ q))] at h
    have hleft := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B X Y Z W)
    have hright := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B Z W X Y)
    rw [← hAsec]
    rw [hleft, hright]
    simpa [σ, vec5, Equiv.ofBijective] using h

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem levi_civita_bianchi_trace_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    SecondBianchiAt (I := I) nablaRm04 ∧
      NablaRmSymmAt (I := I) nablaRm04 ∧
        NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  have hSecond : SecondBianchiAt (I := I) nablaRm04 := by
    simpa [cov, hcov, Rm04, nablaRm04] using
      levi_civita_second_bianchi (I := I) (M := M) g (x := x)
  have hSymm : NablaRmSymmAt (I := I) nablaRm04 := by
    simpa [cov, hcov, Rm04, nablaRm04] using
      levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := x)
  have hTrace : NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic := by
    simpa [cov, hcov, Rm04, Ric, nablaRm04, nablaRic] using
      levi_civita_covariant_ricci_eq_riemann_trace (I := I) (M := M) g basis gInv hinv
  exact ⟨hSecond, hSymm, hTrace⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem levi_civita_bianchi_scalar_trace_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let scalar : M -> Real :=
      fun y => metricTracePair0SAt (I := I) g (Ric y)
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    let dScalar := differential1FormFun (I := I) scalar x
    SecondBianchiAt (I := I) nablaRm04 ∧
      NablaRmSymmAt (I := I) nablaRm04 ∧
        NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic ∧
          DScalarTraceAt (I := I) basis gInv nablaRic dScalar := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real :=
    fun y => metricTracePair0SAt (I := I) g (Ric y)
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  let dScalar := differential1FormFun (I := I) scalar x
  have hcore :
      SecondBianchiAt (I := I) nablaRm04 ∧
        NablaRmSymmAt (I := I) nablaRm04 ∧
          NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic := by
    simpa [cov, hcov, Rm04, Ric, nablaRm04, nablaRic] using
      levi_civita_bianchi_trace_identities (I := I) (M := M) g basis gInv hinv
  have hscalar :
      DScalarTraceAt (I := I) basis gInv nablaRic dScalar := by
    simpa [cov, hcov, Ric, scalar, nablaRic, dScalar] using
      scalar_curvature_differential_eq_ricci_trace (I := I) (M := M) g basis gInv hinv
  exact ⟨hcore.1, hcore.2.1, hcore.2.2, hscalar⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem exists_levi_civita_bianchi_trace_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
    let hcov :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let scalar : M -> Real :=
      fun y => metricTracePair0SAt (I := I) g (Ric y)
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    let dScalar := differential1FormFun (I := I) scalar x
    ∃ nablaRm04 :
        Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x,
      SecondBianchiAt (I := I) nablaRm04 ∧
        NablaRmSymmAt (I := I) nablaRm04 ∧
          NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic ∧
            DScalarTraceAt (I := I) basis gInv nablaRic dScalar := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real :=
    fun y => metricTracePair0SAt (I := I) g (Ric y)
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  refine ⟨nablaRm04, ?_⟩
  simpa [cov, hcov, Rm04, Ric, scalar, nablaRm04] using
    levi_civita_bianchi_scalar_trace_identities (I := I) (M := M) g basis gInv hinv

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Curvature/Sections.lean ======
