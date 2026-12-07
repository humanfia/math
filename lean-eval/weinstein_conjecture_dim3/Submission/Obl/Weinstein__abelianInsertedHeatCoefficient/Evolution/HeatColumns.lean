-- Adapted from this LOT tree, o008/x0024 at a1bfcad, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/HeatColumns.lean.
import Submission.Lib.FramedHeatTrace
import Submission.Obl.Weinstein__hessianSpectralWindows.PhysicalSections
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.SpatialKernels

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatColumns

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open MeasureTheory Set SpatialKernels
open scoped Manifold ContDiff Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c}
  {r t : ℝ} {u : Configuration I M} (m : Modes g r u t)

/-- The smooth eigenvectors in every physical eigenbasis satisfy the weak equation. -/
theorem weak_mode (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (i : m.carrier) :
    WeakEigen g r u t (m.ev i) (m.basis i) := by
  let v := ofSmooth g (m.eigen i).1
  let T := operator g hu r t
  have hT : T v = m.ev i • v := Module.End.mem_eigenspace_iff.mp
    ((mem_eigenspace_iff g hu r t (m.ev i) v).mpr (m.eigen i))
  have hv : physicalEquiv g (v : L2 g) = m.basis i := by
    rw [physicalEquiv_coe]
    exact Lp.ext ((smoothAsLp_ae g v).trans (m.represents i).symm)
  rw [← hv,← weakFirst_iff g hu r t (m.ev i)]
  intro w
  simp only [UniformSpace.Completion.inner_coe]
  change inner ℝ v (T w) = m.ev i * inner ℝ v w
  rw [← operator_symmetric g hu r t v w,hT,real_inner_smul_left]

/-- Testing the squared Hessian against a smooth physical mode produces the
square of its eigenvalue, including the zero eigenspace. -/
theorem square_mode (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (i : m.carrier)
    (w : M → Variation) (hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w) :
    (∫ x, inner ℝ (m.basis i x) (fiberEquiv (hessian g r u t (hessian g r u t w) x)) ∂g.vol) =
      (m.ev i)^2 * ∫ x, inner ℝ (m.basis i x) (fiberEquiv (w x)) ∂g.vol := by
  have h := weak_mode m hu i
  rw [h _ (HessianEnergy.hessian_smooth g hu r t hw),h w hw]
  ring

/-- The smooth, everywhere defined representative of a physical eigenbasis vector. -/
def representative (i : m.carrier) : C(M,Fiber) :=
  ⟨fun x => fiberEquiv (i.val x),fiberEquiv.continuous.comp (m.eigen i).1.continuous⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] in
theorem representative_ae (i : m.carrier) : (m.basis i : SectionL2 g) =ᵐ[g.vol] representative m i :=
  m.represents i

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- The test section obtained by fixing a kernel center and an output vector. -/
def column (K : C(M × M,Fiber →L[ℝ] Z)) (y : M) (z : Z) (x : M) : Variation :=
  fiberEquiv.symm ((K (y,x)).adjoint z)

/-- The residual is the sum of the time derivative and the squared Hessian in
the spatial variable, tested on every vector at each column center. -/
structure Residual (g : Background a c) (r : ℝ) (u : Configuration I M) (t : ℝ)
    (K dK R : C(M × M,Fiber →L[ℝ] Z)) : Prop where
  smooth : ∀ y z, ContMDiff I 𝓘(ℝ,Variation) ∞ (column K y z)
  equation : ∀ y z x, (R (y,x)).adjoint z = (dK (y,x)).adjoint z +
    fiberEquiv (hessian g r u t (hessian g r u t (column K y z)) x)

variable [SecondCountableTopology M] [IsFiniteMeasure g.vol]

omit [FiniteDimensional ℝ E] in
private theorem kernel_pair (K : C(M × M,Fiber →L[ℝ] Z)) (i : m.carrier) (y : M) (z : Z) :
    inner ℝ z (applyKernel g.vol K (representative m i) y) =
      ∫ x, inner ℝ (m.basis i x) ((K (y,x)).adjoint z) ∂g.vol := by
  have hi : Integrable (fun x : M => K (y,x) (representative m i x)) g.vol := (((K.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
    (representative m i).continuous)).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  change inner ℝ z (∫ x, K (y,x) (representative m i x) ∂g.vol) = _
  rw [← integral_inner hi z]
  apply integral_congr_ae
  filter_upwards [representative_ae m i] with x hx
  rw [hx,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]

/-- The adjoint rows of a smooth trial kernel obey the inhomogeneous heat
equation for the actual physical Hessian eigenvalues. -/
theorem row_identity (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    {K dK R : C(M × M,Fiber →L[ℝ] Z)} (h : Residual g r u t K dK R) (i : m.carrier) :
    applyKernel g.vol dK (representative m i) =
      applyKernel g.vol R (representative m i) - (m.ev i)^2 • applyKernel g.vol K (representative m i) := by
  apply ContinuousMap.ext
  intro y
  apply ext_inner_left ℝ
  intro z
  change inner ℝ z (applyKernel g.vol dK (representative m i) y) =
    inner ℝ z (applyKernel g.vol R (representative m i) y - (m.ev i)^2 • applyKernel g.vol K (representative m i) y)
  rw [inner_sub_right,real_inner_smul_right,kernel_pair,kernel_pair,kernel_pair]
  have hi (L : C(M × M,Fiber →L[ℝ] Z)) : Integrable (fun x => inner ℝ (m.basis i x) ((L (y,x)).adjoint z)) g.vol := by
    have hc : Continuous (fun x : M => inner ℝ (representative m i x) ((L (y,x)).adjoint z)) := (representative m i).continuous.inner
      ((ContinuousLinearMap.adjoint.continuous.comp (L.continuous.comp (continuous_const.prodMk continuous_id))).clm_apply
        (continuous_const (y := z)))
    exact (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).congr
      ((representative_ae m i).symm.mono (fun x hx => congrArg (fun f => inner ℝ f ((L (y,x)).adjoint z)) hx))
  let f := column K y z
  let H₂ := hessian g r u t (hessian g r u t f)
  have h₂i : Integrable (fun x => inner ℝ (m.basis i x) (fiberEquiv (H₂ x))) g.vol := by
    apply ((hi R).sub (hi dK)).congr
    apply Filter.Eventually.of_forall
    intro x
    change inner ℝ _ ((R (y,x)).adjoint z) - inner ℝ _ ((dK (y,x)).adjoint z) = _
    rw [h.equation y z x,inner_add_right]; abel
  have heq : (∫ x, inner ℝ (m.basis i x) ((R (y,x)).adjoint z) ∂g.vol) =
      (∫ x, inner ℝ (m.basis i x) ((dK (y,x)).adjoint z) ∂g.vol) +
      ∫ x, inner ℝ (m.basis i x) (fiberEquiv (H₂ x)) ∂g.vol := by
    rw [← integral_add (hi dK) h₂i]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change inner ℝ _ ((R (y,x)).adjoint z) = _; rw [h.equation y z x,inner_add_right])
  have he := square_mode m hu i f (h.smooth y z)
  simp only [f,column,ContinuousLinearEquiv.apply_symm_apply] at he
  rw [heq]
  change _ = _ + (∫ x, inner ℝ (m.basis i x) (fiberEquiv (hessian g r u t (hessian g r u t (column K y z)) x)) ∂g.vol) - _
  rw [he,add_sub_cancel_right]

private theorem map_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {K : ℝ → X} {dK : X} {s : ℝ}
    (hd : HasDerivAt K dK s) : HasDerivAt (L ∘ K) (L dK) s := L.hasFDerivAt.comp_hasDerivAt s hd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Differentiating the trial kernel for positive times gives the strong L²
evolution required by the scalar heat propagator on each physical eigenmode. -/
theorem row_derivative (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (K : ℝ → C(M × M,Fiber →L[ℝ] Z)) {s : ℝ} (dK R : C(M × M,Fiber →L[ℝ] Z))
    (hd : HasDerivAt K dK s) (h : Residual g r u t (K s) dK R) (i : m.carrier) :
    let v := representative m i
    let z := fun q => ContinuousMap.toLp 2 g.vol ℝ (applyKernel g.vol (K q) v)
    HasDerivAt z (ContinuousMap.toLp 2 g.vol ℝ (applyKernel g.vol R v) - (m.ev i)^2 • z s) s := by
  let v := representative m i
  let L := (ContinuousMap.toLp (E := Z) 2 g.vol ℝ).comp (integrateKernel g.vol v)
  have hder := map_derivative (X := C(M × M,Fiber →L[ℝ] Z)) (Y := Lp Z 2 g.vol) L hd
  change HasDerivAt _ (L R-(m.ev i)^2 • L (K s)) s
  have heq : L dK = L R-(m.ev i)^2 • L (K s) := by
    change ContinuousMap.toLp 2 g.vol ℝ (applyKernel g.vol dK v) = _
    rw [row_identity m hu h i,map_sub,map_smul]; rfl
  exact heq ▸ hder


end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatColumns
