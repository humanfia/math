-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Potential.lean, DifferentialGeometry/Tensor/Exterior/Cotangent.lean, DifferentialGeometry/Geometry/Connection/ExteriorDerivative.lean, DifferentialGeometry/Tensor/Exterior/Poincare.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Subbundle.lean, DifferentialGeometry/Geometry/Connection/ParallelLine.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Submission.DG.Analysis.Calculus.Derivative.ParametricIntervalIntegral
import Submission.DG.Tensor.Exterior.Exact
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Submission.DG.Geometry.Connection.TensorNabla.Differentiability.Cotangent
import Submission.DG.Bundle.Frame
import Submission.DG.Bundle.SmoothSubbundle.Basic
import Submission.DG.Geometry.Connection.Subbundle
import Submission.DG.Geometry.Connection.ParallelTransport.Kernel
import Submission.DG.Geometry.Comparison.Variation.Covariant.ChainRule
import Submission.DG.Geometry.Comparison.Variation.Curve.PrescribedTangentInOpenSet
import Submission.DG.Geometry.Comparison.Variation.FirstVariation.Basic
import Submission.DG.Geometry.Curvature.Riemann.Basic.Field

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Potential.lean ======
section


noncomputable section

open MeasureTheory Set
open scoped Interval

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialPotential (omega : E → E →L[ℝ] ℝ) (x0 x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, omega (x0 + t • (x - x0)) (x - x0)

private def radialPotentialIntegrandFDeriv
    (omega : E → E →L[ℝ] ℝ) (x0 x : E) (t : ℝ) : E →L[ℝ] ℝ :=
  (omega (x0 + t • (x - x0))).comp (ContinuousLinearMap.id ℝ E) +
    ((fderiv ℝ omega (x0 + t • (x - x0))).comp
      (t • ContinuousLinearMap.id ℝ E)).flip (x - x0)

private theorem radialPotentialIntegrand_hasFDerivAt
    {omega : E → E →L[ℝ] ℝ}
    (x0 x : E) (t : ℝ) :
    DifferentiableAt ℝ omega (x0 + t • (x - x0)) →
    HasFDerivAt (fun y => omega (x0 + t • (y - x0)) (y - x0))
      (radialPotentialIntegrandFDeriv omega x0 x t) x := by
  intro homega
  have hinner : HasFDerivAt (fun y : E => x0 + t • (y - x0))
      (t • ContinuousLinearMap.id ℝ E) x := by
    convert (hasFDerivAt_id x).sub_const x0 |>.const_smul t |>.const_add x0 using 1
    ext v
    simp
  have houter : HasFDerivAt omega (fderiv ℝ omega (x0 + t • (x - x0)))
      (x0 + t • (x - x0)) := homega.hasFDerivAt
  have hc := houter.comp x hinner
  have hv : HasFDerivAt (fun y : E => y - x0) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x0
  exact hc.clm_apply hv

private theorem radialPotentialIntegrandFDeriv_continuous
    {omega : E → E →L[ℝ] ℝ} {V : Set E} (hV : IsOpen V)
    (homega : ContDiffOn ℝ 1 omega V) (x0 x : E)
    (hsegment : ∀ t ∈ Set.Icc (0 : ℝ) 1, x0 + t • (x - x0) ∈ V) :
    ContinuousOn (fun t => radialPotentialIntegrandFDeriv omega x0 x t)
      (Set.Icc (0 : ℝ) 1) := by
  unfold radialPotentialIntegrandFDeriv
  have hline : Continuous fun t : ℝ => x0 + t • (x - x0) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hfd : ContinuousOn (fun t => fderiv ℝ omega (x0 + t • (x - x0)))
      (Set.Icc (0 : ℝ) 1) :=
    (homega.continuousOn_fderiv_of_isOpen hV le_rfl).comp hline.continuousOn hsegment
  have hcomp : ContinuousOn (fun t =>
      (fderiv ℝ omega (x0 + t • (x - x0))).comp
        (t • ContinuousLinearMap.id ℝ E)) (Set.Icc (0 : ℝ) 1) :=
    hfd.clm_comp (continuous_id.smul continuous_const).continuousOn
  have hflip : ContinuousOn (fun t =>
      ((fderiv ℝ omega (x0 + t • (x - x0))).comp
        (t • ContinuousLinearMap.id ℝ E)).flip) (Set.Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn hcomp
  have homegaLine : ContinuousOn (fun t => omega (x0 + t • (x - x0)))
      (Set.Icc (0 : ℝ) 1) :=
    homega.continuousOn.comp hline.continuousOn hsegment
  exact (homegaLine.clm_comp continuousOn_const).add
    (hflip.clm_apply continuousOn_const)

theorem radialPotential_hasFDerivAt
    {omega : E → E →L[ℝ] ℝ} {V : Set E} (hV : IsOpen V)
    (homega : ContDiffOn ℝ 1 omega V) {x0 x : E}
    (hsegment : ∀ t ∈ Set.Icc (0 : ℝ) 1, x0 + t • (x - x0) ∈ V)
    (hsymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v w : E,
      fderiv ℝ omega (x0 + t • (x - x0)) v w =
        fderiv ℝ omega (x0 + t • (x - x0)) w v) :
    HasFDerivAt (radialPotential omega x0) (omega x) x := by
  let line : E × ℝ → E := fun p => x0 + p.2 • (p.1 - x0)
  have hline : ContDiff ℝ 1 line := by
    have hconst : ContDiff ℝ 1 (fun _p : E × ℝ => x0) := contDiff_const
    have hfst : ContDiff ℝ 1 (fun p : E × ℝ => p.1) := contDiff_fst
    have hsnd : ContDiff ℝ 1 (fun p : E × ℝ => p.2) := contDiff_snd
    exact hconst.add (hsnd.smul (hfst.sub hconst))
  have hopen : IsOpen (line ⁻¹' V) := hV.preimage hline.continuous
  have hslice : ({x} : Set E) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ line ⁻¹' V := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact hsegment t ht
  obtain ⟨U, S, hU, hS, hxU, hIS, hUS⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hslice
  let f : E → ℝ → ℝ := fun y t => omega (x0 + t • (y - x0)) (y - x0)
  have hf : ContDiffOn ℝ 1 (fun p : E × ℝ => f p.1 p.2) (U ×ˢ S) := by
    have hconst : ContDiff ℝ 1 (fun _p : E × ℝ => x0) := contDiff_const
    have hfst : ContDiff ℝ 1 (fun p : E × ℝ => p.1) := contDiff_fst
    have hdiff : ContDiff ℝ 1 (fun p : E × ℝ => p.1 - x0) := hfst.sub hconst
    have homegaComp : ContDiffOn ℝ 1 (omega ∘ line) (U ×ˢ S) :=
      homega.comp hline.contDiffOn hUS
    simpa only [f, line, Function.comp_apply] using homegaComp.clm_apply hdiff.contDiffOn
  have hmain := hasFDerivAt_paramInt f U hU 0 1 S hS
    (fun t ht => hIS (by simpa [Set.uIcc_of_le zero_le_one] using ht))
    x (hxU (Set.mem_singleton x)) hf
  have hderiv : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y : E => f y t) x) =
      ∫ t in (0 : ℝ)..1, radialPotentialIntegrandFDeriv omega x0 x t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using ht
    have homegaAt : DifferentiableAt ℝ omega (x0 + t • (x - x0)) :=
      (homega.contDiffAt (hV.mem_nhds (hsegment t htIcc))).differentiableAt one_ne_zero
    exact (radialPotentialIntegrand_hasFDerivAt x0 x t homegaAt).fderiv
  rw [hderiv] at hmain
  have hintegral :
      (∫ t in (0 : ℝ)..1, radialPotentialIntegrandFDeriv omega x0 x t) = omega x := by
    apply ContinuousLinearMap.ext
    intro v
    let instRealNorm : NormedAddCommGroup ℝ := Real.normedAddCommGroup
    let instRealSpace : NormedSpace ℝ ℝ := RCLike.toInnerProductSpaceReal.toNormedSpace
    have hradialCont :=
      radialPotentialIntegrandFDeriv_continuous hV homega x0 x hsegment
    have hradialCont' : ContinuousOn
        (fun t => radialPotentialIntegrandFDeriv omega x0 x t)
        (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using hradialCont
    rw [ContinuousLinearMap.intervalIntegral_apply hradialCont'.intervalIntegrable]
    let q : ℝ → ℝ := fun t => t • omega (x0 + t • (x - x0)) v
    have hcont : ContinuousOn (fun t => radialPotentialIntegrandFDeriv omega x0 x t v)
        (Set.uIcc (0 : ℝ) 1) :=
      hradialCont'.clm_apply continuousOn_const
    have hqraw (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        @HasDerivAt ℝ _ ℝ instRealNorm.toAddCommGroup instRealSpace.toModule _ _ q
          (omega (x0 + t • (x - x0)) v +
            t • ((fderiv ℝ omega (x0 + t • (x - x0))) (x - x0)) v) t := by
      have hinner : HasDerivAt (fun s : ℝ => x0 + s • (x - x0)) (x - x0) t := by
        convert ((hasDerivAt_id t).smul_const (x - x0)).const_add x0 using 1 <;> simp
      have homegaAt : DifferentiableAt ℝ omega (x0 + t • (x - x0)) :=
        (homega.contDiffAt (hV.mem_nhds (hsegment t ht))).differentiableAt one_ne_zero
      have hmap := homegaAt.hasFDerivAt.comp_hasDerivAt t hinner
      have hvalue : HasDerivAt (fun s => omega (x0 + s • (x - x0)) v)
          (((fderiv ℝ omega (x0 + t • (x - x0))) (x - x0)) v) t := by
        simpa using hmap.clm_apply (hasDerivAt_const t v)
      convert (hasDerivAt_id t).smul hvalue using 1
      · ext s
        rfl
      · simp only [id_eq, one_smul, add_comm]
    have hqderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        @HasDerivAt ℝ _ ℝ instRealNorm.toAddCommGroup instRealSpace.toModule _ _ q
          (radialPotentialIntegrandFDeriv omega x0 x t v) t := by
      intro t ht
      convert hqraw t ht using 1
      simp only [radialPotentialIntegrandFDeriv, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.flip_apply, smul_apply, map_smul,
        hsymm t ht v (x - x0)]
    have hmem (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using ht
    have hftc : (∫ t in (0 : ℝ)..1, radialPotentialIntegrandFDeriv omega x0 x t v) =
        q 1 - q 0 := by
      apply @intervalIntegral.integral_eq_sub_of_hasDerivAt ℝ instRealNorm instRealSpace
      · intro t ht
        exact hqderiv t (hmem t ht)
      · exact hcont.intervalIntegrable
    rw [hftc]
    simp [q]
  rw [hintegral] at hmain
  exact hmain

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Potential.lean ======

-- ====== begin DifferentialGeometry/Tensor/Exterior/Cotangent.lean ======
section


noncomputable section

open Bundle Set ContinuousAlternatingMap Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle

namespace DifferentialGeometry
namespace DifferentialForm

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def ofCotangent
    (theta : ∀ x : M, TangentSpace I x →L[Real] Real)
    (htheta : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun x : M => TotalSpace.mk' (E →L[Real] Real) x (theta x))) :
    DifferentialForm I M 1 :=
  ⟨fun x => ContinuousAlternatingMap.ofSubsingleton Real (TangentSpace I x) Real
      (0 : Fin 1) (theta x), by
    intro x₀
    let ea := trivializationAt (E [⋀^Fin 1]→L[Real] Real)
      (Bundle.continuousAlternatingMap Real (Fin 1) E (TangentSpace I) Real
        (Bundle.Trivial M Real)) x₀
    let ec := trivializationAt (E →L[Real] Real)
      (fun x : M => TangentSpace I x →L[Real] Real) x₀
    rw [Bundle.Trivialization.contMDiffAt_section_iff ea
      (mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[Real] Real)
        (Bundle.continuousAlternatingMap Real (Fin 1) E (TangentSpace I) Real
          (Bundle.Trivial M Real)) x₀)]
    have hc : ContMDiffAt I 𝓘(Real, E →L[Real] Real) ∞
        (fun x : M => (ec ⟨x, theta x⟩).2) x₀ :=
      (Bundle.Trivialization.contMDiffAt_section_iff ec
        (mem_baseSet_trivializationAt (E →L[Real] Real)
          (fun x : M => TangentSpace I x →L[Real] Real) x₀)).mp (htheta x₀)
    let L := (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := Real) (E := E) (F := Real) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
    have hL : ContDiff Real ∞ L := L.contDiff
    have hcomp : ContMDiffAt I 𝓘(Real, E [⋀^Fin 1]→L[Real] Real) ∞
        (fun x : M => L ((ec ⟨x, theta x⟩).2)) x₀ :=
      hL.contMDiff.contMDiffAt.comp x₀ hc
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [ea.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[Real] Real)
          (Bundle.continuousAlternatingMap Real (Fin 1) E (TangentSpace I) Real
            (Bundle.Trivial M Real)) x₀),
      ec.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (E →L[Real] Real)
          (fun x : M => TangentSpace I x →L[Real] Real) x₀)] with x hxa hxc
    rw [continuousAlternatingMap_trivializationAt_apply]
    ext v
    rw [hom_trivializationAt_apply]
    simp [L, ContinuousLinearMap.inCoordinates]
  ⟩

@[simp]
theorem ofCotangent_apply
    (theta : ∀ x : M, TangentSpace I x →L[Real] Real)
    (htheta : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun x : M => TotalSpace.mk' (E →L[Real] Real) x (theta x)))
    (x : M) (v : Fin 1 → TangentSpace I x) :
    ofCotangent theta htheta x v = theta x (v 0) := rfl

end DifferentialForm
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Tensor/Exterior/Cotangent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ExteriorDerivative.lean ======
section


noncomputable section

open Bundle Set ContinuousAlternatingMap Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle

namespace DifferentialGeometry
namespace DifferentialForm

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem extend_eq_symmL
    (x : M) (v : TangentSpace I x) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    FiberBundle.extend E v y =
      (trivializationAt E (TangentSpace I) x).symmL Real y
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  unfold FiberBundle.extend
  rw [e.symmL_apply hy, e.apply_eq_prod_continuousLinearEquivAt Real x hx v]
  apply congrArg (e.symm y)
  exact congrFun (e.coe_continuousLinearEquivAt_eq (R := Real) hx) v

set_option backward.isDefEq.respectTransparency false in
private theorem mlieBracket_extend_extend_eq_zero
    (x : M) (v w : TangentSpace I x) :
    VectorField.mlieBracket I (FiberBundle.extend E v) (FiberBundle.extend E w) x = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply]
  let e := trivializationAt E (TangentSpace I) x
  let vE := e.continuousLinearMapAt Real x v
  let wE := e.continuousLinearMapAt Real x w
  have hleft :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E v) (Set.range I) =ᶠ[nhdsWithin (extChartAt I x x) (Set.range I)]
        fun _ : E => vE := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    simp only [VectorField.mpullbackWithin_apply]
    have hysrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target hy
    have hybase : (extChartAt I x).symm y ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hysrc
    rw [extend_eq_symmL (I := I) x v hybase]
    rw [TangentBundle.symmL_trivializationAt hysrc]
    rw [(extChartAt I x).right_inv hy]
    exact ContinuousLinearMap.IsInvertible.inverse_apply_self
      (isInvertible_mfderivWithin_extChartAt_symm (I := I) hy) vE
  have hright :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E w) (Set.range I) =ᶠ[nhdsWithin (extChartAt I x x) (Set.range I)]
        fun _ : E => wE := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    simp only [VectorField.mpullbackWithin_apply]
    have hysrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target hy
    have hybase : (extChartAt I x).symm y ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hysrc
    rw [extend_eq_symmL (I := I) x w hybase]
    rw [TangentBundle.symmL_trivializationAt hysrc]
    rw [(extChartAt I x).right_inv hy]
    exact ContinuousLinearMap.IsInvertible.inverse_apply_self
      (isInvertible_mfderivWithin_extChartAt_symm (I := I) hy) wE
  have hleft' :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E v) (Set.range I) =ᶠ[
            nhdsWithin (extChartAt I x x)
              ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I)]
        fun _ : E => vE := by
    simpa using hleft
  have hright' :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E w) (Set.range I) =ᶠ[
            nhdsWithin (extChartAt I x x)
              ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I)]
        fun _ : E => wE := by
    simpa using hright
  rw [Filter.EventuallyEq.lieBracketWithin_vectorField_eq_of_mem hleft' hright' (by simp)]
  change (mfderiv I 𝓘(Real, E) (extChartAt I x) x).inverse
    (VectorField.lieBracketWithin Real (fun _ : E => vE) (fun _ : E => wE)
      ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x)) = 0
  rw [show VectorField.lieBracketWithin Real (fun _ : E => vE) (fun _ : E => wE)
      ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x) = 0 by
    simp [VectorField.lieBracketWithin]]
  exact ContinuousLinearMap.map_zero _

omit [IsManifold I ∞ M] in
private theorem mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq
    [BoundarylessManifold I M]
    {f : M → Real} {φ : E → Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hφ : writtenInExtChartAt I 𝓘(Real, Real) x f =ᶠ[nhds (extChartAt I x x)] φ)
    (v : TangentSpace I x) :
    mvfderiv (I := I) f x v = fderiv Real φ (extChartAt I x x) v := by
  rw [mvfderiv_apply_eq_fderivWithin_writtenInExtChartAt (I := I) hf]
  have hzint : extChartAt I x x ∈ interior (Set.range I) := by
    exact interior_mono (extChartAt_target_subset_range x)
      ((ModelWithCorners.isInteriorPoint_iff (I := I)).mp
        (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x)))
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hzint)]
  rw [hφ.fderiv_eq]
  rfl

private def cotangentLocalRep
    (theta : ∀ x : M, TangentSpace I x →L[Real] Real)
    (htheta : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun x : M => TotalSpace.mk' (E →L[Real] Real) x (theta x)))
    (x : M) : E → E [⋀^Fin 1]→L[Real] Real := fun z =>
  (trivializationAt (E [⋀^Fin 1]→L[Real] Real)
    (Bundle.continuousAlternatingMap Real (Fin 1) E (TangentSpace I) Real
      (Bundle.Trivial M Real)) x
    ⟨(extChartAt I x).symm z, ofCotangent theta htheta ((extChartAt I x).symm z)⟩).2

private theorem cotangentLocalRep_apply_const_eventuallyEq
    [BoundarylessManifold I M]
    (theta : ∀ x : M, TangentSpace I x →L[Real] Real)
    (htheta : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun x : M => TotalSpace.mk' (E →L[Real] Real) x (theta x)))
    (x : M) (w : TangentSpace I x) :
    writtenInExtChartAt I 𝓘(Real, Real) x
        (fun y : M => theta y (FiberBundle.extend E w y)) =ᶠ[
          nhds (extChartAt I x x)]
      fun z => cotangentLocalRep theta htheta x z
        (fun _ : Fin 1 =>
          (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x w) := by
  have hzint : extChartAt I x x ∈ interior ((extChartAt I x).target) :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).mp
      (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  filter_upwards [mem_interior_iff_mem_nhds.mp hzint] with z hz
  have hysrc : (extChartAt I x).symm z ∈ (extChartAt I x).source :=
    (extChartAt I x).map_target hz
  have hybase : (extChartAt I x).symm z ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa [extChartAt_source] using hysrc
  simp only [writtenInExtChartAt, Function.comp_apply]
  rw [show FiberBundle.extend E w ((extChartAt I x).symm z) =
      (trivializationAt E (TangentSpace I) x).symmL Real ((extChartAt I x).symm z)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x w) by
    exact extend_eq_symmL (I := I) x w hybase]
  unfold cotangentLocalRep
  rw [continuousAlternatingMap_trivializationAt_apply]
  change theta ((extChartAt I x).symm z)
      ((trivializationAt E (TangentSpace I) x).symmL Real ((extChartAt I x).symm z)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x w)) =
    theta ((extChartAt I x).symm z)
      ((trivializationAt E (TangentSpace I) x).symmL Real ((extChartAt I x).symm z)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x w))
  rfl

private theorem exteriorDerivative_ofCotangent_apply_eq_mvfderiv_sub
    [BoundarylessManifold I M]
    (theta : ∀ x : M, TangentSpace I x →L[Real] Real)
    (htheta : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun x : M => TotalSpace.mk' (E →L[Real] Real) x (theta x)))
    (x : M) (v w : TangentSpace I x) :
    exteriorDerivative (ofCotangent theta htheta) x ![v, w] =
      mvfderiv (I := I) (fun y : M => theta y (FiberBundle.extend E w y)) x v -
        mvfderiv (I := I) (fun y : M => theta y (FiberBundle.extend E v y)) x w := by
  let alpha := ofCotangent theta htheta
  let e := trivializationAt E (TangentSpace I) x
  let ed := trivializationAt (E [⋀^Fin 2]→L[Real] Real)
    (Bundle.continuousAlternatingMap Real (Fin 2) E (TangentSpace I) Real
      (Bundle.Trivial M Real)) x
  have he : e.continuousLinearMapAt Real x = ContinuousLinearMap.id Real E := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (by simp)]
    apply ContinuousLinearMap.ext
    intro u
    exact tangentCoordChange_self (I := I) (x := x) (z := x) (by simp)
  let vE : E := e.continuousLinearMapAt Real x v
  let wE : E := e.continuousLinearMapAt Real x w
  have hvE : vE = v := by
    change e.continuousLinearMapAt Real x v = v
    rw [he]
    rfl
  have hwE : wE = w := by
    change e.continuousLinearMapAt Real x w = w
    rw [he]
    rfl
  have hstep : exteriorDerivativeAt alpha x ![v, w] =
      (ed ⟨x, exteriorDerivativeAt alpha x⟩).2 ![vE, wE] := by
    rw [continuousAlternatingMap_trivializationAt_apply]
    change exteriorDerivativeAt alpha x ![v, w] =
      exteriorDerivativeAt alpha x (e.symmL Real x ∘ ![vE, wE])
    apply congrArg (exteriorDerivativeAt alpha x)
    funext i
    fin_cases i
    · simpa [vE] using (Trivialization.symmL_continuousLinearMapAt
        (R := Real) e (mem_baseSet_trivializationAt E (TangentSpace I) x) v).symm
    · simpa [wE] using (Trivialization.symmL_continuousLinearMapAt
        (R := Real) e (mem_baseSet_trivializationAt E (TangentSpace I) x) w).symm
  have hloc := exteriorDerivative_localRepresentation (IM := I) (M := M)
    (α := alpha) (x₀ := x) (x := x) (mem_extChartAt_source x)
    (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  have hloc' : (ed ⟨x, exteriorDerivativeAt alpha x⟩).2 =
      extDeriv (cotangentLocalRep theta htheta x) (extChartAt I x x) := by
    change (ed ⟨x, exteriorDerivativeAt alpha x⟩).2 =
      extDeriv (cotangentLocalRep theta htheta x) (extChartAt I x x) at hloc
    exact hloc
  have hzint : extChartAt I x x ∈ interior (extChartAt I x).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).mp
      (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  have hrep : DifferentiableAt Real (cotangentLocalRep theta htheta x)
      (extChartAt I x x) := by
    exact ((localRep_contDiffOn alpha x).contDiffAt
      (mem_interior_iff_mem_nhds.mp hzint)).differentiableAt (by simp)
  have hremove₀ : (Fin.removeNth (n := 1) 0 ![vE, wE]) = fun _ : Fin 1 => wE := by
    funext i
    fin_cases i
    rfl
  have hremove₁ : (Fin.removeNth (n := 1) 1 ![vE, wE]) = fun _ : Fin 1 => vE := by
    funext i
    fin_cases i
    rfl
  have heventw := cotangentLocalRep_apply_const_eventuallyEq theta htheta x w
  have heventv := cotangentLocalRep_apply_const_eventuallyEq theta htheta x v
  change writtenInExtChartAt I 𝓘(Real, Real) x
      (fun y : M => theta y (FiberBundle.extend E w y)) =ᶠ[nhds (extChartAt I x x)]
        fun z => cotangentLocalRep theta htheta x z (fun _ : Fin 1 => wE) at heventw
  change writtenInExtChartAt I 𝓘(Real, Real) x
      (fun y : M => theta y (FiberBundle.extend E v y)) =ᶠ[nhds (extChartAt I x x)]
        fun z => cotangentLocalRep theta htheta x z (fun _ : Fin 1 => vE) at heventv
  have htheta' : Geometry.Connection.MDiffAtCotangent theta x := by
    exact (htheta x).mdifferentiableAt (by simp)
  have hpairw : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => theta y (FiberBundle.extend E w y)) x :=
    Geometry.Connection.mdifferentiableAt_pairing htheta'
      (mdifferentiableAt_extend I E w)
  have hpairv : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => theta y (FiberBundle.extend E v y)) x :=
    Geometry.Connection.mdifferentiableAt_pairing htheta'
      (mdifferentiableAt_extend I E v)
  have hderivw := mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq
    hpairw heventw v
  have hderivv := mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq
    hpairv heventv w
  have hderivw' :
      mvfderiv (I := I) (fun y : M => theta y (FiberBundle.extend E w y)) x v =
        fderiv Real (fun z => cotangentLocalRep theta htheta x z
          (fun _ : Fin 1 => wE)) (extChartAt I x x) vE := by
    rw [hvE]
    exact hderivw
  have hderivv' :
      mvfderiv (I := I) (fun y : M => theta y (FiberBundle.extend E v y)) x w =
        fderiv Real (fun z => cotangentLocalRep theta htheta x z
          (fun _ : Fin 1 => vE)) (extChartAt I x x) wE := by
    rw [hwE]
    exact hderivv
  rw [exteriorDerivative_apply, hstep]
  change (ed ⟨x, exteriorDerivativeAt alpha x⟩).2 ![vE, wE] = _
  rw [hloc']
  rw [extDeriv_apply hrep ![vE, wE], Fin.sum_univ_two, hremove₀, hremove₁]
  norm_num
  simpa [sub_eq_add_neg] using congrArg₂ (fun a b : Real => a - b)
    hderivw'.symm hderivv'.symm

theorem exteriorDerivative_ofCotangent_apply
    [BoundarylessManifold I M] [FiniteDimensional Real E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (theta : ∀ x : M, TangentSpace I x →L[Real] Real)
    (htheta : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun x : M => TotalSpace.mk' (E →L[Real] Real) x (theta x)))
    (x : M) (v w : TangentSpace I x) :
    exteriorDerivative (ofCotangent theta htheta) x ![v, w] =
      ((Geometry.Connection.cotangentCov cov).toFun theta x v) w -
        ((Geometry.Connection.cotangentCov cov).toFun theta x w) v +
          theta x (cov.torsion x v w) := by
  rw [exteriorDerivative_ofCotangent_apply_eq_mvfderiv_sub]
  have htheta' : Geometry.Connection.MDiffAtCotangent theta x :=
    (htheta x).mdifferentiableAt (by simp)
  have hpairw := Geometry.Connection.cotangentCov_dualPairing cov htheta'
    (mdifferentiableAt_extend I E w) v
  have hpairv := Geometry.Connection.cotangentCov_dualPairing cov htheta'
    (mdifferentiableAt_extend I E v) w
  simp only [FiberBundle.extend_apply_self] at hpairw hpairv
  rw [hpairw, hpairv]
  have ht := cov.torsion_apply_eq_extend v w
  rw [mlieBracket_extend_extend_eq_zero] at ht
  simp only [FiberBundle.extend_apply_self, sub_zero] at ht
  rw [ht, map_sub]
  ring

theorem isClosed_of_cotangentCov_eq_zero_of_torsion_eq_zero
    [BoundarylessManifold I M] [FiniteDimensional Real E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (theta : ∀ x : M, TangentSpace I x →L[Real] Real)
    (htheta : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun x : M => TotalSpace.mk' (E →L[Real] Real) x (theta x)))
    (hcovtheta : (Geometry.Connection.cotangentCov cov).toFun theta = 0)
    (htorsion : cov.torsion = 0) :
    isClosed (ofCotangent theta htheta) := by
  rw [isClosed]
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro u
  have hu : u = ![u 0, u 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hu, exteriorDerivative_ofCotangent_apply cov theta htheta]
  simp [hcovtheta, htorsion]

end DifferentialForm
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ExteriorDerivative.lean ======

-- ====== begin DifferentialGeometry/Tensor/Exterior/Poincare.lean ======
section


noncomputable section

open Bundle Set ContinuousAlternatingMap Function Filter
open scoped Topology Manifold ContDiff Bundle

namespace DifferentialGeometry
namespace DifferentialForm

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

private theorem oneForm_fderiv_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    (rep : E → E [⋀^Fin 1]→L[Real] Real) (z : E)
    (hrep : DifferentiableAt Real rep z) (hzero : extDeriv rep z = 0) :
    ∀ v w : E,
      fderiv Real (fun y =>
        (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real) (0 : Fin 1)).symm (rep y)) z v w =
        fderiv Real (fun y =>
          (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real) (0 : Fin 1)).symm (rep y)) z w v := by
  let omega : E → E →L[Real] Real :=
    fun y => (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real) (0 : Fin 1)).symm (rep y)
  have homega : HasFDerivAt omega
      ((ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real)
        (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap.comp
        (fderiv Real rep z)) z :=
    (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real)
      (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z
      hrep.hasFDerivAt
  intro v w
  have hext := congrArg (fun L : E [⋀^Fin 2]→L[Real] Real => L ![v, w]) hzero
  rw [extDeriv_apply hrep ![v, w]] at hext
  have hremove0 : (Fin.removeNth (n := 1) 0 ![v, w]) = fun _ : Fin 1 => w := by
    funext i
    fin_cases i
    rfl
  have hremove1 : (Fin.removeNth (n := 1) 1 ![v, w]) = fun _ : Fin 1 => v := by
    funext i
    fin_cases i
    rfl
  rw [Fin.sum_univ_two] at hext
  rw [hremove0, hremove1] at hext
  norm_num at hext
  have heval (u q : E) :
      fderiv Real (fun y => rep y (fun _ : Fin 1 => q)) z u =
        fderiv Real omega z u q := by
    have hfun : (fun y => rep y (fun _ : Fin 1 => q)) = fun y => omega y q := by
      funext y
      simp [omega]
    have hvalue := homega.clm_apply (hasFDerivAt_const q z)
    rw [hfun, hvalue.fderiv, homega.fderiv]
    simp
  rw [heval v w, heval w v] at hext
  exact sub_eq_zero.mp hext

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace Real EM]
  {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners Real EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

private def oneFormLocalRep (alpha : DifferentialForm IM M 1) (x : M) :
    EM → EM [⋀^Fin 1]→L[Real] Real := fun z =>
  (trivializationAt (EM [⋀^Fin 1]→L[Real] Real)
    (Bundle.continuousAlternatingMap Real (Fin 1) EM (TangentSpace IM) Real
      (Bundle.Trivial M Real)) x
    ⟨(extChartAt IM x).symm z, alpha ((extChartAt IM x).symm z)⟩).2

private def oneFormLocalCoeff (alpha : DifferentialForm IM M 1) (x : M) :
    EM → EM →L[Real] Real := fun z =>
  (ofSubsingletonLIE (𝕜 := Real) (E := EM) (F := Real) (0 : Fin 1)).symm
    (oneFormLocalRep alpha x z)

private theorem oneFormLocalCoeff_contDiffOn
    (alpha : DifferentialForm IM M 1) (x : M) :
    ContDiffOn Real ∞ (oneFormLocalCoeff alpha x) (extChartAt IM x).target := by
  let L := (ofSubsingletonLIE (𝕜 := Real) (E := EM) (F := Real)
    (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  have hL : ContDiff Real ∞ L := L.contDiff
  exact hL.comp_contDiffOn ((localRep_contDiffOn alpha x).of_le (by simp))

private theorem oneFormLocalRep_extDeriv_eq_zero
    [BoundarylessManifold IM M] (alpha : DifferentialForm IM M 1)
    (x : M) {z : EM}
    (halpha : exteriorDerivative alpha ((extChartAt IM x).symm z) = 0)
    (hz : z ∈ (extChartAt IM x).target) :
    extDeriv (oneFormLocalRep alpha x) z = 0 := by
  let y := (extChartAt IM x).symm z
  have hy : y ∈ (extChartAt IM x).source := (extChartAt IM x).map_target hz
  have hloc := exteriorDerivative_localRepresentation (IM := IM) (M := M)
    (α := alpha) (x₀ := x) (x := y) hy
    (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := y))
  have hycoord : (extChartAt IM x) y = z := (extChartAt IM x).right_inv hz
  have hzero : exteriorDerivativeAt alpha y = 0 := by
    rw [← exteriorDerivative_apply]
    exact halpha
  have hzero' : exteriorDerivativeAtInterior alpha y
      (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := y)) = 0 := by
    exact hzero
  rw [hycoord] at hloc
  unfold oneFormLocalRep
  rw [← hloc, hzero']
  rw [continuousAlternatingMap_trivializationAt_apply]
  rfl

private theorem oneFormLocalCoeff_fderiv_symm
    [BoundarylessManifold IM M] (alpha : DifferentialForm IM M 1)
    (x : M) {z : EM}
    (halpha : exteriorDerivative alpha ((extChartAt IM x).symm z) = 0)
    (hz : z ∈ interior (extChartAt IM x).target) :
    ∀ v w : EM,
      fderiv Real (oneFormLocalCoeff alpha x) z v w =
        fderiv Real (oneFormLocalCoeff alpha x) z w v := by
  exact oneForm_fderiv_symm (oneFormLocalRep alpha x) z
    (((localRep_contDiffOn alpha x).contDiffAt
      (mem_interior_iff_mem_nhds.mp hz)).differentiableAt (by simp))
    (oneFormLocalRep_extDeriv_eq_zero alpha x halpha (interior_subset hz))

private theorem oneFormLocalCoeff_apply_mvfderiv_extChartAt
    (alpha : DifferentialForm IM M 1) (x : M) {y : M}
    (hy : y ∈ (extChartAt IM x).source) (v : TangentSpace IM y) :
    oneFormLocalCoeff alpha x (extChartAt IM x y)
        (mvfderiv (I := IM) (extChartAt IM x) y v) =
      alpha y (fun _ : Fin 1 => v) := by
  unfold oneFormLocalCoeff oneFormLocalRep
  rw [(extChartAt IM x).left_inv hy]
  let e := ofSubsingletonLIE (𝕜 := Real) (E := EM) (F := Real) (0 : Fin 1)
  let repY : EM [⋀^Fin 1]→L[Real] Real :=
    (trivializationAt (EM [⋀^Fin 1]→L[Real] Real)
    (Bundle.continuousAlternatingMap Real (Fin 1) EM (TangentSpace IM) Real
      (Bundle.Trivial M Real)) x ⟨y, alpha y⟩).2
  let q : EM := mvfderiv (I := IM) (extChartAt IM x) y v
  change (e (e.symm repY)) (fun _ : Fin 1 => q) = alpha y (fun _ : Fin 1 => v)
  rw [e.apply_symm_apply]
  dsimp only [repY]
  rw [continuousAlternatingMap_trivializationAt_apply]
  have hq : q =
      (trivializationAt EM (TangentSpace IM) x).continuousLinearMapAt Real y v := by
    dsimp only [q]
    unfold mvfderiv
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt
      (by simpa [extChartAt_source] using hy)]
    rfl
  rw [hq]
  apply congrArg (alpha y)
  funext i
  exact Trivialization.symmL_continuousLinearMapAt
    (trivializationAt EM (TangentSpace IM) x)
    (by simpa [extChartAt_source] using hy) v

theorem exists_local_potential_of_exteriorDerivative_eq_zero_on
    [BoundarylessManifold IM M]
    (alpha : DifferentialForm IM M 1) (V : Set M) (hVopen : IsOpen V)
    (halpha : ∀ y ∈ V, exteriorDerivative alpha y = 0)
    {x : M} (hxV : x ∈ V) :
    ∃ U : Set M, ∃ f : M → Real,
      And (IsOpen U) (And (x ∈ U) (And (U ⊆ V) (And (f x = 0)
        (And (ContMDiffOn IM 𝓘(Real, Real) ∞ f U)
          (∀ y ∈ U, ∀ v : TangentSpace IM y,
            mvfderiv (I := IM) f y v = alpha y (fun _ : Fin 1 => v)))))) := by
  let z0 : EM := extChartAt IM x x
  have hz0int : z0 ∈ interior (extChartAt IM x).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := IM)).mp
      (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x))
  have hVcoord : (extChartAt IM x).symm ⁻¹' V ∈ nhds z0 := by
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    simpa only [z0, (extChartAt IM x).left_inv (mem_extChartAt_source x)] using
      hVopen.mem_nhds hxV
  have hcoord : Set.inter (interior (extChartAt IM x).target)
      ((extChartAt IM x).symm ⁻¹' V) ∈ nhds z0 :=
    inter_mem (isOpen_interior.mem_nhds hz0int) hVcoord
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcoord
  let B : Set EM := Metric.ball z0 r
  let omega := oneFormLocalCoeff alpha x
  let p : EM → Real := DifferentialGeometry.Analysis.Calculus.radialPotential omega z0
  let U : Set M := (extChartAt IM x).source ∩ (extChartAt IM x) ⁻¹' B
  let f : M → Real := p ∘ extChartAt IM x
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hBsub : B ⊆ interior (extChartAt IM x).target := by
    intro z hz
    exact (hball (by simpa only [B] using hz)).1
  have hBsubV : ∀ z ∈ B, (extChartAt IM x).symm z ∈ V := by
    intro z hz
    exact (hball (by simpa only [B] using hz)).2
  have hsegmentB {z : EM} (hz : z ∈ B) (t : Real)
      (ht : t ∈ Set.Icc (0 : Real) 1) : z0 + t • (z - z0) ∈ B :=
    (convex_ball z0 r).add_smul_sub_mem (Metric.mem_ball_self hr) hz ht
  have hsegment {z : EM} (hz : z ∈ B) (t : Real) (ht : t ∈ Set.Icc (0 : Real) 1) :
      z0 + t • (z - z0) ∈ interior (extChartAt IM x).target := by
    apply hBsub
    exact hsegmentB hz t ht
  have hp (z : EM) (hz : z ∈ B) : HasFDerivAt p (omega z) z := by
    exact DifferentialGeometry.Analysis.Calculus.radialPotential_hasFDerivAt isOpen_interior
      (((oneFormLocalCoeff_contDiffOn alpha x).mono interior_subset).of_le (by simp))
      (fun t ht => hsegment hz t ht)
      (fun t ht v w => oneFormLocalCoeff_fderiv_symm alpha x
        (halpha _ (hBsubV _ (hsegmentB hz t ht))) (hsegment hz t ht) v w)
  have hpSmooth : ContDiffOn Real ∞ p B := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen hBopen]
    refine ⟨fun z hz => (hp z hz).differentiableAt.differentiableWithinAt, ?_⟩
    exact ((oneFormLocalCoeff_contDiffOn alpha x).mono
      (hBsub.trans interior_subset)).congr
      (fun z hz => by simpa only [omega] using (hp z hz).fderiv)
  refine ⟨U, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_extChartAt_preimage' x hBopen
  · refine ⟨mem_extChartAt_source x, ?_⟩
    change extChartAt IM x x ∈ Metric.ball z0 r
    simpa only [z0] using Metric.mem_ball_self hr
  · intro y hy
    rw [← (extChartAt IM x).left_inv hy.1]
    exact hBsubV _ hy.2
  · simp [f, p, DifferentialGeometry.Analysis.Calculus.radialPotential, z0]
  · change ContMDiffOn IM 𝓘(Real, Real) ∞ (p ∘ extChartAt IM x) U
    exact (contMDiffOn_iff_contDiffOn.mpr hpSmooth).comp
      ((contMDiffOn_extChartAt (I := IM) (n := ∞) (x := x)).mono
        (fun y hy => by simpa only [U, extChartAt_source] using hy.1))
      (fun y hy => by simpa only [U] using hy.2)
  · intro y hy v
    have hysrc : y ∈ (extChartAt IM x).source := hy.1
    have hyB : extChartAt IM x y ∈ B := hy.2
    have hpAt := hp (extChartAt IM x y) hyB
    have hchart : MDifferentiableAt IM 𝓘(Real, EM) (extChartAt IM x) y :=
      mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hysrc)
    have hpM : MDifferentiableAt 𝓘(Real, EM) 𝓘(Real, Real) p (extChartAt IM x y) :=
      hpAt.hasMFDerivAt.mdifferentiableAt
    change mvfderiv (I := IM) (p ∘ extChartAt IM x) y v = _
    rw [mvfderiv_comp_apply y hpM hchart v]
    have hmodel :
        mvfderiv (I := 𝓘(Real, EM)) p (extChartAt IM x y)
            (mfderiv IM 𝓘(Real, EM) (extChartAt IM x) y v) =
          omega (extChartAt IM x y)
            (mvfderiv (I := IM) (extChartAt IM x) y v) := by
      unfold mvfderiv
      rw [mfderiv_eq_fderiv, hpAt.fderiv]
      rfl
    rw [hmodel]
    exact oneFormLocalCoeff_apply_mvfderiv_extChartAt alpha x hysrc v

theorem exists_local_potential [BoundarylessManifold IM M]
    (alpha : DifferentialForm IM M 1) (halpha : isClosed alpha) (x : M) :
    ∃ U : Set M, ∃ f : M → Real,
      And (IsOpen U) (And (x ∈ U) (And (f x = 0)
        (And (ContMDiffOn IM 𝓘(Real, Real) ∞ f U)
          (∀ y ∈ U, ∀ v : TangentSpace IM y,
            mvfderiv (I := IM) f y v = alpha y (fun _ : Fin 1 => v))))) := by
  obtain ⟨U, f, hUopen, hxU, hUsub, hfx, hf, hdf⟩ :=
    exists_local_potential_of_exteriorDerivative_eq_zero_on alpha Set.univ isOpen_univ
      (fun y hy => by
        rw [isClosed] at halpha
        simpa using congrArg (fun beta : DifferentialForm IM M 2 => beta y) halpha)
      (Set.mem_univ x)
  exact ⟨U, f, hUopen, hxU, hfx, hf, hdf⟩

end DifferentialForm
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Tensor/Exterior/Poincare.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Subbundle.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Connection

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedSpaceTangentSpace

local instance subbundleTangentT2Space (x : M) : T2Space (TangentSpace I x) :=
  FiberBundle.t2Space E (TangentSpace I) x

local instance subbundleTangentFiberBundle :
    FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

local instance subbundleTangentVectorBundle :
    VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

local instance subbundleTangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem sectionAlongCurve_chartRepAt_differentiableAt
    [I.Boundaryless]
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (s : ∀ y : M, TangentSpace I y) (t : ℝ)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% s) (γ t)) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.chartRepAt
        (I := I) γ (fun r => s (γ r)) t) t := by
  classical
  let α : M := γ t
  let f : E → E :=
    chartESectionRepr (I := I) α (fun x => s x) ∘ (extChartAt I α).symm
  let u : ℝ → E :=
    DifferentialGeometry.Geometry.Riemannian.AlongCurve.chartCurve (I := I) α γ
  have hgood : α ∈ chartLeviCivitaGoodSet (I := I) α :=
    self_mem_chartLeviCivitaGoodSet (I := I) α
  have hf : DifferentiableAt ℝ f (extChartAt I α (γ t)) :=
    differentiableAt_chartE_pullback_of_MDiff (I := I) α hgood
      hs
  have hu : DifferentiableAt ℝ u t := by
    have hchart : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun r => extChartAt I α (γ r)) t :=
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ t))).comp t
        (hγ.contMDiffAt.mdifferentiableAt (by norm_num))
    exact mdifferentiableAt_iff_differentiableAt.mp hchart
  have hcomp : DifferentiableAt ℝ (f ∘ u) t := by
    apply hf.comp t hu
  have hsrc : γ ⁻¹' (extChartAt I α).source ∈ 𝓝 t := by
    apply hγ.continuous.continuousAt.preimage_mem_nhds
    apply (isOpen_extChartAt_source (I := I) α).mem_nhds
    exact mem_extChartAt_source (I := I) α
  have heq : (f ∘ u) =ᶠ[𝓝 t]
      DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.chartRepAt
        (I := I) γ (fun r => s (γ r)) t := by
    filter_upwards [hsrc] with r hr
    simp only [Function.comp_apply, f, u,
      DifferentialGeometry.Geometry.Riemannian.AlongCurve.chartCurve,
      DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.chartRepAt_apply]
    rw [(extChartAt I α).left_inv hr]
    rfl
  exact hcomp.congr_of_eventuallyEq heq.symm

theorem ContMDiffVectorSubbundle.covariantDerivative_eq_zero_on_of_unit_of_rank_eq_one
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : IsParallelSubmoduleFamily g S.fiber)
    (U : Set M) (hU : IsOpen U)
    (s : ∀ y : M, TangentSpace I y)
    (hs : MDifferentiableOn I (I.prod 𝓘(ℝ, E)) (T% s) U)
    (hs_mem : ∀ y ∈ U, s y ∈ S.fiber y)
    (hs_unit : ∀ y ∈ U, g.inner y (s y) (s y) = 1) :
    ∀ y ∈ U, ∀ v : TangentSpace I y,
      (LeviCivita (I := I) g) s y v = 0 := by
  intro y hy v
  obtain ⟨eta, heta, hetaU, heta0, hetaVel⟩ :=
    Riemannian.Variation.exists_smooth_curve y v U hU hy
  subst y
  have heta2 : ContMDiff 𝓘(ℝ, ℝ) I 2 eta :=
    heta.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have h02 : (0 : ℝ) < 2 := by norm_num
  let V : ∀ t, TangentSpace I (eta t) :=
    Riemannian.Variation.parallelTransportSectionOnIcc
      (I := I) g eta heta2 h02 (s (eta 0))
  have hV_mem : ∀ t ∈ Set.Icc (0 : ℝ) 2, V t ∈ S.fiber (eta t) := by
    intro t ht
    exact hS.parallelTransportSectionOnIcc_mem eta heta2 h02
      (hs_mem (eta 0) (hetaU 0)) ht
  have hV0 : V 0 = s (eta 0) := by
    simp [V]
  have hV_unit : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      g.inner (eta t) (V t) (V t) = 1 := by
    intro t ht
    have hinner := Riemannian.Variation.parallel_transport_preserves_inner_product
      (I := I) g eta le_rfl heta2 V V
      (fun r hr => Riemannian.Variation.parallelTransportSectionOnIcc_differentiableAt
        (I := I) g eta heta2 h02 (s (eta 0)) hr)
      (fun r hr => Riemannian.Variation.parallelTransportSectionOnIcc_differentiableAt
        (I := I) g eta heta2 h02 (s (eta 0)) hr)
      (fun r hr => Riemannian.Variation.parallelTransportSectionOnIcc_covDerivAlong
        (I := I) g eta heta2 h02 (s (eta 0)) hr)
      (fun r hr => Riemannian.Variation.parallelTransportSectionOnIcc_covDerivAlong
        (I := I) g eta heta2 h02 (s (eta 0)) hr) t ht
    simpa [V, hs_unit (eta 0) (hetaU 0)] using hinner
  have hsAlongDiff : DifferentiableAt ℝ
      (Riemannian.CovariantDerivativeAlong.chartRepAt
        (I := I) eta (fun t => s (eta t)) 0) 0 :=
    sectionAlongCurve_chartRepAt_differentiableAt
      (I := I) eta (heta2.of_le (by norm_num)) s 0
      ((hs (eta 0) (hetaU 0)).mdifferentiableAt (hU.mem_nhds (hetaU 0)))
  have hVdiff : DifferentiableAt ℝ
      (Riemannian.CovariantDerivativeAlong.chartRepAt (I := I) eta V 0) 0 :=
    Riemannian.Variation.parallelTransportSectionOnIcc_differentiableAt
      (I := I) g eta heta2 h02 (s (eta 0))
      ⟨le_rfl, by norm_num⟩
  have hinnerDeriv := Riemannian.Variation.inner_deriv_at
    (I := I) (by norm_num : (1 : WithTop ℕ∞) ≤ 2) g eta
    (fun t => s (eta t)) V 0 heta2.contMDiffAt hsAlongDiff hVdiff
  have hinner0 : g.inner (eta 0) (s (eta 0)) (V 0) = 1 := by
    rw [hV0]
    exact hs_unit (eta 0) (hetaU 0)
  have hinnerPositive : ∀ᶠ t in nhds (0 : ℝ),
      0 < g.inner (eta t) (s (eta t)) (V t) := by
    apply hinnerDeriv.continuousAt.preimage_mem_nhds (t := Set.Ioi (0 : ℝ))
    rw [hinner0]
    exact Ioi_mem_nhds (by norm_num)
  have hinnerPositiveWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0),
      0 < g.inner (eta t) (s (eta t)) (V t) :=
    hinnerPositive.filter_mono nhdsWithin_le_nhds
  have hltTwo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), t < 2 :=
    (show ∀ᶠ t : ℝ in nhds 0, t < 2 from Iio_mem_nhds h02).filter_mono
      nhdsWithin_le_nhds
  have heqWithin : (fun t => s (eta t)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] V := by
    filter_upwards [hinnerPositiveWithin, hltTwo, self_mem_nhdsWithin]
      with t htpos htlt htge
    have ht : t ∈ Set.Icc (0 : ℝ) 2 := ⟨htge, htlt.le⟩
    have hVunit := hV_unit t ht
    have hsunit := hs_unit (eta t) (hetaU t)
    have hVne : V t ≠ 0 := by
      intro hzero
      rw [hzero] at hVunit
      simp at hVunit
    have hfin : Module.finrank ℝ (S.fiber (eta t)) = 1 := by
      rw [S.finrank_fiber, hSrank]
    have hspan : S.fiber (eta t) = ℝ ∙ V t :=
      eq_span_singleton_of_mem_of_finrank_eq_one hfin
        (hV_mem t ht) hVne
    have hsmem := hs_mem (eta t) (hetaU t)
    rw [hspan, Submodule.mem_span_singleton] at hsmem
    obtain ⟨a, ha⟩ := hsmem
    have haInner : g.inner (eta t) (s (eta t)) (V t) = a := by
      rw [← ha, map_smul, smul_apply, smul_eq_mul, hVunit, mul_one]
    have haPos : 0 < a := by rwa [haInner] at htpos
    have haSq : a * a = 1 := by
      have hscaled : g.inner (eta t) (a • V t) (a • V t) = 1 := by
        simpa only [ha] using hsunit
      simpa only [map_smul, smul_apply, smul_eq_mul, hVunit, mul_one] using hscaled
    have haOne : a = 1 := by nlinarith
    rw [← ha, haOne, one_smul]
  let sRep : ℝ → E := Riemannian.CovariantDerivativeAlong.chartRepAt
    (I := I) eta (fun t => s (eta t)) 0
  let VRep : ℝ → E := Riemannian.CovariantDerivativeAlong.chartRepAt
    (I := I) eta V 0
  have hrepWithin : sRep =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] VRep := by
    filter_upwards [heqWithin] with t ht
    simp only [sRep, VRep]
    rw [Riemannian.CovariantDerivativeAlong.chartRepAt_apply,
      Riemannian.CovariantDerivativeAlong.chartRepAt_apply, ht]
  have hrep0 : sRep 0 = VRep 0 := by
    simp [sRep, VRep, hV0]
  have hderivEq : deriv sRep 0 = deriv VRep 0 := by
    calc
      deriv sRep 0 = derivWithin sRep (Set.Ici 0) 0 :=
        (hsAlongDiff.derivWithin (uniqueDiffWithinAt_Ici 0)).symm
      _ = derivWithin VRep (Set.Ici 0) 0 :=
        hrepWithin.derivWithin_eq hrep0
      _ = deriv VRep 0 := hVdiff.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hcovEq : Riemannian.CovariantDerivativeAlong.covDerivAlong
      (I := I) g eta (fun t => s (eta t)) 0 =
      Riemannian.CovariantDerivativeAlong.covDerivAlong (I := I) g eta V 0 := by
    rw [Riemannian.CovariantDerivativeAlong.covDerivAlong_def,
      Riemannian.CovariantDerivativeAlong.covDerivAlong_def]
    congr 1
    rw [Riemannian.AlongCurve.chartCovDerivAlong_def,
      Riemannian.AlongCurve.chartCovDerivAlong_def]
    rw [show Riemannian.CovariantDerivativeAlong.chartRepAt
        (I := I) eta (fun t => s (eta t)) 0 = sRep by rfl,
      show Riemannian.CovariantDerivativeAlong.chartRepAt (I := I) eta V 0 = VRep by rfl,
      hderivEq, hrep0]
  have hbridge := Riemannian.CovariantDerivativeAlong.covDerivAlong_eq_leviCivita_of_eventuallyEq
    (I := I) g eta 0 ((heta2.of_le (by norm_num)).contMDiffAt)
    ((hs (eta 0) (hetaU 0)).mdifferentiableAt (hU.mem_nhds (hetaU 0))) (hV := by rfl)
  have hLC :
      (LeviCivita (I := I) g) s (eta 0) v =
        Riemannian.CovariantDerivativeAlong.covDerivAlong
          (I := I) g eta (fun t => s (eta t)) 0 := by
    calc
      (LeviCivita (I := I) g) s (eta 0) v =
          (LeviCivita (I := I) g) s (eta 0)
            (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ)) :=
        congrArg ((LeviCivita (I := I) g) s (eta 0)) hetaVel.symm
      _ = Riemannian.CovariantDerivativeAlong.covDerivAlong
          (I := I) g eta (fun t => s (eta t)) 0 := hbridge.symm
  calc
    (LeviCivita (I := I) g) s (eta 0) v =
        Riemannian.CovariantDerivativeAlong.covDerivAlong
          (I := I) g eta (fun t => s (eta t)) 0 := hLC
    _ = Riemannian.CovariantDerivativeAlong.covDerivAlong (I := I) g eta V 0 := hcovEq
    _ = 0 := Riemannian.Variation.parallelTransportSectionOnIcc_covDerivAlong
      (I := I) g eta heta2 h02 (s (eta 0)) ⟨le_rfl, by norm_num⟩

theorem ContMDiffVectorSubbundle.covariantDerivative_eq_zero_of_unit_of_rank_eq_one
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : IsParallelSubmoduleFamily g S.fiber)
    (U : Set M) (hU : IsOpen U)
    (s : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hs_mem : ∀ y ∈ U, s y ∈ S.fiber y)
    (hs_unit : ∀ y ∈ U, g.inner y (s y) (s y) = 1) :
    ∀ y ∈ U, ∀ v : TangentSpace I y,
      (LeviCivita (I := I) g) s y v = 0 := by
  exact ContMDiffVectorSubbundle.covariantDerivative_eq_zero_on_of_unit_of_rank_eq_one
    g S hSrank hS U hU s (s.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
    hs_mem hs_unit

private theorem exists_local_unit_section_of_rank_eq_one
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (x : M) :
    ∃ (U : Set M) (s : Cₛ^∞⟮I; E, TangentSpace I⟯),
      IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, s y ∈ S.fiber y) ∧
      (∀ y ∈ U, g.inner y (s y) (s y) = 1) := by
  obtain ⟨U, e, hU, hxU, he⟩ := S.exists_frame x
  let i : Fin S.rank := ⟨0, by omega⟩
  let q : M → ℝ := fun y => g.inner y (e i y) (e i y)
  let u : ∀ y : M, TangentSpace I y := fun y => (Real.sqrt (q y))⁻¹ • e i y
  have he_ne : ∀ y ∈ U, e i y ≠ 0 := by
    intro y hy
    exact LinearIndependent.ne_zero i (he.linearIndependent hy)
  have hq_pos : ∀ y ∈ U, 0 < q y := by
    intro y hy
    exact g.pos y (e i y) (he_ne y hy)
  have hq_smooth : ContMDiffOn I 𝓘(ℝ) ∞ q U := by
    intro y hy
    exact DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g
      ((he.contMDiffOn i y hy).contMDiffAt (hU.mem_nhds hy))
      ((he.contMDiffOn i y hy).contMDiffAt (hU.mem_nhds hy)) le_rfl |>.contMDiffWithinAt
  have hu_smooth : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% u) U := by
    apply ContMDiffOn.smul_section
    · intro y hy
      have hsqrt : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => Real.sqrt (q z)) y :=
        (Real.contDiffAt_sqrt (ne_of_gt (hq_pos y hy))).contMDiffAt.comp y
          ((hq_smooth y hy).contMDiffAt (hU.mem_nhds hy))
      exact (hsqrt.inv₀ (ne_of_gt (Real.sqrt_pos.mpr (hq_pos y hy)))).contMDiffWithinAt
    · exact he.contMDiffOn i
  have hu_mem : ∀ y ∈ U, u y ∈ S.fiber y := by
    intro y hy
    exact (S.fiber y).smul_mem _ (he.mem_fiber hy i)
  have hu_unit : ∀ y ∈ U, g.inner y (u y) (u y) = 1 := by
    intro y hy
    simp only [u, map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (q y))⁻¹ * ((Real.sqrt (q y))⁻¹ * q y) = 1
    have hsqrt_ne : Real.sqrt (q y) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hq_pos y hy))
    have hsqrt_sq : Real.sqrt (q y) * Real.sqrt (q y) = q y := by
      nlinarith [Real.sq_sqrt (le_of_lt (hq_pos y hy))]
    field_simp [hsqrt_ne]
    simpa [pow_two] using hsqrt_sq.symm
  obtain ⟨u', hu'⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (s := fun _ : Unit => u)
    (fun _ => hu_smooth) hU hxU
  rw [eventually_iff_exists_mem] at hu'
  obtain ⟨V, hV, hu'V⟩ := hu'
  obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp hV
  let s : Cₛ^∞⟮I; E, TangentSpace I⟯ := u' ()
  let N := W ∩ U
  have hNopen : IsOpen N := hWopen.inter hU
  have hxN : x ∈ N := ⟨hxW, hxU⟩
  have hs_eq : ∀ y ∈ N, s y = u y := by
    intro y hy
    exact hu'V y (hWsub hy.1) ()
  have hs_mem : ∀ y ∈ N, s y ∈ S.fiber y := by
    intro y hy
    rw [hs_eq y hy]
    exact hu_mem y hy.2
  have hs_unit : ∀ y ∈ N, g.inner y (s y) (s y) = 1 := by
    intro y hy
    rw [hs_eq y hy]
    exact hu_unit y hy.2
  exact ⟨N, s, hNopen, hxN, hs_mem, hs_unit⟩

theorem ContMDiffVectorSubbundle.exists_local_parallel_unit_section_of_rank_eq_one_of_covariantly_invariant
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : IsCovariantlyInvariantSubmoduleFamily (LeviCivita (I := I) g) S.fiber)
    (x : M) :
    ∃ (U : Set M) (s : Cₛ^∞⟮I; E, TangentSpace I⟯),
      IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, s y ∈ S.fiber y) ∧
      (∀ y ∈ U, g.inner y (s y) (s y) = 1) ∧
      (∀ y ∈ U, ∀ v : TangentSpace I y,
        (LeviCivita (I := I) g) s y v = 0) := by
  obtain ⟨U, s, hUopen, hxU, hs_mem, hs_unit⟩ :=
    exists_local_unit_section_of_rank_eq_one g S hSrank x
  refine ⟨U, s, hUopen, hxU, hs_mem, hs_unit, ?_⟩
  intro y hy v
  have hcov_mem := hS s U hUopen hs_mem y hy v
  have hfin : Module.finrank ℝ (S.fiber y) = 1 := by
    rw [S.finrank_fiber, hSrank]
  have hs_ne : s y ≠ 0 := by
    intro hs0
    have := hs_unit y hy
    rw [hs0] at this
    simp at this
  have hspan : S.fiber y = ℝ ∙ s y :=
    eq_span_singleton_of_mem_of_finrank_eq_one hfin (hs_mem y hy) hs_ne
  rw [hspan, Submodule.mem_span_singleton] at hcov_mem
  obtain ⟨c, hc⟩ := hcov_mem
  have hmetric := (LeviCivita_isMetricCompatible (I := I) g).apply
    (s.contMDiff.mdifferentiableAt (by simp))
    (s.contMDiff.mdifferentiableAt (by simp)) v
  have hinner_local : (fun z => g.inner z (s z) (s z)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hUopen.mem_nhds hy] with z hz
    exact hs_unit z hz
  rw [hinner_local.mfderiv_eq, mfderiv_const] at hmetric
  rw [← hc] at hmetric
  have hc0 : c = 0 := by
    rw [map_smul, smul_apply, smul_eq_mul, g.symm y (s y) (c • s y),
      map_smul, smul_apply, smul_eq_mul, hs_unit y hy] at hmetric
    simp at hmetric
    exact add_self_eq_zero.mp hmetric.symm
  rw [← hc, hc0, zero_smul]

theorem ContMDiffVectorSubbundle.exists_local_parallel_unit_section_of_rank_eq_one
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : IsParallelSubmoduleFamily g S.fiber)
    (x : M) :
    ∃ (U : Set M) (s : Cₛ^∞⟮I; E, TangentSpace I⟯),
      IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, s y ∈ S.fiber y) ∧
      (∀ y ∈ U, g.inner y (s y) (s y) = 1) ∧
      (∀ y ∈ U, ∀ v : TangentSpace I y,
        (LeviCivita (I := I) g) s y v = 0) := by
  obtain ⟨U, s, hUopen, hxU, hs_mem, hs_unit⟩ :=
    exists_local_unit_section_of_rank_eq_one g S hSrank x
  exact ⟨U, s, hUopen, hxU, hs_mem, hs_unit,
    ContMDiffVectorSubbundle.covariantDerivative_eq_zero_of_unit_of_rank_eq_one
      (I := I) g S hSrank hS U hUopen s hs_mem hs_unit⟩

theorem ContMDiffVectorSubbundle.isParallelSubmoduleFamily_of_rank_eq_one
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : IsCovariantlyInvariantSubmoduleFamily (LeviCivita (I := I) g) S.fiber) :
    IsParallelSubmoduleFamily g S.fiber := by
  intro γ hγ a b hab
  let δ : ℝ → M := fun r => γ (r + a)
  have hδ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) δ :=
    hγ.comp (contMDiff_id.add contMDiff_const)
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hpreserves (v : TangentSpace I (δ 0)) (hv : v ∈ S.fiber (δ 0)) :
      parallelTransportLinearEquivOnIcc (I := I) g δ hδ hL v ∈ S.fiber (δ L) := by
    let V : ∀ r, TangentSpace I (δ r) :=
      parallelTransportSectionOnIcc (I := I) g δ hδ hL v
    have hVdiff : ∀ r ∈ Set.Icc (0 : ℝ) L,
        DifferentiableAt ℝ (chartRepAt (I := I) δ V r) r := by
      intro r hr
      exact parallelTransportSectionOnIcc_differentiableAt
        (I := I) g δ hδ hL v hr
    have hVpar : ∀ r ∈ Set.Icc (0 : ℝ) L,
        covDerivAlong (I := I) g δ V r = 0 := by
      intro r hr
      exact parallelTransportSectionOnIcc_covDerivAlong
        (I := I) g δ hδ hL v hr
    let P : Set.Icc (0 : ℝ) L → Prop := fun r => V r ∈ S.fiber (δ r)
    let _ : PreconnectedSpace (Set.Icc (0 : ℝ) L) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have hlocal : ∀ r : Set.Icc (0 : ℝ) L,
        ∀ᶠ q in 𝓝 r, (P r ↔ P q) ∧ (P q ↔ P r) := by
      intro r
      obtain ⟨U, s, hU, hrU, hs_mem, hs_unit, hs_par⟩ :=
        ContMDiffVectorSubbundle.exists_local_parallel_unit_section_of_rank_eq_one_of_covariantly_invariant
          (I := I) g S hSrank hS (δ r)
      have hpre : δ ⁻¹' U ∈ 𝓝 (r : ℝ) :=
        (hU.preimage hδ.continuous).mem_nhds hrU
      obtain ⟨l, u, hrlu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpre
      have hnhd : ((fun q : Set.Icc (0 : ℝ) L => (q : ℝ)) ⁻¹' Set.Ioo l u) ∈ 𝓝 r :=
        (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds hrlu
      filter_upwards [hnhd] with q hq
      have hsegment : ∀ z ∈ Set.Icc (min (r : ℝ) (q : ℝ)) (max (r : ℝ) (q : ℝ)),
          δ z ∈ U := by
        intro z hz
        apply hlu
        exact ⟨(lt_min hrlu.1 hq.1).trans_le hz.1,
          hz.2.trans_lt (max_lt hrlu.2 hq.2)⟩
      have himp : ∀ (r₀ r₁ : Set.Icc (0 : ℝ) L),
          (∀ z ∈ Set.Icc (min (r₀ : ℝ) (r₁ : ℝ)) (max (r₀ : ℝ) (r₁ : ℝ)),
            δ z ∈ U) → P r₀ → P r₁ := by
        intro r₀ r₁ hseg hr₀
        have hs_ne : s (δ r₀) ≠ 0 := by
          intro hs0
          have := hs_unit (δ r₀) (hseg r₀ ⟨min_le_left _ _, le_max_left _ _⟩)
          rw [hs0] at this
          simp at this
        have hfin : Module.finrank ℝ (S.fiber (δ r₀)) = 1 := by
          rw [S.finrank_fiber, hSrank]
        have hspan : S.fiber (δ r₀) = ℝ ∙ s (δ r₀) :=
          eq_span_singleton_of_mem_of_finrank_eq_one hfin
            (hs_mem (δ r₀) (hseg r₀ ⟨min_le_left _ _, le_max_left _ _⟩)) hs_ne
        change V r₀ ∈ S.fiber (δ r₀) at hr₀
        rw [hspan, Submodule.mem_span_singleton] at hr₀
        obtain ⟨c, hc⟩ := hr₀
        let W : ∀ z, TangentSpace I (δ z) := fun z => c • s (δ z)
        have hWdiff : ∀ z ∈ Set.Icc (min (r₀ : ℝ) (r₁ : ℝ))
            (max (r₀ : ℝ) (r₁ : ℝ)),
            DifferentiableAt ℝ (chartRepAt (I := I) δ W z) z := by
          intro z hz
          rw [show chartRepAt (I := I) δ W z =
            fun y => c • chartRepAt (I := I) δ (fun x => s (δ x)) z y by
              simpa [W] using chartRepAt_smul (I := I) δ c (fun x => s (δ x)) z]
          exact (sectionAlongCurve_chartRepAt_differentiableAt
            (I := I) δ (hδ.of_le (by norm_num)) s z s.mdifferentiableAt).const_smul c
        have hWpar : ∀ z ∈ Set.Icc (min (r₀ : ℝ) (r₁ : ℝ))
            (max (r₀ : ℝ) (r₁ : ℝ)), covDerivAlong (I := I) g δ W z = 0 := by
          intro z hz
          rw [show W = fun y => c • s (δ y) by rfl,
            covDerivAlong_smul (I := I) g δ c (fun y => s (δ y)) z]
          have hbridge := covDerivAlong_eq_leviCivita_of_eventuallyEq
            (I := I) g δ z ((hδ z).of_le (by norm_num))
            (s.contMDiff.mdifferentiableAt (by simp)) (hV := by rfl)
          rw [hbridge, hs_par (δ z) (hseg z hz)
            (mfderiv 𝓘(ℝ, ℝ) I δ z (1 : ℝ))]
          simp
        have hseg_global : Set.Icc (min (r₀ : ℝ) (r₁ : ℝ))
            (max (r₀ : ℝ) (r₁ : ℝ)) ⊆ Set.Icc (0 : ℝ) L := by
          intro z hz
          exact ⟨(le_min r₀.2.1 r₁.2.1).trans hz.1,
            hz.2.trans (max_le r₀.2.2 r₁.2.2)⟩
        have hagree : V r₀ = W r₀ := hc.symm
        have hEq := parallel_transport_unique_of_eq_at_point
          (I := I) g δ le_rfl hδ V W
            (fun z hz => hVdiff z (hseg_global hz)) hWdiff
            (fun z hz => hVpar z (hseg_global hz)) hWpar
            (t₀ := (r₀ : ℝ))
            ⟨min_le_left _ _, le_max_left _ _⟩ hagree
            (r₁ : ℝ) ⟨min_le_right _ _, le_max_right _ _⟩
        change V r₁ ∈ S.fiber (δ r₁)
        rw [hEq]
        exact (S.fiber (δ r₁)).smul_mem c
          (hs_mem (δ r₁)
            (hseg r₁ ⟨min_le_right _ _, le_max_right _ _⟩))
      have hrq : P r → P q := himp r q hsegment
      have hsegment' : ∀ z ∈ Set.Icc (min (q : ℝ) (r : ℝ)) (max (q : ℝ) (r : ℝ)),
          δ z ∈ U := by
        simpa [min_comm, max_comm] using hsegment
      have hqr : P q → P r := himp q r hsegment'
      exact ⟨⟨hrq, hqr⟩, ⟨hqr, hrq⟩⟩
    have hPall : ∀ r q : Set.Icc (0 : ℝ) L, P r ↔ P q := by
      intro r q
      exact PreconnectedSpace.induction₂' (fun x y => P x ↔ P y) hlocal
        ⟨fun _ _ _ => Iff.trans⟩ r q
    have hPzero : P ⟨0, le_rfl, le_of_lt hL⟩ := by
      change V 0 ∈ S.fiber (δ 0)
      change parallelTransportSectionOnIcc (I := I) g δ hδ hL v 0 ∈ S.fiber (δ 0)
      rw [parallelTransportSectionOnIcc_initial (I := I) g δ hδ hL]
      exact hv
    have hPL : P ⟨L, le_of_lt hL, le_rfl⟩ :=
      (hPall ⟨0, le_rfl, le_of_lt hL⟩ ⟨L, le_of_lt hL, le_rfl⟩).mp hPzero
    change V L ∈ S.fiber (δ L) at hPL
    simpa [V, parallelTransportLinearEquivOnIcc_apply] using hPL
  have hshiftMap :
      Submodule.map (parallelTransportLinearEquivOnIcc
        (I := I) g δ hδ hL).toLinearMap (S.fiber (δ 0)) = S.fiber (δ L) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro w ⟨v, hv, rfl⟩
      exact hpreserves v hv
    · rw [← (Submodule.equivMapOfInjective
        (parallelTransportLinearEquivOnIcc (I := I) g δ hδ hL).toLinearMap
        (parallelTransportLinearEquivOnIcc (I := I) g δ hδ hL).injective
        (S.fiber (δ 0))).finrank_eq,
        S.finrank_fiber, S.finrank_fiber]
  dsimp only [δ, L] at hshiftMap
  rw [show (0 : ℝ) + a = a by ring, show (b - a) + a = b by ring] at hshiftMap
  unfold parallelTransportLinearEquivBetween
  exact hshiftMap

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Subbundle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelLine.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedSpaceTangentSpace

theorem exists_local_gradient_potential_of_parallel_section
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {U : Set M} (hUopen : IsOpen U)
    {x : M} (hxU : x ∈ U)
    (s : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hparallel : ∀ y ∈ U, ∀ v : TangentSpace I y,
      (LeviCivita (I := I) g) s y v = 0) :
    ∃ (V : Set M) (f : M → ℝ),
      And (IsOpen V) (And (x ∈ V) (And (V ⊆ U)
        (And (f x = 0) (And (ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f V)
          (∀ y ∈ V, ∀ v : TangentSpace I y,
            mvfderiv (I := I) f y v = g.inner y (s y) v))))) := by
  let theta := metricFlat g fun y => s y
  have htheta : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) y (theta y)) := by
    exact ContMDiff.clm_bundle_apply (b := id) g.contMDiff s.contMDiff
  let alpha : DifferentialGeometry.DifferentialForm I M 1 :=
    DifferentialGeometry.DifferentialForm.ofCotangent theta htheta
  have halpha : ∀ y ∈ U, DifferentialGeometry.DifferentialForm.exteriorDerivative alpha y = 0 := by
    intro y hy
    apply ContinuousAlternatingMap.ext
    intro q
    have hq : q = ![q 0, q 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hq]
    rw [DifferentialGeometry.DifferentialForm.exteriorDerivative_ofCotangent_apply
      (LeviCivita (I := I) g) theta htheta y (q 0) (q 1)]
    rw [cotangentCov_metricDuality g
      (s.contMDiff.mdifferentiableAt (by simp)) (q 0) (q 1)]
    rw [cotangentCov_metricDuality g
      (s.contMDiff.mdifferentiableAt (by simp)) (q 1) (q 0)]
    rw [hparallel y hy (q 0), hparallel y hy (q 1)]
    rw [LeviCivita_torsion_eq_zero (I := I) g]
    simp [theta]
  obtain ⟨V, f, hVopen, hxV, hVU, hfx, hf, hdf⟩ :=
    DifferentialGeometry.DifferentialForm.exists_local_potential_of_exteriorDerivative_eq_zero_on
      alpha U hUopen halpha hxU
  refine ⟨V, f, hVopen, hxV, hVU, hfx, hf, ?_⟩
  intro y hy v
  rw [hdf y hy v]
  rw [DifferentialGeometry.DifferentialForm.ofCotangent_apply]
  rfl

theorem ContMDiffVectorSubbundle.exists_local_unit_gradient_section_of_rank_eq_one
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : IsCovariantlyInvariantSubmoduleFamily (LeviCivita (I := I) g) S.fiber)
    (x : M) :
    ∃ (U : Set M) (s : Cₛ^∞⟮I; E, TangentSpace I⟯) (f : M → ℝ),
      And (IsOpen U) (And (x ∈ U)
        (And (∀ y ∈ U, s y ∈ S.fiber y)
          (And (∀ y ∈ U, g.inner y (s y) (s y) = 1)
            (And (∀ y ∈ U, ∀ v : TangentSpace I y,
              (LeviCivita (I := I) g) s y v = 0)
              (And (f x = 0) (And (ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
                (∀ y ∈ U, ∀ v : TangentSpace I y,
                  mvfderiv (I := I) f y v = g.inner y (s y) v))))))) := by
  obtain ⟨V, s, hVopen, hxV, hs_mem, hs_unit, hs_parallel⟩ :=
    ContMDiffVectorSubbundle.exists_local_parallel_unit_section_of_rank_eq_one_of_covariantly_invariant
      g S hSrank hS x
  obtain ⟨U, f, hUopen, hxU, hUsub, hfx, hf, hdf⟩ :=
    exists_local_gradient_potential_of_parallel_section g hVopen hxV s hs_parallel
  refine ⟨U, s, f, hUopen, hxU, ?_, ?_, ?_, hfx, hf, ?_⟩
  · intro y hy
    exact hs_mem y (hUsub hy)
  · intro y hy
    exact hs_unit y (hUsub hy)
  · intro y hy v
    exact hs_parallel y (hUsub hy) v
  · intro y hy v
    exact hdf y hy v

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelLine.lean ======
