-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Lipschitz/FrontierExtension.lean, DifferentialGeometry/Analysis/Complex/WeakHolomorphic.lean, DifferentialGeometry/Analysis/Complex/BoundaryUniqueness.lean, DifferentialGeometry/Topology/Homeomorph/ExtensionFibers.lean, DifferentialGeometry/Analysis/Integration/Measure/SmoothNullImage.lean, DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryHomeomorphism.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Submission.DG.External.DeGiorgi.WeakFormulation.SmoothTests
import Submission.DG.Analysis.Sobolev.WeakDerivativeCommutation
import Submission.DG.Analysis.Elliptic.Euclidean.Regularity.Harmonic
import Submission.DG.Analysis.Sobolev.Euclidean.LocallyLipschitz.ChainRule
import Mathlib.Analysis.Complex.OpenMapping
import Submission.DG.Analysis.Complex.Univalent
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.Topology.Compactness.ConnectedIntersection
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Submission.DG.Analysis.Calculus.Compactness.Lipschitz
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Submission.DG.Analysis.Complex.RiemannMapping.LipschitzExtension
import Submission.DG.Geometry.Measure.Area.EuclideanDisk
import Submission.DG.Topology.Connected.CircleCaps

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Lipschitz/FrontierExtension.lean ======
section


section

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

private theorem exists_frontier_mem_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {x y : E} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ q, q ∈ segment ℝ x y ∧ q ∈ frontier U := by
  by_contra h
  have hfront : ∀ q ∈ segment ℝ x y, q ∉ frontier U := by
    simpa only [not_exists, not_and] using h
  have hclosure : closure U ∩ segment ℝ x y ⊆ U := by
    intro q hq
    by_contra hqU
    exact hfront q hq.2 (by simpa only [frontier, hU.interior_eq, mem_sdiff] using ⟨hq.1, hqU⟩)
  have hsub := (convex_segment x y).isPreconnected.subset_of_closure_inter_subset hU
    ⟨x, left_mem_segment ℝ x y, hx⟩ hclosure
  exact hy (hsub (right_mem_segment ℝ x y))

open Classical in
theorem _root_.LipschitzOnWith.piecewise_const_of_eq_on_frontier
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    {U K : Set E} {f : E → F} {c : F} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (closure U ∩ K)) (hU : IsOpen U) (hK : Convex ℝ K)
    (hfront : ∀ q ∈ frontier U ∩ K, f q = c) :
    LipschitzOnWith L (U.piecewise f (fun _ => c)) K := by
  classical
  have hcross {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxU : x ∈ U) (hyU : y ∉ U) :
      dist (f x) c ≤ L * dist x y := by
    obtain ⟨q, hqseg, hqfront⟩ := exists_frontier_mem_segment hU hxU hyU
    have hqK : q ∈ K := hK.segment_subset hx hy hqseg
    have hdist : dist x q ≤ dist x y := by
      have hh := segment_subset_closedBall_left x y hqseg
      simpa only [Metric.mem_closedBall, dist_comm q x] using hh
    rw [← hfront q ⟨hqfront, hqK⟩]
    exact (hf.dist_le_mul x ⟨subset_closure hxU, hx⟩ q
      ⟨frontier_subset_closure hqfront, hqK⟩).trans
      (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxU : x ∈ U
  · by_cases hyU : y ∈ U
    · rw [piecewise_eq_of_mem U f (fun _ => c) hxU,
        piecewise_eq_of_mem U f (fun _ => c) hyU]
      exact hf.dist_le_mul x ⟨subset_closure hxU, hx⟩ y ⟨subset_closure hyU, hy⟩
    · rw [piecewise_eq_of_mem U f (fun _ => c) hxU,
        piecewise_eq_of_notMem U f (fun _ => c) hyU]
      exact hcross hx hy hxU hyU
  · by_cases hyU : y ∈ U
    · rw [piecewise_eq_of_notMem U f (fun _ => c) hxU,
        piecewise_eq_of_mem U f (fun _ => c) hyU, dist_comm]
      simpa only [dist_comm y x] using hcross hy hx hyU hxU
    · rw [piecewise_eq_of_notMem U f (fun _ => c) hxU,
        piecewise_eq_of_notMem U f (fun _ => c) hyU, dist_self]
      positivity

open Classical in
theorem _root_.LipschitzOnWith.piecewise_sub_const_of_eq_on_frontier
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {U K : Set E} {f : E → F} {c : F} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (closure U ∩ K)) (hU : IsOpen U) (hK : Convex ℝ K)
    (hfront : ∀ q ∈ frontier U ∩ K, f q = c) :
    LipschitzOnWith L (U.piecewise (fun x => f x - c) (fun _ => 0)) K := by
  classical
  have hsub : LipschitzOnWith L (fun x => f x - c) (closure U ∩ K) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_sub_right] using hf.dist_le_mul x hx y hy
  exact hsub.piecewise_const_of_eq_on_frontier hU hK (fun q hq => by rw [hfront q hq, sub_self])

open Classical in
theorem _root_.LipschitzOnWith.piecewise_sub_const_on_ball_of_eq_on_frontier
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {U : Set E} {f : E → F} {c : F} {L : ℝ≥0} {p : E} {R : ℝ}
    (hf : LipschitzOnWith L f (closure U ∩ Metric.ball p R)) (hU : IsOpen U)
    (hfront : ∀ q ∈ frontier U ∩ Metric.ball p R, f q = c) :
    LipschitzOnWith L (U.piecewise (fun x => f x - c) (fun _ => 0)) (Metric.ball p R) :=
  hf.piecewise_sub_const_of_eq_on_frontier hU (convex_ball p R) hfront

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Lipschitz/FrontierExtension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/WeakHolomorphic.lean ======
section


section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem integral_inner_weakGrad_smoothGradField_eq_zero_of_cauchy_riemann
    {p : ENNReal} (hp : 1 ≤ p) {Ω : Set E} {u v : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness p u Ω) (hv : DeGiorgi.MemW1pWitness p v Ω)
    (hcr₀ : (fun x => hu.weakGrad x 0) =ᵐ[volume.restrict Ω]
      (fun x => hv.weakGrad x 1))
    (hcr₁ : (fun x => hu.weakGrad x 1) =ᵐ[volume.restrict Ω]
      (fun x => -hv.weakGrad x 0))
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0 := by
  have hcomm :
      (∫ x in Ω, hv.weakGrad x 1 * fderiv ℝ φ x (EuclideanSpace.single 0 1)) =
        ∫ x in Ω, hv.weakGrad x 0 * fderiv ℝ φ x (EuclideanSpace.single 1 1) :=
    DifferentialGeometry.Analysis.Sobolev.integral_weak_deriv_fderiv_comm
      (μ := volume.restrict Ω) (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
      (hv.isWeakGrad 1) (hv.isWeakGrad 0) hφ.1 hφ.2.1 hφ.2.2
  have hint (i j : Fin 2) :
      Integrable (fun x => hv.weakGrad x i *
        fderiv ℝ φ x (EuclideanSpace.single j 1)) (volume.restrict Ω) := by
    have hloc := (hv.weakGrad_component_memLp i).locallyIntegrable hp
    simpa only [smul_eq_mul] using
      hloc.integrable_smul_right_of_hasCompactSupport
        ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφ.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1))
  calc
    (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) =
        ∫ x in Ω, hv.weakGrad x 1 * fderiv ℝ φ x (EuclideanSpace.single 0 1) -
          hv.weakGrad x 0 * fderiv ℝ φ x (EuclideanSpace.single 1 1) := by
      apply integral_congr_ae
      filter_upwards [hcr₀, hcr₁] with x hx₀ hx₁
      simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two,
        DeGiorgi.smoothGradField]
      rw [hx₀, hx₁]
      ring
    _ = (∫ x in Ω, hv.weakGrad x 1 * fderiv ℝ φ x (EuclideanSpace.single 0 1)) -
        ∫ x in Ω, hv.weakGrad x 0 * fderiv ℝ φ x (EuclideanSpace.single 1 1) :=
      integral_sub (hint 1 0) (hint 0 1)
    _ = 0 := sub_eq_zero.mpr hcomm

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

namespace DifferentialGeometry.Analysis

open Sobolev.Euclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

private def lipschitzBallWitness {f : V → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (c : V) (R : ℝ) :
    DeGiorgi.MemW1pWitness 2 f (Metric.ball c R) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact {
    memLp := (hf.continuous.continuousOn.memLp_top_of_subset_isCompact
      (isCompact_closedBall c R) Metric.isOpen_ball.measurableSet
      Metric.ball_subset_closedBall).mono_exponent le_top
    weakGrad := fun x => WithLp.toLp 2 (fun i => fderiv ℝ f x (EuclideanSpace.single i 1))
    weakGrad_component_memLp := fun i =>
      (memLp_top_fderiv_of_lipschitzOnWith Metric.isOpen_ball
        hf.lipschitzOnWith i).mono_exponent le_top
    isWeakGrad := fun i =>
      hasWeakPartialDeriv_fderiv_of_lipschitzOnWith Metric.isOpen_ball hf.lipschitzOnWith i }

private theorem contDiffAt_of_lipschitz_of_ae_cauchy_riemann
    {F : V → ℂ} {L : ℝ≥0} (hF : LipschitzWith L F)
    {Ω : Set V} (hΩ : IsOpen Ω)
    (hCR : ∀ᵐ x ∂volume.restrict Ω,
      fderiv ℝ (fun y => (F y).re) x (EuclideanSpace.single 0 1) =
        fderiv ℝ (fun y => (F y).im) x (EuclideanSpace.single 1 1) ∧
      fderiv ℝ (fun y => (F y).re) x (EuclideanSpace.single 1 1) =
        -fderiv ℝ (fun y => (F y).im) x (EuclideanSpace.single 0 1))
    {x : V} (hx : x ∈ Ω) : ContDiffAt ℝ ∞ F x := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let u : V → ℝ := fun y => (F y).re
  let v : V → ℝ := fun y => (F y).im
  have huLip : LipschitzWith (‖Complex.reCLM‖₊ * L) u := Complex.reCLM.lipschitzWith.comp hF
  have hvLip : LipschitzWith (‖Complex.imCLM‖₊ * L) v := Complex.imCLM.lipschitzWith.comp hF
  let wu := lipschitzBallWitness huLip x R
  let wv := lipschitzBallWitness hvLip x R
  have hCRball : ∀ᵐ y ∂volume.restrict (Metric.ball x R),
      fderiv ℝ u y (EuclideanSpace.single 0 1) = fderiv ℝ v y (EuclideanSpace.single 1 1) ∧
      fderiv ℝ u y (EuclideanSpace.single 1 1) = -fderiv ℝ v y
        (EuclideanSpace.single 0 1) := ae_mono (Measure.restrict_mono_set
        volume
    (Metric.ball_subset_closedBall.trans hRΩ)) hCR
  have hweakU (φ : V → ℝ) (hφ : DeGiorgi.IsSmoothTestOn (Metric.ball x R) φ)
    := integral_inner_weakGrad_smoothGradField_eq_zero_of_cauchy_riemann (by
    norm_num) wu wv
    (hCRball.mono fun _ h => h.1) (hCRball.mono fun _ h => h.2) hφ
  have hweakV (φ : V → ℝ) (hφ : DeGiorgi.IsSmoothTestOn (Metric.ball x R) φ)
    := integral_inner_weakGrad_smoothGradField_eq_zero_of_cauchy_riemann (by
    norm_num) wv (wu.smul (-1))
    (hCRball.mono fun y h => by
      change fderiv ℝ v y (EuclideanSpace.single 0 1) =
        (-1 : ℝ) * fderiv ℝ u y (EuclideanSpace.single 1 1)
      dsimp only [u, v]
      linarith [h.2])
    (hCRball.mono fun y h => by
      change fderiv ℝ v y (EuclideanSpace.single 1 1) =
        -((-1 : ℝ) * fderiv ℝ u y (EuclideanSpace.single 0 1))
      dsimp only [u, v]
      linarith [h.1]) hφ
  have hsmall : closure (Metric.ball x (R / 2)) ⊆ Metric.ball x R := by
    rw [closure_ball x (by positivity : R / 2 ≠ 0)]
    exact Metric.closedBall_subset_ball (by linarith)
  obtain ⟨u', hu', huu'⟩ := exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
    Metric.isOpen_ball Metric.isOpen_ball
    (by rw [closure_ball x (by positivity : R / 2 ≠ 0)]; exact isCompact_closedBall _ _)
    hsmall wu hweakU
  obtain ⟨v', hv', hvv'⟩ := exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
    Metric.isOpen_ball Metric.isOpen_ball
    (by rw [closure_ball x (by positivity : R / 2 ≠ 0)]; exact isCompact_closedBall _ _)
    hsmall wv hweakV
  have heu : EqOn u u' (Metric.ball x (R / 2)) :=
    Measure.eqOn_open_of_ae_eq huu' Metric.isOpen_ball
      huLip.continuous.continuousOn hu'.continuousOn
  have hev : EqOn v v' (Metric.ball x (R / 2)) :=
    Measure.eqOn_open_of_ae_eq hvv' Metric.isOpen_ball
      hvLip.continuous.continuousOn hv'.continuousOn
  have huC : ContDiffOn ℝ ∞ u (Metric.ball x (R / 2)) := hu'.congr heu
  have hvC : ContDiffOn ℝ ∞ v (Metric.ball x (R / 2)) := hv'.congr hev
  have hc : ContDiffOn ℝ ∞ (fun y => Complex.ofReal (u y) + Complex.ofReal (v y) * Complex.I)
      (Metric.ball x (R / 2)) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn huC).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hvC).mul contDiffOn_const)
  have he : (fun y => Complex.ofReal (u y) + Complex.ofReal (v y) * Complex.I) = F := by
    funext y
    exact Complex.re_add_im (F y)
  rw [he] at hc
  exact hc.contDiffAt (Metric.ball_mem_nhds x (by positivity))

private theorem cauchy_riemann_repr {H : ℂ → ℂ} {x : V}
    (hH : DifferentiableAt ℂ H (Complex.orthonormalBasisOneI.repr.symm x)) :
    fderiv ℝ (fun y => (H (Complex.orthonormalBasisOneI.repr.symm y)).re) x
        (EuclideanSpace.single 0 1) =
      fderiv ℝ (fun y => (H (Complex.orthonormalBasisOneI.repr.symm y)).im) x
        (EuclideanSpace.single 1 1) ∧
    fderiv ℝ (fun y => (H (Complex.orthonormalBasisOneI.repr.symm y)).re) x
        (EuclideanSpace.single 1 1) =
      -fderiv ℝ (fun y => (H (Complex.orthonormalBasisOneI.repr.symm y)).im) x
        (EuclideanSpace.single 0 1) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hd := hH.hasDerivAt.complexToReal_fderiv.comp x e.hasFDerivAt
  have hr := Complex.reCLM.hasFDerivAt.comp x hd
  have hi := Complex.imCLM.hasFDerivAt.comp x hd
  have hreq := hr.fderiv
  have hieq := hi.fderiv
  change fderiv ℝ (fun y => (H (Complex.orthonormalBasisOneI.repr.symm y)).re) x = _ at hreq
  change fderiv ℝ (fun y => (H (Complex.orthonormalBasisOneI.repr.symm y)).im) x = _ at hieq
  rw [hreq, hieq]
  change (deriv H (e x) * e (EuclideanSpace.single 0 1)).re =
      (deriv H (e x) * e (EuclideanSpace.single 1 1)).im ∧
    (deriv H (e x) * e (EuclideanSpace.single 1 1)).re =
      -(deriv H (e x) * e (EuclideanSpace.single 0 1)).im
  simp only [e, Complex.orthonormalBasisOneI.repr_symm_single,
    Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, Complex.mul_I_re, Complex.mul_I_im]
  trivial

private theorem differentiableOn_of_lipschitzWith_of_ae_differentiableAt
    {H : ℂ → ℂ} {L : ℝ≥0} (hH : LipschitzWith L H)
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hae : ∀ᵐ z ∂volume.restrict Ω, DifferentiableAt ℂ H z) :
    DifferentiableOn ℂ H Ω := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let Ω' := e ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage e.continuous
  have hmp : MeasurePreserving e (volume.restrict Ω') (volume.restrict Ω) :=
    e.measurePreserving.restrict_preimage hΩ.measurableSet
  have hae' := hmp.quasiMeasurePreserving.ae hae
  have hCR := hae'.mono fun x hx => cauchy_riemann_repr hx
  have hFc : ∀ x ∈ Ω', ContDiffAt ℝ ∞ (H ∘ e) x :=
    fun x hx => contDiffAt_of_lipschitz_of_ae_cauchy_riemann
      (by simpa only [mul_one] using! hH.comp e.lipschitzWith) hΩ' hCR hx
  have hc : ContDiffOn ℝ ∞ H Ω := by
    intro z hz
    have hx : Complex.orthonormalBasisOneI.repr z ∈ Ω' := by
      simpa only [Ω', mem_preimage, e, LinearIsometryEquiv.symm_apply_apply] using hz
    have hh := (hFc _ hx).comp z Complex.orthonormalBasisOneI.repr.contDiff.contDiffAt
    have he : (H ∘ e) ∘ Complex.orthonormalBasisOneI.repr = H := by
      funext w
      simp only [Function.comp_apply, e, LinearIsometryEquiv.symm_apply_apply]
    rw [he] at hh
    exact hh.contDiffWithinAt
  have hder : ContinuousOn (fderiv ℝ H) Ω :=
    hc.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hcrcont : ContinuousOn (fun z => fderiv ℝ H z Complex.I -
      Complex.I * fderiv ℝ H z 1) Ω :=
    (hder.clm_apply continuousOn_const).sub
      (continuousOn_const.mul (hder.clm_apply continuousOn_const))
  have hcrzero : (fun z => fderiv ℝ H z Complex.I - Complex.I * fderiv ℝ H z 1)
      =ᵐ[volume.restrict Ω] 0 := hae.mono fun z hz => by
    have hh := (differentiableAt_complex_iff_differentiableAt_real.mp hz).2
    simpa only [smul_eq_mul, sub_eq_zero, Pi.zero_apply] using hh
  have hzero := Measure.eqOn_open_of_ae_eq hcrzero hΩ hcrcont continuousOn_const
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  exact ⟨(hc.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp),
    by simpa only [Pi.zero_apply, sub_eq_zero, smul_eq_mul] using hzero hz⟩

theorem differentiableOn_of_lipschitzOnWith_of_ae_differentiableAt
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {H : ℂ → ℂ} {L : ℝ≥0}
    (hH : LipschitzOnWith L H Ω)
    (hae : ∀ᵐ z ∂volume.restrict Ω, DifferentiableAt ℂ H z) :
    DifferentiableOn ℂ H Ω := by
  obtain ⟨G, hG, hHG⟩ := hH.extend_finite_dimension
  have haeG : ∀ᵐ z ∂volume.restrict Ω, DifferentiableAt ℂ G z := by
    filter_upwards [hae, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    exact hz.congr_of_eventuallyEq
      (hHG.eventuallyEq_of_mem (hΩ.mem_nhds hzΩ)).symm
  have hdG := differentiableOn_of_lipschitzWith_of_ae_differentiableAt hG hΩ haeG
  exact hdG.congr hHG

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/WeakHolomorphic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/BoundaryUniqueness.lean ======
section


section

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology NNReal

namespace Complex

theorem not_constant_boundary_patch_of_lipschitz_extension
    (e : OpenPartialHomeomorph ℂ ℂ) (he : DifferentiableOn ℂ e e.source)
    {p : ℂ} (hp : p ∈ frontier e.source) {R : ℝ} (hR : 0 < R)
    (hnull : volume (frontier e.source ∩ ball p R) = 0)
    (hout : ∃ y ∈ ball p R, y ∉ closure e.source)
    {g : ℂ → ℂ} {L : ℝ≥0} (hg : LipschitzOnWith L g (closure e.source ∩ ball p R))
    (hge : EqOn g e (e.source ∩ ball p R)) (c : ℂ) :
    ¬ ∀ y ∈ frontier e.source ∩ ball p R, g y = c := by
  classical
  intro hgc
  let H : ℂ → ℂ := e.source.piecewise (fun z => g z - c) (fun _ => 0)
  have hHLip : LipschitzOnWith L H (ball p R) :=
    hg.piecewise_sub_const_on_ball_of_eq_on_frontier e.open_source hgc
  have hnotfront : ∀ᵐ z : ℂ ∂volume.restrict (ball p R), z ∉ frontier e.source := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq, Measure.restrict_apply
      isClosed_frontier.measurableSet] using hnull
  have hAE : ∀ᵐ z ∂volume.restrict (ball p R), DifferentiableAt ℂ H z := by
    filter_upwards [hnotfront, ae_restrict_mem isOpen_ball.measurableSet]
      with z hzf hz
    by_cases hzs : z ∈ e.source
    · have hnear : H =ᶠ[𝓝 z] fun y => e y - c := by
        filter_upwards [(e.open_source.inter isOpen_ball).mem_nhds ⟨hzs, hz⟩] with y hy
        rw [show H y = g y - c from piecewise_eq_of_mem e.source _ _ hy.1, hge hy]
      exact (((he z hzs).differentiableAt (e.open_source.mem_nhds
        hzs)).sub_const c).congr_of_eventuallyEq hnear
    · have hzcl : z ∉ closure e.source := by
        intro hzc
        apply hzf
        rw [e.open_source.frontier_eq]
        exact ⟨hzc, hzs⟩
      have hnear : H =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzcl] with y hy
        exact piecewise_eq_of_notMem e.source _ _ (fun hs => hy (subset_closure hs))
      exact (differentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hnear
  have hHol :=
    DifferentialGeometry.Analysis.differentiableOn_of_lipschitzOnWith_of_ae_differentiableAt
    isOpen_ball hHLip hAE
  obtain ⟨y, hy, hycl⟩ := hout
  have hzeroNear : H =ᶠ[𝓝 y] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hycl] with z hz
    exact piecewise_eq_of_notMem e.source _ _ (fun hs => hz (subset_closure hs))
  have hzero : EqOn H 0 (ball p R) :=
    hHol.analyticOnNhd isOpen_ball |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball p R).isPreconnected hy hzeroNear
  have hpcl : p ∈ closure e.source := frontier_subset_closure hp
  obtain ⟨z, hzs, hzp⟩ := Metric.mem_closure_iff.mp hpcl R hR
  have hz : z ∈ ball p R := by simpa only [mem_ball, dist_comm] using hzp
  have heNear : e =ᶠ[𝓝 z] fun _ => c := by
    filter_upwards [(e.open_source.inter isOpen_ball).mem_nhds ⟨hzs, hz⟩] with w hw
    have h := hzero hw.2
    change H w = 0 at h
    rw [show H w = g w - c from piecewise_eq_of_mem e.source _ _ hw.1, hge hw] at h
    exact sub_eq_zero.mp h
  have hder : deriv e z = 0 := by simpa only [deriv_const] using heNear.deriv_eq
  exact deriv_ne_zero_of_differentiableOn_of_injOn e.open_source he e.injOn hzs hder

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/BoundaryUniqueness.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/ExtensionFibers.lean ======
section


section

open Set

namespace Homeomorph

private theorem denseRange_inclusion_closure
    {E : Type*} [TopologicalSpace E] {s K : Set E} (hclosure : closure s = K) :
    DenseRange (Set.inclusion (subset_closure.trans_eq hclosure) : s → K) := by
  apply (denseRange_inclusion_iff _).mpr
  rw [hclosure]

theorem surjective_extension_to_closure
    {E : Type*} [TopologicalSpace E] [T2Space E] {s K : Set E}
    (h : s ≃ₜ s) (hK : IsCompact K) (hclosure : closure s = K)
    (F : C(K, K))
    (hF : ∀ z : s, F (Set.inclusion (subset_closure.trans_eq hclosure) z) =
      Set.inclusion (subset_closure.trans_eq hclosure) (h z)) :
    Function.Surjective F := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let i : s → K := Set.inclusion (subset_closure.trans_eq hclosure)
  have hi : DenseRange i := denseRange_inclusion_closure hclosure
  have hsub : range i ⊆ range F := by
    rintro _ ⟨z, rfl⟩
    refine ⟨i (h.symm z), ?_⟩
    exact (hF (h.symm z)).trans (congrArg i (h.apply_symm_apply z))
  have hclosed : IsClosed (range F) := (isCompact_range F.continuous).isClosed
  intro y
  exact closure_minimal hsub hclosed (hi y)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s K : Set E}

theorem isPreconnected_fiber_extension_to_convex_closure
    (h : s ≃ₜ s) (hs : Convex ℝ s) (hK : IsCompact K) (hclosure : closure s = K)
    (F : C(K, K))
    (hF : ∀ z : s, F (Set.inclusion (subset_closure.trans_eq hclosure) z) =
      Set.inclusion (subset_closure.trans_eq hclosure) (h z)) (y : K) :
    IsPreconnected (F ⁻¹' {y}) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let i : s → K := Set.inclusion (subset_closure.trans_eq hclosure)
  have hi : DenseRange i := denseRange_inclusion_closure hclosure
  let f : K → ℝ := fun x => dist (F x) y
  have hf : Continuous f := F.continuous.dist continuous_const
  have hstrict (ε : ℝ) : IsPreconnected {x : K | f x < ε} := by
    have hlens : IsPreconnected ((Subtype.val : s → E) ⁻¹' Metric.ball (y : E) ε) := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [Subtype.image_preimage_coe]
      exact (hs.inter (convex_ball (y : E) ε)).isPreconnected
    have hpre : i ⁻¹' {x : K | f x < ε} =
        h ⁻¹' ((Subtype.val : s → E) ⁻¹' Metric.ball (y : E) ε) := by
      ext z
      change dist (F (i z)) y < ε ↔ dist (h z : E) (y : E) < ε
      rw [hF z]
      rfl
    have hpreconn : IsPreconnected (i ⁻¹' {x : K | f x < ε}) := by
      rw [hpre]
      exact h.isPreconnected_preimage.mpr hlens
    have himage : IsPreconnected (i '' (i ⁻¹' {x : K | f x < ε})) :=
      hpreconn.image i (continuous_inclusion _).continuousOn
    exact himage.subset_closure (image_preimage_subset _ _)
      (hi.subset_closure_image_preimage_of_isOpen (isOpen_lt hf continuous_const))
  have hzero : IsPreconnected {x : K | f x ≤ 0} :=
    hf.isPreconnected_le_of_isPreconnected_lt (by norm_num : (0 : ℝ) < 1)
      (isClosed_le hf continuous_const).isCompact (fun ε _ => hstrict ε)
  convert hzero using 1
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, f, dist_le_zero]

theorem isConnected_fiber_extension_to_convex_closure
    (h : s ≃ₜ s) (hs : Convex ℝ s) (hK : IsCompact K) (hclosure : closure s = K)
    (F : C(K, K))
    (hF : ∀ z : s, F (Set.inclusion (subset_closure.trans_eq hclosure) z) =
      Set.inclusion (subset_closure.trans_eq hclosure) (h z)) (y : K) :
    IsConnected (F ⁻¹' {y}) := by
  obtain ⟨x, hx⟩ := h.surjective_extension_to_closure hK hclosure F hF y
  exact ⟨⟨x, hx⟩, h.isPreconnected_fiber_extension_to_convex_closure hs hK hclosure F hF y⟩

theorem isConnected_fiber_extension_to_closedBall
    {c : E} {r : ℝ} (h : Metric.ball c r ≃ₜ Metric.ball c r)
    (hK : IsCompact (Metric.closedBall c r))
    (F : C(Metric.closedBall c r, Metric.closedBall c r))
    (hF : ∀ z : Metric.ball c r, F ⟨z, Metric.ball_subset_closedBall z.2⟩ =
      ⟨h z, Metric.ball_subset_closedBall (h z).2⟩) (y : Metric.closedBall c r) :
    IsConnected (F ⁻¹' {y}) := by
  by_cases hr : r = 0
  · subst r
    let : Subsingleton (Metric.closedBall c (0 : ℝ)) :=
      (Metric.subsingleton_closedBall c le_rfl).coe_sort
    have heq : F ⁻¹' {y} = univ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [heq]
    exact ⟨⟨y, mem_univ _⟩, isPreconnected_univ⟩
  · exact h.isConnected_fiber_extension_to_convex_closure (convex_ball c r)
      hK (closure_ball c hr) F hF y

end Homeomorph

end
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/ExtensionFibers.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/SmoothNullImage.lean ======
section


section

noncomputable section
open Set MeasureTheory
open scoped MeasureTheory NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem volume_image_eq_zero_of_lipschitzOn {f : E → E} {K : ℝ≥0} {s : Set E}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) : volume (f '' s) = 0 := by
  let H : Measure E := Measure.hausdorffMeasure (Module.finrank ℝ E)
  have hHv : H ≪ volume := Measure.absolutelyContinuous_isAddHaarMeasure H volume
  have hvH : volume ≪ H := Measure.absolutelyContinuous_isAddHaarMeasure volume H
  apply hvH
  have hh := hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
  change H (f '' s) ≤ _ at hh
  rw [show H s = 0 from hHv hs, mul_zero] at hh
  exact le_zero_iff.mp hh

theorem volume_image_compact_eq_zero_of_contDiffOn
    {f : E → E} {Ω K : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hnull : volume K = 0) : volume (f '' K) = 0 := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith_of_isCompact hΩ hK hKΩ
  exact volume_image_eq_zero_of_lipschitzOn hL hnull

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set MeasureTheory

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem volume_image_sphere_eq_zero_of_contDiffOn
    {W : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ 1 W Ω)
    (c : E) (R : ℝ) (hsub : Metric.sphere c R ⊆ Ω) :
    volume (W '' Metric.sphere c R) = 0 :=
  volume_image_compact_eq_zero_of_contDiffOn hΩ hW (isCompact_sphere c R) hsub
    (Measure.addHaar_sphere volume c R)

theorem volume_image_subset_sphere_eq_zero_of_contDiffOn
    {W : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ 1 W Ω)
    (c : E) (R : ℝ) (hsub : Metric.sphere c R ⊆ Ω) {S : Set E}
    (hS : S ⊆ Metric.sphere c R) : volume (W '' S) = 0 :=
  measure_mono_null (image_mono hS) (volume_image_sphere_eq_zero_of_contDiffOn hΩ hW c R hsub)

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/SmoothNullImage.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryHomeomorphism.lean ======
section


section

noncomputable section

open Set Filter Metric MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Topology ContDiff NNReal

namespace Complex

theorem not_constant_on_circle_patch_of_riemann_map_extension
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ 1 W W.source) (hWi : ContDiffOn ℝ 1 W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source)
    (G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) {C : ℝ≥0}
    (hGLip : LipschitzWith C G)
    (hG : ∀ z (hz : z ∈ ball (0 : ℂ) 1),
      (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = f (W z))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) {R : ℝ} (hR : 0 < R) (c : ℂ) :
    ¬ ∀ z (hz : z ∈ sphere (0 : ℂ) 1 ∩ ball p R),
      (G ⟨z, sphere_subset_closedBall hz.1⟩ : ℂ) = c := by
  classical
  intro hconst
  obtain ⟨_, _, hclosure, hfrontier, hclt, hft, _⟩ :=
    buffered_disk_image_geometry W hr hWsource
  have hclosed : closedBall (0 : ℂ) 1 ⊆ W.source := by
    rw [hWsource]
    exact closedBall_subset_ball hr
  have hps := hclosed (sphere_subset_closedBall hp)
  have hpT := W.map_source hps
  have hpF : W p ∈ frontier f.source := by
    rw [hfsource, hfrontier]
    exact mem_image_of_mem W hp
  have hnull : volume (frontier f.source) = 0 := by
    rw [hfsource, hfrontier]
    exact DifferentialGeometry.Analysis.volume_image_sphere_eq_zero_of_contDiffOn W.open_source
      hW (0 : ℂ) 1 (sphere_subset_closedBall.trans hclosed)
  obtain ⟨ε₁, hε₁, hε₁T, L, hLip⟩ := exists_lipschitzOnWith_inverse_ball_of_contDiffOn
    W hWi hpT
  have hnear : W.symm ⁻¹' ball p R ∈ 𝓝 (W p) := by
    have hc := W.continuousOn_invFun.continuousAt (W.open_target.mem_nhds hpT)
    apply hc.preimage_mem_nhds
    change ball p R ∈ 𝓝 (W.symm (W p))
    rw [W.left_inv hps]
    exact ball_mem_nhds p hR
  obtain ⟨ε₂, hε₂, hε₂map⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hεLip : LipschitzOnWith L W.symm (ball (W p) ε) :=
    hLip.mono (ball_subset_ball (min_le_left _ _))
  have hεT : ball (W p) ε ⊆ W.target :=
    (ball_subset_ball (min_le_left _ _)).trans hε₁T
  have hεmap : MapsTo W.symm (ball (W p) ε) (ball p R) :=
    (ball_subset_ball (min_le_right _ _)).trans hε₂map
  let g : ℂ → ℂ := fun y => (G (diskRetraction (W.symm y)) : ℂ)
  have hGcomplex : LipschitzWith C (fun z : closedBall (0 : ℂ) 1 => (G z : ℂ)) := by
    intro x y
    exact hGLip x y
  have hg : LipschitzOnWith (C * L) g (ball (W p) ε) := by
    have h := (hGcomplex.comp diskRetraction_lipschitz).comp_lipschitzOnWith hεLip
    simpa only [mul_one, g, Function.comp_apply] using! h
  have hge : EqOn g f (f.source ∩ ball (W p) ε) := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hfsource ▸ hy.1
    have hzS := hclosed (ball_subset_closedBall hz)
    rw [← hzy]
    change (G (diskRetraction (W.symm (W z))) : ℂ) = f (W z)
    rw [W.left_inv hzS, diskRetraction_coe ⟨z, ball_subset_closedBall hz⟩]
    exact hG z hz
  have hgc : ∀ y ∈ frontier f.source ∩ ball (W p) ε, g y = c := by
    intro y hy
    have hyF : y ∈ W '' sphere (0 : ℂ) 1 := by
      rw [← hfrontier, ← hfsource]
      exact hy.1
    obtain ⟨z, hz, hzy⟩ := hyF
    have hzS := hclosed (sphere_subset_closedBall hz)
    have hznear : z ∈ ball p R := by
      have hh := hεmap hy.2
      rw [← hzy, W.left_inv hzS] at hh
      exact hh
    rw [← hzy]
    change (G (diskRetraction (W.symm (W z))) : ℂ) = c
    rw [W.left_inv hzS, diskRetraction_coe ⟨z, sphere_subset_closedBall hz⟩]
    exact hconst z ⟨hz, hznear⟩
  have hout : ∃ y ∈ ball (W p) ε, y ∉ closure f.source := by
    rw [hfsource]
    exact exists_exterior_point_near_frontier_buffered_disk_image W hr hWsource
      (by simpa only [hfsource] using hpF) hε
  exact not_constant_boundary_patch_of_lipschitz_extension f hf hpF hε
    (measure_mono_null inter_subset_left hnull) hout
    (hg.mono inter_subset_right) hge c hgc

end Complex

end

end

section

noncomputable section

open Set Metric
open scoped ContDiff NNReal

namespace Complex

private theorem bijective_disk_extension_of_no_constant_patch
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hes : e.source = ball (0 : ℂ) 1) (het : e.target = ball (0 : ℂ) 1)
    (G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
    (hG : ∀ z (hz : z ∈ ball (0 : ℂ) 1),
      (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = e z)
    (hpatch : ∀ p ∈ sphere (0 : ℂ) 1, ∀ R > 0, ∀ c : ℂ,
      ¬ ∀ z (hz : z ∈ sphere (0 : ℂ) 1 ∩ ball p R),
        (G ⟨z, sphere_subset_closedBall hz.1⟩ : ℂ) = c) :
    Function.Bijective G := by
  let h : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    e.homeomorphOfImageSubsetSource (by rw [hes]) ((congrArg (fun s => e ''
      s) hes.symm).trans (e.image_source_eq_target.trans het))
  have hh (z : ball (0 : ℂ) 1) : G ⟨z, ball_subset_closedBall z.2⟩ =
      ⟨h z, ball_subset_closedBall (h z).2⟩ := Subtype.ext (hG z z.2)
  have hmap (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) ∈ ball (0 : ℂ) 1) :
      (G z : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [hG z hz]
    exact het ▸ e.map_source (hes ▸ hz)
  have hsurj : Function.Surjective G := by
    intro y
    obtain ⟨x, hx⟩ := (h.isConnected_fiber_extension_to_closedBall
      (isCompact_closedBall (0 : ℂ) 1) G hh y).nonempty
    exact ⟨x, hx⟩
  refine ⟨?_, hsurj⟩
  intro x y hxy
  by_cases hxG : (G x : ℂ) ∈ ball (0 : ℂ) 1
  · have hpre (z : closedBall (0 : ℂ) 1) (hz : G z = G x) :
        (z : ℂ) ∈ ball (0 : ℂ) 1 := by
      have hzn := mem_closedBall_zero_iff.mp z.2
      rcases lt_or_eq_of_le hzn with hi | hb
      · exact mem_ball_zero_iff.mpr hi
      have hnorm := norm_extension_eq_one_on_sphere e hes het G hG
        (mem_sphere_zero_iff_norm.mpr hb)
      rw [hz] at hnorm
      exact False.elim ((ne_of_lt (mem_ball_zero_iff.mp hxG)) hnorm)
    have hx := hpre x rfl
    have hy := hpre y hxy.symm
    apply Subtype.ext
    apply e.injOn (hes ▸ hx) (hes ▸ hy)
    exact (hG x hx).symm.trans ((congrArg Subtype.val hxy).trans (hG y hy))
  · by_contra hne
    let S : Set ℂ := Subtype.val '' (G ⁻¹' {G x})
    have hS : S ⊆ sphere (0 : ℂ) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      have hzG : G z = G x := hz
      apply mem_sphere_zero_iff_norm.mpr
      apply le_antisymm (mem_closedBall_zero_iff.mp z.2)
      by_contra! hzlt
      exact hxG (hzG ▸ hmap z (mem_ball_zero_iff.mpr hzlt))
    have hconn : IsPreconnected S :=
      (h.isConnected_fiber_extension_to_closedBall (isCompact_closedBall (0 : ℂ) 1)
        G hh (G x)).isPreconnected.image Subtype.val continuous_subtype_val.continuousOn
    have hpair : S.Nontrivial := by
      refine ⟨x, ⟨x, rfl, rfl⟩, y, ⟨y, hxy.symm, rfl⟩, ?_⟩
      exact fun hv => hne (Subtype.ext hv)
    obtain ⟨p, hp, R, hR, hRS⟩ :=
      exists_relative_ball_subset_of_isPreconnected_sphere hS hconn hpair
    apply hpatch p hp R hR (G x)
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hRS hz
    have hwsub : w = ⟨z, sphere_subset_closedBall hz.1⟩ := Subtype.ext hwz
    rw [← hwsub]
    exact congrArg Subtype.val hw

theorem exists_lipschitz_homeomorph_riemann_map_comp_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ (C : ℝ≥0) (H : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1),
      LipschitzWith C H ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (H ⟨z, ball_subset_closedBall hz⟩ : ℂ) = f (W z)) ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (H.symm ⟨z, ball_subset_closedBall hz⟩ : ℂ) = W.symm (f.symm z)) := by
  have hD : ball (0 : ℂ) 1 ⊆ W.source := by
    rw [hWsource]
    exact ball_subset_ball hr.le
  let W₁ := W.restrOpen (ball (0 : ℂ) 1) isOpen_ball
  have hW₁s : W₁.source = ball (0 : ℂ) 1 := inter_eq_right.mpr hD
  have hW₁t : W₁.target = f.source := by
    rw [← W₁.image_source_eq_target, hW₁s, hfsource]
    rfl
  let e := W₁.trans' f hW₁t
  have hes : e.source = ball (0 : ℂ) 1 := hW₁s
  have het : e.target = ball (0 : ℂ) 1 := hftarget
  obtain ⟨C, G, hGLip, hG⟩ :=
    exists_lipschitz_riemann_map_comp_extension_of_buffered_disk
      W f hr hWsource hW hWi hfsource hftarget hf
  have hbij : Function.Bijective G := bijective_disk_extension_of_no_constant_patch e hes het G hG
    (fun p hp R hR c => not_constant_on_circle_patch_of_riemann_map_extension W f hr hWsource
      (hW.of_le (by simp)) (hWi.of_le (by simp)) hfsource hf G hGLip hG hp hR c)
  let H := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousClosed G.continuous
    G.continuous.isClosedMap
  refine ⟨C, H, hGLip, hG, ?_⟩
  intro z hz
  have hzT : z ∈ e.target := het ▸ hz
  have hi : e.symm z ∈ ball (0 : ℂ) 1 := hes ▸ e.map_target hzT
  have heq : H ⟨e.symm z, ball_subset_closedBall hi⟩ = ⟨z, ball_subset_closedBall hz⟩ := by
    apply Subtype.ext
    exact (hG _ hi).trans (e.right_inv hzT)
  have hiH := congrArg H.symm heq
  rw [H.symm_apply_apply] at hiH
  exact (congrArg Subtype.val hiH).symm

theorem exists_homeomorph_riemann_map_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ F : closure f.source ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z (hz : z ∈ f.source), (F ⟨z, subset_closure hz⟩ : ℂ) = f z) ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (F.symm ⟨z, ball_subset_closedBall hz⟩ : ℂ) = f.symm z) := by
  obtain ⟨_, H, _, hH, hHi⟩ :=
    exists_lipschitz_homeomorph_riemann_map_comp_of_buffered_disk
      W f hr hWsource hW hWi hfsource hftarget hf
  have hclosed : closedBall (0 : ℂ) 1 ⊆ W.source := by
    rw [hWsource]
    exact closedBall_subset_ball hr
  have hcl : W '' closedBall (0 : ℂ) 1 = closure f.source := by
    rw [hfsource]
    exact (buffered_disk_image_geometry W hr hWsource).2.2.1.symm
  let J := W.homeomorphOfImageSubsetSource hclosed hcl
  let F := J.symm.trans H
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := hfsource ▸ hz
    have hi : W.symm (W x) = x := W.left_inv (hclosed (ball_subset_closedBall hx))
    change (H (J.symm ⟨W x, _⟩) : ℂ) = f (W x)
    have heq : J.symm ⟨W x, subset_closure hz⟩ = ⟨x, ball_subset_closedBall hx⟩ := Subtype.ext hi
    rw [heq]
    exact hH x hx
  · intro z hz
    change W (H.symm ⟨z, ball_subset_closedBall hz⟩) = f.symm z
    rw [hHi z hz]
    apply W.right_inv
    have hfs : f.symm z ∈ W '' ball (0 : ℂ) 1 := hfsource ▸ f.map_target (hftarget ▸ hz)
    obtain ⟨x, hx, hxf⟩ := hfs
    rw [← hxf]
    exact W.map_source (hclosed (ball_subset_closedBall hx))

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryHomeomorphism.lean ======
