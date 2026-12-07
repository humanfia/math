-- Adapted from this LOT tree, o008/x0023 at 6af30d4, InhomogeneousHessian.lean,
-- using the principal and residual matrices of o018, WeakChart.lean.
import Submission.Obl.Weinstein__boundedCoulombGauge.InhomogeneousElliptic
import Submission.Obl.Weinstein__hessianSpectralWindows.WeakChart

/-! # Regularity for the framed Hessian with a smooth right-hand side -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedCoulombGauge.WeakChart

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.RealEllipticRegularity
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_in_double)
open Set Metric Filter Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Test the Hessian against all smooth variations. -/
def WeakEquation (r : ℝ) (u : Configuration I M) (t : ℝ) (w : SectionL2 g) (f : M → Fiber) : Prop :=
  ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v →
    (∫ x, ⟪w x, fiberEquiv (hessian g r u t v x)⟫ ∂g.vol) =
      ∫ x, ⟪f x, fiberEquiv (v x)⟫ ∂g.vol

private def source (i : Fin c.size) (f : M → Fiber) (p : BoxSpace) (l : PhysIndex) :=
  g.frame.boxDensity (c.chart i) p * ⟪f (c.chart i p), physBasis l⟫

variable [CompactSpace M] [T2Space M]
  (r : ℝ) {u : Configuration I M} (t : ℝ) (w : SectionL2 g)
  (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {f : M → Fiber} (hf : ContMDiff I 𝓘(ℝ,Fiber) ∞ f)
  (hw : WeakEquation g r u t w f)

set_option maxHeartbeats 800000 in
include hw hu hf in
private theorem test_row (i : Fin c.size) {q : BoxSpace → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ box) (l : PhysIndex) :
    let T := coordinateTest boxBasis (principalMatrix g i) (residualMatrix g i r u t 0)
      (fun p => physCoord (w (c.chart i p))) q
    let D := fun p => T p l - q p * source g i f p l
    Integrable D ∧ (∫ p, D p) = 0 := by
  let _ := framed_volume_finite g
  let e := c.chart i
  let b := physBasis l
  let χ := chartTest e q
  let v (x : M) := χ x • fiberEquiv.symm b
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := chartTest_contMDiff (c.smooth i) hq hc hs
  have hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v := hχ.smul contMDiff_const
  let J (x : M) := ⟪w x, fiberEquiv (hessian g r u t v x)⟫ - ⟪f x, fiberEquiv (v x)⟫
  have hH := fiberEquiv.continuous.comp (HessianEnergy.hessian_smooth g hu r t hv).continuous
  have hLp := hH.memLp_of_hasCompactSupport (μ := g.vol) (p := 2) (.of_compactSpace _)
  have h₁ := (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) w (hLp.toLp _)).congr
    (hLp.coeFn_toLp.mono fun x hx => congrArg (inner ℝ (w x)) hx)
  have h₂ : Integrable (fun x => ⟪f x, fiberEquiv (v x)⟫) g.vol := (hf.continuous.inner (fiberEquiv.continuous.comp hv.continuous)).integrable_of_hasCompactSupport
    (μ := g.vol) (.of_compactSpace _)
  have zeroJ : (∫ x, J x ∂g.vol) = 0 := (integral_sub h₁ h₂).trans (sub_eq_zero.mpr (hw v hv))
  have offJ (x : M) (hx : x ∉ e '' box) : J x = 0 := by
    have off : χ =ᶠ[𝓝 x] (0 : M → ℝ) := notMem_tsupport_iff_eventuallyEq.mp
      (fun hy => hx (image_mono hs (chartTest_support (c.smooth i) hc hs hy)))
    have hd (j : Fin 3) : g.frame.deriv j χ x = 0 := by
      change mfderiv I 𝓘(ℝ) χ x _ = 0
      rw [off.mfderiv_eq]
      change mfderiv I 𝓘(ℝ) (fun _ : M => (0:ℝ)) x _ = 0
      rw [mfderiv_const]
      rfl
    have hess := hessian_scalar_constant_test g r u t (fiberEquiv.symm b) hχ x
    change hessian g r u t v x = _ at hess
    have hzero : χ x = 0 := off.eq_of_nhds
    have hzsym : hessianSymbol (fun _ => 0) (fiberEquiv.symm b) = 0 := by
      simp [hessianSymbol]
      rfl
    rw [funext hd, hzsym, hzero, zero_smul, add_zero] at hess
    simp only [J, hess, v, hzero, zero_smul, map_zero, inner_zero_right, sub_self]
  obtain ⟨hi,hint⟩ := chart_weighted_integral g i (v := J) (h₁.sub h₂) offJ
  let T := coordinateTest boxBasis (principalMatrix g i) (residualMatrix g i r u t 0)
    (fun p => physCoord (w (e p))) q
  let D (p : BoxSpace) := T p l - q p * source g i f p l
  have onBox (p : BoxSpace) (hp : p ∈ box) : D p = g.frame.boxDensity e p • J (e p) := by
    let dq (j : Fin 3) := fderiv ℝ q p (boxBasis (EuclideanSpace.single j 1))
    have coeff (m : Fin 3) : g.frame.deriv m χ (e p) = ∑ j, dq j * coeffAxes g.frame e j p m := by
      rw [chartTest_frame_deriv (c.smooth i) g.frame hq hc hs hp]
      conv_lhs => rw [← model_expansion (ChartAxes.reference g.frame e m p)]
      simp only [dq, coeffAxes, map_sum, map_smul, smul_eq_mul, mul_comm]
    have symb : fiberEquiv (hessianSymbol (fun m => g.frame.deriv m χ (e p)) (fiberEquiv.symm b)) =
        ∑ j, dq j • physicalSymbol (coeffAxes g.frame e j p) b := by
      calc
        _ = physicalSymbol (fun m => g.frame.deriv m χ (e p)) b :=
          congrArg (fun z : Variation => fiberEquiv z)
            (symbolMap_apply (fun m => g.frame.deriv m χ (e p)) (fiberEquiv.symm b)).symm
        _ = physicalSymbol (fun m => ∑ j, dq j * coeffAxes g.frame e j p m) b :=
          congrArg (fun ξ => physicalSymbol ξ b) (funext coeff)
        _ = _ := (physicalSymbol_sum dq (fun j => coeffAxes g.frame e j p) b).symm
    have hχp : χ (e p) = q p := (chartTest_eventuallyEq (c.smooth i) hp (q := q)).eq_of_nhds
    simp only [D,T,coordinateTest,principalMatrix,residualMatrix,testMatrix_apply,
      ContinuousLinearEquiv.symm_apply_apply,source,J,v,hessian_scalar_constant_test g r u t _ hχ,
      map_add,map_smul,inner_add_right,real_inner_smul_right,residualColumn,zero_smul,sub_zero,
      hχp,ContinuousLinearEquiv.apply_symm_apply,smul_eq_mul,symb,inner_sum]
    dsimp only [dq,b,e]
    ring_nf
    simp only [Finset.mul_sum, mul_comm, mul_assoc]
  have offD (p : BoxSpace) (hp : p ∉ box) : D p = 0 := by
    have hz : p ∉ tsupport q := fun hy => hp (hs hy)
    have hd : fderiv ℝ q p = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hz (tsupport_fderiv_subset ℝ hy))
    simp [D,T,coordinateTest,hd,image_eq_zero_of_notMem_tsupport hz]
  have hae : D =ᵐ[volume.restrict box] fun p => g.frame.boxDensity e p • J (e p) :=
    ae_restrict_of_forall_mem box_open.measurableSet onBox
  change Integrable D ∧ (∫ p, D p) = 0
  exact ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero (hi.congr hae.symm) offD,
    (setIntegral_eq_integral_of_forall_compl_eq_zero offD).symm.trans
      ((integral_congr_ae hae).trans (hint.trans zeroJ))⟩

include hw hu hf in
/-- Smooth forcing gives a smooth representative for every weak solution. -/
theorem smooth_of_weak_equation :
    ∃ v : M → Fiber, ContMDiff I 𝓘(ℝ,Fiber) ∞ v ∧ (fun x => w x) =ᵐ[g.vol] v := by
  let _ := framed_volume_finite g
  let _ := framed_volume_open_pos g
  apply smooth_rep_of_local_Ck
  intro n x
  obtain ⟨i,p,hp,rfl⟩ := c.covers x
  let v (y : BoxSpace) := physCoord (w (c.chart i y))
  have hv : IntegrableOn v box := integrableOn_box_comp_chart g i
    (physCoord.toContinuousLinearMap.integrable_comp (φ := fun x => w x) ((Lp.memLp w).integrable (by norm_num)))
  have hs : ContDiffOn ℝ ∞ (source g i f) box := by
    apply contDiffOn_pi.mpr
    intro l
    apply (chartDensity_contDiffOn g.frame (c.smooth i)).mul
    intro y hy
    exact ((((hf _).comp y (c.smooth i y (box_in_double hy)).2.1).contDiffAt).inner ℝ contDiffAt_const).contDiffWithinAt
  let _ : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have fin : (volume : Measure BoxSpace) box ≠ ⊤ :=
    ((measure_mono box_in_double).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have pos := Submission.Obl.Weinstein__framedPrimitivePairing.frame_boxDensity_pos g.frame
    (c.smooth i) (box_in_double hp)
  obtain ⟨F,hF,W,hn,ho,hW,he⟩ := InhomogeneousElliptic.local_Ck boxBasis volume box_open fin
    (principalMatrix_smooth g i) (residualMatrix_smooth g i r u t 0 hu) hs hv
    (fun q hq hc hq' => by
      have h := test_row g r t w hu hf hw i hq hc hq'
      have int := fun l => (h l).1
      exact ⟨integrable_pi_iff.mpr int,funext fun l => (eval_integral int l).trans (h l).2⟩)
    hp (principal_matrix_injective g.frame (c.smooth i) hp pos) n
  let V := physCoord.symm ∘ F
  have hV : ContDiff ℝ n V := physCoord.symm.contDiff.comp hF
  have eqV : (fun y => w (c.chart i y)) =ᵐ[volume.restrict W] V :=
    he.mono (fun y hy => (physCoord.symm_apply_apply _).symm.trans (congrArg physCoord.symm hy))
  have src : W ⊆ (c.chart i).source := fun y hy => (c.smooth i y (box_in_double (hW hy))).1
  refine ⟨c.chart i '' W, V ∘ (c.chart i).symm, mem_image_of_mem _ (mem_of_mem_nhds hn),
    (c.chart i).isOpen_image_of_subset_source ho src, ?_,
    ae_chart_rep g i (Lp.stronglyMeasurable w).measurable hV.continuous ho hW eqV⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (hV.contMDiff.contMDiffAt.comp _ ((c.smooth i y (box_in_double (hW hy))).2.2.of_le (by simp))).contMDiffWithinAt

end Submission.Obl.Weinstein__boundedCoulombGauge.WeakChart
