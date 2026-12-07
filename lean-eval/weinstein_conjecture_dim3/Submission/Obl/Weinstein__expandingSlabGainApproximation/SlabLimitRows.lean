-- Adapted from this LOT tree, o060/x0158 at 8e5139c, SlabLimitRows.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.PhysicalLimit
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticGauge

/-! # The pointwise extended equation and spinor bound of a strong slab limit -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FloerContinuationData Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open VariationHilbert SpectralBands ReferenceFlow HessianGradient MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Interval Topology NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

theorem residual_rows {F : ℝ × M → Variation} (hF : TimePath.Smooth I F)
    (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (t : ℝ) (x : M) :
    CylinderCore.residual g (SpatialTimePowers.magneticSource g h) ρ F t x =
      Extended.residual g h ρ F (t,x) := by
  let v := CylinderCore.velocity F (t,x)
  have d : HasDerivAt (fun s => F (s,x)) v t := TimePath.hasDerivAt_slice hF t x
  apply Prod.ext
  · funext j
    have dv : deriv (fun s => (F (s,x)).1 j) t = v.1 j :=
      (((ContinuousLinearMap.proj j).comp formPart).hasFDerivAt.comp_hasDerivAt t d).deriv
    change v.1 j + (g.frame.curl _ x j - g.frame.deriv j _ x - moment j _ / 2 +
      ρ t * g.frame.components a x j - g.frame.curl (g.frame.components h) x j) = _
    simp only [Extended.residual,Extended.electric,dv]
    ring
  · apply Prod.ext
    · have dv : deriv (fun s => (F (s,x)).2.1) t = v.2.1 := (spinPart.hasFDerivAt.comp_hasDerivAt t d).deriv
      change v.2.1 + (g.frame.dirac _ _ x + _ + ρ t • (0:Spinor) - 0) = _
      simp only [Extended.residual,TimePath.dt,dv,smul_zero,add_zero,sub_zero,add_assoc]
    · have dv : deriv (fun s => (F (s,x)).2.2) t = v.2.2 := (gaugePart.hasFDerivAt.comp_hasDerivAt t d).deriv
      change v.2.2 + (g.frame.divergence _ x + ρ t * 0 - 0) = _
      simp only [Extended.residual,TimePath.dt,dv,mul_zero,add_zero,sub_zero]

theorem residual_cont {F : ℝ × M → Variation} (hF : TimePath.Smooth I F)
    (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) : Continuous (Extended.residual g h ρ F) := by
  have b := formPart.contDiff.contMDiff.comp hF
  have s := spinPart.contDiff.contMDiff.comp hF
  have z := gaugePart.contDiff.contMDiff.comp hF
  have β := contMDiff_pi_module_iff.mp (Extended.smooth_electric g.frame hF)
  have cur := contMDiff_pi_module_iff.mp (TimePath.smooth_curl g.frame b)
  have mag (j : Fin 3) : Continuous (fun p : ℝ × M => (Extended.residual g h ρ F p).1 j) := by
    have cm : Continuous (fun v : Spinor => moment j v) := by
      unfold moment cliff realPair
      split_ifs <;> fun_prop
    exact (((((β j).continuous.add (cur j).continuous).sub ((cm.comp s.continuous).div_const 2)).add
      ((cρ.comp continuous_fst).mul ((Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)).continuous.comp continuous_snd))).sub
      ((ChartAxes.smooth_curl g.frame h j).continuous.comp continuous_snd))
  have dir := ((TimePath.smooth_dt s).add (TimePath.smooth_dirac g.frame b s)).add
    (spinPart.contDiff.contMDiff.comp (KineticTests.smooth_phase hF))
  exact (continuous_pi mag).prodMk (dir.continuous.prodMk ((TimePath.smooth_dt z).add
    (TimePath.smooth_divergence g.frame b)).continuous)

local notation "h₀" => (contMDiff_const (c := (0 : Spinor)) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (Configuration.spinor (Picard.referenceConfig a)))
local notation "J" => graphValue g (u := Picard.referenceConfig a) h₀ 0 0
local notation "T" => graphAction g (u := Picard.referenceConfig a) h₀ 0 0
local notation "Q" => graphBilinear g (u := Picard.referenceConfig a) h₀ 0 0 quadraticFiber

/-- Uniqueness of the Hilbert derivative makes the integrated residual zero.
The framed volume is positive on opens, hence the smooth residual vanishes pointwise. -/
theorem equation_of_graph {W : ℝ × M → Variation} (hW : TimePath.Smooth I W)
    (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ)
    (flow : ∀ t, HasDerivAt (fun s => J (CylinderCore.graphPath g hW s))
      (-(T (CylinderCore.graphPath g hW t) + (Q (CylinderCore.graphPath g hW t) (CylinderCore.graphPath g hW t) +
        (couplingColumn g (ρ t) - smoothAsLp g (SpatialTimePowers.magneticSource g h))))) t) :
    ∀ p, Extended.residual g h ρ W p = 0 := by
  rintro ⟨t,x⟩
  have d := (CylinderCore.deriv_physical g hW t).unique (flow t)
  have eq := CylinderCore.residual_norm_sq g (SpatialTimePowers.magneticSource g h) ρ hW t
  rw [d,neg_add_cancel,norm_zero,zero_pow (by decide : 2 ≠ 0)] at eq
  let row (y : M) := Extended.residual g h ρ W (t,y)
  have c : Continuous row := (residual_cont g hW h cρ).comp (continuous_const.prodMk continuous_id)
  have e : l2Pair g row row = 0 := by
    simpa only [row,l2Pair,residual_rows g hW h,physical_norm_sq] using eq.symm
  exact congrFun ((l2Pair_self_eq_zero g c).mp e) x

theorem cap_of_pointwise {W : ℝ × M → Variation} (hW : TimePath.Smooth I W) {K : ℝ}
    (cap : ∀ p, realPair (W p).2.1 (W p).2.1 ≤ K) (t : ℝ) :
    KineticTests.path g hW t ∈ CappedSource.cap g.vol (Real.sqrt K).toNNReal := by
  filter_upwards [CylinderCore.measured_ae g hW.continuous t] with x hx
  change ‖(fiberEquiv.symm (CylinderCore.measured g hW.continuous t x)).2.1‖ ≤ _
  rw [hx,ContinuousLinearEquiv.symm_apply_apply]
  exact (spin_norm_le _).trans ((Real.sqrt_le_sqrt ((spinPair_value _ _).le.trans (cap (t,x)))).trans
    (Real.le_coe_toNNReal _))

/-- Closedness of the physical spinor mass cap, with its exact numerical constant. -/
theorem exact_spin_limit {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W) {K : ℝ}
    (spin : ∀ n p, realPair (F n p).2.1 (F n p).2.1 ≤ K)
    (hc : Tendsto (fun n => KineticTests.path g (hF n)) atTop (𝓝 (KineticTests.path g hW))) :
    ∀ p, realPair (W p).2.1 (W p).2.1 ≤ K := by
  rintro ⟨t,x⟩
  let m (v : Fiber) := realPair (fiberEquiv.symm v).2.1 (fiberEquiv.symm v).2.1
  have cm : Continuous m := by
    change Continuous (fun v : Fiber => realPair (fiberEquiv.symm v).2.1 (fiberEquiv.symm v).2.1)
    simp_rw [realPair_self_eq_sq_norms]
    exact (fiberEquiv.symm.continuous.snd.fst.fst.norm.pow 2).add (fiberEquiv.symm.continuous.snd.fst.snd.norm.pow 2)
  let f n := KineticTests.path g (hF n) t
  let w := KineticTests.path g hW t
  have lim : Tendsto f atTop (𝓝 w) := ((continuous_eval_const t).tendsto (KineticTests.path g hW)).comp hc
  obtain ⟨φ,_,ae⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have bound (n : ℕ) : ∀ᵐ y ∂g.vol, m (f n y) ≤ K := by
    filter_upwards [CylinderCore.measured_ae g (hF n).continuous t] with y hy
    simpa only [f,KineticTests.path,hy,m,ContinuousLinearEquiv.symm_apply_apply] using! spin n (t,y)
  have atMost : ∀ᵐ y ∂g.vol, realPair (W (t,y)).2.1 (W (t,y)).2.1 ≤ K := by
    filter_upwards [ae,ae_all_iff.mpr bound,CylinderCore.measured_ae g hW.continuous t] with y hy hb hv
    have v := le_of_tendsto ((cm.tendsto (w y)).comp hy) (.of_forall fun n => hb (φ n))
    simpa only [w,KineticTests.path,hv,m,ContinuousLinearEquiv.symm_apply_apply] using v
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  have c : Continuous (fun y => realPair (W (t,y)).2.1 (W (t,y)).2.1) := by
    have s : Continuous (fun y : M => (W (t,y)).2.1) := (spinPart.continuous.comp hW.continuous).comp (continuous_const.prodMk continuous_id)
    simp_rw [realPair_self_eq_sq_norms]
    exact (s.fst.norm.pow 2).add (s.snd.norm.pow 2)
  have point := Measure.eq_of_ae_eq (atMost.mono fun _ hy => min_eq_left hy) (c.min continuous_const) c
  exact min_eq_left_iff.mp (congrFun point x)

end Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation
