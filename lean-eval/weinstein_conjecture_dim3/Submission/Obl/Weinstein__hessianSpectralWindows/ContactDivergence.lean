-- Adapted from this LOT tree, o008/x0023 at cdadef8, ContactDivergence.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.FramedDivergence
import Submission.Obl.Weinstein__hessianSpectralWindows.ChartAxes
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume

/-! # Full support of frame volume and divergence of magnetic curvature -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Lib.GaugePatching Submission.Lib.ReebFlow
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_in_double)
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_in_chart framed_volume_finite chartVolume)
open Set MeasureTheory Filter Metric Bundle
open scoped Manifold ContDiff Topology NNReal ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}

omit [T2Space M] in
/-- Every nonempty open set has positive frame volume. -/
theorem framed_volume_open_pos (g : Background a c) : g.vol.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩ hzero
  obtain ⟨i,p,hp,rfl⟩ := c.covers x
  let e := c.chart i
  have hc : ContinuousOn e box := e.continuousOn.mono fun y hy => (c.smooth i y (box_in_double hy)).1
  have hm := hc.aemeasurable (μ := (volume : Measure BoxSpace)) box_open.measurableSet
  obtain ⟨L,_,hL,_⟩ := framed_volume_in_chart g i
  have hle : chartVolume e ≤ (L : ℝ≥0∞) • g.vol :=
    hL.trans (_root_.smul_le_smul_left _ Measure.restrict_le_self)
  have h := hle U
  rw [smul_apply, smul_eq_mul, hzero, mul_zero, nonpos_iff_eq_zero] at h
  change (volume.restrict box).map e U = 0 at h
  rw [Measure.map_apply_of_aemeasurable hm hU.measurableSet,
    Measure.restrict_apply₀ (hm.nullMeasurableSet_preimage hU.measurableSet)] at h
  have hn : e ⁻¹' U ∩ box ∈ 𝓝 p := inter_mem
    ((c.smooth i p (box_in_double hp)).2.1.continuousAt (hU.mem_nhds hx)) (box_open.mem_nhds hp)
  exact (Measure.measure_pos_of_mem_nhds volume hn).ne' h

omit [FiniteDimensional ℝ E] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The first-order divergence product rule in frame components. -/
theorem frame_divergence_mul (f : Frame I M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {b : M → Fin 3 → ℝ} (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) (x : M) :
    f.divergence (fun y j => φ y * b y j) x =
      (∑ j, f.deriv j φ x * b x j) + φ x * f.divergence b x := by
  have hd (j : Fin 3) : f.deriv j (fun y => φ y * b y j) x =
      f.deriv j φ x * b x j + φ x * f.deriv j (fun y => b y j) x := by
    have h := frame_deriv_bilinear f (ContinuousLinearMap.mul ℝ ℝ) hφ (hb j) j x
    exact h
  simp only [Frame.divergence, hd, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_sub, Finset.mul_sum]
  have he (k : Fin 3) : f.christoffel j j k x * (φ x * b x k) = φ x * (f.christoffel j j k x * b x k) := by ring
  simp only [he]
  ring

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem smooth_frame_divergence (f : Frame I M) {b : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) :
    ContMDiff I 𝓘(ℝ) ∞ (f.divergence b) :=
  ContMDiff.sum fun j _ => (frame_deriv_smooth f (hb j) j).sub
    (ContMDiff.sum fun k _ => (ChartAxes.smooth_christoffel f j j k).mul (hb k))

variable [I.Boundaryless] [CompactSpace M]

/-- Exterior derivatives have divergence-free magnetic vector in any smooth orthonormal
frame with its volume. This is the weak Stokes identity tested on the divergence itself. -/
theorem framed_divergence_curl_zero (g : Background a c) (P : OneForm I (M := M)) (x : M) :
    g.frame.divergence (g.frame.curl (g.frame.components P)) x = 0 := by
  let f := g.frame
  let b := f.curl (f.components P)
  let d := f.divergence b
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j) := ChartAxes.smooth_curl f P j
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := smooth_frame_divergence f hb
  let G := frameExterior f P
  let Q := gaugeDifferential hd
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  let : ∀ x : M, AddCommMonoid (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (AddCommMonoid (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  let zeroF : TwoForm I (M := M) := ⟨fun _ => 0, contMDiff_zeroSection ℝ _⟩
  have hQ : IsExteriorDerivative I Q zeroF := by
    intro X Y q
    change 0 = _ - _ - _
    have hh := gaugeDifferential_commutator hd X Y q
    exact (sub_eq_zero.mpr hh.symm).symm
  have hst := Submission.Obl.Weinstein__framedPrimitivePairing.framed_stokes g hQ (frameExterior_derivative f P)
  let grad (q : M) := ∑ j, f.deriv j d q * b q j
  have hg : ContMDiff I 𝓘(ℝ) ∞ grad := ContMDiff.sum fun j _ => (frame_deriv_smooth f hd j).mul (hb j)
  have hgrad : (∫ q, grad q ∂g.vol) = 0 := by
    have hmag (q : M) (j : Fin 3) : g.frame.magnetic zeroF q j = 0 := rfl
    have hz : pairing g P zeroF = 0 := by simp [pairing, hmag]
    rw [hz] at hst
    change (∫ q, ∑ j, f.components Q q j * f.magnetic G q j ∂g.vol) = 0 at hst
    have hgmag (q : M) (j : Fin 3) : f.magnetic G q j = b q j := frame_magnetic_curl f (frameExterior_derivative f P) q j
    simp_rw [hgmag] at hst
    exact hst
  have htest := framed_integral_divergence g (fun q j => d q * b q j) (fun j => hd.mul (hb j))
  have heq (q : M) : f.divergence (fun y j => d y * b y j) q = grad q + d q ^ 2 := by
    rw [frame_divergence_mul f hd hb]
    change grad q + d q * d q = _
    ring
  change (∫ q, f.divergence (fun y j => d y * b y j) q ∂g.vol) = 0 at htest
  have hh : Integrable (fun q => d q ^ 2) g.vol :=
    (hd.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [heq] at htest
  rw [integral_add (hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hh,
    hgrad, zero_add] at htest
  have hae := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg (d q)) hh).mp htest
  have hfun := Measure.eq_of_ae_eq hae (hd.continuous.pow 2) continuous_zero
  exact eq_zero_of_pow_eq_zero (congrFun hfun x)

/-- The frame components of an adapted contact covector are divergence-free. -/
theorem framed_contact_divergence_zero (g : Background a c) (x : M) :
    g.frame.divergence (g.frame.components a) x = 0 := by
  have h := framed_divergence_curl_zero g a x
  rw [show g.frame.curl (g.frame.components a) = fun y j => (2:ℝ) * g.frame.components a y j
    from funext fun y => funext (g.adapted y)] at h
  rw [frame_divergence_mul g.frame (b := g.frame.components a) (φ := fun _ => 2) contMDiff_const
    (fun j => contMDiff_oneForm_apply a (g.frame.vec j))] at h
  have hd (j : Fin 3) : g.frame.deriv j (fun _ : M => (2:ℝ)) x = 0 := by
    simp only [Frame.deriv, mfderiv_const]
    rfl
  simp only [hd, zero_mul, Finset.sum_const_zero, zero_add] at h
  linarith

end Submission.Obl.Weinstein__hessianSpectralWindows
