-- Adapted from this LOT tree, o058/x0146 at fb4a70a, PhysicalGain.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MeasuredCylinder
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TemporalGauge
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GainDual
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianAdjoint

/-! # The physical ramp gain in measured connection coordinates -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalGain

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.FramedRampEstimate Submission.Lib.ReebFlow
open Submission.Obl.Weinstein__hessianSpectralWindows
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Interval

abbrev Row := Fin 3 → ℝ
abbrev Fiber := EuclideanSpace ℝ (Fin 3)

def liftRow : Row ≃L[ℝ] Fiber := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

abbrev Smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : ℝ × M → V) :=
  ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,V) ∞ u

def velocity (B : ℝ × M → Row) (p : ℝ × M) (j : Fin 3) := deriv (fun s => B (s,p.2) j) p.1

theorem smooth_velocity {B : ℝ × M → Row} (hB : Smooth (I := I) B) : Smooth (I := I) (velocity B) :=
  contMDiff_pi_module_iff.mpr fun j => smooth_time_derivative _ ((contMDiff_pi_module_iff.mp hB) j)

def gradient (f : Frame I M) (z : ℝ × M → ℝ) (p : ℝ × M) (j : Fin 3) :=
  f.deriv j (fun y => z (p.1,y)) p.2

theorem smooth_gradient (f : Frame I M) {z : ℝ × M → ℝ} (hz : Smooth (I := I) z) :
    Smooth (I := I) (gradient f z) :=
  contMDiff_pi_module_iff.mpr fun j => smooth_spatial_derivative f j hz

def kinetic (f : Frame I M) (B : ℝ × M → Row) (z : ℝ × M → ℝ) (p : ℝ × M) : Row :=
  velocity B p - gradient f z p

theorem smooth_kinetic (f : Frame I M) {B : ℝ × M → Row} {z : ℝ × M → ℝ}
    (hB : Smooth (I := I) B) (hz : Smooth (I := I) z) : Smooth (I := I) (kinetic f B z) :=
  (smooth_velocity hB).sub (smooth_gradient f hz)

def adjoint (f : Frame I M) (w : ℝ × M → Row) (p : ℝ × M) :=
  -f.divergence (fun y => w (p.1,y)) p.2

theorem smooth_adjoint (f : Frame I M) {w : ℝ × M → Row} (hw : Smooth (I := I) w) :
    Smooth (I := I) (adjoint f w) :=
  (ContMDiff.sum fun j _ => (smooth_spatial_derivative f j (contMDiff_pi_module_iff.mp hw j)).sub
    (ContMDiff.sum fun k _ => ((ChartAxes.smooth_christoffel f j j k).comp contMDiff_snd).mul
      (contMDiff_pi_module_iff.mp hw k))).neg

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

/-- Physical L² path of a connection, or any spatial one-form in frame coordinates. -/
def row {B : ℝ × M → Row} (hB : Continuous B) : C(ℝ,Lp Fiber 2 g.vol) :=
  MeasuredCylinder.measured g.vol (liftRow.continuous.comp hB)

theorem deriv_row {B : ℝ × M → Row} (hB : Smooth (I := I) B) (t : ℝ) :
    HasDerivAt (row g hB.continuous) (row g (smooth_velocity hB).continuous t) t := by
  apply MeasuredCylinder.hasDerivAt
  intro s x
  apply liftRow.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
  apply hasDerivAt_pi.mpr
  intro j
  have hs : ContDiff ℝ ∞ (fun q => B (q,x) j) :=
    ((contMDiff_pi_module_iff.mp hB j).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  exact (hs.differentiable (by simp) s).hasDerivAt

theorem inner_row {B C : ℝ × M → Row} (hB : Continuous B) (hC : Continuous C) (t : ℝ) :
    inner ℝ (row g hB t) (row g hC t) = ∫ x, ∑ j, B (t,x) j * C (t,x) j ∂g.vol := by
  rw [row,row,MeasuredCylinder.inner_measured]
  simp only [Function.comp_apply,PiLp.inner_apply,Real.inner_apply]
  rfl

theorem norm_row_sq {B : ℝ × M → Row} (hB : Continuous B) (t : ℝ) :
    ‖row g hB t‖^2 = ∫ x, ∑ j, B (t,x) j ^ 2 ∂g.vol := by
  simpa only [sq] using (real_inner_self_eq_norm_sq (row g hB t)).symm.trans (inner_row g hB hB t)

def contactField (ρ : ℝ → ℝ) (p : ℝ × M) (j : Fin 3) := deriv ρ p.1 * g.frame.components a p.2 j

theorem contact_cont {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : Continuous (contactField g ρ) :=
  continuous_pi fun j => (hρ.continuous_deriv (by simp) |>.comp continuous_fst).mul
    ((contMDiff_oneForm_apply a (g.frame.vec j)).continuous.comp continuous_snd)

variable [T2Space M]

/-- Curl symmetry and adaptedness express the contact term using the undifferentiated connection. -/
theorem contact_test {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {B : ℝ × M → Row}
    (hB : Smooth (I := I) B) (t : ℝ) :
    (∫ x, deriv ρ t / 2 * ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j ∂g.vol) =
      inner ℝ (row g (contact_cont g hρ) t) (row g hB.continuous t) := by
  have hs (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => B (t,x) j) :=
    (contMDiff_pi_module_iff.mp hB j).comp (contMDiff_const.prodMk contMDiff_id)
  rw [inner_row,integral_const_mul,framed_curl_adjoint g (b := g.frame.components a) (d := fun y => B (t,y)) (fun j => contMDiff_oneForm_apply a (g.frame.vec j)) hs]
  simp_rw [g.adapted]
  have h (x : M) : (∑ j, B (t,x) j * (2 * g.frame.components a x j)) =
      2 * ∑ j, g.frame.components a x j * B (t,x) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h' (x : M) : (∑ j, contactField g ρ (t,x) j * B (t,x) j) =
      deriv ρ t * ∑ j, g.frame.components a x j * B (t,x) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [contactField]; ring
  simp_rw [h,h',integral_const_mul]
  ring

/-- Equality of the frozen twofold space-time gain with the Hilbert-space kinetic gain. -/
theorem gain_eq {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {B : ℝ × M → Row} {z : ℝ × M → ℝ}
    (hB : Smooth (I := I) B) (hz : Smooth (I := I) z) :
    TemporalGauge.gain g ρ B z = GainDual.gain (row g (contact_cont g hρ)) (row g hB.continuous)
      (row g (smooth_kinetic g.frame hB hz).continuous) := by
  unfold TemporalGauge.gain GainDual.gain
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [norm_row_sq g (smooth_kinetic g.frame hB hz).continuous t,← contact_test g hρ hB t]
  have hkin : Continuous (fun x => ∑ j, kinetic g.frame B z (t,x) j ^ 2) :=
    continuous_finsetSum _ fun j _ =>
      (((contMDiff_pi_module_iff.mp (smooth_kinetic g.frame hB hz) j).continuous.comp
        (continuous_const.prodMk continuous_id)).pow 2)
  have hs (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => B (t,x) j) :=
    (contMDiff_pi_module_iff.mp hB j).comp (contMDiff_const.prodMk contMDiff_id)
  have hc (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => g.frame.curl (fun y => B (t,y)) x j) :=
    ((frame_deriv_smooth g.frame (hs _) _).sub (frame_deriv_smooth g.frame (hs _) _)).sub
      (ContMDiff.sum fun k _ => (frame_bracket_smooth g.frame _ _ k).mul (hs k))
  have H : Continuous (fun x => deriv ρ t / 2 * ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j) :=
    by
      have hc' : Continuous (fun x => ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j) := by
        apply continuous_finsetSum
        intro j _
        exact (show Continuous (fun x => g.frame.components a x j) from
          (contMDiff_oneForm_apply a (g.frame.vec j)).continuous).mul (hc j).continuous
      exact continuous_const.mul hc'

  rw [← integral_neg]
  exact integral_add (hkin.neg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (H.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem row_sub {B C : ℝ × M → Row} (hB : Continuous B) (hC : Continuous C) (t : ℝ) :
    row g (hB.sub hC) t = row g hB t - row g hC t := by
  let lift (F : ℝ × M → Row) (hF : Continuous F) : C(M,Fiber) :=
    ⟨fun x => liftRow (F (t,x)),liftRow.continuous.comp (hF.comp (continuous_const.prodMk continuous_id))⟩
  change (ContinuousMap.toLp 2 g.vol ℝ) (lift (B-C) (hB.sub hC)) =
    (ContinuousMap.toLp 2 g.vol ℝ) (lift B hB) - (ContinuousMap.toLp 2 g.vol ℝ) (lift C hC)
  rw [← map_sub]
  congr 1

/-- Spatial integration by parts transfers the gauge correction onto the smooth test velocity. -/
theorem gradient_test {w : ℝ × M → Row} {z : ℝ × M → ℝ} (hw : Smooth (I := I) w) (hz : Smooth (I := I) z)
    (t : ℝ) : inner ℝ (row g hw.continuous t) (row g (smooth_gradient g.frame hz).continuous t) =
      inner ℝ (MeasuredCylinder.measured g.vol (smooth_adjoint g.frame hw).continuous t)
        (MeasuredCylinder.measured g.vol hz.continuous t) := by
  have hs (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => w (t,x) j) :=
    (contMDiff_pi_module_iff.mp hw j).comp (contMDiff_const.prodMk contMDiff_id)
  have hzs : ContMDiff I 𝓘(ℝ) ∞ (fun x => z (t,x)) := hz.comp (contMDiff_const.prodMk contMDiff_id)
  have H := framed_integral_divergence g (fun x j => z (t,x)*w (t,x) j) (fun j => hzs.mul (hs j))
  simp only [frame_divergence_mul g.frame hzs hs] at H
  have h1 : Continuous (fun x => ∑ j, g.frame.deriv j (fun y => z (t,y)) x * w (t,x) j) := by
    apply continuous_finsetSum
    intro j _
    exact (frame_deriv_smooth g.frame hzs j).continuous.mul (hs j).continuous
  have h2 : Continuous (fun x => z (t,x) * g.frame.divergence (fun y => w (t,y)) x) :=
    hzs.continuous.mul (smooth_frame_divergence g.frame hs).continuous
  rw [integral_add (h1.integrable_of_hasCompactSupport (.of_compactSpace _))
    (h2.integrable_of_hasCompactSupport (.of_compactSpace _))] at H
  rw [inner_row,MeasuredCylinder.inner_measured]
  simp only [Real.inner_apply,gradient,adjoint,neg_mul,integral_neg]
  have he (x : M) : (∑ j, w (t,x) j * g.frame.deriv j (fun y => z (t,y)) x) =
      ∑ j, g.frame.deriv j (fun y => z (t,y)) x * w (t,x) j :=
    Finset.sum_congr rfl fun j _ => mul_comm ..
  simp_rw [he,mul_comm (g.frame.divergence _ _) _]
  linarith only [H]

theorem kinetic_test {w B : ℝ × M → Row} {z : ℝ × M → ℝ}
    (hw : Smooth (I := I) w) (hB : Smooth (I := I) B) (hz : Smooth (I := I) z) (t : ℝ) :
    inner ℝ (row g hw.continuous t) (row g (smooth_velocity hB).continuous t -
      row g (smooth_kinetic g.frame hB hz).continuous t) =
    inner ℝ (MeasuredCylinder.measured g.vol (smooth_adjoint g.frame hw).continuous t)
      (MeasuredCylinder.measured g.vol hz.continuous t) := by
  have he := row_sub g (smooth_velocity hB).continuous (smooth_gradient g.frame hz).continuous t
  change row g (smooth_kinetic g.frame hB hz).continuous t = _ at he
  rw [he,sub_sub_cancel]
  exact gradient_test g hw hz t

/-- The full physical gain is weakly upper semicontinuous along smooth connections
and scalar time components on the ramp interval. -/
theorem upper {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (B : ℕ → ℝ × M → Row) (z : ℕ → ℝ × M → ℝ)
    (hB : ∀ n, Smooth (I := I) (B n)) (hz : ∀ n, Smooth (I := I) (z n))
    {C : ℝ × M → Row} {u : ℝ × M → ℝ} (hC : Smooth (I := I) C) (hu : Smooth (I := I) u)
    {K : ℝ} (bound : ∀ n t, t ∈ Icc (0:ℝ) 1 →
      ‖row g (hB n).continuous t‖ ≤ K ∧ ‖MeasuredCylinder.measured g.vol (hz n).continuous t‖ ≤ K)
    (wB : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Lp Fiber 2 g.vol,
      Tendsto (fun n => inner ℝ y (row g (hB n).continuous t)) atTop (𝓝 (inner ℝ y (row g hC.continuous t))))
    (wz : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Lp ℝ 2 g.vol,
      Tendsto (fun n => inner ℝ y (MeasuredCylinder.measured g.vol (hz n).continuous t)) atTop
        (𝓝 (inner ℝ y (MeasuredCylinder.measured g.vol hu.continuous t)))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, TemporalGauge.gain g ρ (B n) (z n) < TemporalGauge.gain g ρ C u + ε := by
  let hw := smooth_kinetic g.frame hC hu
  have H := GainDual.upper (a := row g (contact_cont g hρ)) (w := row g hw.continuous)
    (dw := row g (smooth_velocity hw).continuous)
    (adj := MeasuredCylinder.measured g.vol (smooth_adjoint g.frame hw).continuous)
    (row g _).continuous (deriv_row g hw) (row g _).continuous (MeasuredCylinder.measured g.vol _).continuous
    (fun n => row g (hB n).continuous) (fun n => MeasuredCylinder.measured g.vol (hz n).continuous)
    (fun n => row g (smooth_velocity (hB n)).continuous)
    (fun n => row g (smooth_kinetic g.frame (hB n) (hz n)).continuous)
    (fun n => deriv_row g (hB n)) (fun _ => (row g _).continuous) (fun _ => (row g _).continuous)
    (fun _ => (MeasuredCylinder.measured g.vol _).continuous) (fun n => kinetic_test g hw (hB n) (hz n))
    (row g hC.continuous) (row g (smooth_velocity hC).continuous) (MeasuredCylinder.measured g.vol hu.continuous)
    (deriv_row g hC) (row g _).continuous (MeasuredCylinder.measured g.vol _).continuous
    (kinetic_test g hw hC hu) bound wB wz he
  filter_upwards [H] with n hn
  simpa only [gain_eq g hρ (hB n) (hz n),gain_eq g hρ hC hu] using! hn

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalGain
