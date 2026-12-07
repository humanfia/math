-- Adapted from this LOT tree, o058/x0146 at fb4a70a, RampNormalize.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ApproximateRamp
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialGauge
import Submission.Lib.FramedRampEstimate.ContinuationEnergy

/-! # A single time-independent gauge for an approximate ramp -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ApproximateRamp

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FloerContinuationData
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open PhysicalGain MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {K δ : ℝ}

/-- A spatial unitary gauge acts on the actual approximate evolution, preserving both
defect bounds, the total kinetic energy and the ramp increment. -/
theorem changeGauge (P : Trajectory g h ρ K δ) {d : M → Row} {q : M → ℂ}
    (hd : ContMDiff I 𝓘(ℝ,Row) ∞ d) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1)
    (dq : ∀ j x, g.frame.deriv j q x = -(Complex.I * (d x j:ℂ)) * q x)
    (curl : ∀ B : M → Row, ContMDiff I 𝓘(ℝ,Row) ∞ B → ∀ x, g.frame.curl (fun y => B y+d y) x = g.frame.curl B x) :
    ∃ Q : Trajectory g h ρ K δ, Q.B = (fun p => P.B p+d p.2) ∧ Q.Φ = (fun p => q p.2 • P.Φ p) ∧
      TemporalGauge.gain g ρ Q.B 0 = TemporalGauge.gain g ρ P.B 0 := by
  let B (p : ℝ × M) := P.B p+d p.2
  let Φ (p : ℝ × M) := q p.2 • P.Φ p
  have hB : Smooth (I := I) B := P.smoothB.add (hd.comp contMDiff_snd)
  have hΦ : Smooth (I := I) Φ :=
    ((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp
      (hq.comp contMDiff_snd)).clm_apply P.smoothΦ
  have cb (t : ℝ) (x : M) : g.frame.curl (fun y => B (t,y)) x = g.frame.curl (fun y => P.B (t,y)) x :=
    curl _ (P.smoothB.comp (contMDiff_const.prodMk contMDiff_id)) x
  have db (t : ℝ) (x : M) (j : Fin 3) : velocity B (t,x) j = velocity P.B (t,x) j := by
    change deriv (fun s => P.B (s,x) j+d x j) t = _
    exact deriv_add_const (d x j)
  have ds (t : ℝ) (x : M) : spinVelocity Φ (t,x) = q x • spinVelocity P.Φ (t,x) := by
    have cs : ContDiff ℝ ∞ (fun t => P.Φ (t,x)) :=
      (P.smoothΦ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    exact ((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor) (q x)).hasFDerivAt.comp_hasDerivAt t
      (cs.differentiable (by simp) t).hasDerivAt).deriv
  have n1 (x : M) : ‖q x‖ = 1 := by
    have hn := congrArg norm (unit x)
    rw [norm_mul,norm_star,norm_one] at hn
    nlinarith only [hn,norm_nonneg (q x)]
  have hrate (t : ℝ) : rate g B Φ t = rate g P.B P.Φ t := by
    simp only [rate,db,ds,realPair_unit_phase (unit _)]
  refine ⟨⟨B,Φ,hB,hΦ,fun p => (realPair_unit_phase (unit p.2) _ _).le.trans (P.spin p),
    fun T hT => ?_,fun t x j => ?_,fun t x => ?_⟩,rfl,rfl,?_⟩
  · simpa only [hrate] using! P.energy T hT
  · rw [db,cb,moment_unit_phase (unit x) j (P.Φ (t,x))]
    exact P.connection t x j
  · have phase := dirac_phase (s := fun y => P.Φ (t,y)) g.frame d (fun y => P.B (t,y)) hq
      (P.smoothΦ.comp (contMDiff_const.prodMk contMDiff_id)) dq x
    change ‖spinVelocity Φ (t,x) + g.frame.dirac (fun y j => P.B (t,y) j+d y j) (fun y => q y • P.Φ (t,y)) x‖ ≤ δ
    rw [ds,phase,← smul_add,norm_smul,n1,one_mul]
    exact P.dirac t x
  · unfold TemporalGauge.gain
    change (∫ t in (0:ℝ)..1, ∫ x, -(∑ j, (velocity B (t,x) j - _)^2) +
      deriv ρ t / 2 * ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j ∂g.vol) = _
    have dB (t : ℝ) (x : M) (j : Fin 3) : deriv (fun s => B (s,x) j) t = deriv (fun s => P.B (s,x) j) t := db t x j
    simp only [dB,cb,velocity]

variable [T2Space M] [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol]

/-- A common bound for the zero-order part of the connection equation on the varying slab. -/
theorem forcing_bound (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) (K : ℝ) :
    ∃ N ≥ (0:ℝ), ∀ (δ : ℝ) (_ : δ ≤ 1) (P : Trajectory g h ρ K δ) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
      ∀ x j, |velocity P.B (t,x) j + g.frame.curl (fun y => P.B (t,y)) x j| ≤ N := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn cρ.continuousOn
  have hc : Continuous (g.frame.curl (g.frame.components h)) :=
    continuous_pi fun j => (ChartAxes.smooth_curl g.frame h j).continuous
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨1+|K|+|A|+|D|,by positivity,fun δ hδ P t ht x j => ?_⟩
  have hm : |moment j (P.Φ (t,x))| ≤ K := by
    have H := moment_contraction_le (Pi.single j (1:ℝ) : Fin 3 → ℝ) (by simp [Pi.single_apply]) (P.Φ (t,x))
    simpa [Pi.single_apply] using H.trans (P.spin (t,x))
  have ha : |g.frame.components a x j| ≤ 1 := by
    have H := Finset.single_le_sum (fun i _ => sq_nonneg (g.frame.components a x i)) (Finset.mem_univ j)
    rw [g.unit] at H
    exact abs_le.mpr ⟨by nlinarith only [H],by nlinarith only [H]⟩
  have hf : |g.frame.curl (g.frame.components h) x j| ≤ |D| :=
    (norm_le_pi_norm (g.frame.curl (g.frame.components h) x) j).trans ((hD x (mem_univ _)).trans (le_abs_self D))
  have hs : |ρ t * g.frame.components a x j| ≤ |A| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans (by simpa using (hA t ht).trans (le_abs_self A))
  obtain ⟨l,u⟩ := abs_le.mp ((P.connection t x j).trans hδ)
  obtain ⟨ml,mu⟩ := abs_le.mp (hm.trans (le_abs_self K))
  obtain ⟨fl,fu⟩ := abs_le.mp hf
  obtain ⟨sl,su⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith only [l,ml,su,fl,abs_nonneg K],by linarith only [u,mu,sl,fu,abs_nonneg K]⟩

set_option maxHeartbeats 700000 in
/-- There is a time in the varying slab with uniformly L²-bounded curvature, derived directly
from the public kinetic integral and the pointwise connection defect. -/
theorem curvature_slice (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) (K : ℝ) :
    ∃ R ≥ (0:ℝ), ∀ {δ : ℝ} (_ : δ ≤ 1) (P : Trajectory g h ρ K δ),
      ∃ t ∈ Icc (0:ℝ) 1, formEnergy g (g.frame.curl (fun y => P.B (t,y))) ≤ R^2 := by
  obtain ⟨N,hN,force⟩ := forcing_bound g h cρ K
  let V := g.vol.real univ
  let R := Real.sqrt (6*N^2*V+2*|K|)
  have hV : 0 ≤ V := measureReal_nonneg
  have hR : R^2 = 6*N^2*V+2*|K| := Real.sq_sqrt (by positivity)
  refine ⟨R,Real.sqrt_nonneg _,fun {δ} hδ P => ?_⟩
  let v := row g (smooth_velocity P.smoothB).continuous
  obtain ⟨t,ht,hv⟩ := KineticCompact.small_slice (fun s => ‖v s‖) v.continuous.norm
    (s := 0) (d := 1) (C := K) one_pos (by simpa only [zero_add] using (kinetic g P zero_le_one).1)
  simp only [zero_add,div_one] at ht hv
  refine ⟨t,ht,?_⟩
  let beta (x : M) (j : Fin 3) := velocity P.B (t,x) j
  have hs (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => P.B (t,x) j) :=
    (contMDiff_pi_module_iff.mp P.smoothB j).comp (contMDiff_const.prodMk contMDiff_id)
  have hc (j : Fin 3) := HessianEnergy.smooth_curl_coefficients g.frame hs j
  have vb (j : Fin 3) : Continuous (fun x => beta x j) := (contMDiff_pi_module_iff.mp (smooth_velocity P.smoothB) j).continuous.comp
    (continuous_const.prodMk continuous_id)
  have sqb : Continuous (fun x => ∑ j, (beta x j)^2) := continuous_finsetSum _ fun j _ => (vb j).pow 2
  have sqc : Continuous (fun x => ∑ j, g.frame.curl (fun y => P.B (t,y)) x j ^ 2) :=
    continuous_finsetSum _ fun j _ => (hc j).continuous.pow 2
  have point (x : M) : (∑ j, g.frame.curl (fun y => P.B (t,y)) x j ^ 2) ≤ 6*N^2 + 2*∑ j, (beta x j)^2 := by
    have step (j : Fin 3) :
        g.frame.curl (fun y => P.B (t,y)) x j ^ 2 ≤ 2*N^2 + 2*(beta x j)^2 := by
      have add := sq_le_sq.mpr ((force δ hδ P t ht x j).trans (le_abs_self N))
      change (beta x j + _)^2 ≤ N^2 at add
      nlinarith only [add,sq_nonneg (g.frame.curl (fun y => P.B (t,y)) x j + 2*beta x j)]
    have all := Finset.sum_le_sum (s := Finset.univ) fun j _ => step j
    simp [Finset.sum_add_distrib,← Finset.mul_sum] at all
    linarith only [all]
  have H := integral_mono (μ := g.vol) (sqc.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.add (continuous_const.mul sqb)).integrable_of_hasCompactSupport (.of_compactSpace _)) point
  change (∫ x, ∑ j, g.frame.curl (fun y => P.B (t,y)) x j ^ 2 ∂g.vol) ≤ ∫ x, 6*N^2 + 2*∑ j, (beta x j)^2 ∂g.vol at H
  rw [integral_add (f := fun _ => 6*N^2) (g := fun x => 2*∑ j, (beta x j)^2) (integrable_const _)
    ((continuous_const.mul sqb).integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const (6*N^2),smul_eq_mul,integral_const_mul] at H
  change (∫ x, ∑ j, g.frame.curl (fun y => P.B (t,y)) x j ^ 2 ∂g.vol) ≤ V * (6*N^2) + 2*(∫ x, ∑ j, (beta x j)^2 ∂g.vol) at H
  have Hβ : (∫ x, ∑ j, (beta x j)^2 ∂g.vol) ≤ K := (norm_row_sq g (smooth_velocity P.smoothB).continuous t).symm.le.trans hv
  rw [hR]
  unfold formEnergy
  linarith only [H,Hβ,le_abs_self K]

variable [ConnectedSpace M] [I.Boundaryless] [Fact (Module.finrank ℝ E = 3)]

/-- For each approximate ramp, a single time-independent unitary gauge preserves the gain and
gives a common L² bound on its connection at each time, uniformly on compact time sets. -/
theorem normalized (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0:ℝ), ∀ {δ : ℝ} (_ : δ ≤ 1) (P : Trajectory g h ρ K δ),
      ∃ Q : Trajectory g h ρ K δ, TemporalGauge.gain g ρ Q.B 0 = TemporalGauge.gain g ρ P.B 0 ∧
        (∃ s ∈ Icc (0:ℝ) 1, ∀ x, g.frame.divergence (fun y => Q.B (s,y)) x = 0) ∧
        ∀ t, ‖row g Q.smoothB.continuous t‖ ≤ C + Real.sqrt ((|t|+1)*K) := by
  obtain ⟨R,hR,slice⟩ := curvature_slice g h cρ K
  obtain ⟨D,hD,normalize⟩ := SpatialGauge.normalize g R hR
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,fun {δ} hδ P => ?_⟩
  obtain ⟨s,hs,curv⟩ := slice hδ P
  obtain ⟨d,q,hd,hq,unit,dq,curl,div,bd⟩ := normalize _ (P.smoothB.comp (contMDiff_const.prodMk contMDiff_id)) curv
  obtain ⟨Q,cB,_,gain⟩ := changeGauge g P hd hq unit dq curl
  have hbase : ‖row g Q.smoothB.continuous s‖ ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_row_sq]
    simpa only [cB] using! bd
  refine ⟨Q,gain,⟨s,hs,fun x => by rw [cB]; exact div x⟩,fun t => ?_⟩
  have step := displacement g Q s t
  have hst : |t-s| ≤ |t|+1 := by
    have : |s| ≤ 1 := by simpa only [abs_of_nonneg hs.1] using hs.2
    linarith only [abs_sub t s,this]
  have hdist := Real.le_sqrt_of_sq_le (step.trans (mul_le_mul_of_nonneg_right hst hK))
  have tri := dist_triangle (row g Q.smoothB.continuous t) (row g Q.smoothB.continuous s) 0
  simp only [dist_zero_right] at tri
  linarith only [tri,hbase,hdist]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ApproximateRamp
