-- Adapted from this LOT tree, o060/x0158 at 8979324e, SlabNormalization.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.RampNormalize
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabRows

/-! # Finding a bounded spatial gauge from integrated errors and kinetic energy -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow PhysicalGain MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

private theorem some_time {f : ℝ → ℝ} (cf : Continuous f) {C : ℝ} (H : (∫ t in (0:ℝ)..1, f t) ≤ C) :
    ∃ t ∈ Icc (0:ℝ) 1, f t ≤ C := by
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cf.continuousOn
  have le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (f := fun _ => f t) intervalIntegrable_const
    (cf.intervalIntegrable ..) (fun s hs => h hs)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using
    (show ∃ t ∈ Icc (0:ℝ) 1, (∫ _ in (0:ℝ)..1, f t) ≤ C from ⟨t,ht,le.trans H⟩)

/-- Select a single time where the error and the actual temporal velocity are
both small in the mean. Their sum and the spinor cap bound the spatial curl. -/
theorem curvature_slice (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) (K : ℝ) :
    ∃ R ≥ (0:ℝ), ∀ (u : Cylinder I M) {ε T : ℝ}, ε ≤ 1 → 1 ≤ T →
      Observed g h ρ u K ε T → ∃ t ∈ Icc (0:ℝ) 1,
        formEnergy g (g.frame.curl (fun y => u.B (t,y))) ≤ R^2 := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn cρ.continuousOn
  have cb : Continuous (g.frame.curl (g.frame.components h)) :=
    continuous_pi fun j => (ChartAxes.smooth_curl g.frame h j).continuous
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn cb.continuousOn
  let N := |K|+|A|+|D|
  let C := 3*(1+|K|)+9*N^2*g.vol.real univ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro u ε T hε hT obs
  let d := defect g h ρ u
  let v := u.kinetic
  have hd := defect_cont g h cρ u
  have hv := kinetic_cont u
  have q (f : ℝ × M → ℝ) (cf : Continuous f) (nn : ∀ z, 0 ≤ f z) :=
    restrict_integral g (by linarith : -T ≤ 0) zero_le_one hT cf nn
  have hi : (∫ t in (0:ℝ)..1, density g d t + density g v t) ≤ 1+|K| := by
    rw [intervalIntegral.integral_add ((density_cont g hd).intervalIntegrable ..)
      ((density_cont g hv).intervalIntegrable ..)]
    exact add_le_add ((q d hd (defect_nonneg g h ρ u)).trans (obs.errors.trans hε))
      ((q v hv (kinetic_nonneg u)).trans (obs.kinetic.trans (le_abs_self K)))
  obtain ⟨t,ht,hs⟩ := some_time ((density_cont g hd).add (density_cont g hv)) hi
  refine ⟨t,ht,?_⟩
  have bound (x : M) (j : Fin 3) :
      |moment j (u.Φ (t,x))/2 - ρ t*g.frame.components a x j + g.frame.curl (g.frame.components h) x j| ≤ N := by
    have cap := obs.spin t ⟨by linarith [ht.1],ht.2.trans hT⟩ x
    have hM : |moment j (u.Φ (t,x))| ≤ |K| := by
      have h := moment_contraction_le (Pi.single j (1:ℝ) : Fin 3 → ℝ) (by simp [Pi.single_apply]) (u.Φ (t,x))
      simpa [Pi.single_apply] using h.trans (cap.trans (le_abs_self K))
    have ha : |g.frame.components a x j| ≤ 1 := by
      have hh := Finset.single_le_sum (fun k _ => sq_nonneg (g.frame.components a x k)) (Finset.mem_univ j)
      rw [g.unit] at hh
      exact abs_le.mpr ⟨by nlinarith only [hh],by nlinarith only [hh]⟩
    have hρ : |ρ t*g.frame.components a x j| ≤ |A| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans (by simpa using (hA t ht).trans (le_abs_self A))
    have hF := (norm_le_pi_norm (g.frame.curl (g.frame.components h) x) j).trans
      ((hD x (mem_univ _)).trans (le_abs_self D))
    dsimp only [N]
    refine (abs_add_le ..).trans (add_le_add ?_ hF)
    refine (abs_sub ..).trans (add_le_add ?_ hρ)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hM,abs_nonneg K]
  let b := u.curl g
  have step (x : M) (j : Fin 3) :
      b (t,x) j ^ 2 ≤ 3*(magnetic g h ρ u (t,x) j ^ 2 + u.velocity (t,x) j ^ 2 + N^2) := by
    let m := magnetic g h ρ u (t,x) j
    let s := u.velocity (t,x) j
    let f := moment j (u.Φ (t,x))/2 - ρ t*g.frame.components a x j + g.frame.curl (g.frame.components h) x j
    have hb : b (t,x) j = m-s+f := by dsimp [b,m,s,f,magnetic]; ring
    have sq : f^2 ≤ N^2 := sq_le_sq.mpr ((bound x j).trans (le_abs_self N))
    change b (t,x) j ^ 2 ≤ 3*(m^2+s^2+N^2)
    rw [hb]
    nlinarith only [sq_nonneg (m+s),sq_nonneg (m-f),sq_nonneg (s+f),sq]
  have pt (x : M) : (∑ j, b (t,x) j ^ 2) ≤ 3*(d (t,x)+v (t,x))+9*N^2 := by
    have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ => step x j)
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
    dsimp only [d,v,defect,Cylinder.kinetic]
    rw [realPair_self_eq_sq_norms]
    linarith only [H,sq_nonneg ‖spinError g u (t,x)‖,sq_nonneg ‖(u.spinVelocity (t,x)).1‖,
      sq_nonneg ‖(u.spinVelocity (t,x)).2‖]
  have di := slice_integrable g hd t
  have vi := slice_integrable g hv t
  have bi : Integrable (fun x => ∑ j, b (t,x) j ^ 2) g.vol :=
    slice_integrable g (continuous_finsetSum _ fun j _ =>
      ((contMDiff_pi_module_iff.mp (TimePath.smooth_curl g.frame u.smoothB) j).continuous.pow 2)) t
  have sumI : Integrable (fun x => d (t,x)+v (t,x)) g.vol := di.add vi
  have mulI : Integrable (fun x => 3*(d (t,x)+v (t,x))) g.vol := sumI.const_mul 3
  have hi : (∫ x, ∑ j, b (t,x) j ^ 2 ∂g.vol) ≤
      ∫ x, 3*(d (t,x)+v (t,x))+9*N^2 ∂g.vol := integral_mono bi (mulI.add (integrable_const _)) pt
  rw [integral_add mulI (integrable_const (9*N^2)),integral_const_mul,
    integral_add (f := fun x => d (t,x)) (g := fun x => v (t,x)) di vi,integral_const,smul_eq_mul] at hi
  change density g d t + density g v t ≤ _ at hs
  rw [Real.sq_sqrt hC]
  dsimp only [C]
  change (∫ x, ∑ j, b (t,x) j ^ 2 ∂g.vol) ≤ _
  unfold density at hs
  linarith only [hi,hs,mul_comm (g.vol.real univ) (9*N^2)]

end Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation
