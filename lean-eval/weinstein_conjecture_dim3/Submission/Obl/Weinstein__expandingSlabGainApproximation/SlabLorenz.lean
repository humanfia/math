-- Adapted from this LOT tree, o060/x0158 at 2025938, SlabLorenz.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.Conclusion
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabSpatialGauge
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabExtension

/-! # Spacetime gauge normalization for integrated physical defects -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FloerContinuationData Submission.Lib.FiniteMorseApproximation Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open SpectralBands VariationHilbert ReferenceFlow PhysicalGain HessianGradient MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

theorem mono_on {f k : ℝ → ℝ} {l r : ℝ} (hl : l ≤ r) (nn : ∀ t, 0 ≤ f t)
    (hi : IntervalIntegrable k volume l r) (le : ∀ t ∈ Icc l r, f t ≤ k t) :
    (∫ t in l..r, f t) ≤ ∫ t in l..r, k t := by
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl]
  exact integral_mono_of_nonneg (.of_forall nn) hi.1 ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
    fun t ht => le t (Ioc_subset_Icc_self ht))

set_option maxHeartbeats 450000 in
theorem angle_defect (Q : Lorenz.Angle I M) (u : Cylinder I M) (h : OneForm I (M := M))
    {ρ : ℝ → ℝ} (cρ : Continuous ρ) (t : ℝ) {ε : ℝ}
    (sc : (∫ x, (Q.residual g.frame u.B (t,x))^2 ∂g.vol) ≤ ε) :
    Extended.fieldMass g (Extended.residual g h ρ (Extended.gauged g Q u)) t ≤
      2*density g (defect g h ρ u) t + ε := by
  let R := Extended.residual g h ρ (Extended.gauged g Q u)
  let z := Q.residual g.frame u.B
  have cz : Continuous z := (TimePath.smooth_dt Q.hz).continuous.add
    (TimePath.smooth_divergence g.frame (Q.smooth_translate g.frame u.smoothB)).continuous
  have di := slice_integrable g (defect_cont g h cρ u) t
  have zi : Integrable (fun x => z (t,x)^2) g.vol := slice_integrable g (cz.pow 2) t
  have le (x : M) : fiberPair (R (t,x)) (R (t,x)) ≤ 2*defect g h ρ u (t,x) + z (t,x)^2 := by
    obtain ⟨hm,ds,hz⟩ := Extended.residual_gauged g Q u h ρ t x
    have d : ‖(R (t,x)).2.1‖ = ‖spinError g u (t,x)‖ := ds
    have af := (norm_fst_le (R (t,x)).2.1).trans d.le
    have as := (norm_snd_le (R (t,x)).2.1).trans d.le
    have hb : (R (t,x)).1 = magnetic g h ρ u (t,x) := funext hm
    rw [fiberPair_self,hb,show (R (t,x)).2.2 = z (t,x) from hz]
    unfold defect
    linarith only [Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (magnetic g h ρ u (t,x) j)),
      pow_le_pow_left₀ (norm_nonneg _) af 2,pow_le_pow_left₀ (norm_nonneg _) as 2]
  have H : (∫ x, fiberPair (R (t,x)) (R (t,x)) ∂g.vol) ≤ ∫ x, 2*defect g h ρ u (t,x)+z (t,x)^2 ∂g.vol :=
    integral_mono_of_nonneg (.of_forall fun x => fiberPair_nonneg (R (t,x))) ((di.const_mul 2).add zi) (.of_forall le)
  rw [integral_add (f := fun x => 2*defect g h ρ u (t,x)) (g := fun x => z (t,x)^2) (di.const_mul 2) zi,
    integral_const_mul] at H
  change (∫ x, fiberPair (R (t,x)) (R (t,x)) ∂g.vol) ≤ 2*(∫ x, defect g h ρ u (t,x) ∂g.vol)+ε
  exact H.trans (add_le_add le_rfl sc)

theorem dt_energy {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {K ε T : ℝ} {u : Cylinder I M} (hT : 0 ≤ T)
    (obs : Observed g h ρ u K ε T) : (∫ t in -T..T, Lorenz.mass g (TimePath.dt u.B) t) ≤ K := by
  refine (mono_on (neg_le_self hT) (fun t => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((density_cont g (kinetic_cont u)).intervalIntegrable ..) fun t _ => ?_).trans obs.kinetic
  apply integral_mono_of_nonneg (.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (slice_integrable g (kinetic_cont u) t)
  filter_upwards with y
  simp only [Lorenz.Angle.form_dt_apply u.smoothB,Cylinder.kinetic,Cylinder.velocity,realPair_self_eq_sq_norms]
  exact le_add_of_nonneg_right (by positivity)

theorem eventually_covered (T : ℝ) : ∀ᶠ n : ℕ in atTop, T ≤ (n:ℝ)+1 := by
  filter_upwards [eventually_ge_atTop ⌈T⌉₊] with n hn
  exact (Nat.le_ceil T).trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))

theorem gauges (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) {K C : ℝ} (hK : 0 ≤ K)
    (U : ℕ → Cylinder I M) (ε : ℕ → ℝ) (e0 : Tendsto ε atTop (𝓝 0))
    (cap : ∀ n z, realPair ((U n).Φ z) ((U n).Φ z) ≤ K)
    (obs : ∀ n, Observed g h ρ (U n) K (ε n) ((n:ℝ)+1))
    (B : ∀ (n : ℕ) (t : ℝ), |t| ≤ (n:ℝ)+1 → ‖row g (U n).smoothB.continuous t‖ ≤ C+Real.sqrt ((|t|+1)*K)) :
    ∃ Q : ℕ → Lorenz.Angle I M,
      (∀ T ≥ (0:ℝ), ∃ A, ∀ᶠ n in atTop,
        (∫ t in -T..T, Extended.fieldMass g (Extended.gauged g (Q n) (U n)) t) ≤ A) ∧
      ∀ T ≥ (0:ℝ), Tendsto (fun n => ∫ t in -T..T, Extended.fieldMass g
        (Extended.residual g h ρ (Extended.gauged g (Q n) (U n))) t) atTop (𝓝 0) := by
  let s (n : ℕ) := (n:ℝ)+1
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  obtain ⟨D,hD,angle⟩ := Lorenz.exists_angle g
  choose Q small mass using fun n : ℕ => angle (U n).smoothB (show -s n < s n by linarith [hs n]) (Exhaustion.positive n)
  let Z n := Extended.gauged g (Q n) (U n)
  let V := g.vol.real univ
  refine ⟨Q,?_,?_⟩
  · intro T hT
    let A := C+Real.sqrt ((T+1)*K)
    refine ⟨12*((2*T)*A^2) + D*K + (2*T)*(V*K),?_⟩
    filter_upwards [eventually_covered T] with n hn
    have bmass (t : ℝ) (ht : t ∈ Icc (-T) T) : Lorenz.mass g (U n).B t ≤ A^2 := by
      unfold Lorenz.mass
      rw [← norm_row_sq g (U n).smoothB.continuous]
      exact pow_le_pow_left₀ (norm_nonneg _) ((B n t ((abs_le.mpr ht).trans hn)).trans
        (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (add_le_add (abs_le.mpr ht) (le_refl 1)) hK)))) 2
    have mb : (∫ t in -T..T, Lorenz.mass g (U n).B t) ≤ ∫ _ in -T..T, A^2 := mono_on (neg_le_self hT) (fun t => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      intervalIntegrable_const bmass
    have cm : Continuous ((Q n).mass g (U n).B) := density_cont g ((continuous_finsetSum _ fun j _ =>
      ((contMDiff_pi_module_iff.mp ((Q n).smooth_translate g.frame (U n).smoothB)) j).continuous.pow 2).add
      ((Q n).hz.continuous.pow 2))
    have ms : (∫ t in -T..T, Extended.fieldMass g (Z n) t) ≤ ∫ t in -T..T, (Q n).mass g (U n).B t + V*K :=
      mono_on (neg_le_self hT) (fun t => integral_nonneg fun x => fiberPair_nonneg (Z n (t,x)))
      ((cm.add continuous_const).intervalIntegrable ..) (fun t _ => Extended.gauged_mass g (Q n) (U n) (cap n) t)
    rw [intervalIntegral.integral_add (cm.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul] at ms
    rw [intervalIntegral.integral_const,smul_eq_mul] at mb
    have m := mass n (neg_le_neg hn) (neg_le_self hT) hn
    have k := mul_le_mul_of_nonneg_left (dt_energy g (hs n).le (obs n)) hD
    change (∫ t in -T..T, Extended.fieldMass g (Z n) t) ≤ _
    linarith only [ms,mb,m,k]
  · intro T hT
    let f (n : ℕ) (t : ℝ) := Extended.fieldMass g (Extended.residual g h ρ (Z n)) t
    have H : ∀ᶠ n in atTop, (∫ t in -T..T, f n t) ≤ 2*ε n+(2*T)*(Exhaustion.tolerance n)^2 := by
      filter_upwards [eventually_covered T] with n hn
      have ci := (density_cont g (defect_cont g h cρ (U n))).intervalIntegrable (-T) T (μ := volume)
      have le : (∫ t in -T..T, f n t) ≤ ∫ t in -T..T, 2*density g (defect g h ρ (U n)) t + (Exhaustion.tolerance n)^2 :=
        mono_on (neg_le_self hT) (fun t => integral_nonneg fun x => fiberPair_nonneg
          (Extended.residual g h ρ (Z n) (t,x)))
        ((ci.const_mul 2).add intervalIntegrable_const) (fun t ht =>
          angle_defect g (Q n) (U n) h cρ t (small n t ⟨(neg_le_neg hn).trans ht.1,ht.2.trans hn⟩))
      rw [intervalIntegral.integral_add (ci.const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at le
      have bd := ((obs n).restrict g cρ hT hn).errors
      rw [show T- -T = 2*T by ring] at le
      exact le.trans (add_le_add (mul_le_mul_of_nonneg_left bd (by norm_num : 0 ≤ (2:ℝ))) le_rfl)
    apply squeeze_zero' (Eventually.of_forall fun n => intervalIntegral.integral_nonneg (neg_le_self hT)
      fun t _ => integral_nonneg fun x => fiberPair_nonneg _) H
    simpa using (e0.const_mul 2).add ((Exhaustion.tolerance_tendsto.pow 2).const_mul (2*T))

end Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation
