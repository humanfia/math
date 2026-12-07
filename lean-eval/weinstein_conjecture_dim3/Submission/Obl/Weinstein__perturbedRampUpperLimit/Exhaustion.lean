import Submission.Obl.Weinstein__perturbedRampUpperLimit.Extended

/-! # Applying the space-time gauge on an exhaustion by symmetric intervals -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.Exhaustion

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

def tolerance (n : ℕ) : ℝ := 1/(n+1:ℝ)

theorem positive (n : ℕ) : 0 < tolerance n := by dsimp [tolerance]; positivity

theorem tolerance_le (n : ℕ) : tolerance n ≤ 1 :=
  (div_le_one (by positivity : (0:ℝ) < n+1)).mpr (by norm_num)

theorem tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private theorem eventually_covered (T : ℝ) : ∀ᶠ n : ℕ in atTop, T ≤ (n:ℝ)+1 := by
  filter_upwards [eventually_ge_atTop ⌈T⌉₊] with n hn
  exact (Nat.le_ceil T).trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))

private theorem bounded {x : ℕ → ℝ} {L : ℝ} (h : ∀ᶠ n in atTop, x n ≤ L) : ∃ D, ∀ n, x n ≤ D := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨max L (∑ k ∈ Finset.range N, |x k|),fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left ..)
  · exact ((le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (x k))
      (Finset.mem_range.mpr (lt_of_not_ge hn)))).trans (le_max_right ..)

private theorem integral_le {l r : ℝ} (hl : l ≤ r) {f q : ℝ → ℝ} (hn : ∀ t, 0 ≤ f t)
    (hi : IntervalIntegrable q volume l r) (h : ∀ t ∈ Icc l r, f t ≤ q t) :
    (∫ t in l..r, f t) ≤ ∫ t in l..r, q t := by
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl]
  apply integral_mono_of_nonneg (ae_of_all _ hn) hi.1
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact h t (Ioc_subset_Icc_self ht)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [T2Space M] [I.Boundaryless] in
private theorem int_cont {F : ℝ × M → ℝ} (hF : Continuous F) :
    Continuous (fun t : ℝ => ∫ x, F (t,x) ∂g.vol) := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := g.vol) (f := fun t x => F (t,x)) hF isCompact_univ)

omit [T2Space M] [I.Boundaryless] in
private theorem form_mass_cont {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) :
    Continuous (Lorenz.mass g B) := int_cont g (continuous_finsetSum _ fun j _ =>
      ((contMDiff_pi_module_iff.mp hB) j).continuous.pow 2)

omit [T2Space M] [I.Boundaryless] in
private theorem shifted_mass_cont {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) (Q : Lorenz.Angle I M) :
    Continuous (Q.mass g B) := int_cont g ((continuous_finsetSum _ fun j _ =>
      ((contMDiff_pi_module_iff.mp (Q.smooth_translate g.frame hB)) j).continuous.pow 2).add (Q.hz.continuous.pow 2))

omit [T2Space M] [I.Boundaryless] in
theorem kinetic (U : Cylinder I M) {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {K δ : ℝ}
    (ha : U.Approximate g h ρ K δ) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in -T..T, Lorenz.mass g (TimePath.dt U.B) t) ≤ K := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let f (p : ℝ × M) := ∑ j, (U.velocity p j)^2
  let q (p : ℝ × M) := realPair (U.spinVelocity p) (U.spinVelocity p)
  have hf : Continuous f := continuous_finsetSum _ (fun j _ => ((contMDiff_pi_module_iff.mp U.smooth_velocity) j).continuous.pow 2)
  have hq : Continuous q := by
    simp only [q,realPair_self_eq_sq_norms]
    exact (U.smooth_spinVelocity.continuous.fst.norm.pow 2).add (U.smooth_spinVelocity.continuous.snd.norm.pow 2)
  have hdt (t : ℝ) : Lorenz.mass g (TimePath.dt U.B) t = ∫ x, f (t,x) ∂g.vol := by
    simp only [f,Lorenz.mass,Cylinder.velocity, Lorenz.Angle.form_dt_apply U.smoothB]
  apply le_trans _ (ha.kineticBound T hT)
  simp_rw [hdt]
  apply integral_le (by linarith) (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((int_cont g (hf.add hq)).intervalIntegrable _ _)
  intro t _
  apply integral_mono_of_nonneg (ae_of_all _ (fun x : M => Finset.sum_nonneg fun j _ => sq_nonneg (U.velocity (t,x) j)))
    (((hf.add hq).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _))
  filter_upwards with x
  change f (t,x) ≤ f (t,x) + q (t,x)
  apply le_add_of_nonneg_right
  dsimp only [q]
  rw [realPair_self_eq_sq_norms]
  positivity

/-- Normalize a sequence on increasing intervals. Every compact slab then has
a common mass bound, and the integrated squared residual tends to zero there. -/
theorem gauges (U : ℕ → Cylinder I M) {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {K : ℝ}
    (ha : ∀ n, (U n).Approximate g h ρ K (tolerance n))
    (hB : ∀ T ≥ (0:ℝ), ∃ L, ∀ n, (∫ t in -T..T, Lorenz.mass g (U n).B t) ≤ L) :
    ∃ Q : ℕ → Lorenz.Angle I M,
      (∀ T ≥ (0:ℝ), ∃ L, ∀ n, (∫ t in -T..T, Extended.fieldMass g (Extended.gauged g (Q n) (U n)) t) ≤ L) ∧
      ∀ T ≥ (0:ℝ), Tendsto (fun n => ∫ t in -T..T,
        Extended.fieldMass g (Extended.residual g h ρ (Extended.gauged g (Q n) (U n))) t) atTop (𝓝 0) := by
  let s (n : ℕ) := (n:ℝ)+1
  have hs (n) : 0 < s n := by dsimp [s]; positivity
  obtain ⟨C,hC,hg⟩ := Lorenz.exists_angle g
  choose Q hq hm using fun n : ℕ => hg (U n).smoothB (show -s n < s n by linarith [hs n]) (positive n)
  let F (n : ℕ) := Extended.gauged g (Q n) (U n)
  let V := g.vol.real univ
  refine ⟨Q,?_,?_⟩
  · intro T hT
    obtain ⟨L,hL⟩ := hB T hT
    apply bounded (L := 12*L + C*K + (2*T)*(V*K))
    filter_upwards [eventually_covered T] with n hn
    have hT' : -T ≤ T := by linarith
    have h₁ := hm n (neg_le_neg hn) hT' hn
    have h₂ := kinetic g (U n) (ha n) (s n) (hs n).le
    have h₃ : (∫ t in -T..T, Extended.fieldMass g (F n) t) ≤
        ∫ t in -T..T, (Q n).mass g (U n).B t + V*K :=
      integral_le hT' (fun t => integral_nonneg (fun x => fiberPair_nonneg _))
        (((shifted_mass_cont g (U n).smoothB (Q n)).add continuous_const).intervalIntegrable _ _)
        (fun t _ => Extended.gauged_mass g (Q n) (U n) (ha n).spinBound t)
    rw [intervalIntegral.integral_add ((shifted_mass_cont g (U n).smoothB (Q n)).intervalIntegrable _ _)
      (intervalIntegrable_const (a := -T) (b := T)),intervalIntegral.integral_const,smul_eq_mul] at h₃
    have hk := mul_le_mul_of_nonneg_left h₂ hC
    have hb := hL n
    change (∫ t in -T..T, Extended.fieldMass g (F n) t) ≤ _
    linarith only [h₁,hk,hb,h₃]
  · intro T hT
    let x (n : ℕ) := ∫ t in -T..T, Extended.fieldMass g (Extended.residual g h ρ (F n)) t
    have hn (n) : 0 ≤ x n := intervalIntegral.integral_nonneg (by linarith)
      (fun t _ => integral_nonneg fun x => fiberPair_nonneg _)
    have H : ∀ᶠ n in atTop, x n ≤ (2*T)*(V*(5*(tolerance n)^2)+(tolerance n)^2) := by
      filter_upwards [eventually_covered T] with n hn
      have hh : x n ≤ ∫ t in -T..T, V*(5*(tolerance n)^2)+(tolerance n)^2 := by
        apply integral_le (by linarith) (fun _ => integral_nonneg (fun x => fiberPair_nonneg _)) intervalIntegrable_const
        intro t ht
        exact Extended.residual_mass g (Q n) (U n) (ha n) t
          (hq n t ⟨(neg_le_neg hn).trans ht.1,ht.2.trans hn⟩)
      rw [intervalIntegral.integral_const,smul_eq_mul] at hh
      convert hh using 1
      ring
    apply squeeze_zero' (Eventually.of_forall hn) H
    have ht := tolerance_tendsto.pow 2
    simpa using (tendsto_const_nhds (x := 2*T)).mul (((tendsto_const_nhds (x := V)).mul
      ((tendsto_const_nhds (x := (5:ℝ))).mul ht)).add ht)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.Exhaustion
