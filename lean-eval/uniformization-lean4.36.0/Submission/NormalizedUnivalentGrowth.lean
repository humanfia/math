import Submission.NormalizedUnivalent
import Submission.ThirdParty.TauCeti.Analysis.Complex.Conformal.LocalDegree
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall

namespace Submission

open Complex Metric Set
open scoped ComplexConjugate
open TauCeti
open BenchmarkMathlib.LeanEval.deBranges_theorem.Submission

noncomputable def discMove (w z : ℂ) : ℂ :=
  (z + w) / (1 + (starRingEnd ℂ) w * z)

lemma discMove_eq_moebius (w z : ℂ) :
    discMove w z = (z - (-w)) / (1 - (starRingEnd ℂ) (-w) * z) := by
  simp [discMove]

lemma discMove_mapsTo {w : ℂ} (hw : ‖w‖ < 1) :
    MapsTo (discMove w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [discMove_eq_moebius]
  exact mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -w)
    (by simpa using hw) hz

lemma discMove_differentiableOn {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (discMove w) (ball (0 : ℂ) 1) := by
  have heq : discMove w = fun z =>
      (z - (-w)) / (1 - (starRingEnd ℂ) (-w) * z) := by
    funext z
    exact discMove_eq_moebius w z
  rw [heq]
  intro z hz
  exact differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -w)
    (by simpa using hw) z hz

lemma discMove_injOn {w : ℂ} (hw : ‖w‖ < 1) :
    (ball (0 : ℂ) 1).InjOn (discMove w) := by
  intro z hz u hu hzu
  apply (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -w)
    (by simpa using hw)).injOn hz hu
  simpa only [discMove_eq_moebius] using hzu

lemma discMove_zero (w : ℂ) : discMove w 0 = w := by
  simp [discMove]

lemma discMove_hasDerivAt_zero (w : ℂ) :
    HasDerivAt (discMove w) ((1 : ℂ) - ‖w‖ ^ 2) 0 := by
  have h := hasDerivAt_unitDiscMoebiusFormula (-w) 0 (by simp)
  convert h using 1
  · funext z
    exact discMove_eq_moebius w z
  · simp [map_neg, Complex.conj_mul']

lemma discMove_secondDeriv_zero (w : ℂ) :
    HasDerivAt (deriv (discMove w))
      (-2 * (starRingEnd ℂ) w * ((1 : ℂ) - ‖w‖ ^ 2)) 0 := by
  let c : ℂ := (starRingEnd ℂ) w
  let a : ℂ := (1 : ℂ) - ‖w‖ ^ 2
  have hden : ∀ᶠ z in nhds (0 : ℂ),
      1 - (starRingEnd ℂ) (-w) * z ≠ 0 := by
    have hcont : ContinuousAt (fun z : ℂ =>
        1 - (starRingEnd ℂ) (-w) * z) 0 := by fun_prop
    exact hcont.eventually_ne (by simp)
  have hEq : Filter.EventuallyEq (nhds (0 : ℂ)) (deriv (discMove w))
      (fun z => a / (1 + c * z) ^ 2) := by
    filter_upwards [hden] with z hz
    have hden : 1 - (starRingEnd ℂ) (-w) * z ≠ 0 := by
      exact hz
    have h := (hasDerivAt_unitDiscMoebiusFormula (-w) z hden).deriv
    change deriv (discMove w) z = _
    rw [show deriv (discMove w) z =
        deriv (fun z => (z - (-w)) / (1 - (starRingEnd ℂ) (-w) * z)) z by
      apply Filter.EventuallyEq.deriv_eq
      exact Filter.Eventually.of_forall fun u => (discMove_eq_moebius w u)]
    rw [h]
    simp [a, c, map_neg, Complex.conj_mul']
  have hbase : HasDerivAt (fun z : ℂ => 1 + c * z) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c |>.const_add 1
  have hp := (hasDerivAt_const (x := (0 : ℂ)) a).div (hbase.pow 2) (by simp)
  have hp' := hp.congr_of_eventuallyEq hEq
  simpa [a, c, mul_comm, mul_left_comm, mul_assoc] using hp'

lemma preSchwarzian_bound {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (ball 0 1))
    (hfi : (ball (0 : ℂ) 1).InjOn f)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv (deriv f) w / deriv f w -
        2 * (starRingEnd ℂ) w)‖ ≤ 4 := by
  have hwmem : w ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff]
  have hfw : deriv f w ≠ 0 :=
    deriv_ne_zero_of_injOn hfd isOpen_ball hfi hwmem
  have haR : 0 < 1 - ‖w‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hw
  let a : ℂ := ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)
  have ha : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast haR.ne'
  let A : ℂ → ℂ := discMove w
  let g : ℂ → ℂ := fun z => (f (A z) - f w) / (a * deriv f w)
  have hAd : DifferentiableOn ℂ A (ball (0 : ℂ) 1) := discMove_differentiableOn hw
  have hAm : MapsTo A (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := discMove_mapsTo hw
  have hAi : (ball (0 : ℂ) 1).InjOn A := discMove_injOn hw
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    exact ((hfd.comp hAd hAm).sub (differentiableOn_const (c := f w))).div_const _
  have hgi : (ball (0 : ℂ) 1).InjOn g := by
    intro z hz u hu heq
    apply hAi hz hu
    apply hfi (hAm hz) (hAm hu)
    dsimp only [g] at heq
    exact sub_left_injective ((div_left_inj' (mul_ne_zero ha hfw)).mp heq)
  have hg0 : g 0 = 0 := by simp [g, A, discMove_zero]
  have hA1 : deriv A 0 = a := by
    simpa [A, a] using (discMove_hasDerivAt_zero w).deriv
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hfA0 : DifferentiableAt ℂ f (A 0) :=
    hfd.differentiableAt (isOpen_ball.mem_nhds (hAm hzero))
  have hA0 : DifferentiableAt ℂ A 0 :=
    hAd.differentiableAt (isOpen_ball.mem_nhds hzero)
  have hg1 : deriv g 0 = 1 := by
    have h := ((hfA0.hasDerivAt.comp 0 hA0.hasDerivAt).sub_const (f w)).div_const
      (a * deriv f w)
    have h' : HasDerivAt (fun z => (f (A z) - f w) / (a * deriv f w))
        (deriv f (A 0) * deriv A 0 / (a * deriv f w)) 0 := by
      simpa [Function.comp_def] using h
    change deriv (fun z => (f (A z) - f w) / (a * deriv f w)) 0 = 1
    rw [h'.deriv, hA1]
    simp only [A, discMove_zero]
    field_simp
  have hg2bound := normalizedUnivalent_taylorCoeff_two_le hgd hgi hg0 hg1
  have hg2 : ‖deriv (deriv g) 0‖ ≤ 4 := by
    rw [show taylorCoeff g 2 = deriv (deriv g) 0 / 2 by
      simp [taylorCoeff, iteratedDeriv_succ'] ] at hg2bound
    rw [norm_div] at hg2bound
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2] at hg2bound
    linarith
  have hfderiv : DifferentiableAt ℂ (deriv f) w :=
    (hfd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hwmem)
  have hAderiv : DifferentiableAt ℂ (deriv A) 0 := by
    exact (discMove_secondDeriv_zero w).differentiableAt
  have hderivEq : Filter.EventuallyEq (nhds (0 : ℂ)) (deriv g)
      (fun z => (deriv f (A z) * deriv A z) / (a * deriv f w)) := by
    filter_upwards [isOpen_ball.mem_nhds hzero] with z hz
    have hAz : DifferentiableAt ℂ A z :=
      hAd.differentiableAt (isOpen_ball.mem_nhds hz)
    have hfAt : DifferentiableAt ℂ f (A z) :=
      hfd.differentiableAt (isOpen_ball.mem_nhds (hAm hz))
    dsimp only [g]
    have h := ((hfAt.hasDerivAt.comp z hAz.hasDerivAt).sub_const (f w)).div_const
      (a * deriv f w)
    simpa [Function.comp_def] using h.deriv
  have hfderivA : DifferentiableAt ℂ (deriv f) (A 0) := by
    simpa [A, discMove_zero] using hfderiv
  have hnum := (hfderivA.hasDerivAt.comp 0 hA0.hasDerivAt).mul hAderiv.hasDerivAt
  have hquot := hnum.div_const (a * deriv f w)
  have hquot' : HasDerivAt
      (fun z => deriv f (A z) * deriv A z / (a * deriv f w))
      ((deriv (deriv f) (A 0) * deriv A 0 * deriv A 0 +
        deriv f (A 0) * deriv (deriv A) 0) / (a * deriv f w)) 0 := by
    simpa [Function.comp_def] using hquot
  have hgsecond : deriv (deriv g) 0 =
      (deriv (deriv f) w * a * a +
        deriv f w * (-2 * (starRingEnd ℂ) w * a)) / (a * deriv f w) := by
    rw [hderivEq.deriv_eq, hquot'.deriv, hA1,
      show A 0 = w by simp [A, discMove_zero],
      show deriv (deriv A) 0 = -2 * (starRingEnd ℂ) w * a by
        simpa [A, a] using (discMove_secondDeriv_zero w).deriv]
  have heq :
      (deriv (deriv f) w * a * a + deriv f w * (-2 * (starRingEnd ℂ) w * a)) /
          (a * deriv f w) =
        a * deriv (deriv f) w / deriv f w - 2 * (starRingEnd ℂ) w := by
    field_simp
    ring
  rw [hgsecond, heq] at hg2
  exact hg2

lemma hasDerivAt_comp_real_mul {F : ℂ → ℂ} {F' z : ℂ} {t : ℝ}
    (hF : HasDerivAt F F' ((t : ℂ) * z)) :
    HasDerivAt (fun s : ℝ => F ((s : ℂ) * z)) (F' * z) t := by
  have hz : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
  simpa [Function.comp_def] using!
    hF.complexToReal_fderiv.comp_hasDerivAt t hz

lemma univalent_secondDeriv_norm_le {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (ball 0 1))
    (hfi : (ball (0 : ℂ) 1).InjOn f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖deriv (deriv f) w‖ ≤ (6 / (1 - r ^ 2)) * ‖deriv f w‖ := by
  have hw1 : ‖w‖ < 1 := hw.trans_lt hr1
  have hwmem : w ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff]
  have hfw : deriv f w ≠ 0 :=
    deriv_ne_zero_of_injOn hfd isOpen_ball hfi hwmem
  have ha : 0 < 1 - ‖w‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hw1
  have har : 0 < 1 - r ^ 2 := by nlinarith
  have hpre := preSchwarzian_bound hfd hfi hw1
  have hmul :
      ‖(((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv (deriv f) w / deriv f w)‖ ≤ 6 := by
    calc
      _ = ‖((((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv (deriv f) w / deriv f w -
          2 * (starRingEnd ℂ) w) + 2 * (starRingEnd ℂ) w)‖ := by ring_nf
      _ ≤ ‖(((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv (deriv f) w / deriv f w -
          2 * (starRingEnd ℂ) w)‖ + ‖2 * (starRingEnd ℂ) w‖ := norm_add_le _ _
      _ ≤ 4 + 2 * ‖w‖ := by
        gcongr
        simp
      _ ≤ 6 := by nlinarith
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at hmul
  have hdpos : 0 < ‖deriv f w‖ := norm_pos_iff.mpr hfw
  have hcross : (1 - ‖w‖ ^ 2) * ‖deriv (deriv f) w‖ ≤
      6 * ‖deriv f w‖ := (div_le_iff₀ hdpos).mp hmul
  have hlocal : ‖deriv (deriv f) w‖ ≤
      (6 / (1 - ‖w‖ ^ 2)) * ‖deriv f w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith
  calc
    ‖deriv (deriv f) w‖ ≤ (6 / (1 - ‖w‖ ^ 2)) * ‖deriv f w‖ := hlocal
    _ ≤ (6 / (1 - r ^ 2)) * ‖deriv f w‖ := by
      have hsq : ‖w‖ ^ 2 ≤ r ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hr0).2 hw
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (div_le_div_iff₀ ha har).2 (by nlinarith)

lemma normalizedUnivalent_deriv_norm_le {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (ball 0 1))
    (hfi : (ball (0 : ℂ) 1).InjOn f) (hf1 : deriv f 0 = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖deriv f z‖ ≤ Real.exp (6 * r / (1 - r ^ 2)) := by
  let p : ℝ → ℂ := fun t => deriv f ((t : ℂ) * z)
  let K : ℝ := 6 * r / (1 - r ^ 2)
  have har : 0 < 1 - r ^ 2 := by nlinarith
  have hpath (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖((t : ℂ) * z)‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      t * ‖z‖ ≤ 1 * r := mul_le_mul ht.2 hz (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  have hpderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt p (deriv (deriv f) ((t : ℂ) * z) * z) t := by
    have htball : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact (hpath t ht).trans_lt hr1
    have hdd : DifferentiableAt ℂ (deriv f) ((t : ℂ) * z) :=
      (hfd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds htball)
    exact hasDerivAt_comp_real_mul hdd.hasDerivAt
  have hpcont : ContinuousOn p (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hpderiv t ht).continuousAt.continuousWithinAt
  have hpbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖deriv (deriv f) ((t : ℂ) * z) * z‖ ≤ K * ‖p t‖ := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hsecond := univalent_secondDeriv_norm_le hfd hfi hr0 hr1 (hpath t ht')
    rw [norm_mul]
    calc
      ‖deriv (deriv f) ((t : ℂ) * z)‖ * ‖z‖ ≤
          ((6 / (1 - r ^ 2)) * ‖deriv f ((t : ℂ) * z)‖) * r := by
        gcongr
      _ = K * ‖p t‖ := by
        simp only [p, K]
        field_simp
  have hgronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    (E := ℂ) (a := (0 : ℝ)) (b := 1) (f := p)
    (f' := fun t => deriv (deriv f) ((t : ℂ) * z) * z)
    (δ := 1) (K := K) (ε := 0) hpcont
    (fun t ht => (hpderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [p, hf1]) (by simpa using hpbound)
  have h := hgronwall 1 (by constructor <;> norm_num)
  simpa [p, K, gronwallBound_ε0] using h

lemma normalizedUnivalent_norm_le {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (ball 0 1))
    (hfi : (ball (0 : ℂ) 1).InjOn f) (hf0 : f 0 = 0)
    (hf1 : deriv f 0 = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ r * Real.exp (6 * r / (1 - r ^ 2)) := by
  let q : ℝ → ℂ := fun t => f ((t : ℂ) * z)
  let B : ℝ := r * Real.exp (6 * r / (1 - r ^ 2))
  have hpath (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖((t : ℂ) * z)‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      t * ‖z‖ ≤ 1 * r := mul_le_mul ht.2 hz (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  have hqderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt q (deriv f ((t : ℂ) * z) * z) t := by
    have htball : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact (hpath t ht).trans_lt hr1
    have hd : DifferentiableAt ℂ f ((t : ℂ) * z) :=
      hfd.differentiableAt (isOpen_ball.mem_nhds htball)
    exact hasDerivAt_comp_real_mul hd.hasDerivAt
  have hqcont : ContinuousOn q (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hqderiv t ht).continuousAt.continuousWithinAt
  have hqbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖deriv f ((t : ℂ) * z) * z‖ ≤ B := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hd := normalizedUnivalent_deriv_norm_le hfd hfi hf1 hr0 hr1 (hpath t ht')
    rw [norm_mul]
    calc
      ‖deriv f ((t : ℂ) * z)‖ * ‖z‖ ≤
          Real.exp (6 * r / (1 - r ^ 2)) * r :=
        mul_le_mul hd hz (norm_nonneg _) (Real.exp_pos _).le
      _ = B := by simp [B, mul_comm]
  have hgronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    (E := ℂ) (a := (0 : ℝ)) (b := 1) (f := q)
    (f' := fun t => deriv f ((t : ℂ) * z) * z)
    (δ := 0) (K := 0) (ε := B) hqcont
    (fun t ht => (hqderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [q, hf0]) (by simpa using hqbound)
  have h := hgronwall 1 (by constructor <;> norm_num)
  simpa [q, B, gronwallBound_K0] using h

end Submission
