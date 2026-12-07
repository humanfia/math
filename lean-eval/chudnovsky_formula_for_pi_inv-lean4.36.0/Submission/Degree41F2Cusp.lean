import Submission.Degree41BaseLimit

set_option warningAsError false

noncomputable section

open Complex Filter Function UpperHalfPlane
open scoped BigOperators Topology

namespace Degree41Analytic

open WeberSystemCertificate

theorem signedZ_eq_q_mul_delta_ratio (z : ℍ) :
    signedZ z = -4096 * Periodic.qParam 1 z *
      (deltaFactor (twicePoint z) / deltaFactor z) := by
  rw [signedZ_eq_delta_quotient,
    discriminant_eq_q_mul_deltaFactor,
    discriminant_eq_q_mul_deltaFactor,
    qParam_twice_eq_sq]
  have hq : Periodic.qParam 1 z ≠ 0 := by
    exact Periodic.qParam_ne_zero z
  have hdelta : deltaFactor z ≠ 0 := deltaFactor_ne_zero z
  field_simp [hq, hdelta]

theorem signedZ_tendsto_zero :
    Tendsto signedZ atImInfty (nhds 0) := by
  have hq : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z)
      atImInfty (nhds 0) := qParam_tendsto_atImInfty one_pos
  have hratio : Tendsto
      ((fun z : ℍ ↦ deltaFactor (twicePoint z)) / deltaFactor)
      atImInfty (nhds 1) := by
    simpa only [div_one] using
      deltaFactor_twice_tendsto_one.div deltaFactor_tendsto_one
        (by norm_num)
  have hconst : Tendsto (fun _ : ℍ ↦ (-4096 : ℂ))
      atImInfty (nhds (-4096)) := tendsto_const_nhds
  have hlim : Tendsto (fun z : ℍ ↦
      (-4096 : ℂ) * Periodic.qParam 1 z *
        (deltaFactor (twicePoint z) / deltaFactor z))
      atImInfty (nhds 0) := by
    convert (hconst.mul hq).mul hratio using 1; norm_num
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦
    (signedZ_eq_q_mul_delta_ratio z).symm)

theorem weberF2_pow_24_tendsto_zero :
    Tendsto (fun z : ℍ ↦ weberF2 z ^ 24) atImInfty (nhds 0) := by
  simpa only [signedZ, neg_neg, neg_zero] using signedZ_tendsto_zero.neg

theorem tendsto_zero_of_pow_tendsto_zero
    {X : Type*} {l : Filter X} (f : X → ℂ) (n : Nat) (hn : n ≠ 0)
    (hpow : Tendsto (fun x ↦ f x ^ n) l (nhds 0)) :
    Tendsto f l (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hevent := (Metric.tendsto_nhds.mp hpow) (ε ^ n) (pow_pos hε n)
  filter_upwards [hevent] with x hx
  simp only [dist_zero_right, norm_pow] at hx ⊢
  exact (pow_lt_pow_iff_left₀ (norm_nonneg (f x)) hε.le hn).mp hx

theorem weberF2_tendsto_zero :
    Tendsto weberF2 atImInfty (nhds 0) := by
  exact tendsto_zero_of_pow_tendsto_zero weberF2 24 (by norm_num)
    weberF2_pow_24_tendsto_zero

theorem stateValue_f2_tendsto_zero (m : Fin 24) :
    Tendsto (stateValue (.f2, m)) atImInfty (nhds 0) := by
  change Tendsto
    (fun z : ℍ ↦ weberPhase ^ phaseExponent (.f2, m) * weberF2 z)
      atImInfty (nhds 0)
  have hlim := (tendsto_const_nhds : Tendsto
    (fun _ : ℍ ↦ weberPhase ^ phaseExponent (.f2, m))
      atImInfty (nhds (weberPhase ^ phaseExponent (.f2, m)))).mul
      weberF2_tendsto_zero
  simpa only [mul_zero] using hlim

theorem repPoint_tendsto_atImInfty (r : RootRep) :
    Tendsto (repPoint r) atImInfty atImInfty := by
  rw [tendsto_def]
  intro s hs
  rw [UpperHalfPlane.atImInfty_mem] at hs ⊢
  obtain ⟨A, hA⟩ := hs
  cases r with
  | none =>
      refine ⟨A / 41, fun z hz ↦ hA (repPoint none z) ?_⟩
      simpa [repPoint, repArg] using (show A ≤ 41 * z.im by linarith)
  | some nu =>
      refine ⟨41 * A, fun z hz ↦ hA (repPoint (some nu) z) ?_⟩
      simpa [repPoint, repArg] using (show A ≤ z.im / 41 by linarith)

theorem rootValue_f2_tendsto_zero (m : Fin 24) (r : RootRep) :
    Tendsto (rootValue (.f2, m) r) atImInfty (nhds 0) := by
  change Tendsto
    (fun z ↦ stateValue (.f2, finScaleOdd m) (repPoint r z))
      atImInfty (nhds 0)
  exact (stateValue_f2_tendsto_zero (finScaleOdd m)).comp
    (repPoint_tendsto_atImInfty r)

end Degree41Analytic
