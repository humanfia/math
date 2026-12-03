import Mathlib
import ChallengeDeps

noncomputable section

namespace Submission.Obl.br3_unit_shell_of_oscillatory

open Set Function MeasureTheory
open scoped Topology ContDiff Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Output := ℝ × Plane
abbrev AmplitudeDomain := ℝ × Plane × Plane

/-- The frozen oscillatory estimate, including its unrestricted phase gauge. -/
abbrev OscillatoryEstimate : Prop := (∀ (Kv Kx : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ (a₀ a₁ A : ℝ), 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ζ q.1 q.2) → (∀ (v p u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ (v p u : EuclideanSpace ℝ (Fin 2)), a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fun r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (x v : EuclideanSpace ℝ (Fin 2)), HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ (k : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, v ∉ Kv → f v = 0) → MeasureTheory.eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume)

/-- Center of the output bump. -/
def outputCenter : Output := (1 / 2, 0)

def outputBump : ContDiffBump outputCenter :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

def inputBump : ContDiffBump (0 : Plane) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def inputWeight : Plane → ℝ := inputBump.normed volume

def testInput : Plane → ℂ := (Metric.closedBall (0 : Plane) 1).indicator (fun _ => 1)

/-- The quadratic phase with gradient `x - c • v`. -/
def quadraticPhase (c : ℝ) (x v : Plane) : ℝ := inner ℝ x v - c / 2 * ‖v‖ ^ 2

/-- A phase gauge that the frozen gradient conditions do not constrain. -/
def gaugedPhase (N : Set Output) (c : ℝ) (x v : Plane) : ℝ :=
  quadraticPhase c x v + if (c, x) ∈ N then Real.pi / 2 else 0

/-- A smooth amplitude that cancels the quadratic oscillation at frequency two. -/
def cancellingAmplitude (r : AmplitudeDomain) : ℂ :=
  (outputBump (r.1, r.2.1) : ℂ) * (inputWeight r.2.2 : ℂ) *
    Complex.exp (-(Complex.I * ((2 * quadraticPhase r.1 r.2.1 r.2.2 : ℝ) : ℂ)))

lemma testInput_memLp : MemLp testInput 3 volume :=
  memLp_indicator_const 3 measurableSet_closedBall 1 (Or.inr measure_closedBall_lt_top.ne)

lemma testInput_vanishes (v : Plane) (hv : v ∉ Metric.closedBall (0 : Plane) 1) :
    testInput v = 0 := by simp [testInput, hv]

lemma inputWeight_contDiff : ContDiff ℝ ∞ inputWeight := inputBump.contDiff_normed

lemma inputWeight_support : Function.support inputWeight = Metric.ball (0 : Plane) (1 / 2) :=
  inputBump.support_normed_eq

lemma inputWeight_integral : ∫ v, (inputWeight v : ℂ) = 1 := by
  rw [integral_complex_ofReal]
  simpa [inputWeight] using congrArg Complex.ofReal (inputBump.integral_normed (μ := volume))

lemma inputWeight_mul_testInput (v : Plane) :
    (inputWeight v : ℂ) * testInput v = inputWeight v := by
  by_cases hv : v ∈ Metric.closedBall (0 : Plane) 1
  · simp [testInput, hv]
  · have hz : inputWeight v = 0 := by
      apply notMem_support.mp
      rw [inputWeight_support, Metric.mem_ball, dist_zero_right]
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      linarith
    simp [hz]

lemma quadraticPhase_gradient (c : ℝ) (x v : Plane) :
    HasGradientAt (quadraticPhase c x) (x - c • v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := (innerSL ℝ x).hasFDerivAt.sub
    ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (c / 2))
  convert hd using 1
  · rfl
  · ext u
    simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring

lemma gaugedPhase_gradient (N : Set Output) (c : ℝ) (x v : Plane) :
    HasGradientAt (gaugedPhase N c x) (x - c • v) v := by
  exact (quadraticPhase_gradient c x v).hasFDerivAt.add_const
    (if (c, x) ∈ N then Real.pi / 2 else 0)

lemma quadraticPhase_contDiff : ContDiff ℝ ∞
    (fun r : AmplitudeDomain => quadraticPhase r.1 r.2.1 r.2.2) := by
  unfold quadraticPhase
  exact ((contDiff_snd.fst).inner ℝ (contDiff_snd.snd)).sub
    ((contDiff_fst.div_const 2).mul ((contDiff_snd.snd).norm_sq ℝ))

lemma cancellingAmplitude_contDiff : ContDiff ℝ ∞ cancellingAmplitude := by
  have ho : ContDiff ℝ ∞ (fun r : AmplitudeDomain => (outputBump (r.1, r.2.1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (outputBump.contDiff.comp
      (contDiff_fst.prodMk (contDiff_snd.fst)))
  have hi : ContDiff ℝ ∞ (fun r : AmplitudeDomain => (inputWeight r.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (inputWeight_contDiff.comp (contDiff_snd.snd))
  exact (ho.mul hi).mul (Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul quadraticPhase_contDiff))).neg))

lemma cancellingAmplitude_support {r : AmplitudeDomain} (hr : cancellingAmplitude r ≠ 0) :
    (r.1, r.2.1) ∈ Metric.ball outputCenter (1 / 4) ∧
      r.2.2 ∈ Metric.ball (0 : Plane) (1 / 2) := by
  have ho : outputBump (r.1, r.2.1) ≠ 0 := by
    intro h
    apply hr
    simp [cancellingAmplitude, h]
  have hi : inputWeight r.2.2 ≠ 0 := by
    intro h
    apply hr
    simp [cancellingAmplitude, h]
  constructor
  · change (r.1, r.2.1) ∈ Metric.ball outputCenter outputBump.rOut
    rw [← outputBump.support_eq]
    exact ho
  · rw [← inputWeight_support]
    exact hi

lemma cancellingAmplitude_admissible {r : AmplitudeDomain} (hr : cancellingAmplitude r ≠ 0) :
    r.1 ∈ Icc (0 : ℝ) 1 ∧ r.2.1 ∈ Metric.closedBall (0 : Plane) 1 ∧
      r.2.2 ∈ Metric.closedBall (0 : Plane) 1 := by
  obtain ⟨ho, hi⟩ := cancellingAmplitude_support hr
  simp only [Metric.mem_ball, Prod.dist_eq, outputCenter, max_lt_iff, dist_zero_right,
    Real.dist_eq] at ho hi
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hc := abs_lt.mp ho.1
  exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, by linarith [ho.2], by linarith⟩

lemma cancellingAmplitude_hasCompactSupport : HasCompactSupport cancellingAmplitude := by
  apply (isCompact_closedBall (x := ((1 / 2, (0, 0)) : AmplitudeDomain)) (r := 1)).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro r hr
  obtain ⟨ho, hi⟩ := cancellingAmplitude_support hr
  simp only [Metric.mem_ball, Prod.dist_eq, outputCenter, max_lt_iff, dist_zero_right] at ho hi
  simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right]
  exact ⟨by linarith [ho.1], by linarith [ho.2], by linarith⟩

lemma cancellingAmplitude_derivative_bounds :
    ∃ M : ℕ → ℝ, ∀ k r, ‖iteratedFDeriv ℝ k cancellingAmplitude r‖ ≤ M k := by
  have h := fun k => cancellingAmplitude_hasCompactSupport.exists_bound_iteratedFDeriv
    cancellingAmplitude_contDiff k
  choose M hM hbound using h
  exact ⟨M, fun k r => hbound k k le_rfl r⟩

/-- The cancelled operator is the output bump with an arbitrary sign gauge. -/
lemma cancelled_integral (N : Set Output) (q : Output) :
    (∫ v, Complex.exp (Complex.I * ((2 * gaugedPhase N q.1 q.2 v : ℝ) : ℂ)) *
        cancellingAmplitude (q.1, q.2, v) * testInput v) =
      if q ∈ N then -(outputBump q : ℂ) else (outputBump q : ℂ) := by
  have he (v : Plane) :
      Complex.exp (Complex.I * ((2 * gaugedPhase N q.1 q.2 v : ℝ) : ℂ)) *
          cancellingAmplitude (q.1, q.2, v) * testInput v =
        (if q ∈ N then -(outputBump q : ℂ) else (outputBump q : ℂ)) * (inputWeight v : ℂ) := by
    have hc : Complex.exp (Complex.I * ((2 * gaugedPhase N q.1 q.2 v : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((2 * quadraticPhase q.1 q.2 v : ℝ) : ℂ))) =
          if q ∈ N then -1 else 1 := by
      rw [← Complex.exp_add]
      by_cases hq : q ∈ N
      · rw [ite_eq_left hq]
        have harg : Complex.I * ((2 * gaugedPhase N q.1 q.2 v : ℝ) : ℂ) +
            -(Complex.I * ((2 * quadraticPhase q.1 q.2 v : ℝ) : ℂ)) = Real.pi * Complex.I := by
          simp only [gaugedPhase, ite_eq_left hq, Complex.ofReal_mul, Complex.ofReal_add,
            Complex.ofReal_div, Complex.ofReal_ofNat]
          ring
        rw [harg, Complex.exp_pi_mul_I]
      · rw [ite_eq_right hq]
        simp [gaugedPhase, hq]
    calc
      _ = ((Complex.exp (Complex.I * ((2 * gaugedPhase N q.1 q.2 v : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((2 * quadraticPhase q.1 q.2 v : ℝ) : ℂ)))) *
          (outputBump q : ℂ)) * ((inputWeight v : ℂ) * testInput v) := by
            unfold cancellingAmplitude
            ring
      _ = _ := by rw [hc, inputWeight_mul_testInput]; split_ifs <;> ring
  simp_rw [he]
  rw [integral_const_mul, inputWeight_integral, mul_one]

/-- The frozen estimate would make every subset of a small open ball null measurable. -/
lemma oscillatory_forces_nullMeasurable (h : OscillatoryEstimate) {N : Set Output}
    (hN : N ⊆ Metric.ball outputCenter (1 / 8)) : NullMeasurableSet N volume := by
  obtain ⟨M, hM⟩ := cancellingAmplitude_derivative_bounds
  obtain ⟨C, hC⟩ := h (Metric.closedBall 0 1) (Metric.closedBall 0 1)
    Metric.isBounded_closedBall Metric.isBounded_closedBall
    1 1 1 zero_lt_one le_rfl M 1 zero_lt_one
  have hζ : ContDiff ℝ ∞ (fun q : Plane × Plane => q.2) := contDiff_snd
  have hsymm : ∀ (v p u w : Plane),
      inner ℝ (fderiv ℝ (fun p : Plane => p) p u) w =
        inner ℝ u (fderiv ℝ (fun p : Plane => p) p w) := by
    intros
    simp
  have hdef : ∀ (v p u : Plane),
      1 * ‖u‖ ^ 2 ≤ 1 * inner ℝ (fderiv ℝ (fun p : Plane => p) p u) u ∧
      1 * inner ℝ (fderiv ℝ (fun p : Plane => p) p u) u ≤ 1 * ‖u‖ ^ 2 := by
    intros
    simp
  have hgev : ∀ (j : ℕ) (q : Plane × Plane),
      ‖iteratedFDeriv ℝ j (fun r : Plane × Plane =>
        fderiv ℝ (fun p : Plane => p) r.2) q‖ ≤ 1 ^ (j + 1) * (j.factorial : ℝ) ^ 3 := by
    intro j q
    simp only [fderiv_fun_id]
    cases j with
    | zero => simp
    | succ j => simp [iteratedFDeriv_succ_const]
  have he := hC 2 le_rfl 1 (Or.inl rfl) (fun (_ : Plane) (p : Plane) => p)
    (gaugedPhase N) hζ hsymm hdef hgev
    (fun c _ x v => gaugedPhase_gradient N c x v)
    cancellingAmplitude cancellingAmplitude_contDiff
    (fun r hr => cancellingAmplitude_admissible hr) hM testInput testInput_memLp
    testInput_vanishes
  have hfin : ENNReal.ofReal (C * (2 : ℝ) ^ (-1 + (1 : ℝ))) *
      eLpNorm testInput 3 volume < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top testInput_memLp
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_of_lt (he.trans_lt hfin))
  simp only [cancelled_integral] at hm
  have hreal : AEMeasurable
      (fun q : Output => (if q ∈ N then -(outputBump q : ℂ) else (outputBump q : ℂ)).re)
        volume := Complex.measurable_re.comp_aemeasurable hm.aemeasurable
  have hp := hreal.nullMeasurableSet_preimage (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))
  have hset : (fun q : Output =>
      (if q ∈ N then -(outputBump q : ℂ) else (outputBump q : ℂ)).re) ⁻¹' Iio (0 : ℝ) = N := by
    ext q
    by_cases hq : q ∈ N
    · have hone : outputBump q = 1 :=
        outputBump.one_of_mem_closedBall (Metric.ball_subset_closedBall (hN hq))
      simp [hq, hone]
    · simp [hq, not_lt.mpr (outputBump.nonneg (x := q))]
  rwa [hset] at hp

end Submission.Obl.br3_unit_shell_of_oscillatory
