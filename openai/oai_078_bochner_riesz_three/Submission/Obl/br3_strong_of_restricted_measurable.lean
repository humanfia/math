import Mathlib
import ChallengeDeps
import Submission.Obl.br3_strong_of_restricted_measurable.KernelOperator

/-!
# `Submission.br3_strong_of_restricted_measurable`

The last paragraph of the proof of Theorem 12.1 of the paper: the restricted-type estimate
(12.5) with loss `λ^{ν/2}` gives the strong-type estimate with loss `λ^ν`. The input is split
into `2N` dyadic levels with `N = ⌈log₂ λ⌉`, each controlled by (12.5) and Chebyshev, and two
tails `|f| ≤ 2^{-N}‖f‖₃`, `|f| > 2^N ‖f‖₃`, controlled by the trivial `L¹ → L³` bound; the
number of levels `2N = O(log λ)` is absorbed in `λ^{ν/2}`. The abstract operator bound is
`eLpNorm_kerOp_le_of_restricted` in `KernelOperator.lean`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Submission.Obl.br3_strong_of_restricted_measurable

/-- A measurable function bounded by the indicator of a set of finite measure is in `L³`. -/
theorem memLp_of_le_indicator {h : EuclideanSpace ℝ (Fin 2) → ℂ} (hh : Measurable h)
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : MeasurableSet F) (hFfin : volume F ≠ ∞)
    (hh1 : ∀ v, ‖h v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) : MemLp h 3 volume := by
  refine lt_of_le_of_lt (eLpNorm_mono_real hh.aestronglyMeasurable hh1) ?_
  rw [eLpNorm_indicator_const hF.nullMeasurableSet (by norm_num) (by norm_num)]
  simp only [enorm_one, one_mul]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hFfin

/-- `⌈log₂ λ⌉` dyadic levels: `λ ≤ 2^N`. -/
theorem le_two_pow_ceil_logb {lam : ℝ} (hlam : 0 < lam) :
    lam ≤ (2 : ℝ) ^ ⌈Real.logb 2 lam⌉₊ := by
  calc lam = (2 : ℝ) ^ Real.logb 2 lam := (Real.rpow_logb (by norm_num) (by norm_num) hlam).symm
    _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 lam⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (2 : ℝ) ^ ⌈Real.logb 2 lam⌉₊ := Real.rpow_natCast _ _

/-- `⌈log₂ λ⌉ ≤ 4 λ^ε / (2 ε log 2)` for `λ ≥ 2`. -/
theorem ceil_logb_le {lam : ℝ} (hlam : 2 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    (⌈Real.logb 2 lam⌉₊ : ℝ) ≤ 2 / (ε * Real.log 2) * lam ^ ε := by
  have hlam0 : 0 < lam := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 ≤ Real.logb 2 lam := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hlam0]
    simpa using hlam
  have hN : (⌈Real.logb 2 lam⌉₊ : ℝ) ≤ 2 * Real.logb 2 lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 lam by linarith)
    linarith
  have hlog : Real.log lam ≤ lam ^ ε / ε := Real.log_le_rpow_div hlam0.le hε
  calc (⌈Real.logb 2 lam⌉₊ : ℝ) ≤ 2 * Real.logb 2 lam := hN
    _ = 2 * (Real.log lam / Real.log 2) := rfl
    _ ≤ 2 * ((lam ^ ε / ε) / Real.log 2) := by gcongr
    _ = 2 / (ε * Real.log 2) * lam ^ ε := by field_simp

/-- **Restricted type implies strong type** for the oscillatory operators of o016. -/
theorem strong_of_restricted : (∀ (Kv Kx : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ (a₀ a₁ A : ℝ), 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => Φ q.1 q.2.1 q.2.2) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ζ q.1 q.2) → (∀ (v p u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ (v p u : EuclideanSpace ℝ (Fin 2)), a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fun r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (x v : EuclideanSpace ℝ (Fin 2)), HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ (k : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → F ⊆ Kv → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) → MeasureTheory.eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.volume F ^ ((1 : ℝ) / 3)) → ∀ (Kv Kx : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ (a₀ a₁ A : ℝ), 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => Φ q.1 q.2.1 q.2.2) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ζ q.1 q.2) → (∀ (v p u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ (v p u : EuclideanSpace ℝ (Fin 2)), a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fun r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (x v : EuclideanSpace ℝ (Fin 2)), HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ (k : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, v ∉ Kv → f v = 0) → MeasureTheory.eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume := by
  intro hR Kv Kx hKv hKx a₀ a₁ A ha₀ hA Mb ν hν
  obtain ⟨C₁, hC₁⟩ := hR Kv Kx hKv hKx a₀ a₁ A ha₀ hA Mb (ν / 2) (by positivity)
  obtain ⟨rv, hrv⟩ := hKv.subset_closedBall 0
  obtain ⟨rx, hrx⟩ := hKx.subset_closedBall 0
  set S : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 rx with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hSfin : volume S ≠ ∞ := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne
  have hVfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) rv) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  set mS := (volume S).toReal with hmS
  set mV := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) rv)).toReal with hmV
  set Kmax := max (Mb 0) 0 with hKmaxdef
  set C₁' := max C₁ 0 with hC₁'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Kmax * mS ^ ((1 : ℝ) / 3) * (mV + 1) + 4 * C₁' * (2 / (ν / 2 * Real.log 2)), ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hdef hgev hgrad B hB hBsupp hBbd f hf hfK
  have hlam0 : 0 < lam := by linarith
  -- the kernel of the operator
  set K : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun q v => Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) with hK
  have hKm : StronglyMeasurable (Function.uncurry K) := by
    have h1 : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) =>
        Φ p.1.1 p.1.2 p.2) := hΦ.comp MeasurableEquiv.prodAssoc.measurable
    have h2 : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) =>
        B (p.1.1, p.1.2, p.2)) := hB.continuous.measurable.comp MeasurableEquiv.prodAssoc.measurable
    refine Measurable.stronglyMeasurable ?_
    exact ((measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_const.mul h1))).cexp).mul h2
  have hKmax : ∀ q v, ‖K q v‖ ≤ Kmax := by
    intro q v
    simp only [hK]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    calc ‖B (q.1, q.2, v)‖ = ‖iteratedFDeriv ℝ 0 B (q.1, q.2, v)‖ :=
          norm_iteratedFDeriv_zero.symm
      _ ≤ Mb 0 := hBbd 0 _
      _ ≤ Kmax := le_max_left _ _
  have hKS : ∀ q v, K q v ≠ 0 → q ∈ S := by
    intro q v hq
    have hB0 : B (q.1, q.2, v) ≠ 0 := by
      intro h0
      apply hq
      simp only [hK, h0, mul_zero]
    obtain ⟨h1, h2, -⟩ := hBsupp (q.1, q.2, v) hB0
    exact ⟨h1, hrx h2⟩
  have hKv' : volume Kv ≠ ∞ := ((measure_mono hrv).trans_lt measure_closedBall_lt_top).ne
  -- the restricted-type hypothesis, for the kernel `K`
  have hRK : ∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → F ⊆ Kv →
      ∀ h : EuclideanSpace ℝ (Fin 2) → ℂ, Measurable h →
      (∀ v, ‖h v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) →
      eLpNorm (kerOp volume K h) 3 volume ≤
        ENNReal.ofReal (C₁' * lam ^ (-1 + ν / 2)) * volume F ^ ((1 : ℝ) / 3) := by
    intro F hF hFK h hh hh1
    have hFfin : volume F ≠ ∞ := ((measure_mono hFK).trans_lt (lt_top_iff_ne_top.mpr hKv')).ne
    refine (hC₁ lam hlam σ hσ ζ Φ hΦ hζ hsym hdef hgev hgrad B hB hBsupp hBbd F hF hFK h
      (memLp_of_le_indicator hh hF hFfin hh1) hh1).trans ?_
    gcongr
    exact le_max_left _ _
  set N := ⌈Real.logb 2 lam⌉₊ with hN
  have hmain := eLpNorm_kerOp_le_of_restricted (μ := volume) (μQ := volume) hKm hKmax hSm hKS
    hKv' hRK hf hfK N
  refine hmain.trans ?_
  gcongr
  -- the constant
  have h2N : lam ≤ (2 : ℝ) ^ N := le_two_pow_ceil_logb hlam0
  have hNb : (N : ℝ) ≤ 2 / (ν / 2 * Real.log 2) * lam ^ (ν / 2) :=
    ceil_logb_le hlam (by positivity)
  have hS3 : volume S ^ ((1 : ℝ) / 3) = ENNReal.ofReal (mS ^ ((1 : ℝ) / 3)) := by
    rw [hmS, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hSfin]
  have hV1 : volume Kv + 1 ≤ ENNReal.ofReal (mV + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hVfin,
      ENNReal.ofReal_one]
    gcongr
  have he : ENNReal.ofReal (((2 : ℝ) ^ N)⁻¹) ≤ ENNReal.ofReal lam⁻¹ := by
    apply ENNReal.ofReal_le_ofReal
    exact inv_anti₀ hlam0 h2N
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  have hKmax0 : 0 ≤ Kmax := le_max_right _ _
  have hmS0 : 0 ≤ mS := ENNReal.toReal_nonneg
  have hmV0 : 0 ≤ mV := ENNReal.toReal_nonneg
  calc 4 * (N : ℝ≥0∞) * ENNReal.ofReal (C₁' * lam ^ (-1 + ν / 2)) +
        ENNReal.ofReal Kmax * volume S ^ ((1 : ℝ) / 3) * (volume Kv + 1) *
          ENNReal.ofReal (((2 : ℝ) ^ N)⁻¹)
      ≤ ENNReal.ofReal (4 * N * (C₁' * lam ^ (-1 + ν / 2))) +
        ENNReal.ofReal Kmax * ENNReal.ofReal (mS ^ ((1 : ℝ) / 3)) * ENNReal.ofReal (mV + 1) *
          ENNReal.ofReal lam⁻¹ := by
        rw [hS3]
        have e1 : 4 * (N : ℝ≥0∞) * ENNReal.ofReal (C₁' * lam ^ (-1 + ν / 2)) =
            ENNReal.ofReal (4 * N * (C₁' * lam ^ (-1 + ν / 2))) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * N),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          simp
        rw [e1]
        gcongr
    _ = ENNReal.ofReal (4 * N * (C₁' * lam ^ (-1 + ν / 2)) +
          Kmax * mS ^ ((1 : ℝ) / 3) * (mV + 1) * lam⁻¹) := by
        conv_rhs => rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((Kmax * mS ^ ((1 : ℝ) / 3) * (mV + 1) +
          4 * C₁' * (2 / (ν / 2 * Real.log 2))) * lam ^ (-1 + ν)) := by
        apply ENNReal.ofReal_le_ofReal
        have hinv : lam⁻¹ ≤ lam ^ (-1 + ν) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hsplit : lam ^ (ν / 2) * lam ^ (-1 + ν / 2) = lam ^ (-1 + ν) := by
          rw [← Real.rpow_add hlam0]
          ring_nf
        have hpow0 : 0 ≤ lam ^ (-1 + ν / 2) := by positivity
        have h1 : 4 * N * (C₁' * lam ^ (-1 + ν / 2)) ≤
            4 * C₁' * (2 / (ν / 2 * Real.log 2)) * lam ^ (-1 + ν) := by
          rw [← hsplit]
          have := mul_le_mul_of_nonneg_left hNb (show 0 ≤ 4 * C₁' * lam ^ (-1 + ν / 2) by
            positivity)
          nlinarith
        have h2 : Kmax * mS ^ ((1 : ℝ) / 3) * (mV + 1) * lam⁻¹ ≤
            Kmax * mS ^ ((1 : ℝ) / 3) * (mV + 1) * lam ^ (-1 + ν) := by
          gcongr
        nlinarith

end Submission.Obl.br3_strong_of_restricted_measurable

theorem Submission.br3_strong_of_restricted_measurable : (∀ (Kv Kx : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ (a₀ a₁ A : ℝ), 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => Φ q.1 q.2.1 q.2.2) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ζ q.1 q.2) → (∀ (v p u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ (v p u : EuclideanSpace ℝ (Fin 2)), a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fun r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (x v : EuclideanSpace ℝ (Fin 2)), HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ (k : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → F ⊆ Kv → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) → MeasureTheory.eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.volume F ^ ((1 : ℝ) / 3)) → ∀ (Kv Kx : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ (a₀ a₁ A : ℝ), 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => Φ q.1 q.2.1 q.2.2) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ζ q.1 q.2) → (∀ (v p u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ (v p u : EuclideanSpace ℝ (Fin 2)), a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fun r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (x v : EuclideanSpace ℝ (Fin 2)), HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ (k : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, v ∉ Kv → f v = 0) → MeasureTheory.eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume :=
  Submission.Obl.br3_strong_of_restricted_measurable.strong_of_restricted
