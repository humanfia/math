import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Squares
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Averaging
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.Nearby
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.SamplingAverage

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory Finset

/-- Common bounded Fourier modes reduce all independently chosen windows
to the assumed continuous estimate. -/
theorem exists_fixed_strip (hNormal : ContinuousNormalStrip)
    (R a₀ a₁ : ℝ) (A M : ℕ → ℝ) (J : ℕ) (hR : 1 ≤ R) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ) (ζ : Plane → Plane → Plane)
      (Φ : ℝ → Plane → Plane → ℝ), Phase a₀ a₁ A σ ζ Φ →
      ∀ (s ρ c₀ : ℝ) (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane) (f : Plane → ℂ),
      0 < s → s ≤ ρ → ρ ≤ 1 → c₀ ∈ Set.Icc (0 : ℝ) 1 → Measurable f → MemLp f 2 →
      (∀ v, f v ≠ 0 → ‖v - V‖ ≤ R * ρ ∧ |(U (v - V)) 1| ≤ s) →
      ∀ (m : ℕ) (W P : Fin m → Plane) (ψ : Fin m → Plane → ℂ) (χ : Fin m → Fin J),
      (∀ O, ‖W O - V‖ ≤ R * ρ ∧ Window R M (ψ O) ∧
        Rectangle U X s (s ^ 2 / ρ) (P O)) →
      (∀ O O', O ≠ O' → χ O = χ O' →
        ρ ≤ ‖W O - W O'‖ ∨ s ^ 2 / ρ ≤ ‖P O - P O'‖) →
      (∑ O, ‖test Φ s ρ c₀ (W O) (P O) (ψ O) f‖ ^ 2) ≤
        C * (s / ρ) * ∫ v, ‖f v‖ ^ 2 := by
  obtain ⟨L, hL, Cw, hCw, hcompare⟩ :=
    Sampling.exists_uniform_moved_site_comparison A 1 R R zero_le_one M
  obtain ⟨Cn, hCn, hnormal⟩ := exists_enlarged_normal_strip hNormal R a₀ a₁ A hR ha₀
  let Nt : ℝ := J * ((8 * R + 2) ^ 2 * 18 ^ 2)
  let C0 : ℝ := Cw * Nt * 72 * Cn
  have hNt : 0 ≤ Nt := by dsimp only [Nt]; positivity
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  refine ⟨C0 + 1, by positivity, ?_⟩
  intro σ ζ Φ hPhase s ρ c₀ U V X f hs hsρ hρ1 hc₀ hfm hf hfs m W P ψ χ hsite hsep
  have hρ : 0 < ρ := hs.trans_le hsρ
  have hs1 : s ≤ 1 := hsρ.trans hρ1
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  let δ : ℝ := s ^ 2 / ρ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδs : δ ≤ s := by dsimp only [δ]; apply (div_le_iff₀ hρ).mpr; nlinarith
  have hδ1 : δ ≤ 1 := hδs.trans hs1
  have hfsR (v : Plane) (hv : f v ≠ 0) : ‖v - V‖ ≤ R :=
    (hfs v hv).1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hρ1 hR0)
  have hfi : Integrable f := integrable_of_memLp_ball hf V R hfsR
  have hφ : Measurable (fun q : Plane × Plane => Φ c₀ q.1 q.2) :=
    (hPhase.2.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  let mode : (Fin 2 → ℤ) → Plane → ℂ := fun n => Sampling.planeMode V (L * ρ) n
  let F : (Fin 2 → ℤ) → Plane → ℂ := fun n x => ∫ v,
    Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c₀ x v : ℝ) : ℂ)) * mode n v * f v
  have hmode (n : Fin 2 → ℤ) (v : Plane) : ‖mode n v‖ ≤ 1 :=
    Sampling.norm_planeMode_le V (L * ρ) n v
  have hmodeM (n : Fin 2 → ℤ) : Measurable (mode n) := Sampling.measurable_planeMode _ _ _
  have hFm (n : Fin 2 → ℤ) : Measurable (F n) :=
    (Submission.Lib.BR3Phase.stronglyMeasurable_oscillatoryIntegral_aeInput
      hφ ((hmodeM n).comp measurable_snd) hf.aestronglyMeasurable (s ^ (-2 : ℤ))).measurable
  have hFb (n : Fin 2 → ℤ) (x : Plane) : ‖F n x‖ ≤ ∫ v, ‖f v‖ := by
    apply norm_integral_le_of_norm_le hfi.norm
    exact Filter.Eventually.of_forall fun v => by
      rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hmode n v)
  let S : Set Plane := {x | Rectangle U X (2 * s) (2 * δ) x}
  let μ : Measure Plane := volume.restrict S
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_rectangle_lt_top _ _ _ _).ne
  let H : ℝ := Cn * δ * s ^ 3 * ∫ v, ‖f v‖ ^ 2
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hmodeInt (n : Fin 2 → ℤ) : (∫ x, ‖F n x‖ ^ 2 ∂μ) ≤ H := by
    have hmb (v : Plane) : ‖mode n v * f v‖ ≤ ‖f v‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hmode n v)
    have hmf : MemLp (fun v => mode n v * f v) 2 :=
      hf.of_le_mul (c := (1 : ℝ))
        ((hmodeM n).aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun v => by simpa only [one_mul] using hmb v)
    have he : (∫ v, ‖mode n v * f v‖ ^ 2) ≤ ∫ v, ‖f v‖ ^ 2 := by
      apply integral_mono
        ((memLp_two_iff_integrable_sq_norm hmf.aestronglyMeasurable).mp hmf)
        ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      intro v
      exact pow_le_pow_left₀ (norm_nonneg _) (hmb v) 2
    have hb := hnormal σ ζ Φ hPhase s δ c₀ U V X (fun v => mode n v * f v)
      hs hs1 hδ hδ1 hc₀ hmf (fun v hv =>
        ⟨hfsR v (mul_ne_zero_iff.mp hv).2, (hfs v (mul_ne_zero_iff.mp hv).2).2⟩)
    have hb' : (∫ x, ‖F n x‖ ^ 2 ∂μ) ≤
        Cn * δ * s ^ 3 * ∫ v, ‖mode n v * f v‖ ^ 2 := by
      simpa only [F, μ, S, mul_assoc] using hb
    exact hb'.trans (mul_le_mul_of_nonneg_left he (by positivity))
  let Eout : Plane → ℝ := fun x => ∑' n : Fin 2 → ℤ, Sampling.fourierWeight n * ‖F n x‖ ^ 2
  have hEi := Sampling.integral_weighted_modes_le μ Sampling.fourierWeight
    (fun n x => ‖F n x‖ ^ 2) Sampling.fourierWeight_nonneg Sampling.summable_fourierWeight
    (fun n => (hFm n).norm.pow_const 2) (B := (∫ v, ‖f v‖) ^ 2)
    (fun n x => ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hFb n x) 2⟩) hmodeInt
  have hE0 (x : Plane) : 0 ≤ Eout x :=
    tsum_nonneg fun n => mul_nonneg (Sampling.fourierWeight_nonneg n) (sq_nonneg _)
  have hEInt : (∫ x, Eout x ∂μ) ≤ 72 * H :=
    hEi.2.trans (mul_le_mul_of_nonneg_right Sampling.tsum_fourierWeight_le hH)
  let box : Fin m → Set Plane := fun O => averagingSquare U (P O) δ
  let q : Fin m → ℝ := fun O => ‖∫ v,
    Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c₀ (P O) v : ℝ) : ℂ)) *
      ψ O (ρ⁻¹ • (v - W O)) * f v‖ ^ 2
  have hbox (O : Fin m) : MeasurableSet (box O) := measurableSet_averagingSquare _ _ _
  have hboxS (O : Fin m) : box O ⊆ S :=
    averagingSquare_subset U X (P O) hδ.le hδs (hsite O).2.2
  have hvol (O : Fin m) : (μ (box O)).toReal = δ ^ 2 := by
    rw [show μ (box O) = volume (box O) by
      dsimp only [μ]
      rw [Measure.restrict_apply (hbox O), Set.inter_eq_left.mpr (hboxS O)]]
    exact volume_real_averagingSquare U (P O) hδ.le
  have hlocal (O : Fin m) (x : Plane) (hx : x ∈ box O) : q O ≤ Cw * Eout x := by
    have hnear : s ^ (-2 : ℤ) * ρ * ‖P O - x‖ ≤ 1 := by
      calc
        _ ≤ s ^ (-2 : ℤ) * ρ * δ := mul_le_mul_of_nonneg_left
          (by rw [norm_sub_rev]; exact norm_sub_le_of_mem_averagingSquare U (P O) x hδ.le hx)
          (by positivity)
        _ = 1 := by dsimp only [δ]; simp only [zpow_neg, zpow_ofNat]; field_simp
    exact hcompare ζ Φ (s ^ (-2 : ℤ)) c₀ ρ V (W O) (P O) x (ψ O)
      hPhase.2.2.1 hPhase.2.2.2.2.2.1 hPhase.2.2.2.2.2.2
      (by positivity) hc₀ hρ hρ1 hnear (by rw [norm_sub_rev]; exact (hsite O).1)
      (hsite O).2.1.1 (hsite O).2.1.2.1 (hsite O).2.1.2.2 f hfm hf
  have hsamp := sum_samples_le_of_local_average μ box q Eout hbox
    (fun _ => by finiteness) hvol hCw hEi.1 hE0 hlocal
    (averagingSquares_overlap_le U W P χ hρ hδ hR0 V hsep (fun O => (hsite O).1))
  have hbound : δ ^ 2 * ∑ O, q O ≤ Cw * Nt * (72 * H) :=
    hsamp.trans (mul_le_mul_of_nonneg_left hEInt (mul_nonneg hCw hNt))
  calc
    _ = (ρ ^ 2 * δ ^ 2)⁻¹ * (δ ^ 2 * ∑ O, q O) := by
      simp only [test, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow, ← Finset.mul_sum]
      dsimp only [q]
      field_simp [hρ.ne', hδ.ne']
    _ ≤ (ρ ^ 2 * δ ^ 2)⁻¹ * (Cw * Nt * (72 * H)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = C0 * (s / ρ) * ∫ v, ‖f v‖ ^ 2 := by
      dsimp only [C0, H, δ]
      field_simp [hs.ne', hρ.ne']
    _ ≤ _ := by gcongr; linarith

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
