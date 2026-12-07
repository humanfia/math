import Mathlib

/-!
Uniform finite truncation of an input against a fixed finite family of tests.
The retained basis modes are chosen before the arbitrary input. Quantitative
frequency cutoffs and physical packet localization require further estimates.
-/

open scoped InnerProductSpace

namespace Submission.Lib.BR3PacketFinite

variable {ι H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def truncation (b : HilbertBasis ι ℂ H) (s : Finset ι) (f : H) : H :=
  ∑ i ∈ s, ⟪b i, f⟫_ℂ • b i

/-- Moving the finite orthogonal truncation from input to test preserves the pairing. -/
theorem truncation_self_adjoint (b : HilbertBasis ι ℂ H) (s : Finset ι) (f g : H) :
    ⟪g, truncation b s f⟫_ℂ = ⟪truncation b s g, f⟫_ℂ := by
  simp only [truncation, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

/-- The retained Fourier energy is exactly the squared norm of the truncation. -/
theorem truncation_norm_sq (b : HilbertBasis ι ℂ H) (s : Finset ι) (f : H) :
    ‖truncation b s f‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, f⟫_ℂ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪truncation b s f, truncation b s f⟫_ℂ).re = _
  simp only [truncation, sum_inner, inner_smul_left, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [b.orthonormal.inner_right_sum (fun j => ⟪b j, f⟫_ℂ) hi]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem truncation_inner_re (b : HilbertBasis ι ℂ H) (s : Finset ι) (f : H) :
    (⟪f, truncation b s f⟫_ℂ).re = ∑ i ∈ s, ‖⟪b i, f⟫_ℂ‖ ^ 2 := by
  simp only [truncation, inner_sum, inner_smul_right, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_conj_symm f (b i), Complex.mul_conj']
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Parseval's finite remainder identity, with no convergence-rate hypothesis. -/
theorem truncation_error_sq (b : HilbertBasis ι ℂ H) (s : Finset ι) (f : H) :
    ‖f - truncation b s f‖ ^ 2 = ‖f‖ ^ 2 - ∑ i ∈ s, ‖⟪b i, f⟫_ℂ‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), truncation_norm_sq]
  change ‖f‖ ^ 2 - 2 * (⟪f, truncation b s f⟫_ℂ).re +
    (∑ i ∈ s, ‖⟪b i, f⟫_ℂ‖ ^ 2) = _
  rw [truncation_inner_re]
  ring

/-- The test's truncation error controls the input error uniformly over the input. -/
theorem truncation_pairing_error_le (b : HilbertBasis ι ℂ H) (s : Finset ι) (f g : H) :
    ‖⟪g, f - truncation b s f⟫_ℂ‖ ≤ ‖g - truncation b s g‖ * ‖f‖ := by
  calc
    _ = ‖⟪g - truncation b s g, f⟫_ℂ‖ := by
      congr 1
      rw [inner_sub_right, inner_sub_left, truncation_self_adjoint]
    _ ≤ _ := norm_inner_le_norm _ _

/-- A quantitative tail-energy bound for the test gives an input-uniform
pairing error at that same explicit frequency cutoff. -/
theorem truncation_pairing_error_of_energy (b : HilbertBasis ι ℂ H)
    (s : Finset ι) (f g : H) {E : ℝ} (hE : 0 ≤ E)
    (henergy : ‖g‖ ^ 2 - (∑ i ∈ s, ‖⟪b i, g⟫_ℂ‖ ^ 2) ≤ E ^ 2) :
    ‖⟪g, f - truncation b s f⟫_ℂ‖ ≤ E * ‖f‖ := by
  have ht : ‖g - truncation b s g‖ ≤ E := by
    apply (sq_le_sq₀ (norm_nonneg _) hE).mp
    rwa [truncation_error_sq]
  exact (truncation_pairing_error_le b s f g).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg f))

/-- One finite mode set approximates every test in a finite family, uniformly
over all inputs, while retaining the exact Bessel coefficient bound. -/
theorem exists_uniform_finite_truncation [Fintype I]
    (b : HilbertBasis ι ℂ H) (g : I → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι,
      (∀ f : H, (∑ i ∈ s, ‖⟪b i, f⟫_ℂ‖ ^ 2) ≤ ‖f‖ ^ 2) ∧
      ∀ j f, ‖⟪g j, f - truncation b s f⟫_ℂ‖ ≤ ε * ‖f‖ := by
  have hnear (j : I) : ∀ᶠ s : Finset ι in Filter.atTop,
      ‖g j - truncation b s (g j)‖ < ε := by
    have ht : Filter.Tendsto (fun s : Finset ι => truncation b s (g j))
        Filter.atTop (nhds (g j)) := by
      simpa only [truncation, HilbertBasis.repr_apply_apply, HasSum,
        SummationFilter.unconditional_filter] using b.hasSum_repr (g j)
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with s hs
    simpa only [dist_eq_norm, norm_sub_rev] using hs
  obtain ⟨s, hs⟩ := (Filter.eventually_all.mpr hnear).exists
  refine ⟨s, fun f => b.orthonormal.sum_inner_products_le f, ?_⟩
  intro j f
  exact (truncation_pairing_error_le b s f (g j)).trans
    (mul_le_mul_of_nonneg_right (hs j).le (norm_nonneg f))

section Fourier

noncomputable section

-- Match the Haar normalization used by Mathlib.Analysis.Fourier.AddCircleMulti.
local instance : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The finite uniform truncation for actual two-dimensional Fourier modes. -/
theorem exists_uniform_fourier_truncation [Fintype I]
    (g : I → MeasureTheory.Lp ℂ 2
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (Fin 2 → ℤ),
      (∀ f : MeasureTheory.Lp ℂ 2
          (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2))),
        (∑ i ∈ s, ‖UnitAddTorus.mFourierCoeff f i‖ ^ 2) ≤ ‖f‖ ^ 2) ∧
      ∀ (j : I) (f : MeasureTheory.Lp ℂ 2
          (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2)))),
        ‖⟪g j, f - ∑ i ∈ s,
        UnitAddTorus.mFourierCoeff f i • UnitAddTorus.mFourierLp 2 i⟫_ℂ‖ ≤ ε * ‖f‖ := by
  obtain ⟨s, hc, ht⟩ := exists_uniform_finite_truncation
    (UnitAddTorus.mFourierBasis (d := Fin 2)) g hε
  have hcoeff (f : MeasureTheory.Lp ℂ 2
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2)))) (i : Fin 2 → ℤ) :
      ⟪UnitAddTorus.mFourierLp 2 i, f⟫_ℂ = UnitAddTorus.mFourierCoeff f i := by
    simpa only [UnitAddTorus.coe_mFourierBasis] using
      ((HilbertBasis.repr_apply_apply UnitAddTorus.mFourierBasis f i).symm.trans
        (UnitAddTorus.mFourierBasis_repr f i))
  refine ⟨s, ?_, ?_⟩
  · intro f
    simpa only [← HilbertBasis.repr_apply_apply, UnitAddTorus.mFourierBasis_repr] using hc f
  · intro j f
    simpa only [truncation, UnitAddTorus.coe_mFourierBasis, hcoeff] using ht j f

end

end Fourier

end Submission.Lib.BR3PacketFinite
