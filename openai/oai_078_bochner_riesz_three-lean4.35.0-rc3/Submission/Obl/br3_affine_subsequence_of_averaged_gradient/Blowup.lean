import Mathlib
import Submission.Obl.br3_affine_subsequence_of_averaged_gradient.GradientControl

/-!
# Normalized blowups and the pointwise affine limit

For `p a : Fin m → ℝ` and `h ≠ 0` the blowup `ξ ↦ (f (p + h ξ) - f p) / h - a · ξ` of a
`K`-Lipschitz `f` is `(K + ∑ |a α|)`-Lipschitz, vanishes at `0`, and its derivative is bounded by
the coordinate errors `∑ α |∂_α f (p + h ξ) - a α|` (at points where `f` is not differentiable
the blowup is not differentiable either). With `uniform_zero_of_gradient_integrals` this turns
vanishing averaged coordinate errors along `h l` into uniform affine convergence.
-/

open MeasureTheory Metric Set Filter Topology

namespace Submission.Obl.br3_affine_subsequence_of_averaged_gradient

variable {m : ℕ}

/-- The normalized blowup `ξ ↦ (f (p + h ξ) - f p) / h - a · ξ`. -/
noncomputable def blowup (f : (Fin m → ℝ) → ℝ) (p a : Fin m → ℝ) (h : ℝ) (ξ : Fin m → ℝ) : ℝ :=
  (f (p + h • ξ) - f p) / h - ∑ α, a α * ξ α

theorem abs_sum_mul_le (a v : Fin m → ℝ) : |∑ α, a α * v α| ≤ ‖v‖ * ∑ α, |a α| := by
  calc |∑ α, a α * v α| ≤ ∑ α, |a α * v α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α, |a α| * ‖v‖ := by
        gcongr with α
        rw [abs_mul]
        gcongr
        exact (Real.norm_eq_abs (v α)).symm.le.trans (norm_le_pi_norm v α)
    _ = ‖v‖ * ∑ α, |a α| := by rw [← Finset.sum_mul, mul_comm]

/-- A linear form on `Fin m → ℝ` (sup norm) is bounded by the sum of its values on the
coordinate vectors. -/
theorem abs_clm_apply_le (T : (Fin m → ℝ) →L[ℝ] ℝ) (v : Fin m → ℝ) :
    |T v| ≤ ‖v‖ * ∑ α, |T (Pi.single α 1)| := by
  have hv : v = ∑ α, v α • (Pi.single α 1 : Fin m → ℝ) := by
    ext β; simp [Pi.single_apply]
  have : T v = ∑ α, T (Pi.single α 1) * v α := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, mul_comm]
  rw [this]
  exact abs_sum_mul_le _ v

theorem hasFDerivAt_blowup {f : (Fin m → ℝ) → ℝ} (p a : Fin m → ℝ) (h : ℝ) (y : Fin m → ℝ)
    (hd : DifferentiableAt ℝ f (p + h • y)) :
    HasFDerivAt (blowup f p a h)
      (h⁻¹ • ((fderiv ℝ f (p + h • y)).comp (h • ContinuousLinearMap.id ℝ (Fin m → ℝ))) -
        ∑ α, a α • ContinuousLinearMap.proj α) y := by
  have hlin : HasFDerivAt (fun ξ : Fin m → ℝ => ∑ α, a α * ξ α)
      (∑ α, a α • (ContinuousLinearMap.proj α : (Fin m → ℝ) →L[ℝ] ℝ)) y := by
    have := (∑ α, a α • (ContinuousLinearMap.proj α : (Fin m → ℝ) →L[ℝ] ℝ)).hasFDerivAt (x := y)
    convert this using 1
    ext ξ
    simp
  have haff : HasFDerivAt (fun ξ : Fin m → ℝ => p + h • ξ)
      (h • ContinuousLinearMap.id ℝ (Fin m → ℝ)) y := by
    have := ((h • ContinuousLinearMap.id ℝ (Fin m → ℝ)).hasFDerivAt (x := y)).const_add p
    simpa using this
  have hF := hd.hasFDerivAt.comp y haff
  have := ((hF.sub_const (f p)).const_smul h⁻¹).sub hlin
  convert this using 1
  ext ξ
  simp [blowup, div_eq_inv_mul]

theorem fderiv_blowup_single {f : (Fin m → ℝ) → ℝ} (p a : Fin m → ℝ) {h : ℝ} (hh : h ≠ 0)
    (y : Fin m → ℝ) (hd : DifferentiableAt ℝ f (p + h • y)) (α : Fin m) :
    fderiv ℝ (blowup f p a h) y (Pi.single α 1) =
      fderiv ℝ f (p + h • y) (Pi.single α 1) - a α := by
  rw [(hasFDerivAt_blowup p a h y hd).fderiv]
  simp [Pi.single_apply, hh]

theorem not_differentiableAt_blowup {f : (Fin m → ℝ) → ℝ} (p a : Fin m → ℝ) {h : ℝ} (hh : h ≠ 0)
    (y : Fin m → ℝ) (hd : ¬ DifferentiableAt ℝ f (p + h • y)) :
    ¬ DifferentiableAt ℝ (blowup f p a h) y := by
  intro hu
  apply hd
  have hfeq : f = fun z => h * blowup f p a h (h⁻¹ • (z - p)) + f p +
      ∑ α, a α * (z - p) α := by
    funext z
    simp only [blowup, smul_smul, mul_inv_cancel₀ hh, one_smul, add_sub_cancel, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_sub, mul_div_cancel₀ _ hh, Finset.mul_sum]
    have : ∀ α, h * (a α * (h⁻¹ * (z - p) α)) = a α * (z - p) α := by
      intro α; field_simp
    simp only [this]
    ring
  rw [hfeq]
  have hpt : h⁻¹ • (p + h • y - p) = y := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]
  have h1 : DifferentiableAt ℝ (fun z : Fin m → ℝ => h⁻¹ • (z - p)) (p + h • y) := by
    fun_prop
  have h2 : DifferentiableAt ℝ (fun z : Fin m → ℝ => blowup f p a h (h⁻¹ • (z - p))) (p + h • y) := by
    refine DifferentiableAt.comp (g := blowup f p a h) (p + h • y) ?_ h1
    rwa [hpt]
  have h3 : DifferentiableAt ℝ (fun z : Fin m → ℝ => ∑ α, a α * (z - p) α) (p + h • y) := by
    fun_prop
  exact ((h2.const_mul h).add_const (f p)).add h3

/-- The coordinate errors control every directional derivative of the blowup. -/
theorem abs_fderiv_blowup_le {f : (Fin m → ℝ) → ℝ} (p a : Fin m → ℝ) {h : ℝ} (hh : h ≠ 0)
    (y v : Fin m → ℝ) :
    |fderiv ℝ (blowup f p a h) y v| ≤
      ‖v‖ * ∑ α, |fderiv ℝ f (p + h • y) (Pi.single α 1) - a α| := by
  by_cases hd : DifferentiableAt ℝ f (p + h • y)
  · refine (abs_clm_apply_le _ v).trans_eq ?_
    simp only [fderiv_blowup_single p a hh y hd]
  · have h0 : fderiv ℝ (blowup f p a h) y v = 0 := by
      rw [fderiv_zero_of_not_differentiableAt (not_differentiableAt_blowup p a hh y hd)]
      rfl
    rw [h0, abs_zero]
    positivity

theorem norm_fderiv_blowup_le {f : (Fin m → ℝ) → ℝ} (p a : Fin m → ℝ) {h : ℝ} (hh : h ≠ 0)
    (y : Fin m → ℝ) :
    ‖fderiv ℝ (blowup f p a h) y‖ ≤
      ∑ α, |fderiv ℝ f (p + h • y) (Pi.single α 1) - a α| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Real.norm_eq_abs, mul_comm]
  exact abs_fderiv_blowup_le p a hh y v

theorem blowup_zero (f : (Fin m → ℝ) → ℝ) (p a : Fin m → ℝ) (h : ℝ) :
    blowup f p a h 0 = 0 := by
  simp [blowup]

theorem lipschitzWith_blowup {K : NNReal} {f : (Fin m → ℝ) → ℝ} (hf : LipschitzWith K f)
    (p a : Fin m → ℝ) {h : ℝ} (hh : 0 < h) :
    LipschitzWith (K + ∑ α, ‖a α‖₊) (blowup f p a h) := by
  refine LipschitzWith.of_dist_le_mul fun ξ η => ?_
  have h1 : dist (f (p + h • ξ)) (f (p + h • η)) ≤ K * (h * dist ξ η) := by
    calc dist (f (p + h • ξ)) (f (p + h • η)) ≤ K * dist (p + h • ξ) (p + h • η) :=
          hf.dist_le_mul _ _
      _ = K * (h * dist ξ η) := by
          rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh]
  have h2 : |∑ α, a α * (ξ - η) α| ≤ ‖ξ - η‖ * ∑ α, |a α| := abs_sum_mul_le a (ξ - η)
  rw [Real.dist_eq] at h1 ⊢
  rw [dist_eq_norm]
  have e : blowup f p a h ξ - blowup f p a h η =
      (f (p + h • ξ) - f (p + h • η)) / h - ∑ α, a α * (ξ - η) α := by
    simp only [blowup, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    field_simp
    ring
  rw [e]
  push_cast
  simp only [Real.norm_eq_abs]
  calc |(f (p + h • ξ) - f (p + h • η)) / h - ∑ α, a α * (ξ - η) α|
      ≤ |(f (p + h • ξ) - f (p + h • η)) / h| + |∑ α, a α * (ξ - η) α| := abs_sub _ _
    _ ≤ K * ‖ξ - η‖ + ‖ξ - η‖ * ∑ α, |a α| := by
        gcongr
        rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, dist_eq_norm] at *
        linarith
    _ = (K + ∑ α, |a α|) * ‖ξ - η‖ := by ring

/-- The coordinate error `∑ α |∂_α f (p + h ξ) - a α|` is measurable and bounded. -/
theorem measurable_coordError (f : (Fin m → ℝ) → ℝ) (p a : Fin m → ℝ) (h : ℝ) :
    Measurable fun ξ : Fin m → ℝ => ∑ α, |fderiv ℝ f (p + h • ξ) (Pi.single α 1) - a α| := by
  refine Finset.measurable_sum _ fun α _ => ?_
  exact (((measurable_fderiv_apply_const ℝ f (Pi.single α 1)).comp
    (measurable_const_add p |>.comp (measurable_const_smul h))).sub measurable_const).abs

theorem coordError_le {K : NNReal} {f : (Fin m → ℝ) → ℝ} (hf : LipschitzWith K f)
    (p a : Fin m → ℝ) (h : ℝ) (ξ : Fin m → ℝ) :
    ∑ α, |fderiv ℝ f (p + h • ξ) (Pi.single α 1) - a α| ≤ ∑ α, ((K : ℝ) + |a α|) := by
  refine Finset.sum_le_sum fun α _ => ?_
  have hd : |fderiv ℝ f (p + h • ξ) (Pi.single α 1)| ≤ (K : ℝ) := by
    simpa [Real.norm_eq_abs, Pi.norm_single] using
      (ContinuousLinearMap.le_opNorm (fderiv ℝ f (p + h • ξ)) (Pi.single α 1)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  exact (abs_sub _ _).trans (add_le_add hd le_rfl)

/-- **Pointwise affine limit.** If the averaged coordinate errors at the base point `p` vanish
along `h l` on every bounded piece of `C`, the blowups converge to `ξ ↦ a · ξ` uniformly on every
bounded piece of `C`. -/
theorem pointwise_affine {C : Set (Fin m → ℝ)} (hC : IsClosed C) (hconv : Convex ℝ C)
    (h0 : (0 : Fin m → ℝ) ∈ C) (hint : (interior C).Nonempty) {K : NNReal}
    {f : (Fin m → ℝ) → ℝ} (hf : LipschitzWith K f) (p a : Fin m → ℝ) (h : ℕ → ℝ)
    (hpos : ∀ l, 0 < h l)
    (hJ : ∀ j : ℕ, Tendsto (fun l => ∫ ξ in C ∩ closedBall 0 ((j : ℝ) + 1),
      ∑ α : Fin m, |fderiv ℝ f (p + h l • ξ) (Pi.single α 1) - a α|) atTop (𝓝 0)) :
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ l in atTop, ∀ ξ : Fin m → ℝ, ξ ∈ C → ‖ξ‖ ≤ R →
      |(f (p + h l • ξ) - f p) / h l - (∑ α : Fin m, a α * ξ α)| ≤ ε := by
  have key := uniform_zero_of_gradient_integrals (u := fun l => blowup f p a (h l))
    (K := K + ∑ α, ‖a α‖₊) (fun l => lipschitzWith_blowup hf p a (hpos l))
    (fun l => blowup_zero f p a (h l)) hC hconv h0 hint ?_
  · intro R ε hR hε
    filter_upwards [key R ε hR hε] with l hl ξ hξ hξR
    exact hl ξ hξ hξR
  · intro R hR
    obtain ⟨j, hj⟩ := exists_nat_ge R
    refine squeeze_zero (fun l => integral_nonneg fun _ => norm_nonneg _) (fun l => ?_) (hJ j)
    have hmeasR : MeasurableSet (C ∩ closedBall (0 : Fin m → ℝ) R) :=
      hC.measurableSet.inter measurableSet_closedBall
    have hfinR : volume (C ∩ closedBall (0 : Fin m → ℝ) R) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
    have hfinJ : volume (C ∩ closedBall (0 : Fin m → ℝ) ((j : ℝ) + 1)) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
    have hGint : ∀ S : Set (Fin m → ℝ), volume S ≠ ⊤ → IntegrableOn
        (fun ξ => ∑ α : Fin m, |fderiv ℝ f (p + h l • ξ) (Pi.single α 1) - a α|) S := by
      intro S hS
      refine Measure.integrableOn_of_bounded hS
        (measurable_coordError f p a (h l)).aestronglyMeasurable
        (M := ∑ α, ((K : ℝ) + |a α|)) (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact coordError_le hf p a (h l) ξ
    have hDint : IntegrableOn (fun ξ => ‖fderiv ℝ (blowup f p a (h l)) ξ‖)
        (C ∩ closedBall (0 : Fin m → ℝ) R) := by
      refine Measure.integrableOn_of_bounded hfinR
        (measurable_fderiv ℝ (blowup f p a (h l))).norm.aestronglyMeasurable
        (M := ((K + ∑ α, ‖a α‖₊ : NNReal) : ℝ)) (Eventually.of_forall fun ξ => ?_)
      rw [norm_norm]
      exact norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_blowup hf p a (hpos l))
    calc ∫ ξ in C ∩ closedBall 0 R, ‖fderiv ℝ (blowup f p a (h l)) ξ‖
        ≤ ∫ ξ in C ∩ closedBall 0 R,
            ∑ α : Fin m, |fderiv ℝ f (p + h l • ξ) (Pi.single α 1) - a α| :=
          setIntegral_mono_on hDint (hGint _ hfinR) hmeasR
            (fun ξ _ => norm_fderiv_blowup_le p a (hpos l).ne' ξ)
      _ ≤ ∫ ξ in C ∩ closedBall 0 ((j : ℝ) + 1),
            ∑ α : Fin m, |fderiv ℝ f (p + h l • ξ) (Pi.single α 1) - a α| := by
          refine setIntegral_mono_set (hGint _ hfinJ)
            (Eventually.of_forall fun ξ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Eventually.of_forall ?_)
          refine inter_subset_inter_right C (closedBall_subset_closedBall ?_)
          linarith

end Submission.Obl.br3_affine_subsequence_of_averaged_gradient
