import Submission.Obl.Root.DensityContinuity
import Submission.Obl.Entropy__smooth_approximation.Tails

open MeasureTheory Set
open scoped Matrix

namespace Submission.Obl.Root.ExponentialInterpolation

open Submission.Lib.EntropyTools

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
variable {m : ℕ} {s : Set T}
variable {f : T → EuclideanSpace ℝ (Fin m) → ℝ}
variable {H : EuclideanSpace ℝ (Fin m) → ℝ}

noncomputable def normalized (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∫ y, f y)⁻¹ * f x

/-- Normalization preserves pointwise continuity when the normalizing masses stay positive. -/
theorem continuousOn_normalized
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    (hZ : ∀ t ∈ s, 0 < ∫ x, f t x) (x : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun t => normalized (f t) x) s :=
  ((DensityContinuity.continuousOn_mass hc hm hH hb).inv₀
    (fun t ht => (hZ t ht).ne')).mul (hc x)

/-- Compactness gives a common integrable envelope after dividing by the masses. -/
theorem exists_normalized_envelope (hs : IsCompact s) (hsn : s.Nonempty)
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    (hZ : ∀ t ∈ s, 0 < ∫ x, f t x) :
    ∃ B : EuclideanSpace ℝ (Fin m) → ℝ, Integrable B volume ∧
      ∀ t ∈ s, ∀ᵐ x, |normalized (f t) x| * (1 + ‖x‖ ^ 2) ≤ B x := by
  obtain ⟨t₀, ht₀, hmin⟩ := hs.exists_isMinOn hsn (DensityContinuity.continuousOn_mass hc hm hH hb)
  refine ⟨fun x => (∫ y, f t₀ y)⁻¹ * H x, hH.const_mul _, ?_⟩
  intro t ht
  have hz := hZ t ht
  have hz₀ := hZ t₀ ht₀
  have hinv : (∫ y, f t y)⁻¹ ≤ (∫ y, f t₀ y)⁻¹ := inv_anti₀ hz₀ (hmin ht)
  filter_upwards [hb t ht] with x hx
  rw [normalized, abs_mul, abs_of_pos (inv_pos.mpr hz)]
  calc
    (∫ y, f t y)⁻¹ * |f t x| * (1 + ‖x‖ ^ 2) ≤
        (∫ y, f t₀ y)⁻¹ * (|f t x| * (1 + ‖x‖ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hinv
        (show 0 ≤ |f t x| * (1 + ‖x‖ ^ 2) by positivity)
      nlinarith only [this]
    _ ≤ (∫ y, f t₀ y)⁻¹ * H x := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hz₀.le)

theorem continuousOn_normalized_covariance (hs : IsCompact s)
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    (hpos : ∀ t ∈ s, ∀ x, 0 ≤ f t x) (hZ : ∀ t ∈ s, 0 < ∫ x, f t x) :
    ContinuousOn (fun t => densityCovariance (normalized (f t))
      (∫ x, normalized (f t) x • x)) s := by
  by_cases hsn : s.Nonempty
  · obtain ⟨B, hB, hBb⟩ := exists_normalized_envelope hs hsn hc hm hH hb hZ
    apply DensityContinuity.continuousOn_covariance (continuousOn_normalized hc hm hH hb hZ)
      (fun t ht => (hm t ht).const_mul _) hB hBb
    · intro t ht x
      exact mul_nonneg (inv_nonneg.mpr (hZ t ht).le) (hpos t ht x)
    · intro t ht
      simp only [normalized, integral_const_mul, inv_mul_cancel₀ (hZ t ht).ne']
  · intro t ht
    exact (hsn ⟨t, ht⟩).elim

theorem uniform_normalized_covariance_bounds [Nonempty (Fin m)] (hs : IsCompact s)
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    (hpos : ∀ t ∈ s, ∀ x, 0 ≤ f t x) (hZ : ∀ t ∈ s, 0 < ∫ x, f t x) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ t ∈ s, ∀ v : EuclideanSpace ℝ (Fin m),
      c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (densityCovariance (normalized (f t))
        (∫ x, normalized (f t) x • x) *ᵥ v.ofLp) ∧
      v.ofLp ⬝ᵥ (densityCovariance (normalized (f t))
        (∫ x, normalized (f t) x • x) *ᵥ v.ofLp) ≤ C * ‖v‖ ^ 2 := by
  by_cases hsn : s.Nonempty
  · obtain ⟨B, hB, hBb⟩ := exists_normalized_envelope hs hsn hc hm hH hb hZ
    apply DensityContinuity.uniform_covariance_bounds hs (continuousOn_normalized hc hm hH hb hZ)
      (fun t ht => (hm t ht).const_mul _) hB hBb
    · intro t ht x
      exact mul_nonneg (inv_nonneg.mpr (hZ t ht).le) (hpos t ht x)
    · intro t ht
      simp only [normalized, integral_const_mul, inv_mul_cancel₀ (hZ t ht).ne']
  · refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
    intro t ht
    exact (hsn ⟨t, ht⟩).elim

theorem continuousOn_normalized_mean (hs : IsCompact s)
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    (hZ : ∀ t ∈ s, 0 < ∫ x, f t x) :
    ContinuousOn (fun t => ∫ x, normalized (f t) x • x) s := by
  by_cases hsn : s.Nonempty
  · obtain ⟨B, hB, hBb⟩ := exists_normalized_envelope hs hsn hc hm hH hb hZ
    exact DensityContinuity.continuousOn_mean (continuousOn_normalized hc hm hH hb hZ)
      (fun t ht => (hm t ht).const_mul _) hB hBb
  · intro t ht
    exact (hsn ⟨t, ht⟩).elim

noncomputable def interpolatedDensity (U V : EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-((1 - θ) * U x + θ * V x))

/-- The two endpoint densities dominate the entire exponential interpolation. -/
theorem interpolatedDensity_le_sum (U V : EuclideanSpace ℝ (Fin m) → ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin m)) :
    interpolatedDensity U V θ x ≤ Real.exp (-U x) + Real.exp (-V x) := by
  by_cases huv : U x ≤ V x
  · have hlow : U x ≤ (1 - θ) * U x + θ * V x := by
      nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr huv)]
    exact (Real.exp_le_exp.mpr (neg_le_neg hlow)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hlow : V x ≤ (1 - θ) * U x + θ * V x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr (le_of_not_ge huv))]
    exact (Real.exp_le_exp.mpr (neg_le_neg hlow)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem interpolated_mass_continuous_and_pos
    {U V : EuclideanSpace ℝ (Fin m) → ℝ} (hUc : Continuous U) (hVc : Continuous V)
    (hU : Integrable (fun x => Real.exp (-U x)) volume)
    (hV : Integrable (fun x => Real.exp (-V x)) volume) :
    ContinuousOn (fun θ => ∫ x, interpolatedDensity U V θ x) (Icc 0 1) ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, 0 < ∫ x, interpolatedDensity U V θ x := by
  have hm (θ : ℝ) : AEStronglyMeasurable (interpolatedDensity U V θ) volume := by
    have hcont : Continuous (interpolatedDensity U V θ) := by
      unfold interpolatedDensity
      fun_prop
    exact hcont.aestronglyMeasurable
  have hb (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ x, ‖interpolatedDensity U V θ x‖ ≤ Real.exp (-U x) + Real.exp (-V x) := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < interpolatedDensity U V θ x from Real.exp_pos _)]
    exact interpolatedDensity_le_sum U V hθ x
  constructor
  · apply continuousOn_of_dominated (fun θ _ => hm θ) hb (hU.add hV)
    filter_upwards [] with x
    unfold interpolatedDensity
    fun_prop
  · intro θ hθ
    exact integral_exp_pos ((hU.add hV).mono' (hm θ) (hb θ hθ))

/-- The covariance part of the normalization homotopy only needs finite endpoint moments. -/
theorem interpolated_covariance_continuous_and_bounded [Nonempty (Fin m)]
    {U V : EuclideanSpace ℝ (Fin m) → ℝ} (hUc : Continuous U) (hVc : Continuous V)
    (hU : Integrable (fun x => Real.exp (-U x)) volume)
    (hV : Integrable (fun x => Real.exp (-V x)) volume)
    (hU2 : Integrable (fun x => Real.exp (-U x) * ‖x‖ ^ 2) volume)
    (hV2 : Integrable (fun x => Real.exp (-V x) * ‖x‖ ^ 2) volume) :
    let Cθ := fun θ => densityCovariance (normalized (interpolatedDensity U V θ))
      (∫ x, normalized (interpolatedDensity U V θ) x • x)
    ContinuousOn Cθ (Icc 0 1) ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin m),
        c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Cθ θ *ᵥ v.ofLp) ∧
        v.ofLp ⬝ᵥ (Cθ θ *ᵥ v.ofLp) ≤ C * ‖v‖ ^ 2 := by
  let B := fun x => (Real.exp (-U x) + Real.exp (-V x)) * (1 + ‖x‖ ^ 2)
  have hB : Integrable B volume := by
    have heq : B = fun x => (Real.exp (-U x) + Real.exp (-V x)) +
        (Real.exp (-U x) * ‖x‖ ^ 2 + Real.exp (-V x) * ‖x‖ ^ 2) := by
      ext x
      dsimp [B]
      ring
    rw [heq]
    exact (hU.add hV).add (hU2.add hV2)
  have hc (x) : ContinuousOn (fun θ => interpolatedDensity U V θ x) (Icc (0 : ℝ) 1) := by
    unfold interpolatedDensity
    fun_prop
  have hm (θ : ℝ) (_ : θ ∈ Icc (0 : ℝ) 1) :
      AEStronglyMeasurable (interpolatedDensity U V θ) volume := by
    have hcont : Continuous (interpolatedDensity U V θ) := by
      unfold interpolatedDensity
      fun_prop
    exact hcont.aestronglyMeasurable
  have hb (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ x, |interpolatedDensity U V θ x| * (1 + ‖x‖ ^ 2) ≤ B x := by
    filter_upwards [] with x
    rw [abs_of_pos (show 0 < interpolatedDensity U V θ x from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (interpolatedDensity_le_sum U V hθ x) (by positivity)
  have hp (θ : ℝ) (_ : θ ∈ Icc (0 : ℝ) 1) (x) : 0 ≤ interpolatedDensity U V θ x :=
    (Real.exp_pos _).le
  have hZ (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < ∫ x, interpolatedDensity U V θ x :=
    integral_exp_pos (DensityContinuity.integrable_density_and_second_moment hm hB hb hθ).1
  exact ⟨continuousOn_normalized_covariance isCompact_Icc hc hm hB hb hp hZ,
    uniform_normalized_covariance_bounds isCompact_Icc hc hm hB hb hp hZ⟩

/-- The Gaussian endpoint has finite mass and second moment in every dimension. -/
theorem gaussian_endpoint_moments (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-(‖x‖ ^ 2 / 2))) volume ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-(‖x‖ ^ 2 / 2)) * ‖x‖ ^ 2)
      volume := by
  have hH := Submission.Obl.Entropy__smooth_approximation.integrable_exp_tail_second
    (m := m) (a := 1) (by norm_num) (1 / 2)
  apply DensityContinuity.integrable_density_and_second_moment
    (T := Unit) (s := univ) (f := fun _ x => Real.exp (-(‖x‖ ^ 2 / 2)))
    (fun _ _ => by fun_prop) hH (t := ()) (ht := mem_univ _)
  intro t ht
  filter_upwards [] with x
  rw [abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Equation (2.11) for the Gaussian-to-target interpolation. -/
theorem gaussian_interpolation_covariance_continuous_and_bounded [Nonempty (Fin m)]
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hVc : Continuous V)
    (hV : Integrable (fun x => Real.exp (-V x)) volume)
    (hV2 : Integrable (fun x => Real.exp (-V x) * ‖x‖ ^ 2) volume) :
    let Cθ := fun θ => densityCovariance
      (normalized (interpolatedDensity (fun x => ‖x‖ ^ 2 / 2) V θ))
      (∫ x, normalized (interpolatedDensity (fun x => ‖x‖ ^ 2 / 2) V θ) x • x)
    ContinuousOn Cθ (Icc 0 1) ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin m),
        c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Cθ θ *ᵥ v.ofLp) ∧
        v.ofLp ⬝ᵥ (Cθ θ *ᵥ v.ofLp) ≤ C * ‖v‖ ^ 2 :=
  interpolated_covariance_continuous_and_bounded (by fun_prop) hVc
    (gaussian_endpoint_moments m).1 hV (gaussian_endpoint_moments m).2 hV2

end Submission.Obl.Root.ExponentialInterpolation
