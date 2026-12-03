import Submission.Lib.EntropyTools.DensityMoments
import Submission.Obl.Root.CompactCoercivity

open MeasureTheory Set
open scoped Matrix

namespace Submission.Obl.Root.DensityContinuity

open Submission.Lib.EntropyTools

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
variable {m : ℕ} {s : Set T}
variable {f : T → EuclideanSpace ℝ (Fin m) → ℝ}
variable {H : EuclideanSpace ℝ (Fin m) → ℝ}

/-- A common quadratic envelope makes all moments of at most quadratic growth continuous. -/
theorem continuousOn_moment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : AEStronglyMeasurable g volume)
    (hgb : ∀ x, ‖g x‖ ≤ 1 + ‖x‖ ^ 2) :
    ContinuousOn (fun t => ∫ x, f t x • g x) s := by
  apply continuousOn_of_dominated (bound := H)
  · exact fun t ht => (hm t ht).smul hg
  · intro t ht
    filter_upwards [hb t ht] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg _)).trans hx
  · exact hH
  · exact Filter.Eventually.of_forall fun x => (hc x).smul continuousOn_const

/-- The same envelope gives the integrability needed by covariance identities. -/
theorem integrable_density_and_second_moment
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    {t : T} (ht : t ∈ s) :
    Integrable (f t) volume ∧ Integrable (fun x => f t x * ‖x‖ ^ 2) volume := by
  constructor
  · apply hH.mono' (hm t ht)
    filter_upwards [hb t ht] with x hx
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (f t x), sq_nonneg ‖x‖]
  · apply hH.mono' ((hm t ht).mul (continuous_norm.pow 2).aestronglyMeasurable)
    filter_upwards [hb t ht] with x hx
    change ‖f t x * ‖x‖ ^ 2‖ ≤ H x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
    nlinarith [abs_nonneg (f t x)]

theorem continuousOn_mean
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x) :
    ContinuousOn (fun t => ∫ x, f t x • x) s := by
  apply continuousOn_moment hc hm hH hb continuous_id.aestronglyMeasurable
  intro x
  change ‖x‖ ≤ 1 + ‖x‖ ^ 2
  nlinarith [sq_nonneg (‖x‖ - 1)]

theorem continuousOn_mass
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x) :
    ContinuousOn (fun t => ∫ x, f t x) s := by
  simpa only [smul_eq_mul, mul_one] using
    continuousOn_moment hc hm hH hb (g := fun _ => (1 : ℝ)) aestronglyMeasurable_const
      (fun x => by simp only [norm_one]; nlinarith [sq_nonneg ‖x‖])

theorem continuousOn_second_moment
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x) (i j : Fin m) :
    ContinuousOn (fun t => ∫ x, f t x * x i * x j) s := by
  have hg : Continuous (fun x : EuclideanSpace ℝ (Fin m) => x i * x j) := by fun_prop
  have hgb (x : EuclideanSpace ℝ (Fin m)) : ‖x i * x j‖ ≤ 1 + ‖x‖ ^ 2 := by
    rw [norm_mul]
    have hi := PiLp.norm_apply_le x i
    have hj := PiLp.norm_apply_le x j
    calc
      ‖x i‖ * ‖x j‖ ≤ ‖x‖ * ‖x‖ := mul_le_mul hi hj (norm_nonneg _) (norm_nonneg _)
      _ ≤ 1 + ‖x‖ ^ 2 := by nlinarith
  simpa only [smul_eq_mul, mul_assoc] using
    continuousOn_moment hc hm hH hb hg.aestronglyMeasurable hgb

/-- A dominated probability-density path has a continuous covariance matrix. -/
theorem continuousOn_covariance
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    (hpos : ∀ t ∈ s, ∀ x, 0 ≤ f t x) (hprob : ∀ t ∈ s, ∫ x, f t x = 1) :
    ContinuousOn (fun t => densityCovariance (f t) (∫ x, f t x • x)) s := by
  have hmean (i : Fin m) : ContinuousOn (fun t => (∫ x, f t x • x) i) s :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (continuousOn_mean hc hm hH hb)
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply ((continuousOn_second_moment hc hm hH hb i j).sub ((hmean i).mul (hmean j))).congr
  intro t ht
  obtain ⟨hf, hf2⟩ := integrable_density_and_second_moment hm hH hb ht
  exact Submission.Lib.EntropyTools.densityCovariance_eq_raw_moments
    (hpos t ht) hf (hprob t ht) hf2 _ rfl i j

/-- Compact dominated density paths have common positive covariance bounds. -/
theorem uniform_covariance_bounds [Nonempty (Fin m)] (hs : IsCompact s)
    (hc : ∀ x, ContinuousOn (fun t => f t x) s)
    (hm : ∀ t ∈ s, AEStronglyMeasurable (f t) volume)
    (hH : Integrable H volume)
    (hb : ∀ t ∈ s, ∀ᵐ x, |f t x| * (1 + ‖x‖ ^ 2) ≤ H x)
    (hpos : ∀ t ∈ s, ∀ x, 0 ≤ f t x) (hprob : ∀ t ∈ s, ∫ x, f t x = 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ t ∈ s, ∀ v : EuclideanSpace ℝ (Fin m),
      c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (densityCovariance (f t) (∫ x, f t x • x) *ᵥ v.ofLp) ∧
      v.ofLp ⬝ᵥ (densityCovariance (f t) (∫ x, f t x • x) *ᵥ v.ofLp) ≤ C * ‖v‖ ^ 2 := by
  apply CompactCoercivity.uniform_matrix_quadratic_bounds hs
    (continuousOn_covariance hc hm hH hb hpos hprob)
  intro t ht
  obtain ⟨hf, hf2⟩ := integrable_density_and_second_moment hm hH hb ht
  exact Submission.Lib.EntropyTools.densityCovariance_posDef
    (hpos t ht) hf (hprob t ht) hf2 _

end Submission.Obl.Root.DensityContinuity
