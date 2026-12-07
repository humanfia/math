import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IntegratingFactors
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TraceEstimates

/-!
# Metric comparison with an arbitrarily small power loss

Qualitative roundness controls the logarithmic derivative of the normalized metric.
Integrating it gives comparison with any fixed small power of the remaining time.
Unlike a uniform positive lower bound, this needs no spatial derivative estimate.
-/

open Set

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

/-- Integrating a relative derivative bound of order `p / (T - t)`. -/
lemma power_comparison_of_relative_derivative
    {q q' : ℝ → ℝ} {a T p : ℝ} (haT : a < T)
    (hd : ∀ t ∈ Ico a T, HasDerivWithinAt q (q' t) (Ico a T) t)
    (hb : ∀ t ∈ Ico a T, |q' t| ≤ p / (T - t) * q t) :
    ∀ t ∈ Ico a T,
      (T - t) ^ p * q t ≤ (T - a) ^ p * q a ∧
      (T - a) ^ (-p) * q a ≤ (T - t) ^ (-p) * q t := by
  have hdβ (β : ℝ) (t : ℝ) (ht : t ∈ Ico a T) :
      HasDerivWithinAt (fun s => (T - s) ^ β * q s)
        ((T - t) ^ β * (q' t - β / (T - t) * q t)) (Ico a T) t := by
    have hp := (((hasDerivAt_id t).const_sub T).rpow_const
      (p := β) (Or.inl (sub_pos.mpr ht.2).ne')).hasDerivWithinAt (s := Ico a T)
    convert hp.mul (hd t ht) using 1
    · rfl
    · dsimp
      rw [Real.rpow_sub_one (sub_pos.mpr ht.2).ne']
      ring
  have hupper : AntitoneOn (fun s => (T - s) ^ p * q s) (Ico a T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico a T)
      (fun t ht => (hdβ p t ht).continuousWithinAt)
      (fun t ht => (hdβ p t (interior_subset ht)).mono interior_subset)
    intro t ht
    apply mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg (sub_pos.mpr (interior_subset ht).2).le p)
    linarith [le_abs_self (q' t), hb t (interior_subset ht)]
  have hlower : MonotoneOn (fun s => (T - s) ^ (-p) * q s) (Ico a T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico a T)
      (fun t ht => (hdβ (-p) t ht).continuousWithinAt)
      (fun t ht => (hdβ (-p) t (interior_subset ht)).mono interior_subset)
    intro t ht
    apply mul_nonneg (Real.rpow_nonneg (sub_pos.mpr (interior_subset ht).2).le (-p))
    rw [neg_div]
    linarith [neg_le_abs (q' t), hb t (interior_subset ht)]
  intro t ht
  exact ⟨hupper ⟨le_rfl, haT⟩ ht ht.1, hlower ⟨le_rfl, haT⟩ ht ht.1⟩

/-- Explicit upper and lower comparisons from the preceding weighted inequalities. -/
lemma power_ratio_comparison_of_relative_derivative
    {q q' : ℝ → ℝ} {a T p : ℝ} (haT : a < T)
    (hd : ∀ t ∈ Ico a T, HasDerivWithinAt q (q' t) (Ico a T) t)
    (hb : ∀ t ∈ Ico a T, |q' t| ≤ p / (T - t) * q t)
    {t : ℝ} (ht : t ∈ Ico a T) :
    (T - t) ^ p * (T - a) ^ (-p) * q a ≤ q t ∧
      q t ≤ (T - t) ^ (-p) * (T - a) ^ p * q a := by
  obtain ⟨hu, hl⟩ := power_comparison_of_relative_derivative haT hd hb t ht
  have hr : 0 < T - t := sub_pos.mpr ht.2
  have hid : (T - t) ^ p * (T - t) ^ (-p) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  constructor
  · have h := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hr.le p)
    simpa only [← mul_assoc, hid, one_mul] using h
  · have h := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hr.le (-p))
    have hid' : (T - t) ^ (-p) * (T - t) ^ p = 1 := by rw [mul_comm]; exact hid
    simpa only [← mul_assoc, hid', one_mul] using h

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Uniform qualitative sectional roundness yields a comparison with any prescribed
positive power, on a common time tail and for all points and tangent vectors. -/
lemma normalized_metric_power_comparison
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3)
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T,
      ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
            ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v)) :
    ∀ p : ℝ, 0 < p → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x (v : TangentSpace I x),
      (T - t) ^ p * (T - a) ^ (-p) * ((4 * (T - a))⁻¹ * (g a).inner x v v) ≤
          (4 * (T - t))⁻¹ * (g t).inner x v v ∧
      (4 * (T - t))⁻¹ * (g t).inner x v v ≤
        (T - t) ^ (-p) * (T - a) ^ p * ((4 * (T - a))⁻¹ * (g a).inner x v v) := by
  intro p hp
  obtain ⟨a, ha, hround⟩ := ricci_roundness_of_sectional_roundness T g R hdim hsec p hp
  refine ⟨a, ha, ?_⟩
  intro t ht x v
  apply power_ratio_comparison_of_relative_derivative ha.2 (q' := fun s =>
    ((g s).inner x v v - 2 * (T - s) *
      LinearMap.trace ℝ E (((R s x).flip v).flip v)) / (4 * (T - s) ^ 2))
    (t := t) (q := fun s => (4 * (T - s))⁻¹ * (g s).inner x v v) ?_ ?_ ht
  · intro s hs
    exact (hasDerivWithinAt_normalized_pairing
      (hflow s ⟨ha.1.trans hs.1, hs.2⟩ x v) hs.2).mono
      (Ico_subset_Ico_left ha.1)
  · intro s hs
    exact abs_normalized_derivative_le hs.2 (hround s hs x v)

end Flow

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
