import Mathlib

/-!
# Jensen selection from a Lipschitz bound on contact covectors

Maximizers of `x ↦ f x - η/2 ‖x - x₀‖² - ⟪a, x - x₀⟫` over the closed ball (small tilts `a`)
are upper contact points of `f`. Given that the covectors of such upper paraboloids depend
Lipschitz-continuously on the contact point, the tilt is a Lipschitz function of the contact
point, so the tilts of contact points in a null set form a null set (Hausdorff measure), and
a good tilt yields a contact point outside any prescribed null set.
(Same measure-theoretic argument as `Submission.Seed.OAI360.jensen_C11_select`.)
-/

namespace Submission.Obl.iharm_semiconvex_jensen

open MeasureTheory Metric Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The upper paraboloid at a maximizer of the tilted function
`x ↦ f x - η/2 ‖x - x₀‖² - ⟪a, x - x₀⟫`. -/
theorem upper_of_tilt_max {f : E → ℝ} {x₀ z a : E} {η : ℝ} {s : Set E}
    (hzmax : ∀ x ∈ s, f x - η / 2 * ‖x - x₀‖ ^ 2 - inner ℝ a (x - x₀) ≤
      f z - η / 2 * ‖z - x₀‖ ^ 2 - inner ℝ a (z - x₀)) :
    ∀ x ∈ s, f x ≤ f z + inner ℝ (η • (z - x₀) + a) (x - z) + η / 2 * ‖x - z‖ ^ 2 := by
  intro x hx
  have hm := hzmax x hx
  have hnorm : ‖x - x₀‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * inner ℝ (z - x₀) (x - z) + ‖z - x₀‖ ^ 2 := by
    rw [show x - x₀ = (x - z) + (z - x₀) by abel, norm_add_sq_real, real_inner_comm]
  have hinner : inner ℝ a (x - x₀) = inner ℝ a (x - z) + inner ℝ a (z - x₀) := by
    rw [show x - x₀ = (x - z) + (z - x₀) by abel, inner_add_right]
  rw [hnorm, hinner] at hm
  rw [inner_add_left, real_inner_smul_left]
  linarith

/-- A maximizer of the tilted function over the closed ball, with a small tilt, lies in the
ball of radius `r / 4`. -/
theorem tilt_max_near {f : E → ℝ} {x₀ z a : E} {r η : ℝ} (hη : 0 < η)
    (hmax : ∀ x ∈ closedBall x₀ r, f x ≤ f x₀) (hr : 0 < r)
    (ha : ‖a‖ < η * r / 8) (hz : z ∈ closedBall x₀ r)
    (hzmax : ∀ x ∈ closedBall x₀ r, f x - η / 2 * ‖x - x₀‖ ^ 2 - inner ℝ a (x - x₀) ≤
      f z - η / 2 * ‖z - x₀‖ ^ 2 - inner ℝ a (z - x₀)) :
    ‖z - x₀‖ < r / 4 := by
  have h0 := hzmax x₀ (mem_closedBall_self hr.le)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, inner_zero_right, sub_zero] at h0
  have hfz := hmax z hz
  have hcs : inner ℝ a (z - x₀) ≥ -(‖a‖ * ‖z - x₀‖) := by
    have := abs_real_inner_le_norm a (z - x₀)
    have := neg_abs_le (inner ℝ a (z - x₀))
    linarith
  have key : η / 2 * ‖z - x₀‖ ^ 2 ≤ ‖a‖ * ‖z - x₀‖ := by linarith
  by_contra hcon
  have hpos : 0 < ‖z - x₀‖ := by linarith
  have : η / 2 * ‖z - x₀‖ ≤ ‖a‖ := by
    rw [pow_two, ← mul_assoc] at key
    exact le_of_mul_le_mul_right key hpos
  nlinarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Jensen selection, assuming that the covectors of upper paraboloids touching `f` at points
near the center depend Lipschitz-continuously on the contact point. -/
theorem jensen_of_contact_lipschitz
    {f : E → ℝ} {x₀ : E} {r η : ℝ} (L : ℝ≥0) (hr : 0 < r) (hη : 0 < η)
    (hf : ContinuousOn f (closedBall x₀ r))
    (hmax : ∀ x ∈ closedBall x₀ r, f x ≤ f x₀)
    (hlip : ∀ y z p q : E, ‖y - x₀‖ < r / 4 → ‖z - x₀‖ < r / 4 →
      (∀ x ∈ ball x₀ r, f x ≤ f y + inner ℝ p (x - y) + η / 2 * ‖x - y‖ ^ 2) →
      (∀ x ∈ ball x₀ r, f x ≤ f z + inner ℝ q (x - z) + η / 2 * ‖x - z‖ ^ 2) →
      ‖p - q‖ ≤ L * ‖y - z‖)
    (μ : Measure E) [μ.IsAddHaarMeasure] {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ z ∈ ball x₀ r, P z ∧ ∃ p : E, ‖p‖ ≤ 2 * η * r ∧
      ∀ x ∈ closedBall x₀ r, f x ≤ f z + inner ℝ p (x - z) + η / 2 * ‖x - z‖ ^ 2 := by
  classical
  -- `Contact z a`: `z` maximizes the function tilted by `a` over the closed ball
  let Contact : E → E → Prop := fun z a => ‖a‖ < η * r / 8 ∧ z ∈ closedBall x₀ r ∧
    ∀ x ∈ closedBall x₀ r, f x - η / 2 * ‖x - x₀‖ ^ 2 - inner ℝ a (x - x₀) ≤
      f z - η / 2 * ‖z - x₀‖ ^ 2 - inner ℝ a (z - x₀)
  let C : Set E := {z | ∃ a, Contact z a}
  let tilt : E → E := fun z => if h : ∃ a, Contact z a then h.choose else 0
  have htilt : ∀ z ∈ C, Contact z (tilt z) := by
    intro z hz
    have hz' : ∃ a, Contact z a := hz
    simp only [tilt, hz', ↓reduceDIte]
    exact hz'.choose_spec
  -- the tilt of a contact point is a Lipschitz function of the point
  have hcmp : ∀ y z a b, Contact y a → Contact z b → ‖a - b‖ ≤ (L + η) * ‖y - z‖ := by
    rintro y z a b ⟨ha, hy, hya⟩ ⟨hb, hz, hzb⟩
    have hpq := hlip y z _ _ (tilt_max_near hη hmax hr ha hy hya)
      (tilt_max_near hη hmax hr hb hz hzb)
      (fun x hx => upper_of_tilt_max hya x (ball_subset_closedBall hx))
      (fun x hx => upper_of_tilt_max hzb x (ball_subset_closedBall hx))
    have heq : a - b = (η • (y - x₀) + a - (η • (z - x₀) + b)) - η • (y - z) := by
      simp only [smul_sub]; abel
    rw [heq]
    calc ‖(η • (y - x₀) + a - (η • (z - x₀) + b)) - η • (y - z)‖
        ≤ ‖η • (y - x₀) + a - (η • (z - x₀) + b)‖ + ‖η • (y - z)‖ := norm_sub_le _ _
      _ ≤ L * ‖y - z‖ + η * ‖y - z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη.le]; linarith
      _ = (L + η) * ‖y - z‖ := by ring
  have htilt_lip : LipschitzOnWith (L + ⟨η, hη.le⟩) tilt C := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [dist_eq_norm, dist_eq_norm]
    exact hcmp y z _ _ (htilt y hy) (htilt z hz)
  -- the tilts of bad contact points form a null set
  let nu : Measure E := Measure.hausdorffMeasure (Module.finrank ℝ E)
  let N : Set E := C ∩ {x | ¬P x}
  have hN : μ N = 0 := measure_mono_null inter_subset_right (ae_iff.mp hP)
  have hNnu : nu N = 0 := (Measure.absolutelyContinuous_isAddHaarMeasure nu μ) hN
  have hnullnu : nu (tilt '' N) = 0 := by
    have hh := (htilt_lip.mono (show N ⊆ C from inter_subset_left)).hausdorffMeasure_image_le
      (by positivity : (0:ℝ) ≤ Module.finrank ℝ E)
    simpa only [nu, hNnu, mul_zero, nonpos_iff_eq_zero] using hh
  have hnull : μ (tilt '' N) = 0 :=
    (Measure.absolutelyContinuous_isAddHaarMeasure μ nu) hnullnu
  have hdense : Dense {a | a ∉ tilt '' N} := μ.dense_of_ae
    (ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull))
  obtain ⟨a, ha, han⟩ := hdense.inter_open_nonempty (ball 0 (η * r / 8))
    isOpen_ball (nonempty_ball.mpr (by positivity))
  have hanorm : ‖a‖ < η * r / 8 := by simpa only [mem_ball, dist_zero_right] using ha
  -- a good tilt, and a maximizer of the function tilted by it
  have hFc : ContinuousOn (fun x => f x - η / 2 * ‖x - x₀‖ ^ 2 - inner ℝ a (x - x₀))
      (closedBall x₀ r) :=
    (hf.sub (by fun_prop)).sub (by fun_prop)
  obtain ⟨z, hz, hzmax⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) hFc
  have hcont : Contact z a := ⟨hanorm, hz, fun x hx => hzmax hx⟩
  have hzC : z ∈ C := ⟨a, hcont⟩
  have htz : tilt z = a := by
    have h := hcmp z z _ _ (htilt z hzC) hcont
    rw [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hz4 := tilt_max_near hη hmax hr hanorm hz (fun x hx => hzmax hx)
  have hzP : P z := by
    by_contra hn
    exact han ⟨z, ⟨hzC, hn⟩, htz⟩
  refine ⟨z, ?_, hzP, η • (z - x₀) + a, ?_, upper_of_tilt_max (fun x hx => hzmax hx)⟩
  · rw [mem_ball, dist_eq_norm]; linarith
  · calc ‖η • (z - x₀) + a‖ ≤ ‖η • (z - x₀)‖ + ‖a‖ := norm_add_le _ _
      _ = η * ‖z - x₀‖ + ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hη.le]
      _ ≤ 2 * η * r := by nlinarith

end Submission.Obl.iharm_semiconvex_jensen
