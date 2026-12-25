import Submission.Obl.iharm_jensen_extremizing_sequence.Configurations

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def barycentricValues (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : Set ℝ :=
  {s | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧
    (∑ i, θ i) = 1 ∧ mean θ y = z.1 ∧
    s = (∑ i, θ i * f (y i, z.2)) - (∑ i, θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}

lemma self_mem_barycentricValues (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) :
    f z ∈ barycentricValues r f z := by
  refine ⟨1, fun _ => 1, fun _ => z.1, ?_, ?_, ?_, ?_⟩
  · intro i; norm_num
  · simp
  · simp [mean]
  · simp

lemma barycentricValues_nonempty (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) :
    (barycentricValues r f z).Nonempty := ⟨f z, self_mem_barycentricValues r f z⟩

lemma barycentricValues_le {κ r : ℝ} {f : E × ℝ → ℝ}
    (hr : 0 < r) (hj : JensenBound κ f) (z : E × ℝ) :
    ∀ s ∈ barycentricValues r f z, s ≤ f z + κ ^ 2 * r / 2 := by
  rintro s ⟨n, θ, y, hθ, hsum, hmean, rfl⟩
  have hj' := hj z.2 n θ y hθ hsum
  have hrad := radius_sq (fun i => (hθ i).le) y
  have hpen := sq_nonneg (radius θ y - κ * r)
  simp only [defect, hmean] at hj'
  simp only [variance, hmean] at hrad
  nlinarith [div_mul_cancel₀ (∑ i, θ i * ‖y i - z.1‖ ^ 2) (ne_of_gt (show 0 < 2 * r by positivity))]

lemma barycentricValues_bddAbove {κ r : ℝ} {f : E × ℝ → ℝ}
    (hr : 0 < r) (hj : JensenBound κ f) (z : E × ℝ) :
    BddAbove (barycentricValues r f z) :=
  ⟨f z + κ ^ 2 * r / 2, barycentricValues_le hr hj z⟩

lemma barycentric_gap_bounds {κ r : ℝ} {f : E × ℝ → ℝ}
    (hr : 0 < r) (hj : JensenBound κ f) (z : E × ℝ) :
    0 ≤ sSup (barycentricValues r f z) - f z ∧
      sSup (barycentricValues r f z) - f z ≤ κ ^ 2 * r / 2 := by
  constructor
  · exact sub_nonneg.mpr (le_csSup (barycentricValues_bddAbove hr hj z)
      (self_mem_barycentricValues r f z))
  · have h := csSup_le (barycentricValues_nonempty r f z) (barycentricValues_le hr hj z)
    linarith

lemma configuration_le_barycentric_gap {κ r : ℝ} {f : E × ℝ → ℝ}
    (hr : 0 < r) (hj : JensenBound κ f) (t : ℝ)
    {n : ℕ} {θ : Fin n → ℝ} (y : Fin n → E)
    (hθ : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1) :
    defect f t θ y - variance θ y / (2 * r) ≤
      sSup (barycentricValues r f (mean θ y, t)) - f (mean θ y, t) := by
  have h := le_csSup (barycentricValues_bddAbove hr hj (mean θ y, t))
    (show (∑ i, θ i * f (y i, t)) - variance θ y / (2 * r) ∈
        barycentricValues r f (mean θ y, t) from
      ⟨n, θ, y, hθ, hsum, rfl, rfl⟩)
  dsimp only [defect]
  linarith

end Submission.Obl.iharm_jensen_extremizing_sequence
