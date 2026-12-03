import Submission.Obl.iharm_fit_compactness.Basic

namespace Submission.Obl.iharm_fit_compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Fits.scale_compare_nat {C : ℝ} {v : E × ℝ → ℝ} (hv : Fits C v) (hC : 0 ≤ C)
    {x : E} {t r : ℝ} {p : E} {a : ℝ} (hr : 0 < r) (hp : Fit C v x t r p a)
    (n : ℕ) {q : E} {b : ℝ} (hq : Fit C v x t (r * 2 ^ n) q b) :
    ‖p - q‖ + |a - b| ≤ ((n : ℝ) + 1) * comparisonConstant C := by
  induction n generalizing q b with
  | zero =>
    simpa using hp.compare hr hC le_rfl (by linarith) (by simpa using hq)
  | succ n ih =>
    have hrn : 0 < r * (2 : ℝ) ^ n := by positivity
    obtain ⟨q', b', hq'⟩ := hv x t (r * 2 ^ n) hrn
    have hi := ih hq'
    have hc := hq'.compare hrn hC (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; ring_nf; rfl) hq
    have hn := norm_sub_le_norm_sub_add_norm_sub p q' q
    have ha := abs_sub_le a b' b
    push_cast
    nlinarith

lemma Fits.scale_compare_le {C : ℝ} {v : E × ℝ → ℝ} (hv : Fits C v) (hC : 0 ≤ C)
    {x : E} {t r R : ℝ} {p q : E} {a b : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hp : Fit C v x t r p a) (hq : Fit C v x t R q b) :
    ‖p - q‖ + |a - b| ≤ (2 + (Real.log R - Real.log r) / Real.log 2) * comparisonConstant C := by
  have hR : 0 < R := hr.trans_le hrR
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hr).mpr hrR) (by norm_num : (1 : ℝ) < 2)
  have hrn : 0 < r * (2 : ℝ) ^ n := by positivity
  have hnR : r * (2 : ℝ) ^ n ≤ R := by
    have := (le_div_iff₀ hr).mp hn
    nlinarith
  have hRn : R ≤ 2 * (r * (2 : ℝ) ^ n) := by
    have := (div_lt_iff₀ hr).mp hn'
    rw [pow_succ] at this
    nlinarith
  obtain ⟨q', b', hq'⟩ := hv x t (r * 2 ^ n) hrn
  have hi := hv.scale_compare_nat hC hr hp n hq'
  have hc := hq'.compare hrn hC hnR hRn hq
  have hnlog : (n : ℝ) * Real.log 2 ≤ Real.log R - Real.log r := by
    have := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ n) hn
    rwa [Real.log_pow, Real.log_div hR.ne' hr.ne'] at this
  have hnle : (n : ℝ) ≤ (Real.log R - Real.log r) / Real.log 2 :=
    (le_div_iff₀ hlog).mpr hnlog
  have hn := norm_sub_le_norm_sub_add_norm_sub p q' q
  have ha := abs_sub_le a b' b
  have hB := (comparisonConstant_pos hC).le
  nlinarith [mul_le_mul_of_nonneg_right hnle hB]

lemma Fits.scale_compare {C : ℝ} {v : E × ℝ → ℝ} (hv : Fits C v) (hC : 0 ≤ C)
    {x : E} {t r R : ℝ} {p q : E} {a b : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hp : Fit C v x t r p a) (hq : Fit C v x t R q b) :
    ‖p - q‖ + |a - b| ≤
      (2 + |Real.log R - Real.log r| / Real.log 2) * comparisonConstant C := by
  rcases le_total r R with h | h
  · have hl : 0 ≤ Real.log R - Real.log r := sub_nonneg.mpr (Real.log_le_log hr h)
    simpa [abs_of_nonneg hl] using hv.scale_compare_le hC hr h hp hq
  · have hl : Real.log R - Real.log r ≤ 0 := sub_nonpos.mpr (Real.log_le_log hR h)
    have hh := hv.scale_compare_le hC hR h hq hp
    rw [norm_sub_rev q p, abs_sub_comm b a] at hh
    rw [abs_of_nonpos hl]
    convert hh using 1; ring

/-- The logarithmic bound at a center with a prescribed radius-one zero fit. -/
lemma Fits.center_parameter_bound {C : ℝ} {v : E × ℝ → ℝ} (hv : Fits C v) (hC : 0 ≤ C)
    {x : E} {t : ℝ} (hc : Fit C v x t 1 0 0)
    {r : ℝ} {p : E} {a : ℝ} (hr : 0 < r) (hp : Fit C v x t r p a) :
    ‖p‖ + |a| ≤ (2 + |Real.log r| / Real.log 2) * comparisonConstant C := by
  simpa using hv.scale_compare hC (by norm_num) hr hc hp

end Submission.Obl.iharm_fit_compactness
