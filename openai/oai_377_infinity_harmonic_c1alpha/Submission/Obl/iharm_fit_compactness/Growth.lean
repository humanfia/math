import Submission.Obl.iharm_fit_compactness.Scale

namespace Submission.Obl.iharm_fit_compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Fit.increment_bound {C : ℝ} {v : E × ℝ → ℝ} {x : E} {t r : ℝ} {p : E} {a : ℝ}
    (hp : Fit C v x t r p a) {h : E} {l : ℝ} (hl : |l| ≤ r) (hh : ‖h - l • p‖ ≤ r) :
    |v (x + h, t + l) - v (x, t)| ≤
      C * r + ‖p‖ * ‖h‖ + (|a| + ‖p‖ ^ 2 / 2) * |l| := by
  have he := hp h l hl hh
  calc
    |v (x + h, t + l) - v (x, t)| =
      |(v (x + h, t + l) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * l) +
        inner ℝ p h + (a - ‖p‖ ^ 2 / 2) * l| := by congr 1; ring
    _ ≤ |v (x + h, t + l) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * l| +
        |inner ℝ p h| + |(a - ‖p‖ ^ 2 / 2) * l| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C * r + ‖p‖ * ‖h‖ + (|a| + ‖p‖ ^ 2 / 2) * |l| := by
      have ht : |(a - ‖p‖ ^ 2 / 2) * l| ≤ (|a| + ‖p‖ ^ 2 / 2) * |l| := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg l)
        calc
          |a - ‖p‖ ^ 2 / 2| ≤ |a| + |‖p‖ ^ 2 / 2| := abs_sub _ _
          _ = |a| + ‖p‖ ^ 2 / 2 := by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ ^ 2 / 2)]
      exact add_le_add (add_le_add he (abs_real_inner_le_norm _ _)) ht

lemma Fits.center_parameter_bound' {C : ℝ} {v : E × ℝ → ℝ} (hv : Fits C v) (hC : 0 ≤ C)
    {x : E} {t : ℝ} (hc : Fit C v x t 1 0 0)
    {r : ℝ} {p : E} {a : ℝ} (hr : 0 < r) (hp : Fit C v x t r p a) :
    ‖p‖ + |a| ≤ (comparisonConstant C * (2 + 1 / Real.log 2)) * (1 + |Real.log r|) := by
  have hb := hv.center_parameter_bound hC hc hr hp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := (comparisonConstant_pos hC).le
  have h := abs_nonneg (Real.log r)
  have hdiv : 0 ≤ 1 / Real.log 2 := by positivity
  have he : (2 + |Real.log r| / Real.log 2) ≤ (2 + 1 / Real.log 2) * (1 + |Real.log r|) := by
    rw [div_eq_mul_inv, one_div]
    have hinv : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog.le
    nlinarith only [h, hinv]
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left he hB])

/-- A fixed dilation large enough to enclose a box despite logarithmic slopes. -/
lemma exists_enclosing_dilation {B : ℝ} (hB : 0 ≤ B) :
    ∃ A : ℝ, 2 ≤ A ∧ 1 + 2 * (B * (3 + Real.log A)) ≤ A := by
  let Q : ℝ := 16 * (B + 1)
  let A : ℝ := Q ^ 2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hl : Real.log A ≤ 2 * Q := by
    dsimp [A]
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hQ.le) (by norm_num)
  refine ⟨A, ?_, ?_⟩
  · dsimp [A, Q]
    nlinarith [sq_nonneg B]
  · have hmul := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * B)
    dsimp [A, Q] at *
    nlinarith [sq_nonneg B]

/-- Uniform logarithmic growth uses the fitted boxes alone. -/
theorem growth_from_fits (C : ℝ) (hC : 0 ≤ C) :
    ∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, Fits C v → Centered C v →
      ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2 := by
  let B : ℝ := comparisonConstant C * (2 + 1 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B]; exact mul_pos (comparisonConstant_pos hC) (by positivity)
  obtain ⟨A, hA, hAdom⟩ := exists_enclosing_dilation hB.le
  let D : ℝ := B * (3 + Real.log A)
  have hApos : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C * A + 3 * D + D ^ 2 + 1, by positivity, ?_⟩
  intro v hv hc K hK x t hx ht
  let L : ℝ := 1 + Real.log K
  have hKpos : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  let R : ℝ := A * K * L
  have hR : 0 < R := by dsimp [R]; positivity
  have hAK : 1 ≤ A * K := by
    calc
      1 ≤ (2 : ℝ) * 2 := by norm_num
      _ ≤ A * K := mul_le_mul hA hK (by norm_num) hApos.le
  have hAKL : A * K ≤ A * K * L := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ A * K) (sub_nonneg.mpr hL)]
  have hRone : 1 ≤ R := hAK.trans hAKL
  have hlogR : Real.log R ≤ Real.log A + 2 * Real.log K := by
    dsimp [R]
    rw [Real.log_mul (mul_pos hApos hKpos).ne' hLpos.ne', Real.log_mul hApos.ne' hKpos.ne']
    have := Real.log_le_sub_one_of_pos hLpos
    dsimp [L] at this
    linarith
  obtain ⟨p, a, hp⟩ := hv 0 1 R hR
  have hparam := hv.center_parameter_bound' hC hc.fit hR hp
  change ‖p‖ + |a| ≤ B * (1 + |Real.log R|) at hparam
  rw [abs_of_nonneg (Real.log_nonneg hRone)] at hparam
  have hparam' : ‖p‖ + |a| ≤ D * L := by
    apply hparam.trans
    have he : 1 + Real.log R ≤ (3 + Real.log A) * L := by
      dsimp [L]
      nlinarith only [hlogR, hlogA, hlogK, mul_nonneg hlogA hlogK]
    simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left he hB.le
  have hpbound : ‖p‖ ≤ D * L := by linarith [abs_nonneg a]
  have habound : |a| ≤ D * L := by linarith [norm_nonneg p]
  have htt : |t - 1| ≤ 2 * K := by
    calc
      |t - 1| ≤ |t| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 2 * K := by norm_num; linarith
  have htime : |t - 1| ≤ R := by
    apply htt.trans
    exact (mul_le_mul_of_nonneg_right hA hKpos.le).trans hAKL
  have hspace : ‖x - (t - 1) • p‖ ≤ R := by
    calc
      ‖x - (t - 1) • p‖ ≤ ‖x‖ + ‖(t - 1) • p‖ := norm_sub_le _ _
      _ = ‖x‖ + |t - 1| * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ K + (2 * K) * (D * L) := by gcongr
      _ ≤ K * L + (2 * K) * (D * L) := by
        nlinarith only [mul_nonneg hKpos.le (sub_nonneg.mpr hL)]
      _ = (1 + 2 * D) * (K * L) := by ring
      _ ≤ A * (K * L) := mul_le_mul_of_nonneg_right hAdom (by positivity)
      _ = A * K * L := by ring
  have hi := hp.increment_bound htime hspace
  have hval : |v (x, t)| ≤ C * R + ‖p‖ * ‖x‖ + (|a| + ‖p‖ ^ 2 / 2) * |t - 1| := by
    simpa [hc.1] using hi
  calc
    |v (x, t)| ≤ C * R + ‖p‖ * ‖x‖ + (|a| + ‖p‖ ^ 2 / 2) * |t - 1| := hval
    _ ≤ C * (A * K * L) + (D * L) * K + ((D * L) + (D * L) ^ 2 / 2) * (2 * K) := by
      dsimp [R]
      gcongr
    _ = K * ((C * A + 3 * D) * L + D ^ 2 * L ^ 2) := by ring
    _ ≤ K * ((C * A + 3 * D) * L ^ 2 + D ^ 2 * L ^ 2) := by
      gcongr
      nlinarith only [hL]
    _ ≤ (C * A + 3 * D + D ^ 2 + 1) * K * (1 + Real.log K) ^ 2 := by
      change K * ((C * A + 3 * D) * L ^ 2 + D ^ 2 * L ^ 2) ≤ _ * K * L ^ 2
      nlinarith only [mul_nonneg hKpos.le (sq_nonneg L)]

/-- The growth assertion for any class whose members have the stated fits. -/
theorem class_growth (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop)
    (hfits : ∀ v, A v → Fits C0 v) :
    ∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, A v →
      (v (0, 1) = 0 ∧ ∀ (h : E) (l : ℝ), |l| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + l)| ≤ C0) →
      ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2 := by
  have hC : (0 : ℝ) ≤ max C0 1 := le_trans (by norm_num) (le_max_right C0 1)
  obtain ⟨G, hG, hg⟩ := growth_from_fits (E := E) (max C0 1) hC
  refine ⟨G, hG, ?_⟩
  intro v hv hc
  apply hg v
  · intro x t r hr
    obtain ⟨p, a, hp⟩ := hfits v hv x t r hr
    exact ⟨p, a, hp.mono_error (le_max_left C0 1) hr.le⟩
  · exact Centered.mono_error hc (le_max_left C0 1)

end Submission.Obl.iharm_fit_compactness
