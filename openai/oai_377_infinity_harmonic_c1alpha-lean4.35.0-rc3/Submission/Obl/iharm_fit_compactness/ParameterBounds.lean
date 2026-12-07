import Submission.Obl.iharm_fit_compactness.Basic

namespace Submission.Obl.iharm_fit_compactness

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Values on a straight box control all parameters of a sheared-box fit of the same radius. -/
lemma Fit.parameter_bound_of_box {C M : ℝ} {v : E × ℝ → ℝ} {x : E} {t r : ℝ} {p : E} {a : ℝ}
    (hp : Fit C v x t r p a) (hC : 0 ≤ C) (hM : 0 ≤ M) (hr : 0 < r)
    (hb : ∀ (u : E) (l : ℝ), ‖u‖ ≤ r → |l| ≤ r → |v (x + u, t + l)| ≤ M) :
    ‖p‖ + |a| ≤ 2 * (C + 2 * M / r) + 2 * (C + 2 * M / r) ^ 2 + 1 := by
  let P : ℝ := C + 2 * M / r
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hPr : P * r = C * r + 2 * M := by dsimp [P]; field_simp
  have hbase : |v (x, t)| ≤ M := by simpa using hb 0 0 (by simpa using hr.le) (by simpa using hr.le)
  have hdiff (u : E) (l : ℝ) (hu : ‖u‖ ≤ r) (hl : |l| ≤ r) :
      |v (x + u, t + l) - v (x, t)| ≤ 2 * M := by
    exact (abs_sub _ _).trans (by linarith only [hb u l hu hl, hbase])
  have hpn : ‖p‖ ≤ P := by
    apply norm_le_of_abs_inner_le hr
    intro u hu
    have hd : |v (x + u, t) - v (x, t)| ≤ 2 * M := by
      simpa using hdiff u 0 hu (by simpa using hr.le)
    have he := hp.horizontal hr.le hu
    calc
      |inner ℝ p u| = |(v (x + u, t) - v (x, t)) -
        (v (x + u, t) - v (x, t) - inner ℝ p u)| := by congr 1; ring
      _ ≤ |v (x + u, t) - v (x, t)| + |v (x + u, t) - v (x, t) - inner ℝ p u| := abs_sub _ _
      _ ≤ 2 * M + C * r := add_le_add hd he
      _ = P * r := by linarith only [hPr]
  let l : ℝ := r / (1 + P)
  have hden : 0 < 1 + P := by positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hrl : (1 + P) * l = r := by dsimp [l]; field_simp
  have hlr : l ≤ r := by nlinarith only [hrl, hP, hl.le]
  have hlp : l * ‖p‖ ≤ r := by nlinarith only [hrl, hpn, hl.le]
  have htest := hp 0 l (by simpa only [abs_of_pos hl] using hlr)
    (by simpa only [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hl] using hlp)
  simp only [add_zero, inner_zero_right, sub_zero] at htest
  have hd : |v (x, t + l) - v (x, t)| ≤ 2 * M := by
    simpa using hdiff 0 l (by simpa using hr.le) (by simpa only [abs_of_pos hl] using hlr)
  have hq : |(a - ‖p‖ ^ 2 / 2) * l| ≤ P * r := by
    calc
      |(a - ‖p‖ ^ 2 / 2) * l| = |(v (x, t + l) - v (x, t)) -
        (v (x, t + l) - v (x, t) - (a - ‖p‖ ^ 2 / 2) * l)| := by congr 1; ring
      _ ≤ |v (x, t + l) - v (x, t)| +
        |v (x, t + l) - v (x, t) - (a - ‖p‖ ^ 2 / 2) * l| := abs_sub _ _
      _ ≤ 2 * M + C * r := add_le_add hd htest
      _ = P * r := by linarith only [hPr]
  have hq' : |a - ‖p‖ ^ 2 / 2| ≤ P * (1 + P) := by
    apply (mul_le_mul_iff_left₀ hl).mp
    rw [← abs_of_pos hl, ← abs_mul]
    calc
      |(a - ‖p‖ ^ 2 / 2) * l| ≤ P * r := hq
      _ = P * (1 + P) * |l| := by rw [abs_of_pos hl, ← hrl]; ring
  have ha : |a| ≤ |a - ‖p‖ ^ 2 / 2| + ‖p‖ ^ 2 / 2 := by
    calc
      |a| = |(a - ‖p‖ ^ 2 / 2) + ‖p‖ ^ 2 / 2| := by congr 1; ring
      _ ≤ |a - ‖p‖ ^ 2 / 2| + |‖p‖ ^ 2 / 2| := abs_add_le _ _
      _ = |a - ‖p‖ ^ 2 / 2| + ‖p‖ ^ 2 / 2 := by rw [abs_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ 2 / 2)]
  have hp2 := pow_le_pow_left₀ (norm_nonneg p) hpn 2
  change ‖p‖ + |a| ≤ 2 * P + 2 * P ^ 2 + 1
  nlinarith only [hpn, hq', ha, hp2, sq_nonneg P]

/-- Common bounds on fixed boxes give bounded fit witnesses at each center and radius. -/
theorem parameters_bounded_of_local_bounds {C : ℝ} (hC : 0 ≤ C) (v : ℕ → E × ℝ → ℝ)
    (hfit : ∀ n, Fits C (v n))
    (hbound : ∀ K : ℝ, 2 ≤ K → ∃ M : ℝ, 0 ≤ M ∧
      ∀ (n : ℕ) (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v n (x, t)| ≤ M) :
    ∀ (x : E) (t r : ℝ), 0 < r → ∃ M : ℝ, ∀ n,
      ∃ (p : E) (a : ℝ), Fit C (v n) x t r p a ∧ ‖p‖ + |a| ≤ M := by
  intro x t r hr
  let K : ℝ := 2 + ‖x‖ + |t| + r
  have hK : 2 ≤ K := by dsimp [K]; linarith only [norm_nonneg x, abs_nonneg t, hr]
  obtain ⟨M, hM, hb⟩ := hbound K hK
  refine ⟨2 * (C + 2 * M / r) + 2 * (C + 2 * M / r) ^ 2 + 1, ?_⟩
  intro n
  obtain ⟨p, a, hp⟩ := hfit n x t r hr
  refine ⟨p, a, hp, hp.parameter_bound_of_box hC hM hr ?_⟩
  intro u l hu hl
  apply hb n
  · calc
      ‖x + u‖ ≤ ‖x‖ + ‖u‖ := norm_add_le _ _
      _ ≤ K := by dsimp [K]; linarith only [hu, abs_nonneg t]
  · calc
      |t + l| ≤ |t| + |l| := abs_add_le _ _
      _ ≤ K := by dsimp [K]; linarith only [hl, norm_nonneg x]

end Submission.Obl.iharm_fit_compactness
