import Mathlib

namespace Submission.Obl.iharm_fit_compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine fit on a closed sheared box. -/
def Fit (C : ℝ) (v : E × ℝ → ℝ) (x : E) (t r : ℝ) (p : E) (a : ℝ) : Prop :=
  ∀ (h : E) (l : ℝ), |l| ≤ r → ‖h - l • p‖ ≤ r →
    |v (x + h, t + l) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * l| ≤ C * r

/-- Fits are available at every center and positive radius. -/
def Fits (C : ℝ) (v : E × ℝ → ℝ) : Prop :=
  ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), Fit C v x t r p a

/-- Normalization used in the compactness theorem. -/
def Centered (C : ℝ) (v : E × ℝ → ℝ) : Prop :=
  v (0, 1) = 0 ∧ ∀ (h : E) (l : ℝ), |l| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + l)| ≤ C

lemma Fit.mono_error {C D : ℝ} {v : E × ℝ → ℝ} {x : E} {t r : ℝ} {p : E} {a : ℝ}
    (h : Fit C v x t r p a) (hCD : C ≤ D) (hr : 0 ≤ r) : Fit D v x t r p a := by
  intro u l hl hu
  exact (h u l hl hu).trans (mul_le_mul_of_nonneg_right hCD hr)

omit [InnerProductSpace ℝ E] in
lemma Centered.mono_error {C D : ℝ} {v : E × ℝ → ℝ}
    (h : Centered C v) (hCD : C ≤ D) : Centered D v :=
  ⟨h.1, fun u l hl hu => (h.2 u l hl hu).trans hCD⟩

lemma Centered.fit {C : ℝ} {v : E × ℝ → ℝ} (h : Centered C v) :
    Fit C v 0 1 1 0 0 := by
  intro u l hl hu
  simpa [h.1] using h.2 u l hl (by simpa using hu)

lemma Fit.horizontal {C : ℝ} {v : E × ℝ → ℝ} {x : E} {t r : ℝ} {p : E} {a : ℝ}
    (h : Fit C v x t r p a) (hr : 0 ≤ r) {u : E} (hu : ‖u‖ ≤ r) :
    |v (x + u, t) - v (x, t) - inner ℝ p u| ≤ C * r := by
  simpa using h u 0 (by simpa) (by simpa using hu)

lemma norm_le_of_abs_inner_le {r B : ℝ} (hr : 0 < r) (p : E)
    (h : ∀ u : E, ‖u‖ ≤ r → |inner ℝ p u| ≤ B * r) : ‖p‖ ≤ B := by
  by_cases hp : p = 0
  · have h0 := h 0 (by simpa using hr.le)
    simp only [inner_zero_right, abs_zero] at h0
    simpa [hp] using (nonneg_of_mul_nonneg_left h0 hr)
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hu : ‖(r / ‖p‖) • p‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hpn), div_mul_cancel₀ _ hpn.ne']
  have hh := h ((r / ‖p‖) • p) hu
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at hh
  have he : r / ‖p‖ * ‖p‖ ^ 2 = r * ‖p‖ := by field_simp
  rw [he, abs_of_nonneg (mul_nonneg hr.le hpn.le)] at hh
  nlinarith

lemma Fit.slope_compare {C : ℝ} {v : E × ℝ → ℝ} {x : E} {t r R : ℝ}
    {p q : E} {a b : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hrR : r ≤ R) (hR : R ≤ 2 * r)
    (hp : Fit C v x t r p a) (hq : Fit C v x t R q b) : ‖p - q‖ ≤ 3 * C := by
  apply norm_le_of_abs_inner_le hr
  intro u hu
  have hp' := hp.horizontal hr.le hu
  have hq' := hq.horizontal (hr.le.trans hrR) (hu.trans hrR)
  calc
    |inner ℝ (p - q) u| =
        |(v (x + u, t) - v (x, t) - inner ℝ q u) -
          (v (x + u, t) - v (x, t) - inner ℝ p u)| := by
      congr 1
      rw [inner_sub_left]
      ring
    _ ≤ |v (x + u, t) - v (x, t) - inner ℝ q u| +
        |v (x + u, t) - v (x, t) - inner ℝ p u| := abs_sub _ _
    _ ≤ C * R + C * r := add_le_add hq' hp'
    _ ≤ (3 * C) * r := by nlinarith

/-- A bound for changing the radius by at most a factor of two. -/
def comparisonConstant (C : ℝ) : ℝ := 1 + 10 * C + 20 * C ^ 2

lemma comparisonConstant_pos {C : ℝ} (hC : 0 ≤ C) : 0 < comparisonConstant C := by
  dsimp [comparisonConstant]
  positivity

lemma Fit.compare {C : ℝ} {v : E × ℝ → ℝ} {x : E} {t r R : ℝ}
    {p q : E} {a b : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hrR : r ≤ R) (hR : R ≤ 2 * r)
    (hp : Fit C v x t r p a) (hq : Fit C v x t R q b) :
    ‖p - q‖ + |a - b| ≤ comparisonConstant C := by
  have hd := hp.slope_compare hr hC hrR hR hq
  let D : ℝ := 1 + 3 * C
  have hD : 0 < D := by dsimp [D]; positivity
  let l : ℝ := r / D
  have hl : 0 < l := div_pos hr hD
  have hDl : D * l = r := by dsimp [l]; field_simp
  have hlr : l ≤ r := by nlinarith
  have hhq : ‖l • p - l • q‖ ≤ R := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    calc
      l * ‖p - q‖ ≤ l * (3 * C) := mul_le_mul_of_nonneg_left hd hl.le
      _ ≤ r := by dsimp [D] at hDl; nlinarith
      _ ≤ R := hrR
  have hp' := hp (l • p) l (by simpa [abs_of_pos hl] using hlr) (by simpa using hr.le)
  have hq' := hq (l • p) l (by simpa [abs_of_pos hl] using hlr.trans hrR) hhq
  have he :
      (v (x + l • p, t + l) - v (x, t) - inner ℝ q (l • p) -
        (b - ‖q‖ ^ 2 / 2) * l) -
      (v (x + l • p, t + l) - v (x, t) - inner ℝ p (l • p) -
        (a - ‖p‖ ^ 2 / 2) * l) = (a - b + ‖p - q‖ ^ 2 / 2) * l := by
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_comm q p]
    ring
  have hab : |(a - b + ‖p - q‖ ^ 2 / 2) * l| ≤ 3 * C * r := by
    rw [← he]
    exact (abs_sub _ _).trans ((add_le_add hq' hp').trans (by nlinarith))
  have hd2 : ‖p - q‖ ^ 2 ≤ (3 * C) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hd 2
  have haa : |a - b| * l ≤ 3 * C * r + ‖p - q‖ ^ 2 / 2 * l := by
    calc
      |a - b| * l = |(a - b) * l| := by rw [abs_mul, abs_of_pos hl]
      _ = |(a - b + ‖p - q‖ ^ 2 / 2) * l - ‖p - q‖ ^ 2 / 2 * l| := by
        congr 1; ring
      _ ≤ |(a - b + ‖p - q‖ ^ 2 / 2) * l| + |‖p - q‖ ^ 2 / 2 * l| := abs_sub _ _
      _ ≤ 3 * C * r + ‖p - q‖ ^ 2 / 2 * l := by
        rw [abs_of_nonneg (by positivity : 0 ≤ ‖p - q‖ ^ 2 / 2 * l)]
        exact add_le_add hab le_rfl
  have haa' : |a - b| ≤ 3 * C * D + (3 * C) ^ 2 / 2 := by
    apply (mul_le_mul_iff_left₀ hl).mp
    calc
      |a - b| * l ≤ 3 * C * r + ‖p - q‖ ^ 2 / 2 * l := by nlinarith [haa]
      _ ≤ 3 * C * r + (3 * C) ^ 2 / 2 * l := by nlinarith
      _ = (3 * C * D + (3 * C) ^ 2 / 2) * l := by rw [← hDl]; ring
  dsimp [comparisonConstant, D] at *
  nlinarith [sq_nonneg C]

end Submission.Obl.iharm_fit_compactness
