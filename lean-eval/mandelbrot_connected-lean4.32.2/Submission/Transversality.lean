import Submission.FiniteConnectivity

namespace Submission.Transversality

open Helpers OrbitPolynomial

/-- Parameter sensitivity of the critical orbit. -/
def orbitDerivative (c : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => 2 * orbit c n * orbitDerivative c n + 1

@[simp]
theorem orbitDerivative_zero (c : ℂ) :
    orbitDerivative c 0 = 0 := rfl

@[simp]
theorem orbitDerivative_succ (c : ℂ) (n : ℕ) :
    orbitDerivative c (n + 1) =
      2 * orbit c n * orbitDerivative c n + 1 := rfl

theorem orbitDerivative_ofReal (x : ℝ) :
    ∀ n : ℕ,
      orbitDerivative (x : ℂ) n =
        (realOrbitDerivative x n : ℂ)
  | 0 => by simp
  | n + 1 => by
      rw [orbitDerivative_succ, realOrbitDerivative_succ,
        orbit_ofReal, orbitDerivative_ofReal x n]
      norm_cast

theorem eval_derivative_orbitPolynomial (c : ℂ) :
    ∀ n : ℕ,
      (orbitPolynomial n).derivative.eval c = orbitDerivative c n
  | 0 => by simp [orbitPolynomial, orbitDerivative]
  | n + 1 => by
      rw [derivative_orbitPolynomial_succ]
      simp [eval_orbitPolynomial, eval_derivative_orbitPolynomial c n,
        orbitDerivative]

/-- At the first nontrivial stage, crossing the escape circle already forces
the derivative cone.  This is the elementary base case for a first-escape
induction: the escape inequality forces `1 < ‖c‖`, after which comparison of
the two squared norms controls the only possible complex cancellation. -/
theorem firstEscapeCone_two (c : ℂ)
    (hescape : 2 < ‖orbit c 2‖) :
    ‖orbit c 2‖ ≤ ‖c * orbitDerivative c 2‖ := by
  have horbit : orbit c 2 = c * (c + 1) := by
    rw [show (2 : ℕ) = 1 + 1 by omega, orbit_succ]
    simp [orbit_succ]
    ring
  have hderivative : orbitDerivative c 2 = 2 * c + 1 := by
    rw [show (2 : ℕ) = 1 + 1 by omega, orbitDerivative_succ]
    simp [orbitDerivative_succ, orbit_succ]
  rw [horbit] at hescape ⊢
  rw [hderivative]
  have hcadd : ‖c + 1‖ ≤ ‖c‖ + 1 := by
    calc
      ‖c + 1‖ ≤ ‖c‖ + ‖(1 : ℂ)‖ := norm_add_le c 1
      _ = ‖c‖ + 1 := by norm_num
  have hprod : 2 < ‖c‖ * ‖c + 1‖ := by
    simpa only [norm_mul] using hescape
  have hcnorm : 1 < ‖c‖ := by
    by_contra hc
    have hcle : ‖c‖ ≤ 1 := le_of_not_gt hc
    have hupper : ‖c‖ * ‖c + 1‖ ≤ 2 := by
      calc
        ‖c‖ * ‖c + 1‖ ≤ ‖c‖ * (‖c‖ + 1) := by gcongr
        _ ≤ 1 * (1 + 1) := by gcongr
        _ = 2 := by norm_num
    linarith
  have hre : -‖c‖ ≤ c.re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm c)
  have hnormsq :
      ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hsquare : ‖c + 1‖ ^ 2 ≤ ‖2 * c + 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
    nlinarith [sq_nonneg (‖c‖ - 1)]
  have hnorm : ‖c + 1‖ ≤ ‖2 * c + 1‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare
  simpa only [norm_mul] using
    mul_le_mul_of_nonneg_left hnorm (norm_nonneg c)

/-- The real-algebra estimate used at the third orbit stage.  The two lower
bounds on `u` are respectively the escape bound and the reverse-triangle bound
coming from `z₂ = c (c + 1)`. -/
theorem firstEscapeCone_three_scalar (r u : ℝ)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hu0 : 0 ≤ u)
    (hescape : 2 - r ≤ u)
    (horbit : r ^ 2 * (r - 1) ^ 2 ≤ u) :
    0 ≤
      7 * u ^ 2 +
        4 * r * (r - 1) * (2 * r ^ 2 + 2 * r + 1) * u -
        4 * r ^ 2 := by
  let A := 4 * r * (r - 1) * (2 * r ^ 2 + 2 * r + 1)
  let F := fun x : ℝ ↦ 7 * x ^ 2 + A * x - 4 * r ^ 2
  by_cases hr1 : r ≤ 1
  · have hsq_le : r ^ 2 ≤ r := by
      nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
    have hquarter : r ^ 3 * (1 - r) ≤ 1 / 4 := by
      have hr_one : r ^ 2 ≤ 1 := hsq_le.trans hr1
      have hmul :
          r ^ 2 * (r * (1 - r)) ≤ 1 * (r * (1 - r)) := by
        gcongr
      nlinarith [hmul, sq_nonneg (r - 1 / 2)]
    have hK :
        0 ≤ 25 - 11 * r - 12 * r ^ 2 - 8 * r ^ 3 * (1 - r) := by
      nlinarith
    have hbase : 0 ≤ F (2 - r) := by
      have hprod :=
        mul_nonneg (sub_nonneg.mpr hr1) hK
      dsimp [F, A]
      nlinarith [hprod]
    have hfactor :
        0 ≤ 7 * (u + (2 - r)) + A := by
      have hfour : 0 ≤ r ^ 4 := by positivity
      have hminimum :
          0 ≤ 14 * (2 - r) + A := by
        dsimp [A]
        nlinarith
      nlinarith
    have hdiff := mul_nonneg (sub_nonneg.mpr hescape) hfactor
    dsimp [F, A] at hbase hdiff ⊢
    nlinarith
  · have hr1 : 1 ≤ r := le_of_not_ge hr1
    have hA : 0 ≤ A := by
      dsimp [A]
      positivity
    by_cases hrthree : r ≤ 3 / 2
    · let t := r - 1
      have ht0 : 0 ≤ t := by
        dsimp [t]
        linarith
      have hthalf : t ≤ 1 / 2 := by
        dsimp [t]
        linarith
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have ht3 : t ^ 3 ≤ (1 / 2) * t ^ 2 := by
        have h :=
          mul_nonneg ht2 (sub_nonneg.mpr hthalf)
        nlinarith
      have ht4 : t ^ 4 ≤ (1 / 4) * t ^ 2 := by
        have ht_sq : t ^ 2 ≤ 1 / 4 := by
          nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hthalf)]
        have h :=
          mul_nonneg ht2 (sub_nonneg.mpr ht_sq)
        nlinarith
      have ht5 : t ^ 5 ≤ (1 / 8) * t ^ 2 := by
        have ht4nonneg : 0 ≤ t ^ 4 := by positivity
        have h :=
          mul_nonneg ht4nonneg (sub_nonneg.mpr hthalf)
        nlinarith
      have hbase_t :
          0 ≤
            3 - 2 * t + 27 * t ^ 2 - 12 * t ^ 3 -
              24 * t ^ 4 - 8 * t ^ 5 := by
        nlinarith
      have hbase : 0 ≤ F (2 - r) := by
        dsimp [F, A, t] at hbase_t ⊢
        nlinarith
      have hfactor :
          0 ≤ 7 * (u + (2 - r)) + A := by
        have : 0 ≤ 2 - r := by linarith
        positivity
      have hdiff := mul_nonneg (sub_nonneg.mpr hescape) hfactor
      dsimp [F, A] at hbase hdiff ⊢
      nlinarith
    · have hrthree : 3 / 2 ≤ r := le_of_not_ge hrthree
      let t := r - 1
      have ht : 1 / 2 ≤ t := by
        dsimp [t]
        linarith
      have ht0 : 0 ≤ t := le_trans (by norm_num) ht
      have hB :
          17 / 2 ≤ 2 * r ^ 2 + 2 * r + 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hrthree)
          (by linarith : 0 ≤ r + 3 / 2)]
      have ht3 : (1 / 2 : ℝ) ^ 3 ≤ t ^ 3 := by
        gcongr
      have hlarge :
          4 ≤
            4 * r * t ^ 3 * (2 * r ^ 2 + 2 * r + 1) := by
        calc
          4 ≤ 4 * (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ 3 * (17 / 2 : ℝ) := by
            norm_num
          _ ≤ 4 * r * t ^ 3 * (2 * r ^ 2 + 2 * r + 1) := by
            gcongr
      have hbase : 0 ≤ F (r ^ 2 * (r - 1) ^ 2) := by
        have hnonneg : 0 ≤ 7 * r ^ 2 * t ^ 4 := by positivity
        dsimp [F, A, t] at hnonneg hlarge ⊢
        nlinarith
      have hfactor :
          0 ≤ 7 * (u + r ^ 2 * (r - 1) ^ 2) + A := by
        positivity
      have hdiff := mul_nonneg (sub_nonneg.mpr horbit) hfactor
      dsimp [F, A] at hbase hdiff ⊢
      nlinarith

/-- The first-escape derivative cone at the third orbit stage. -/
theorem firstEscapeCone_three (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hescape : 2 < ‖orbit c 3‖) :
    ‖orbit c 3‖ ≤ ‖c * orbitDerivative c 3‖ := by
  set z : ℂ := orbit c 2
  set d : ℂ := orbitDerivative c 2
  set r : ℝ := ‖c‖
  set a : ℝ := ‖z‖
  set v : ℝ := ‖d‖
  set u : ℝ := a ^ 2
  have hz : z = c * (c + 1) := by
    dsimp [z]
    rw [show (2 : ℕ) = 1 + 1 by omega, orbit_succ]
    simp [orbit_succ]
    ring
  have hd : d = 2 * c + 1 := by
    change orbitDerivative c 2 = 2 * c + 1
    rw [show (2 : ℕ) = 1 + 1 by omega, orbitDerivative_succ]
    simp [orbitDerivative_succ, orbit_succ]
  have horbit_three : orbit c 3 = z ^ 2 + c := by
    rw [show (3 : ℕ) = 2 + 1 by omega, orbit_succ]
  have hderivative_three :
      orbitDerivative c 3 = 2 * z * d + 1 := by
    rw [show (3 : ℕ) = 2 + 1 by omega, orbitDerivative_succ]
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact norm_nonneg c
  have hr2 : r ≤ 2 := by
    simpa only [r] using hc
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact norm_nonneg z
  have hv0 : 0 ≤ v := by
    dsimp [v]
    exact norm_nonneg d
  have hu0 : 0 ≤ u := by
    dsimp [u]
    positivity
  have hupper : ‖orbit c 3‖ ≤ u + r := by
    rw [horbit_three]
    calc
      ‖z ^ 2 + c‖ ≤ ‖z ^ 2‖ + ‖c‖ := norm_add_le _ _
      _ = u + r := by
        rw [norm_pow]
  have hescape_real : 2 - r ≤ u := by
    linarith
  have habs : |r - 1| ≤ ‖c + 1‖ := by
    simpa only [r, norm_neg, norm_one, sub_neg_eq_add] using
      (abs_norm_sub_norm_le c (-1 : ℂ))
  have hmul :
      r * |r - 1| ≤ a := by
    calc
      r * |r - 1| ≤ r * ‖c + 1‖ :=
        mul_le_mul_of_nonneg_left habs hr0
      _ = ‖c * (c + 1)‖ := by rw [norm_mul]
      _ = a := by rw [← hz]
  have horbit_real : r ^ 2 * (r - 1) ^ 2 ≤ u := by
    have hsquare :=
      (sq_le_sq₀ (mul_nonneg hr0 (abs_nonneg _)) ha0).mpr hmul
    dsimp [u]
    simpa only [mul_pow, sq_abs] using hsquare
  have hscalar :=
    firstEscapeCone_three_scalar r u hr0 hr2 hu0 hescape_real horbit_real
  have hnorm_c :
      r ^ 2 = c.re * c.re + c.im * c.im := by
    dsimp [r]
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hcadd :
      ‖c + 1‖ ^ 2 = r ^ 2 + 2 * c.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im]
    norm_num
    nlinarith
  have hdsq :
      v ^ 2 = 4 * r ^ 2 + 4 * c.re + 1 := by
    dsimp [v]
    rw [hd]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
    nlinarith
  have husq :
      u = r ^ 2 * ‖c + 1‖ ^ 2 := by
    dsimp [u, a]
    rw [hz, norm_mul]
    dsimp [r]
    ring
  have hnorm_identity :
      r ^ 2 * v ^ 2 = 2 * r ^ 4 - r ^ 2 + 2 * u := by
    rw [hdsq, husq, hcadd]
    ring
  have hright_square :
      (2 * r * a * v) ^ 2 =
        4 * u * (2 * r ^ 4 - r ^ 2 + 2 * u) := by
    calc
      (2 * r * a * v) ^ 2 =
          4 * a ^ 2 * (r ^ 2 * v ^ 2) := by ring
      _ = 4 * u * (2 * r ^ 4 - r ^ 2 + 2 * u) := by
        rw [← hnorm_identity]
  have hsquare :
      (u + 2 * r) ^ 2 ≤ (2 * r * a * v) ^ 2 := by
    rw [hright_square]
    nlinarith
  have hlinear :
      u + 2 * r ≤ 2 * r * a * v := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    exact hsquare
  have hinner :
      2 * a * v - 1 ≤ ‖2 * z * d + 1‖ := by
    have h :=
      norm_sub_le_norm_add ((2 : ℂ) * z * d) 1
    simpa only [norm_mul, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num] using h
  have hderivative_lower :
      2 * r * a * v - r ≤ ‖c * orbitDerivative c 3‖ := by
    rw [hderivative_three, norm_mul]
    have h := mul_le_mul_of_nonneg_left hinner hr0
    dsimp [r]
    nlinarith
  exact hupper.trans <| by
    calc
      u + r ≤ 2 * r * a * v - r := by linarith
      _ ≤ ‖c * orbitDerivative c 3‖ := hderivative_lower

theorem firstEscape_index_two_le {c : ℂ} {n : ℕ}
    (hc : ‖c‖ ≤ 2) (hescape : 2 < ‖orbit c n‖) :
    2 ≤ n := by
  by_contra hn
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · norm_num at hescape
  · have horbit : ‖orbit c 1‖ ≤ 2 := by
      simpa [orbit_succ] using hc
    exact (not_lt_of_ge horbit) hescape

/-- The first-escape cone obligation is completely discharged through stage
two; later work can therefore assume that at least two nonzero recurrence
steps precede the crossing. -/
theorem firstEscapeCone_of_index_le_two
    (c : ℂ) (n : ℕ) (hc : ‖c‖ ≤ 2)
    (hescape : 2 < ‖orbit c n‖) (hn : n ≤ 2) :
    ‖orbit c n‖ ≤ ‖c * orbitDerivative c n‖ := by
  have htwo : 2 ≤ n := firstEscape_index_two_le hc hescape
  have : n = 2 := by omega
  subst n
  exact firstEscapeCone_two c hescape

/-- Once the critical orbit is outside the escape disk, the cone estimate
`‖z‖ ≤ ‖c * d‖` is preserved by the orbit/parameter-derivative recurrence. -/
theorem escapeDerivativeCone_step {c z d : ℂ}
    (hc : ‖c‖ ≤ 2) (hz : 2 < ‖z‖) (hcone : ‖z‖ ≤ ‖c * d‖) :
    2 < ‖z ^ 2 + c‖ ∧
      ‖z ^ 2 + c‖ ≤ ‖c * (2 * z * d + 1)‖ := by
  have hcz : ‖c‖ ≤ ‖z‖ := hc.trans hz.le
  have hescape : 2 < ‖z ^ 2 + c‖ := by
    exact hz.trans (by
      simpa only [LeanEval.ComplexAnalysis.MandelbrotProblem.Tc] using
        Helpers.norm_lt_norm_Tc hz hcz)
  have hleft : ‖z ^ 2 + c‖ ≤ ‖z‖ ^ 2 + ‖c‖ := by
    calc
      ‖z ^ 2 + c‖ ≤ ‖z ^ 2‖ + ‖c‖ := norm_add_le (z ^ 2) c
      _ = ‖z‖ ^ 2 + ‖c‖ := by rw [norm_pow]
  have hright :
      2 * ‖z‖ * ‖c * d‖ - ‖c‖ ≤ ‖c * (2 * z * d + 1)‖ := by
    have hnorm :
        ‖(2 : ℂ) * z * (c * d)‖ - ‖c‖ ≤
          ‖(2 : ℂ) * z * (c * d) + c‖ :=
      norm_sub_le_norm_add ((2 : ℂ) * z * (c * d)) c
    rw [show c * (2 * z * d + 1) =
        (2 : ℂ) * z * (c * d) + c by ring]
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    simpa only [norm_mul, htwo] using hnorm
  have hmiddle :
      ‖z‖ ^ 2 + ‖c‖ ≤ 2 * ‖z‖ * ‖c * d‖ - ‖c‖ := by
    have hnonneg : 0 ≤ ‖z‖ := norm_nonneg z
    have hmul :
        2 * ‖z‖ * ‖z‖ ≤ 2 * ‖z‖ * ‖c * d‖ := by
      gcongr
    nlinarith [sq_nonneg (‖z‖ - 2)]
  exact ⟨hescape, hleft.trans (hmiddle.trans hright)⟩

theorem escapeDerivativeCone_add {c : ℂ} (hc : ‖c‖ ≤ 2)
    {m : ℕ}
    (hescape : 2 < ‖orbit c m‖)
    (hcone : ‖orbit c m‖ ≤ ‖c * orbitDerivative c m‖) :
    ∀ k : ℕ,
      2 < ‖orbit c (m + k)‖ ∧
        ‖orbit c (m + k)‖ ≤
          ‖c * orbitDerivative c (m + k)‖ := by
  intro k
  induction k with
  | zero =>
      simpa using And.intro hescape hcone
  | succ k ih =>
      have hstep :=
        escapeDerivativeCone_step hc ih.1 ih.2
      simpa only [← Nat.add_assoc, orbit_succ, orbitDerivative_succ] using hstep

/-- If a later parameter derivative vanishes, then the derivative at an
earlier escaping iterate must be small.  This is the reverse counterpart to
the forward cone estimate: along the escaping tail every multiplier has norm
at least `2 * ‖orbit c m‖`, so the affine `+1` terms form a geometric bound. -/
theorem orbitDerivative_norm_le_of_later_zero {c : ℂ} {m k : ℕ}
    (hescape : 2 < ‖orbit c m‖)
    (hzero : orbitDerivative c (m + k) = 0) :
    ‖orbitDerivative c m‖ ≤
      1 / (2 * ‖orbit c m‖ - 1) := by
  let a : ℝ := ‖orbit c m‖
  let B : ℝ := 1 / (2 * a - 1)
  have ha : 2 < a := by simpa only [a] using hescape
  have hden : 0 < 2 * a - 1 := by linarith
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hidentity : B + 1 = 2 * a * B := by
    dsimp [B]
    field_simp [ne_of_gt hden]
    ring
  rcases Helpers.orbit_linear_escape hescape with ⟨δ, hδ, hgrow⟩
  have htail {i : ℕ} (hi : m ≤ i) :
      a ≤ ‖orbit c i‖ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hjδ : 0 ≤ (j : ℝ) * δ :=
      mul_nonneg (Nat.cast_nonneg j) hδ.le
    have hj := hgrow j
    dsimp [a]
    linarith
  have hback :
      ∀ q i : ℕ, m ≤ i →
        orbitDerivative c (i + q) = 0 →
        ‖orbitDerivative c i‖ ≤ B := by
    intro q
    induction q with
    | zero =>
        intro i hi hz
        simp only [Nat.add_zero] at hz
        rw [hz, norm_zero]
        exact hB0
    | succ q ih =>
        intro i hi hz
        have hz' : orbitDerivative c ((i + 1) + q) = 0 := by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz
        have hnext :
            ‖orbitDerivative c (i + 1)‖ ≤ B :=
          ih (i + 1) (Nat.le_trans hi (Nat.le_add_right i 1)) hz'
        have hterm :
            ‖(2 : ℂ) * orbit c i * orbitDerivative c i‖ ≤
              ‖orbitDerivative c (i + 1)‖ + 1 := by
          calc
            ‖(2 : ℂ) * orbit c i * orbitDerivative c i‖ =
                ‖orbitDerivative c (i + 1) - 1‖ := by
              rw [orbitDerivative_succ]
              congr 1
              ring
            _ ≤ ‖orbitDerivative c (i + 1)‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
            _ = ‖orbitDerivative c (i + 1)‖ + 1 := by norm_num
        have hterm' :
            2 * ‖orbit c i‖ * ‖orbitDerivative c i‖ ≤ B + 1 := by
          calc
            2 * ‖orbit c i‖ * ‖orbitDerivative c i‖ =
                ‖(2 : ℂ) * orbit c i * orbitDerivative c i‖ := by
              simp only [norm_mul]
              norm_num
            _ ≤ ‖orbitDerivative c (i + 1)‖ + 1 := hterm
            _ ≤ B + 1 := by linarith
        have hscaled :
            2 * a * ‖orbitDerivative c i‖ ≤ B + 1 := by
          have hai : a ≤ ‖orbit c i‖ := htail hi
          calc
            2 * a * ‖orbitDerivative c i‖ ≤
                2 * ‖orbit c i‖ * ‖orbitDerivative c i‖ := by
              gcongr
            _ ≤ B + 1 := hterm'
        rw [hidentity] at hscaled
        nlinarith [norm_nonneg (orbitDerivative c i)]
  simpa only [a, B] using hback k m le_rfl hzero

/-- The global transversality estimate reduces to the cone estimate at the
first iterate that leaves the radius-two disk. -/
theorem orbit_transversality_of_firstEscapeCone
    (hfirst : ∀ c : ℂ, ∀ n : ℕ, ‖c‖ ≤ 2 →
      (∀ k : ℕ, k < n → ‖orbit c k‖ ≤ 2) →
      2 < ‖orbit c n‖ →
      ‖orbit c n‖ ≤ ‖c * orbitDerivative c n‖) :
    ∀ c : ℂ, ∀ n : ℕ, ‖c‖ ≤ 2 →
      orbitDerivative c n = 0 → ‖orbit c n‖ ≤ 2 := by
  intro c n hc hd
  by_contra hn
  have hn' : 2 < ‖orbit c n‖ := lt_of_not_ge hn
  let hex : ∃ m : ℕ, 2 < ‖orbit c m‖ := ⟨n, hn'⟩
  let m := Nat.find hex
  have hm : 2 < ‖orbit c m‖ := Nat.find_spec hex
  have hmle : m ≤ n := Nat.find_min' hex hn'
  have hbefore : ∀ k : ℕ, k < m → ‖orbit c k‖ ≤ 2 := by
    intro k hk
    exact le_of_not_gt (Nat.find_min hex hk)
  have hmcone :
      ‖orbit c m‖ ≤ ‖c * orbitDerivative c m‖ :=
    hfirst c m hc hbefore hm
  have hprop :=
    escapeDerivativeCone_add hc hm hmcone (n - m)
  rw [Nat.add_sub_of_le hmle] at hprop
  rw [hd, mul_zero, norm_zero] at hprop
  linarith [hprop.1, hprop.2]

/-- A weaker first-crossing reduction suffices for derivative nonvanishing.
Instead of the full cone, it is enough to beat the geometric upper bound that
would be forced at the first escape if a later derivative vanished. -/
theorem orbit_transversality_of_firstEscapeDerivativeLower
    (hfirst : ∀ c : ℂ, ∀ n : ℕ, ‖c‖ ≤ 2 →
      (∀ j : ℕ, j < n → ‖orbit c j‖ ≤ 2) →
      2 < ‖orbit c n‖ →
      1 / (2 * ‖orbit c n‖ - 1) <
        ‖orbitDerivative c n‖) :
    ∀ c : ℂ, ∀ n : ℕ, ‖c‖ ≤ 2 →
      orbitDerivative c n = 0 → ‖orbit c n‖ ≤ 2 := by
  intro c n hc hd
  by_contra hn
  have hn' : 2 < ‖orbit c n‖ := lt_of_not_ge hn
  let hex : ∃ m : ℕ, 2 < ‖orbit c m‖ := ⟨n, hn'⟩
  let m := Nat.find hex
  have hm : 2 < ‖orbit c m‖ := Nat.find_spec hex
  have hmle : m ≤ n := Nat.find_min' hex hn'
  have hbefore : ∀ j : ℕ, j < m → ‖orbit c j‖ ≤ 2 := by
    intro j hj
    exact le_of_not_gt (Nat.find_min hex hj)
  have hlower :
      1 / (2 * ‖orbit c m‖ - 1) <
        ‖orbitDerivative c m‖ :=
    hfirst c m hc hbefore hm
  have hd' : orbitDerivative c (m + (n - m)) = 0 := by
    rw [Nat.add_sub_of_le hmle]
    exact hd
  have hupper :=
    orbitDerivative_norm_le_of_later_zero hm hd'
  exact (not_lt_of_ge hupper) hlower

/-- With the elementary stages discharged, the global transversality theorem
only needs a first-escape cone estimate from stage three onward. -/
theorem orbit_transversality_of_firstEscapeCone_three
    (hfirst : ∀ c : ℂ, ∀ n : ℕ, 3 ≤ n →
      (1 / 4 : ℝ) < ‖c‖ → ‖c‖ ≤ 2 →
      (∀ k : ℕ, k < n → ‖orbit c k‖ ≤ 2) →
      2 < ‖orbit c n‖ →
      ‖orbit c n‖ ≤ ‖c * orbitDerivative c n‖) :
    ∀ c : ℂ, ∀ n : ℕ, ‖c‖ ≤ 2 →
      orbitDerivative c n = 0 → ‖orbit c n‖ ≤ 2 := by
  apply orbit_transversality_of_firstEscapeCone
  intro c n hc hbefore hescape
  by_cases hn : n ≤ 2
  · exact firstEscapeCone_of_index_le_two c n hc hescape hn
  · exact hfirst c n (by omega)
      (Helpers.quarter_lt_norm_parameter_of_orbit_two_lt hescape)
      hc hbefore hescape

/-- After the explicit third-stage estimate, only first escapes from stage four
onward remain in the forward-cone formulation. -/
theorem orbit_transversality_of_firstEscapeCone_four
    (hfirst : ∀ c : ℂ, ∀ n : ℕ, 4 ≤ n →
      (1 / 4 : ℝ) < ‖c‖ → ‖c‖ ≤ 2 →
      (∀ j : ℕ, j < n → ‖orbit c j‖ ≤ 2) →
      2 < ‖orbit c n‖ →
      ‖orbit c n‖ ≤ ‖c * orbitDerivative c n‖) :
    ∀ c : ℂ, ∀ n : ℕ, ‖c‖ ≤ 2 →
      orbitDerivative c n = 0 → ‖orbit c n‖ ≤ 2 := by
  apply orbit_transversality_of_firstEscapeCone_three
  intro c n hn hquarter hc hbefore hescape
  by_cases hn3 : n ≤ 3
  · have hn_eq : n = 3 := by omega
    subst n
    exact firstEscapeCone_three c hc hescape
  · exact hfirst c n (by omega) hquarter hc hbefore hescape

/-- The low-degree part of the stage-four critical-value remainder is bounded
sharply on the closed unit disk. -/
theorem norm_stageFour_lowTerms_le (c : ℂ) (hc : ‖c‖ ≤ 1) :
    ‖6 * c ^ 2 + 12 * c - 1‖ ≤ 17 := by
  let s : ℝ := c.re * c.re + c.im * c.im
  have hs0 : 0 ≤ s := by
    dsimp [s]
    nlinarith [sq_nonneg c.re, sq_nonneg c.im]
  have hs : s ≤ 1 := by
    have hnormsq :
        ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [s]
    rw [← hnormsq]
    nlinarith [norm_nonneg c]
  have hxabs : |c.re| ≤ 1 :=
    (Complex.abs_re_le_norm c).trans hc
  have hxlower : -1 ≤ c.re := neg_le_of_abs_le hxabs
  have hxupper : c.re ≤ 1 := le_of_abs_le hxabs
  have hcoefficient :
      0 ≤ 36 * (1 + s) + 156 + 144 * c.re := by
    nlinarith
  have hfirst :=
    mul_nonneg (sub_nonneg.mpr hs) hcoefficient
  have hsecond :=
    mul_nonneg (sub_nonneg.mpr hxupper)
      (by linarith : 0 ≤ 4 - c.re)
  have hnormsq :
      ‖6 * c ^ 2 + 12 * c - 1‖ ^ 2 =
        36 * s ^ 2 + 156 * s + 1 +
          144 * s * c.re - 24 * c.re ^ 2 - 24 * c.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, pow_two]
    dsimp [s]
    ring
  have hsquare :
      ‖6 * c ^ 2 + 12 * c - 1‖ ^ 2 ≤ (17 : ℝ) ^ 2 := by
    rw [hnormsq]
    nlinarith
  exact
    (sq_le_sq₀ (norm_nonneg (6 * c ^ 2 + 12 * c - 1))
      (by norm_num : (0 : ℝ) ≤ 17)).mp hsquare

/-- Polynomial division by the fourth parameter derivative leaves a
degree-six remainder for the fourth critical value. -/
theorem stageFour_reduction_identity (c : ℂ) :
    16 * orbit c 4 -
        (-4 * c ^ 6 + 10 * c ^ 4 + 6 * c ^ 2 + 12 * c - 1) =
      (2 * c + 1) * orbitDerivative c 4 := by
  norm_num [orbit_succ, orbitDerivative_succ]
  ring

/-- A stage-four critical parameter in the closed unit disk has critical value
strictly inside the radius-two disk. -/
theorem orbit_four_norm_le_two_of_derivative_zero_of_norm_le_one
    (c : ℂ) (hc : ‖c‖ ≤ 1)
    (hzero : orbitDerivative c 4 = 0) :
    ‖orbit c 4‖ ≤ 2 := by
  let R : ℂ :=
    -4 * c ^ 6 + 10 * c ^ 4 + 6 * c ^ 2 + 12 * c - 1
  have hhigh :
      ‖-4 * c ^ 6 + 10 * c ^ 4‖ ≤ 14 := by
    calc
      ‖-4 * c ^ 6 + 10 * c ^ 4‖ ≤
          ‖(-4 : ℂ) * c ^ 6‖ + ‖(10 : ℂ) * c ^ 4‖ :=
        norm_add_le _ _
      _ = 4 * ‖c‖ ^ 6 + 10 * ‖c‖ ^ 4 := by
        simp only [norm_mul, norm_pow]
        norm_num
      _ ≤ 4 * 1 ^ 6 + 10 * 1 ^ 4 := by
        gcongr
      _ = 14 := by norm_num
  have hlow :
      ‖6 * c ^ 2 + 12 * c - 1‖ ≤ 17 :=
    norm_stageFour_lowTerms_le c hc
  have hR : ‖R‖ ≤ 31 := by
    have hsplit :
        R =
          (-4 * c ^ 6 + 10 * c ^ 4) +
            (6 * c ^ 2 + 12 * c - 1) := by
      dsimp [R]
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hid := stageFour_reduction_identity c
  rw [hzero, mul_zero] at hid
  have heq : (16 : ℂ) * orbit c 4 = R := by
    apply sub_eq_zero.mp
    simpa only [R] using hid
  have hnormeq : 16 * ‖orbit c 4‖ = ‖R‖ := by
    calc
      16 * ‖orbit c 4‖ = ‖(16 : ℂ) * orbit c 4‖ := by
        norm_num [norm_mul]
      _ = ‖R‖ := congrArg norm heq
  nlinarith [norm_nonneg (orbit c 4)]

theorem criticalValue_le_two_of_real_criticalParameter
    (n : ℕ) (x : ℝ)
    (hc :
      (orbitPolynomial (n + 1)).derivative.eval (x : ℂ) = 0) :
    ‖(orbitPolynomial (n + 1)).eval (x : ℂ)‖ ≤ 2 := by
  have hnorm :
      ‖(x : ℂ)‖ ≤ 2 :=
    Submission.CriticalValues.norm_criticalParameter_orbitPolynomial_succ_le_two
      n (x : ℂ) hc
  have habs : |x| ≤ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hnorm
  have hxlower : -2 ≤ x := neg_le_of_abs_le habs
  have hxnonpos : x ≤ 0 := by
    by_contra hx
    have hx0 : 0 ≤ x := le_of_not_ge hx
    have hzero : orbitDerivative (x : ℂ) (n + 1) = 0 := by
      simpa only [← eval_derivative_orbitPolynomial] using hc
    rw [orbitDerivative_ofReal] at hzero
    have hzero_real : realOrbitDerivative x (n + 1) = 0 := by
      exact_mod_cast hzero
    have hpos := realOrbitDerivative_pos_of_nonneg hx0 n
    linarith
  rw [eval_orbitPolynomial]
  exact Helpers.orbit_norm_le_two_of_real_parameter hxlower
    (hxnonpos.trans (by norm_num)) (n + 1)

/-- The stage-four certificate in orbit-polynomial notation. -/
theorem criticalValue_four_le_two_of_norm_le_one
    (c : ℂ) (hnorm : ‖c‖ ≤ 1)
    (hcritical : (orbitPolynomial 4).derivative.eval c = 0) :
    ‖(orbitPolynomial 4).eval c‖ ≤ 2 := by
  rw [eval_orbitPolynomial]
  apply orbit_four_norm_le_two_of_derivative_zero_of_norm_le_one c hnorm
  simpa only [← eval_derivative_orbitPolynomial] using hcritical

/-- Consequently, the fourth critical-value estimate is reduced exactly to
the explicit root-location alternative recorded for its derivative. -/
theorem criticalValue_four_le_two_of_real_or_norm_le_one
    (c : ℂ) (hcritical : (orbitPolynomial 4).derivative.eval c = 0)
    (hlocation : c.im = 0 ∨ ‖c‖ ≤ 1) :
    ‖(orbitPolynomial 4).eval c‖ ≤ 2 := by
  rcases hlocation with him | hnorm
  · have hc_real : c = (c.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    rw [hc_real] at hcritical ⊢
    exact criticalValue_le_two_of_real_criticalParameter 3 c.re hcritical
  · exact criticalValue_four_le_two_of_norm_le_one c hnorm hcritical

/-- Since the real critical-parameter branch is completely elementary, the
remaining all-stage input may be restricted to nonreal critical parameters. -/
theorem mandelbrot_connected_of_nonreal_criticalValue_le
    (hnonreal : ∀ n : ℕ, ∀ c : ℂ, c.im ≠ 0 →
      (orbitPolynomial (n + 1)).derivative.eval c = 0 →
        ‖(orbitPolynomial (n + 1)).eval c‖ ≤ 2) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply Submission.FiniteConnectivity.mandelbrot_connected_of_criticalValue_le
  intro n c hcritical
  by_cases him : c.im = 0
  · have hc_real : c = (c.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    rw [hc_real] at hcritical ⊢
    exact criticalValue_le_two_of_real_criticalParameter n c.re hcritical
  · exact hnonreal n c him hcritical

theorem criticalValue_le_two_of_orbit_transversality
    (htrans : ∀ c : ℂ, ∀ n : ℕ, ‖c‖ ≤ 2 →
      orbitDerivative c n = 0 → ‖orbit c n‖ ≤ 2)
    (n : ℕ) (c : ℂ)
    (hc : (orbitPolynomial (n + 1)).derivative.eval c = 0) :
    ‖(orbitPolynomial (n + 1)).eval c‖ ≤ 2 := by
  rw [eval_orbitPolynomial]
  apply htrans c (n + 1)
  · exact
      Submission.CriticalValues.norm_criticalParameter_orbitPolynomial_succ_le_two
        n c hc
  · simpa only [← eval_derivative_orbitPolynomial] using hc

/-- Recurrence-level form of the remaining Douady--Hubbard transversality
estimate. -/
theorem mandelbrot_connected_of_orbit_transversality
    (htrans : ∀ c : ℂ, ∀ n : ℕ, ‖c‖ ≤ 2 →
      orbitDerivative c n = 0 → ‖orbit c n‖ ≤ 2) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply Submission.FiniteConnectivity.mandelbrot_connected_of_criticalValue_le
  intro n c hc
  exact criticalValue_le_two_of_orbit_transversality htrans n c hc

end Submission.Transversality
