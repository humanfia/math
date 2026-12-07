import Submission.Scalar

open scoped InnerProductSpace

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

open LeanEval.Analysis

noncomputable section

/-- A bounded Pexider equation on a group has no nonconstant one-variable
part. Boundedness is used only along powers of a single group element. -/
theorem pexider_left_eq_const_of_bounded
    {G : Type*} [Group G] (A E D : G → ℝ)
    (hpex : ∀ p q, A q + E (p * q) = D p)
    (M : ℝ) (hA : ∀ q, |A q| ≤ M) :
    ∀ q, A q = A 1 := by
  have hadd (p q : G) :
      A 1 - A (p * q) = (A 1 - A p) + (A 1 - A q) := by
    have hpq := hpex p q
    have hp := hpex 1 p
    have hpq1 := hpex 1 (p * q)
    have hp1 := hpex p 1
    rw [one_mul] at hp hpq1
    rw [mul_one] at hp1
    linarith
  intro q
  have hpow (n : ℕ) :
      A 1 - A (q ^ ((2 : ℕ) ^ n)) =
        (2 : ℝ) ^ n * (A 1 - A q) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, pow_mul, pow_two, hadd, ih]
        rw [pow_succ]
        ring
  have hbound (n : ℕ) :
      |(2 : ℝ) ^ n * (A 1 - A q)| ≤ 2 * M := by
    rw [← hpow]
    calc
      |A 1 - A (q ^ ((2 : ℕ) ^ n))| ≤
          |A 1| + |A (q ^ ((2 : ℕ) ^ n))| := abs_sub _ _
      _ ≤ 2 * M := by
        linarith [hA 1, hA (q ^ ((2 : ℕ) ^ n))]
  have hz := eq_zero_of_abs_two_pow_mul_le (A 1 - A q) (2 * M) hbound
  linarith

/-- The scalar lemma extracted from the balanced three-edge relation. -/
theorem balanced_cocycle_middle_eq_zero
    (A B C : ℝ → ℝ)
    (_hA0 : A 0 = 0) (_hB0 : B 0 = 0) (_hC0 : C 0 = 0)
    (hAh : A (1 / 2) = 0) (hBh : B (1 / 2) = 0)
    (hCh : C (1 / 2) = 0)
    (hAcomp : ∀ t, 0 ≤ t → t ≤ 1 → A (1 - t) = -A t)
    (hBcomp : ∀ t, 0 ≤ t → t ≤ 1 → B (1 - t) = -B t)
    (hCcomp : ∀ t, 0 ≤ t → t ≤ 1 → C (1 - t) = -C t)
    (hbalanced : ∀ a b c,
      0 ≤ a → 0 ≤ b → 0 ≤ c →
      a ≤ 1 / 2 → b ≤ 1 / 2 → c ≤ 1 / 2 →
      a + b + c = 1 →
      B b + B c = A a + C a)
    (M : ℝ) (hbound : ∀ t, 0 ≤ t → t ≤ 1 → |B t| ≤ M) :
    ∀ t, 0 ≤ t → t ≤ 1 → B t = 0 := by
  have hreflect (t : ℝ) (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2) :
      B (1 / 2 - t) = -B t := by
    have h := hbalanced (1 / 2) t (1 / 2 - t)
      (by norm_num) ht₀ (by linarith)
      (by norm_num) hth (by linarith) (by ring)
    rw [hAh, hCh] at h
    linarith
  have haxis (t : ℝ) (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2) :
      B t = -A t - C t := by
    have h := hbalanced t (1 / 2) (1 / 2 - t)
      ht₀ (by norm_num) (by linarith)
      hth (by norm_num) (by linarith) (by ring)
    rw [hBh, hreflect t ht₀ hth] at h
    linarith
  have hadd (x y : ℝ) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
      (hxh : x ≤ 1 / 2) (hyh : y ≤ 1 / 2) :
      B (x + y) = B x + B y := by
    by_cases hsum : x + y ≤ 1 / 2
    · have h := hbalanced (x + y) (1 / 2 - x) (1 / 2 - y)
        (by positivity) (by linarith) (by linarith)
        hsum (by linarith) (by linarith) (by ring)
      rw [hreflect x hx₀ hxh, hreflect y hy₀ hyh] at h
      rw [haxis (x + y) (by positivity) hsum]
      linarith
    · have hs₀ : 0 ≤ 1 - (x + y) := by linarith
      have hsh : 1 - (x + y) ≤ 1 / 2 := by linarith
      have h := hbalanced (1 - (x + y)) x y
        hs₀ hx₀ hy₀ hsh hxh hyh (by ring)
      have hcompA := hAcomp (x + y) (by positivity) (by linarith)
      have hcompB := hBcomp (x + y) (by positivity) (by linarith)
      have hcompC := hCcomp (x + y) (by positivity) (by linarith)
      have haxis' := haxis (1 - (x + y)) hs₀ hsh
      linarith
  have hperiod (t : ℝ) (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2) :
      B (1 / 2 + t) = B t := by
    have hc := hBcomp (1 / 2 + t) (by linarith) (by linarith)
    have hr := hreflect t ht₀ hth
    rw [show 1 - (1 / 2 + t) = 1 / 2 - t by ring] at hc
    linarith
  let T : ℝ → ℝ :=
    fun t ↦ if t ≤ 1 / 4 then 2 * t else 2 * t - 1 / 2
  have hT (t : ℝ) (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2) :
      0 ≤ T t ∧ T t ≤ 1 / 2 := by
    dsimp [T]
    split_ifs with ht <;> constructor <;> linarith
  have hstep (t : ℝ) (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2) :
      B (T t) = 2 * B t := by
    have hdouble := hadd t t ht₀ ht₀ hth hth
    dsimp [T]
    split_ifs with ht
    · simpa only [two_mul] using hdouble
    · have hp := hperiod (2 * t - 1 / 2) (by linarith) (by linarith)
      rw [show 1 / 2 + (2 * t - 1 / 2) = t + t by ring] at hp
      rw [← hp]
      simpa only [two_mul] using hdouble
  have hhalf (t : ℝ) (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2) : B t = 0 := by
    apply eq_zero_of_abs_two_pow_mul_le (B t) M
    intro n
    let u : ℕ → ℝ := fun k ↦ (T^[k]) t
    have hu (k : ℕ) : 0 ≤ u k ∧ u k ≤ 1 / 2 := by
      induction k with
      | zero =>
          simpa [u] using And.intro ht₀ hth
      | succ k ih =>
          simpa [u, Function.iterate_succ_apply'] using hT (u k) ih.1 ih.2
    have hvalue (k : ℕ) : B (u k) = (2 : ℝ) ^ k * B t := by
      induction k with
      | zero => simp [u]
      | succ k ih =>
          rw [show u (k + 1) = T (u k) by
            simp [u, Function.iterate_succ_apply'],
            hstep (u k) (hu k).1 (hu k).2, ih, pow_succ]
          ring
    rw [← hvalue]
    exact hbound (u n) (hu n).1 (by linarith [(hu n).2])
  intro t ht₀ ht₁
  by_cases hth : t ≤ 1 / 2
  · exact hhalf t ht₀ hth
  · have htc : 0 ≤ 1 - t := by linarith
    have htch : 1 - t ≤ 1 / 2 := by linarith
    have hz := hhalf (1 - t) htc htch
    rw [hBcomp t ht₀ ht₁] at hz
    linarith

/-- The defect at half the total energy of two ordered coordinate axes. -/
noncomputable def frameEdgeHalf {ι : Type v}
    (f : SphereFrameFunction.{u, v} H)
    (b : HilbertBasis ι ℂ H) (i j : ι) (t : ℝ) : ℝ :=
  frameDefect f
    (((Real.sqrt (t / 2) : ℝ) : ℂ) • b i)
    (((Real.sqrt ((1 - t) / 2) : ℝ) : ℂ) • b j)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem basis_smul_inner_zero {ι : Type v}
    (b : HilbertBasis ι ℂ H) {i j : ι} (hij : i ≠ j) (x y : ℂ) :
    inner ℂ (x • b i) (y • b j) = 0 := by
  classical
  simp [orthonormal_iff_ite.mp b.orthonormal i j, hij]

/-- On a balanced coefficient frame, the phase on one right-cone edge can
be moved arbitrarily. -/
theorem balanced_edge_phase_orbit {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {a c t : ℝ}
    (ha₀ : 0 ≤ a) (hc₀ : 0 ≤ c) (ht₀ : 0 ≤ t)
    (ha₁ : a ≤ 1 / 2) (hc₁ : c ≤ 1 / 2) (ht₁ : t ≤ 1 / 2)
    (hsum : a + t + c = 1) :
    ∃ x y : ℂ,
      ‖x‖ ^ 2 = t / 2 ∧ ‖y‖ ^ 2 = (1 - t) / 2 ∧
      ∀ z : Circle,
        frameDefect f (((z : ℂ) * x) • b i₁) (y • b i₂) =
          frameDefect f (x • b i₁) (y • b i₂) := by
  classical
  obtain ⟨d, hd0, hd10, hd11, hd12, hd20, hd21, hd22⟩ :=
    exists_balanced_coefficient_basis ha₀ ht₀ hc₀ ha₁ ht₁ hc₁ hsum
  obtain ⟨d', hd'0, hd'10, hd'11, hd'12, hd'20, hd'21, hd'22⟩ :=
    exists_balanced_coefficient_basis ht₀ hc₀ ha₀ ht₁ hc₁ ha₁ (by linarith)
  let dcyc : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
    fun j ↦ cycleCoordinates3 (d' j)
  have hdcyc : Orthonormal ℂ dcyc := by
    simpa only [dcyc] using orthonormal_cycleCoordinates3 d'
  have hfirst : d 0 = dcyc 0 := by
    rw [hd0]
    simp only [dcyc, hd'0]
    ext i
    fin_cases i <;> simp [cycleCoordinates3]
  have hdc10 : ‖dcyc 1 0‖ ^ 2 = (1 - c) / 2 := by
    simpa [dcyc] using hd'12
  have hdc11 : ‖dcyc 1 1‖ ^ 2 = 1 / 2 := by
    simpa [dcyc] using hd'10
  have hdc12 : ‖dcyc 1 2‖ ^ 2 = c / 2 := by
    simpa [dcyc] using hd'11
  have hdc20 : ‖dcyc 2 0‖ ^ 2 = (1 - t) / 2 := by
    simpa [dcyc] using hd'22
  have hdc21 : ‖dcyc 2 1‖ ^ 2 = t / 2 := by
    simpa [dcyc] using hd'20
  have hdc22 : ‖dcyc 2 2‖ ^ 2 = 1 / 2 := by
    simpa [dcyc] using hd'21
  have hunit (z : Circle) :
      starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    norm_cast
    exact Circle.normSq_coe z
  let A : Circle → ℝ := fun z ↦
    frameDefect f (((z : ℂ) * d 1 1) • b i₁) ((d 1 2) • b i₂)
  let B : Circle → ℝ := fun z ↦
    frameDefect f (((z : ℂ) * d 2 0) • b i₀) ((d 2 2) • b i₂)
  let C : Circle → ℝ := fun z ↦
    frameDefect f (((z : ℂ) * dcyc 1 0) • b i₀)
      ((dcyc 1 2) • b i₂)
  let D : Circle → ℝ := fun z ↦
    frameDefect f (((z : ℂ) * dcyc 2 0) • b i₀)
      ((dcyc 2 1) • b i₁)
  have hpex (p q : Circle) : A q + (B (p * q) - C (p * q)) = D p := by
    let s : Fin 3 → ℂ := ![((p * q : Circle) : ℂ), (q : ℂ), 1]
    have hs (i : Fin 3) : starRingEnd ℂ (s i) * s i = 1 := by
      fin_cases i
      · simpa [s] using hunit (p * q)
      · simpa [s] using hunit q
      · simp [s]
    let dt : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
      fun j ↦ coordinateTwist3 s (d j)
    let dct : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
      fun j ↦ coordinateTwist3 s (dcyc j)
    have hdt : Orthonormal ℂ dt := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [dt]
      rw [inner_coordinateTwist3 s hs]
      exact orthonormal_iff_ite.mp d.orthonormal i j
    have hdct : Orthonormal ℂ dct := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [dct]
      rw [inner_coordinateTwist3 s hs]
      exact orthonormal_iff_ite.mp hdcyc i j
    have hsumd :=
      sum_signResidual3_orthonormal f b i₀ i₁ i₂ h01 h02 h12 dt hdt
    have hsumdc :=
      sum_signResidual3_orthonormal f b i₀ i₁ i₂ h01 h02 h12 dct hdct
    have hrow0 :
        signResidual3 (frameQuadratic f)
            ((dt 0 0) • b i₀) ((dt 0 1) • b i₁) ((dt 0 2) • b i₂) =
          signResidual3 (frameQuadratic f)
            ((dct 0 0) • b i₀) ((dct 0 1) • b i₁) ((dct 0 2) • b i₂) := by
      rw [show dt 0 = dct 0 by simp only [dt, dct, hfirst]]
    have htrade :
        signResidual3 (frameQuadratic f)
              ((dt 1 0) • b i₀) ((dt 1 1) • b i₁) ((dt 1 2) • b i₂) +
            signResidual3 (frameQuadratic f)
              ((dt 2 0) • b i₀) ((dt 2 1) • b i₁) ((dt 2 2) • b i₂) =
          signResidual3 (frameQuadratic f)
              ((dct 1 0) • b i₀) ((dct 1 1) • b i₁) ((dct 1 2) • b i₂) +
            signResidual3 (frameQuadratic f)
              ((dct 2 0) • b i₀) ((dct 2 1) • b i₁) ((dct 2 2) • b i₂) := by
      rw [Fin.sum_univ_three] at hsumd hsumdc
      linarith
    have hnorm_dt (j i : Fin 3) : ‖dt j i‖ = ‖d j i‖ := by
      simp only [dt, coordinateTwist3, PiLp.toLp_apply, norm_mul]
      rw [show ‖s i‖ = 1 by
        fin_cases i <;> simp [s]]
      simp
    have hnorm_dct (j i : Fin 3) : ‖dct j i‖ = ‖dcyc j i‖ := by
      simp only [dct, coordinateTwist3, PiLp.toLp_apply, norm_mul]
      rw [show ‖s i‖ = 1 by
        fin_cases i <;> simp [s]]
      simp
    have hr1 :
        signResidual3 (frameQuadratic f)
            ((dt 1 0) • b i₀) ((dt 1 1) • b i₁) ((dt 1 2) • b i₂) =
          A q / 2 := by
      rw [signResidual3_of_orthogonal_norm_add_first f hdim
        (basis_smul_inner_zero b h01 _ _)
        (basis_smul_inner_zero b h02 _ _)
        (basis_smul_inner_zero b h12 _ _)]
      · simp [A, dt, coordinateTwist3, s]
      · simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one, hnorm_dt]
        rw [hd10, hd11, hd12]
        ring
    have hr2 :
        signResidual3 (frameQuadratic f)
            ((dt 2 0) • b i₀) ((dt 2 1) • b i₁) ((dt 2 2) • b i₂) =
          B (p * q) / 2 := by
      rw [signResidual3_of_orthogonal_norm_add f hdim
        (basis_smul_inner_zero b h01 _ _)
        (basis_smul_inner_zero b h02 _ _)
        (basis_smul_inner_zero b h12 _ _)]
      · simp [B, dt, coordinateTwist3, s]
      · simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one, hnorm_dt]
        rw [hd20, hd21, hd22]
        ring
    have hrc1 :
        signResidual3 (frameQuadratic f)
            ((dct 1 0) • b i₀) ((dct 1 1) • b i₁) ((dct 1 2) • b i₂) =
          C (p * q) / 2 := by
      rw [signResidual3_of_orthogonal_norm_add f hdim
        (basis_smul_inner_zero b h01 _ _)
        (basis_smul_inner_zero b h02 _ _)
        (basis_smul_inner_zero b h12 _ _)]
      · simp [C, dct, coordinateTwist3, s]
      · simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one, hnorm_dct]
        rw [hdc10, hdc11, hdc12]
        ring
    have hrc2 :
        signResidual3 (frameQuadratic f)
            ((dct 2 0) • b i₀) ((dct 2 1) • b i₁) ((dct 2 2) • b i₂) =
          D p / 2 := by
      rw [signResidual3_of_orthogonal_norm_add_third f hdim
        (basis_smul_inner_zero b h01 _ _)
        (basis_smul_inner_zero b h02 _ _)
        (basis_smul_inner_zero b h12 _ _)]
      · have hscale := frameDefect_smul f (q : ℂ)
          (((p : ℂ) * dcyc 2 0) • b i₀) ((dcyc 2 1) • b i₁)
        rw [Circle.norm_coe, one_pow, one_mul] at hscale
        simpa [D, dct, coordinateTwist3, s, smul_smul, mul_assoc,
          mul_comm, mul_left_comm] using hscale
      · simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one, hnorm_dct]
        rw [hdc20, hdc21, hdc22]
        ring
    rw [hr1, hr2, hrc1, hrc2] at htrade
    linarith
  have hAbound (z : Circle) : |A z| ≤ 2 := by
    refine (abs_frameDefect_le f
      (((z : ℂ) * d 1 1) • b i₁) ((d 1 2) • b i₂)).trans_eq ?_
    simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one, norm_mul,
      Circle.norm_coe, one_mul, hd11, hd12]
    ring
  have hAconst := pexider_left_eq_const_of_bounded
    A (fun z ↦ B z - C z) D hpex 2 hAbound
  refine ⟨d 1 1, d 1 2, hd11, hd12, ?_⟩
  intro z
  simpa [A] using hAconst z

/-- On the small half-energy edge, the defect depends only on the two
coefficient norms. -/
theorem frameDefect_phase_independent_half {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2)
    {α β : ℂ} (hα : ‖α‖ ^ 2 = t / 2)
    (hβ : ‖β‖ ^ 2 = (1 - t) / 2) :
    frameDefect f (α • b i₁) (β • b i₂) =
      frameEdgeHalf f b i₁ i₂ t := by
  have hc₀ : 0 ≤ 1 / 2 - t := by linarith
  have hc₁ : 1 / 2 - t ≤ 1 / 2 := by linarith
  obtain ⟨x, y, hx, hy, horbit⟩ :=
    balanced_edge_phase_orbit f hdim b i₀ i₁ i₂ h01 h02 h12
      (a := 1 / 2) (t := t) (c := 1 / 2 - t)
      (by norm_num) (by linarith) ht₀
      (by norm_num) (by linarith) hth (by ring)
  by_cases ht : t = 0
  · subst t
    have hα0 : α = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg α])
    have hx0 : x = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg x])
    subst α
    subst x
    simp [frameEdgeHalf]
  have htpos : 0 < t := lt_of_le_of_ne ht₀ (Ne.symm ht)
  have hxpos : 0 < ‖x‖ := by
    have hs : 0 < ‖x‖ ^ 2 := by
      rw [hx]
      linarith
    nlinarith [norm_nonneg x]
  have hypos : 0 < ‖y‖ := by
    have hs : 0 < ‖y‖ ^ 2 := by
      rw [hy]
      linarith
    nlinarith [norm_nonneg y]
  have hαpos : 0 < ‖α‖ := by
    have hs : 0 < ‖α‖ ^ 2 := by
      rw [hα]
      linarith
    nlinarith [norm_nonneg α]
  have hβpos : 0 < ‖β‖ := by
    have hs : 0 < ‖β‖ ^ 2 := by
      rw [hβ]
      linarith
    nlinarith [norm_nonneg β]
  have hxα : ‖x‖ = ‖α‖ := by
    nlinarith [norm_nonneg x, norm_nonneg α]
  have hyβ : ‖y‖ = ‖β‖ := by
    nlinarith [norm_nonneg y, norm_nonneg β]
  have hcompare (a d : ℂ)
      (ha : ‖a‖ = ‖x‖) (hd : ‖d‖ = ‖y‖) :
      frameDefect f (a • b i₁) (d • b i₂) =
        frameDefect f (x • b i₁) (y • b i₂) := by
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hxpos)
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hypos)
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp <| by
      rw [ha]
      exact ne_of_gt hxpos
    have hd0 : d ≠ 0 := norm_ne_zero_iff.mp <| by
      rw [hd]
      exact ne_of_gt hypos
    let phase : Circle :=
      ⟨d / y, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, hd, div_self (ne_of_gt hypos)])⟩
    have hphasey : (phase : ℂ) * y = d := by
      dsimp [phase]
      field_simp
    have hphasex0 : (phase : ℂ) * x ≠ 0 :=
      mul_ne_zero (Circle.coe_ne_zero phase) hx0
    let z : Circle :=
      ⟨a / ((phase : ℂ) * x), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, norm_mul, Circle.norm_coe, one_mul, ha,
          div_self (ne_of_gt hxpos)])⟩
    have hzx : (phase : ℂ) * ((z : ℂ) * x) = a := by
      dsimp [z]
      field_simp
    have horbit' := horbit z
    have hscale := frameDefect_smul f (phase : ℂ)
      (((z : ℂ) * x) • b i₁) (y • b i₂)
    rw [Circle.norm_coe, one_pow, one_mul] at hscale
    calc
      frameDefect f (a • b i₁) (d • b i₂) =
          frameDefect f
            ((phase : ℂ) • (((z : ℂ) * x) • b i₁))
            ((phase : ℂ) • (y • b i₂)) := by
              simp only [smul_smul]
              rw [hzx, hphasey]
      _ = frameDefect f (((z : ℂ) * x) • b i₁) (y • b i₂) := hscale
      _ = frameDefect f (x • b i₁) (y • b i₂) := horbit'
  have hleft := hcompare α β hxα.symm hyβ.symm
  have hsqrtα :
      ‖(((Real.sqrt (t / 2) : ℝ) : ℂ))‖ = ‖x‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsquare := Real.sq_sqrt (by positivity : 0 ≤ t / 2)
    nlinarith [Real.sqrt_nonneg (t / 2), norm_nonneg x]
  have hsqrtβ :
      ‖(((Real.sqrt ((1 - t) / 2) : ℝ) : ℂ))‖ = ‖y‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsquare := Real.sq_sqrt (by linarith : 0 ≤ (1 - t) / 2)
    nlinarith [Real.sqrt_nonneg ((1 - t) / 2), norm_nonneg y]
  exact hleft.trans (hcompare _ _ hsqrtα hsqrtβ).symm

theorem frameDefect_phase_independent_half_zero_two {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2)
    {α β : ℂ} (hα : ‖α‖ ^ 2 = t / 2)
    (hβ : ‖β‖ ^ 2 = (1 - t) / 2) :
    frameDefect f (α • b i₀) (β • b i₂) =
      frameEdgeHalf f b i₀ i₂ t :=
  frameDefect_phase_independent_half f hdim b i₁ i₀ i₂
    (Ne.symm h01) h12 h02 ht₀ hth hα hβ

theorem frameDefect_phase_independent_half_zero_one {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (hth : t ≤ 1 / 2)
    {α β : ℂ} (hα : ‖α‖ ^ 2 = t / 2)
    (hβ : ‖β‖ ^ 2 = (1 - t) / 2) :
    frameDefect f (α • b i₀) (β • b i₁) =
      frameEdgeHalf f b i₀ i₁ t :=
  frameDefect_phase_independent_half f hdim b i₂ i₀ i₁
    (Ne.symm h02) (Ne.symm h12) h01 ht₀ hth hα hβ

/-- Comparing two balanced coefficient bases gives the three-edge scalar
cocycle relation. -/
theorem frameEdgeHalf_balanced {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {a c t : ℝ}
    (ha₀ : 0 ≤ a) (hc₀ : 0 ≤ c) (ht₀ : 0 ≤ t)
    (ha₁ : a ≤ 1 / 2) (hc₁ : c ≤ 1 / 2) (ht₁ : t ≤ 1 / 2)
    (hsum : a + t + c = 1) :
    frameEdgeHalf f b i₀ i₂ t + frameEdgeHalf f b i₀ i₂ c =
      -frameEdgeHalf f b i₁ i₂ a - frameEdgeHalf f b i₀ i₁ a := by
  classical
  obtain ⟨d, hd0, hd10, hd11, hd12, hd20, hd21, hd22⟩ :=
    exists_balanced_coefficient_basis ht₀ ha₀ hc₀ ht₁ ha₁ hc₁ (by linarith)
  obtain ⟨d', hd'0, hd'10, hd'11, hd'12, hd'20, hd'21, hd'22⟩ :=
    exists_balanced_coefficient_basis ha₀ hc₀ ht₀ ha₁ hc₁ ht₁ (by linarith)
  let dcyc : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
    fun j ↦ cycleCoordinates3 (d' j)
  have hdcyc : Orthonormal ℂ dcyc := by
    simpa only [dcyc] using orthonormal_cycleCoordinates3 d'
  have hfirst : d 0 = dcyc 0 := by
    rw [hd0]
    simp only [dcyc, hd'0]
    ext i
    fin_cases i <;> simp [cycleCoordinates3]
  have hdc10 : ‖dcyc 1 0‖ ^ 2 = (1 - c) / 2 := by
    simpa [dcyc] using hd'12
  have hdc11 : ‖dcyc 1 1‖ ^ 2 = 1 / 2 := by
    simpa [dcyc] using hd'10
  have hdc12 : ‖dcyc 1 2‖ ^ 2 = c / 2 := by
    simpa [dcyc] using hd'11
  have hdc20 : ‖dcyc 2 0‖ ^ 2 = (1 - a) / 2 := by
    simpa [dcyc] using hd'22
  have hdc21 : ‖dcyc 2 1‖ ^ 2 = a / 2 := by
    simpa [dcyc] using hd'20
  have hdc22 : ‖dcyc 2 2‖ ^ 2 = 1 / 2 := by
    simpa [dcyc] using hd'21
  have hsumd :=
    sum_signResidual3_orthonormalBasis f b i₀ i₁ i₂ h01 h02 h12 d
  have hsumdc :=
    sum_signResidual3_orthonormal f b i₀ i₁ i₂ h01 h02 h12 dcyc hdcyc
  have htrade :
      signResidual3 (frameQuadratic f)
            ((d 1 0) • b i₀) ((d 1 1) • b i₁) ((d 1 2) • b i₂) +
          signResidual3 (frameQuadratic f)
            ((d 2 0) • b i₀) ((d 2 1) • b i₁) ((d 2 2) • b i₂) =
        signResidual3 (frameQuadratic f)
            ((dcyc 1 0) • b i₀) ((dcyc 1 1) • b i₁)
              ((dcyc 1 2) • b i₂) +
          signResidual3 (frameQuadratic f)
            ((dcyc 2 0) • b i₀) ((dcyc 2 1) • b i₁)
              ((dcyc 2 2) • b i₂) := by
    have hrow0 :
        signResidual3 (frameQuadratic f)
            ((d 0 0) • b i₀) ((d 0 1) • b i₁) ((d 0 2) • b i₂) =
          signResidual3 (frameQuadratic f)
            ((dcyc 0 0) • b i₀) ((dcyc 0 1) • b i₁)
              ((dcyc 0 2) • b i₂) := by
      rw [hfirst]
    rw [Fin.sum_univ_three] at hsumd hsumdc
    linarith
  have hr1 :
      signResidual3 (frameQuadratic f)
          ((d 1 0) • b i₀) ((d 1 1) • b i₁) ((d 1 2) • b i₂) =
        frameDefect f ((d 1 1) • b i₁) ((d 1 2) • b i₂) / 2 := by
    apply signResidual3_of_orthogonal_norm_add_first f hdim
      (basis_smul_inner_zero b h01 _ _)
      (basis_smul_inner_zero b h02 _ _)
      (basis_smul_inner_zero b h12 _ _)
    simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one]
    rw [hd10, hd11, hd12]
    ring
  have hr2 :
      signResidual3 (frameQuadratic f)
          ((d 2 0) • b i₀) ((d 2 1) • b i₁) ((d 2 2) • b i₂) =
        frameDefect f ((d 2 0) • b i₀) ((d 2 2) • b i₂) / 2 := by
    apply signResidual3_of_orthogonal_norm_add f hdim
      (basis_smul_inner_zero b h01 _ _)
      (basis_smul_inner_zero b h02 _ _)
      (basis_smul_inner_zero b h12 _ _)
    simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one]
    rw [hd20, hd21, hd22]
    ring
  have hrc1 :
      signResidual3 (frameQuadratic f)
          ((dcyc 1 0) • b i₀) ((dcyc 1 1) • b i₁)
            ((dcyc 1 2) • b i₂) =
        frameDefect f ((dcyc 1 0) • b i₀) ((dcyc 1 2) • b i₂) / 2 := by
    apply signResidual3_of_orthogonal_norm_add f hdim
      (basis_smul_inner_zero b h01 _ _)
      (basis_smul_inner_zero b h02 _ _)
      (basis_smul_inner_zero b h12 _ _)
    simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one]
    rw [hdc10, hdc11, hdc12]
    ring
  have hrc2 :
      signResidual3 (frameQuadratic f)
          ((dcyc 2 0) • b i₀) ((dcyc 2 1) • b i₁)
            ((dcyc 2 2) • b i₂) =
        frameDefect f ((dcyc 2 0) • b i₀) ((dcyc 2 1) • b i₁) / 2 := by
    apply signResidual3_of_orthogonal_norm_add_third f hdim
      (basis_smul_inner_zero b h01 _ _)
      (basis_smul_inner_zero b h02 _ _)
      (basis_smul_inner_zero b h12 _ _)
    simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one]
    rw [hdc20, hdc21, hdc22]
    ring
  have hphase12 :
      frameDefect f ((d 1 1) • b i₁) ((d 1 2) • b i₂) =
        frameEdgeHalf f b i₁ i₂ a :=
    frameDefect_phase_independent_half f hdim b i₀ i₁ i₂
      h01 h02 h12 ha₀ ha₁ hd11 hd12
  have hphase02 :
      frameDefect f ((d 2 0) • b i₀) ((d 2 2) • b i₂) =
        frameEdgeHalf f b i₀ i₂ t :=
    frameDefect_phase_independent_half_zero_two f hdim b i₀ i₁ i₂
      h01 h02 h12 ht₀ ht₁ hd20 hd22
  have hphasec :
      frameDefect f ((dcyc 1 0) • b i₀) ((dcyc 1 2) • b i₂) =
        -frameEdgeHalf f b i₀ i₂ c := by
    have hswap := frameDefect_rotation_complex_coeff_swap'
      f b i₀ i₂ h02 (dcyc 1 0) (dcyc 1 2)
    have hsmall :
        frameDefect f
            ((starRingEnd ℂ (dcyc 1 2)) • b i₀)
            ((starRingEnd ℂ (dcyc 1 0)) • b i₂) =
          frameEdgeHalf f b i₀ i₂ c := by
      apply frameDefect_phase_independent_half_zero_two
        f hdim b i₀ i₁ i₂ h01 h02 h12 hc₀ hc₁
      · simpa only [starRingEnd_apply, norm_star] using hdc12
      · simpa only [starRingEnd_apply, norm_star] using hdc10
    linarith
  have hphasea :
      frameDefect f ((dcyc 2 0) • b i₀) ((dcyc 2 1) • b i₁) =
        -frameEdgeHalf f b i₀ i₁ a := by
    have hswap := frameDefect_rotation_complex_coeff_swap'
      f b i₀ i₁ h01 (dcyc 2 0) (dcyc 2 1)
    have hsmall :
        frameDefect f
            ((starRingEnd ℂ (dcyc 2 1)) • b i₀)
            ((starRingEnd ℂ (dcyc 2 0)) • b i₁) =
          frameEdgeHalf f b i₀ i₁ a := by
      apply frameDefect_phase_independent_half_zero_one
        f hdim b i₀ i₁ i₂ h01 h02 h12 ha₀ ha₁
      · simpa only [starRingEnd_apply, norm_star] using hdc21
      · simpa only [starRingEnd_apply, norm_star] using hdc20
    linarith
  rw [hr1, hr2, hrc1, hrc2, hphase12, hphase02, hphasec, hphasea] at htrade
  linarith

/-- The half-energy defect vanishes on the middle edge of every ordered
orthonormal coordinate triple. -/
theorem frameEdgeHalf_zero {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∀ t, 0 ≤ t → t ≤ 1 → frameEdgeHalf f b i₀ i₂ t = 0 := by
  let A : ℝ → ℝ := fun t ↦ -frameEdgeHalf f b i₁ i₂ t
  let B : ℝ → ℝ := fun t ↦ frameEdgeHalf f b i₀ i₂ t
  let C : ℝ → ℝ := fun t ↦ -frameEdgeHalf f b i₀ i₁ t
  have hzero (i j : ι) : frameEdgeHalf f b i j 0 = 0 := by
    simp [frameEdgeHalf]
  have hhalf (i j : ι) (hij : i ≠ j) :
      frameEdgeHalf f b i j (1 / 2) = 0 := by
    apply frameDefect_eq_zero_of_orthogonal_of_norm_eq f hdim
    · exact basis_smul_inner_zero b hij _ _
    · simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
  have hcomp (i j : ι) (hij : i ≠ j)
      (t : ℝ) (_ht₀ : 0 ≤ t) (_ht₁ : t ≤ 1) :
      frameEdgeHalf f b i j (1 - t) = -frameEdgeHalf f b i j t := by
    have hswap := frameDefect_rotation_coeff_swap' f b i j hij
      (Real.sqrt ((1 - t) / 2)) (Real.sqrt (t / 2))
    have hsum :
        frameEdgeHalf f b i j (1 - t) +
          frameEdgeHalf f b i j t = 0 := by
      simpa only [frameEdgeHalf, show 1 - (1 - t) = t by ring] using hswap
    linarith
  have hbound (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : |B t| ≤ 2 := by
    have hsqt := Real.sq_sqrt (by positivity : 0 ≤ t / 2)
    have hsqc := Real.sq_sqrt (by linarith : 0 ≤ (1 - t) / 2)
    refine (abs_frameDefect_le f
      ((((Real.sqrt (t / 2) : ℝ) : ℂ)) • b i₀)
      ((((Real.sqrt ((1 - t) / 2) : ℝ) : ℂ)) • b i₂)).trans_eq ?_
    simp only [norm_smul, b.orthonormal.norm_eq_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  have hbalanced (a t c : ℝ)
      (ha₀ : 0 ≤ a) (ht₀ : 0 ≤ t) (hc₀ : 0 ≤ c)
      (ha₁ : a ≤ 1 / 2) (ht₁ : t ≤ 1 / 2) (hc₁ : c ≤ 1 / 2)
      (hsum : a + t + c = 1) :
      B t + B c = A a + C a := by
    simpa [A, B, C, sub_eq_add_neg] using
      frameEdgeHalf_balanced f hdim b i₀ i₁ i₂ h01 h02 h12
        ha₀ hc₀ ht₀ ha₁ hc₁ ht₁ hsum
  have hvanish := balanced_cocycle_middle_eq_zero A B C
    (by simp [A, hzero]) (by simp [B, hzero]) (by simp [C, hzero])
    (by
      dsimp [A]
      rw [hhalf i₁ i₂ h12]
      simp)
    (by
      dsimp [B]
      rw [hhalf i₀ i₂ h02])
    (by
      dsimp [C]
      rw [hhalf i₀ i₁ h01]
      simp)
    (by
      intro t ht₀ ht₁
      simp only [A]
      rw [hcomp i₁ i₂ h12 t ht₀ ht₁])
    (hcomp i₀ i₂ h02)
    (by
      intro t ht₀ ht₁
      simp only [C]
      rw [hcomp i₀ i₁ h01 t ht₀ ht₁])
    hbalanced 2 hbound
  simpa [B] using hvanish

/-- The quadratic defect vanishes on every orthogonal pair. -/
theorem frameDefect_eq_zero_of_orthogonal
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    {x y : H} (hxy : inner ℂ x y = 0) :
    frameDefect f x y = 0 := by
  have hsmall {a d : H} (had : inner ℂ a d = 0)
      (hnorm : ‖a‖ ≤ ‖d‖) :
      frameDefect f a d = 0 := by
    by_cases ha0 : a = 0
    · subst a
      simp
    by_cases hd0 : d = 0
    · subst d
      simp
    have hanorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
    have hdnorm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
    let a₀ : H := ((‖a‖ : ℂ)⁻¹) • a
    let d₀ : H := ((‖d‖ : ℂ)⁻¹) • d
    have ha₀ : ‖a₀‖ = 1 := by simp [a₀, norm_smul, hanorm]
    have hd₀ : ‖d₀‖ = 1 := by simp [d₀, norm_smul, hdnorm]
    have had₀ : inner ℂ a₀ d₀ = 0 := by simp [a₀, d₀, had]
    obtain ⟨p, hp, hp0, hp1⟩ :=
      exists_orthonormalTriple_of_pair hdim ha₀ hd₀ had₀
    let b : HilbertBasis (LiftedTripleGSIndex.{u, v} p) ℂ H :=
      hilbertBasisWithTriple p
    let idx (i : Fin 3) : LiftedTripleGSIndex.{u, v} p :=
      tripleIndex p hp i
    have hbidx (i : Fin 3) :
        b (idx i) = p i := by
      change hilbertBasisWithTriple p (tripleIndex p hp i) = p i
      exact hilbertBasisWithTriple_tripleIndex p hp i
    have hidx {i j : Fin 3} (hij : i ≠ j) : idx i ≠ idx j := by
      intro h
      have hpij : p i = p j := by rw [← hbidx i, ← hbidx j, h]
      have horth := hp.2 hij
      change inner ℂ (p i) (p j) = 0 at horth
      rw [hpij, inner_self_eq_norm_sq_to_K, hp.1 j] at horth
      norm_num at horth
    let i₀ := idx 0
    let i₁ := idx 2
    let i₂ := idx 1
    have h01 : i₀ ≠ i₁ := hidx (by decide)
    have h02 : i₀ ≠ i₂ := hidx (by decide)
    have h12 : i₁ ≠ i₂ := hidx (by decide)
    have hb0 : b i₀ = a₀ := by
      rw [show b i₀ = p 0 by exact hbidx 0, hp0]
    have hb2 : b i₂ = d₀ := by
      rw [show b i₂ = p 1 by exact hbidx 1, hp1]
    let E : ℝ := ‖a‖ ^ 2 + ‖d‖ ^ 2
    have hEpos : 0 < E := by
      dsimp [E]
      positivity
    let r : ℝ := Real.sqrt (2 * E)
    have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr0 : r ≠ 0 := ne_of_gt hrpos
    have hr2 : r ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
    let t : ℝ := ‖a‖ ^ 2 / E
    have ht₀ : 0 ≤ t := by positivity
    have hth : t ≤ 1 / 2 := by
      dsimp [t, E]
      apply (div_le_iff₀ hEpos).2
      nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖d‖,
        mul_self_le_mul_self (norm_nonneg a) hnorm]
    have ht₁ : t ≤ 1 := hth.trans (by norm_num)
    have hedge := frameEdgeHalf_zero f hdim b i₀ i₁ i₂
      h01 h02 h12 t ht₀ ht₁
    have hαsq : (‖a‖ / r) ^ 2 = t / 2 := by
      dsimp [t]
      field_simp [hr0, ne_of_gt hEpos]
      nlinarith
    have hβsq : (‖d‖ / r) ^ 2 = (1 - t) / 2 := by
      dsimp [t, E] at *
      field_simp [hr0, ne_of_gt hEpos]
      nlinarith
    have hphase :=
      frameDefect_phase_independent_half_zero_two
        f hdim b i₀ i₁ i₂ h01 h02 h12 ht₀ hth
        (α := (((‖a‖ / r : ℝ) : ℂ)))
        (β := (((‖d‖ / r : ℝ) : ℂ)))
        (by
          simpa only [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (norm_nonneg a) hrpos.le)] using hαsq)
        (by
          simpa only [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (norm_nonneg d) hrpos.le)] using hβsq)
    rw [hb0, hb2, hedge] at hphase
    have hscale := frameDefect_smul f (r : ℂ)
      ((((‖a‖ / r : ℝ) : ℂ)) • a₀)
      ((((‖d‖ / r : ℝ) : ℂ)) • d₀)
    have hra :
        (r : ℂ) • ((((‖a‖ / r : ℝ) : ℂ)) • a₀) = a := by
      rw [smul_smul]
      have hrα : (r : ℂ) * ((‖a‖ / r : ℝ) : ℂ) = (‖a‖ : ℂ) := by
        push_cast
        field_simp [hr0]
      rw [hrα]
      simp [a₀, hanorm]
    have hrd :
        (r : ℂ) • ((((‖d‖ / r : ℝ) : ℂ)) • d₀) = d := by
      rw [smul_smul]
      have hrβ : (r : ℂ) * ((‖d‖ / r : ℝ) : ℂ) = (‖d‖ : ℂ) := by
        push_cast
        field_simp [hr0]
      rw [hrβ]
      simp [d₀, hdnorm]
    rw [hra, hrd, hphase, mul_zero] at hscale
    exact hscale
  rcases le_total ‖x‖ ‖y‖ with hle | hle
  · exact hsmall hxy hle
  · have hyx : inner ℂ y x = 0 := inner_eq_zero_symm.mp hxy
    have hz := hsmall hyx hle
    rw [frameDefect_comm] at hz
    exact hz

end

end Submission.Helpers
