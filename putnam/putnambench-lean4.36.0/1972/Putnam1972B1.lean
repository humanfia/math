import Mathlib

open EuclideanGeometry Filter Topology Set MeasureTheory Metric

private lemma putnam_1972_b1_S_eq_exp (S : ℝ → ℝ)
(hS : S = fun (x : ℝ) => ∑' n : ℕ, x^n * (x - 1)^(2*n) / (Nat.factorial n))
(x : ℝ) : S x = Real.exp (x * (x - 1)^2) := by
  rw [hS, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  apply tsum_congr
  intro n
  rw [mul_pow, ← pow_mul]

private lemma putnam_1972_b1_S_ne_zero (S : ℝ → ℝ)
(hS : S = fun (x : ℝ) => ∑' n : ℕ, x^n * (x - 1)^(2*n) / (Nat.factorial n))
(x : ℝ) : S x ≠ 0 := by
  rw [putnam_1972_b1_S_eq_exp S hS x]
  exact Real.exp_ne_zero _

private lemma putnam_1972_b1_hasFPowerSeriesAt_of_hp
(S : ℝ → ℝ)
(hS : S = fun (x : ℝ) => ∑' n : ℕ, x^n * (x - 1)^(2*n) / (Nat.factorial n))
(p : ℕ → ℝ)
(hp : ∃ a : ℝ, a > 0 ∧ ∀ x ∈ ball 0 a, ∑' n : ℕ, (p n)*x^n = S x) :
    HasFPowerSeriesAt S (FormalMultilinearSeries.ofScalars ℝ p) 0 := by
  rcases hp with ⟨a, ha_pos, hp_eq⟩
  let rNN : NNReal := ⟨a / 4, le_of_lt (by linarith)⟩
  refine ⟨(rNN : ENNReal), ?_⟩
  have h_radius : (rNN : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ p).radius := by
    let x0 : ℝ := a / 2
    have hx0_ball : x0 ∈ ball (0 : ℝ) a := by
      rw [Metric.mem_ball]
      dsimp [x0]
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < a / 2)]
      linarith
    have hx0_tsum : (∑' n : ℕ, p n * x0 ^ n) = S x0 := hp_eq x0 hx0_ball
    have hx0_summable : Summable fun n : ℕ => p n * x0 ^ n := by
      by_contra hnot
      have hzero : (∑' n : ℕ, p n * x0 ^ n) = 0 := tsum_eq_zero_of_not_summable hnot
      exact putnam_1972_b1_S_ne_zero S hS x0 (by rw [← hx0_tsum, hzero])
    have hx0_norm_summable : Summable fun n : ℕ => ‖p n * x0 ^ n‖ :=
      summable_norm_iff.mpr hx0_summable
    have hratio : (rNN : ℝ) ≤ ‖x0‖ := by
      show a / 4 ≤ ‖a / 2‖
      rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a / 2)]
      linarith
    have htarget :
        Summable fun n : ℕ => ‖(FormalMultilinearSeries.ofScalars ℝ p) n‖ *
          (rNN : ℝ) ^ n := by
      refine Summable.of_nonneg_of_le (fun n => ?_) ?_ hx0_norm_summable
      · exact mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg rNN) n)
      · intro n
        have hpow : (rNN : ℝ) ^ n ≤ ‖x0‖ ^ n :=
          pow_le_pow_left₀ (NNReal.coe_nonneg rNN) hratio n
        calc
          ‖(FormalMultilinearSeries.ofScalars ℝ p) n‖ * (rNN : ℝ) ^ n =
              ‖p n‖ * (rNN : ℝ) ^ n := by
            rw [FormalMultilinearSeries.ofScalars_norm]
          _ ≤ ‖p n‖ * ‖x0‖ ^ n := by
            exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = ‖p n * x0 ^ n‖ := by
            rw [norm_mul, norm_pow]
    exact FormalMultilinearSeries.le_radius_of_summable
      (FormalMultilinearSeries.ofScalars ℝ p) htarget
  refine ⟨h_radius, ?_, ?_⟩
  · exact ENNReal.coe_pos.2 (by rw [← NNReal.coe_pos]; show (0 : ℝ) < a / 4; linarith)
  · intro y hy
    have hy_dist_small : dist y 0 < a / 4 := by
      have hyed : edist y 0 < (rNN : ENNReal) := hy
      have hynnd : nndist y 0 < rNN := edist_lt_coe.mp hyed
      exact hynnd
    have hy_ball : y ∈ ball (0 : ℝ) a := by
      rw [Metric.mem_ball]
      linarith
    have hy_tsum : (∑' n : ℕ, p n * y ^ n) = S y := hp_eq y hy_ball
    have hy_summable : Summable fun n : ℕ => p n * y ^ n := by
      by_contra hnot
      have hzero : (∑' n : ℕ, p n * y ^ n) = 0 := tsum_eq_zero_of_not_summable hnot
      exact putnam_1972_b1_S_ne_zero S hS y (by rw [← hy_tsum, hzero])
    have hy_hasSum : HasSum (fun n : ℕ => p n * y ^ n) (S y) := by
      simpa [hy_tsum] using hy_summable.hasSum
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul, mul_comm,
      mul_left_comm, mul_assoc] using hy_hasSum

private lemma sum_range_ite_zero_one_two_apply {α : Type*} [AddCommMonoid α]
    (A B C : ℕ → α) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 3),
      (if i = 0 then A i else if i = 1 then B i else if i = 2 then C i else 0)) =
      A 0 + B 1 + C 2 := by
  have hsplit :
      (fun i => (if i = 0 then A i else if i = 1 then B i else if i = 2 then C i else 0)) =
        (fun i => (if i = 0 then A i else 0) + (if i = 1 then B i else 0) +
          (if i = 2 then C i else 0)) := by
    funext i
    split_ifs <;> simp_all
  rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

private lemma cast_choose_add_two_two (m : ℕ) :
    (((m + 2).choose 2 : ℝ)) = ((m + 2 : ℝ) * (m + 1 : ℝ)) / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [Nat.choose_succ_succ]
      norm_num only [Nat.succ_eq_add_one]
      rw [Nat.cast_add, ih, Nat.choose_one_right]
      norm_num
      ring

private lemma putnam_1972_b1_q_deriv :
    deriv (fun x : ℝ => 1 - 4*x + 3*x^2) = fun x : ℝ => -4 + 6*x := by
  funext x
  have h : HasDerivAt (fun x : ℝ => 1 - 4*x + 3*x^2) (-4 + 6*x) x := by
    convert (((hasDerivAt_const x (1:ℝ)).sub
      (((hasDerivAt_const x (4:ℝ)).mul (hasDerivAt_id x)))).add
      (((hasDerivAt_const x (3:ℝ)).mul ((hasDerivAt_id x).pow 2)))) using 1
    all_goals first
      | (funext y
         simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring)
      | (simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
         norm_num <;> ring)
  exact h.deriv

private lemma putnam_1972_b1_q_deriv2 :
    deriv (deriv (fun x : ℝ => 1 - 4*x + 3*x^2)) = fun _ : ℝ => 6 := by
  rw [putnam_1972_b1_q_deriv]
  funext x
  have h : HasDerivAt (fun x : ℝ => -4 + 6*x) 6 x := by
    convert ((hasDerivAt_const x (-4:ℝ)).add
      (((hasDerivAt_const x (6:ℝ)).mul (hasDerivAt_id x)))) using 1
    all_goals first
      | (funext y
         simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring)
      | (simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
         norm_num <;> ring)
  exact h.deriv

private lemma putnam_1972_b1_q_deriv3 :
    deriv (deriv (deriv (fun x : ℝ => 1 - 4*x + 3*x^2))) = fun _ : ℝ => 0 := by
  rw [putnam_1972_b1_q_deriv2]
  funext x
  simp

private lemma putnam_1972_b1_q_iteratedDeriv_zero (i : ℕ) :
    iteratedDeriv i (fun x : ℝ => 1 - 4*x + 3*x^2) 0 =
      (if i = 0 then 1 else if i = 1 then -4 else if i = 2 then 6 else 0) := by
  rcases i with _ | _ | _ | i
  · change iteratedDeriv 0 (fun x : ℝ => 1 - 4*x + 3*x^2) 0 = 1
    simp [iteratedDeriv_zero]
  · change iteratedDeriv 1 (fun x : ℝ => 1 - 4*x + 3*x^2) 0 = -4
    rw [iteratedDeriv_succ', putnam_1972_b1_q_deriv]
    norm_num
  · change iteratedDeriv 2 (fun x : ℝ => 1 - 4*x + 3*x^2) 0 = 6
    rw [iteratedDeriv_succ']
    rw [show iteratedDeriv 1 (deriv fun x : ℝ => 1 - 4*x + 3*x^2) 0 =
      deriv (deriv fun x : ℝ => 1 - 4*x + 3*x^2) 0 by simp [iteratedDeriv_succ']]
    rw [putnam_1972_b1_q_deriv2]
  · change iteratedDeriv (i + 3) (fun x : ℝ => 1 - 4*x + 3*x^2) 0 = 0
    rw [show i + 3 = (i + 2) + 1 by omega, iteratedDeriv_succ']
    rw [show i + 2 = (i + 1) + 1 by omega, iteratedDeriv_succ']
    rw [show i + 1 = i + 1 by rfl, iteratedDeriv_succ']
    rw [putnam_1972_b1_q_deriv3]
    simp [iteratedDeriv_const]

private lemma putnam_1972_b1_F_deriv :
    deriv (fun x : ℝ => Real.exp (x * (x - 1)^2)) =
      fun x : ℝ => (1 - 4*x + 3*x^2) * Real.exp (x * (x - 1)^2) := by
  funext x
  have hg : HasDerivAt (fun x : ℝ => x * (x - 1)^2) (1 - 4*x + 3*x^2) x := by
    convert (((hasDerivAt_id x).mul
      (((hasDerivAt_id x).sub (hasDerivAt_const x 1)).pow 2))) using 1
    all_goals first
      | (funext y
         simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring)
      | (simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
         norm_num <;> ring)
  have h := (Real.hasDerivAt_exp (x * (x - 1)^2)).comp x hg
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h.deriv

private lemma putnam_1972_b1_F_deriv_recurrence (m : ℕ) :
    iteratedDeriv (m + 3) (fun x : ℝ => Real.exp (x * (x - 1)^2)) 0 =
      iteratedDeriv (m + 2) (fun x : ℝ => Real.exp (x * (x - 1)^2)) 0
      - 4 * (m + 2 : ℝ) *
        iteratedDeriv (m + 1) (fun x : ℝ => Real.exp (x * (x - 1)^2)) 0
      + 3 * (m + 2 : ℝ) * (m + 1 : ℝ) *
        iteratedDeriv m (fun x : ℝ => Real.exp (x * (x - 1)^2)) 0 := by
  rw [show m + 3 = (m + 2) + 1 by omega, iteratedDeriv_succ',
    putnam_1972_b1_F_deriv]
  rw [iteratedDeriv_fun_mul (x := (0 : ℝ)) (n := m + 2) (by fun_prop) (by fun_prop)]
  simp [putnam_1972_b1_q_iteratedDeriv_zero]
  rw [show m + 2 + 1 = m + 3 by omega]
  rw [sum_range_ite_zero_one_two_apply]
  simp [cast_choose_add_two_two, Nat.choose_one_right]
  ring_nf

private lemma putnam_1972_b1_coeff_recurrence_of_deriv (p D : ℕ → ℝ)
    (hp : ∀ k : ℕ, p k = D k / (Nat.factorial k : ℝ))
    (hD : ∀ m : ℕ, D (m + 3) = D (m + 2) - 4 * (m + 2 : ℝ) * D (m + 1)
      + 3 * (m + 2 : ℝ) * (m + 1 : ℝ) * D m) :
    ∀ m : ℕ, (m + 3 : ℝ) * p (m + 3) =
      p (m + 2) - 4 * p (m + 1) + 3 * p m := by
  intro m
  rw [hp (m + 3), hp (m + 2), hp (m + 1), hp m]
  have hfact1 : ((Nat.factorial (m + 1) : ℝ)) =
      (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
    rw [show m + 1 = m + 1 by rfl, Nat.factorial_succ, Nat.cast_mul]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by norm_cast
    rw [hcast]
  have hfact2 : ((Nat.factorial (m + 2) : ℝ)) =
      (m + 2 : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
    rw [show m + 2 = (m + 1) + 1 by omega]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m + 2 : ℝ) := by norm_cast
    rw [hcast]
  have hfact3 : ((Nat.factorial (m + 3) : ℝ)) =
      (m + 3 : ℝ) * (Nat.factorial (m + 2) : ℝ) := by
    rw [show m + 3 = (m + 2) + 1 by omega]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hcast : ((m + 2 + 1 : ℕ) : ℝ) = (m + 3 : ℝ) := by norm_cast
    rw [hcast]
  rw [hfact3, hfact2, hfact1]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  have hDm := hD m
  ring_nf at hDm ⊢
  nlinarith

/--
Prove that no three consecutive coefficients of the power series of $$\sum_{n = 0}^{\infty} \frac{x^n(x - 1)^{2n}}{n!}$$ all equal $0$.
-/
theorem putnam_1972_b1
(S : ℝ → ℝ)
(hS : S = fun (x : ℝ) => ∑' n : ℕ, x^n * (x - 1)^(2*n) / (Nat.factorial n))
(p : ℕ → ℝ)
(hp : ∃ a : ℝ, a > 0 ∧ ∀ x ∈ ball 0 a, ∑' n : ℕ, (p n)*x^n = S x)
: ¬∃ n : ℕ, p n = 0 ∧ p (n + 1) = 0 ∧ p (n + 2) = 0 :=
by
  have hp_series : HasFPowerSeriesAt S (FormalMultilinearSeries.ofScalars ℝ p) 0 :=
    putnam_1972_b1_hasFPowerSeriesAt_of_hp S hS p hp
  have hFanalytic : AnalyticAt ℝ (fun x : ℝ => Real.exp (x * (x - 1)^2)) 0 := by
    fun_prop
  have hSanalytic : AnalyticAt ℝ S 0 :=
    hFanalytic.congr (Eventually.of_forall fun x => (putnam_1972_b1_S_eq_exp S hS x).symm)
  have hseries_eq :
      FormalMultilinearSeries.ofScalars ℝ p =
        FormalMultilinearSeries.ofScalars ℝ
          (fun n => iteratedDeriv n S 0 / (Nat.factorial n : ℝ)) :=
    hp_series.eq_formalMultilinearSeries hSanalytic.hasFPowerSeriesAt
  have hp_coeff : ∀ k : ℕ, p k = iteratedDeriv k S 0 / (Nat.factorial k : ℝ) := by
    intro k
    have h := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q.coeff k) hseries_eq
    simpa [FormalMultilinearSeries.coeff_ofScalars] using h
  have hS_eq_F : S = fun x : ℝ => Real.exp (x * (x - 1)^2) :=
    funext fun x => putnam_1972_b1_S_eq_exp S hS x
  have hp_coeffF : ∀ k : ℕ,
      p k =
        iteratedDeriv k (fun x : ℝ => Real.exp (x * (x - 1)^2)) 0 /
          (Nat.factorial k : ℝ) := by
    intro k
    rw [hp_coeff k, hS_eq_F]
  have hp0 : p 0 = 1 := by
    rw [hp_coeffF 0, iteratedDeriv_zero]
    norm_num
  let D : ℕ → ℝ := fun k => iteratedDeriv k (fun x : ℝ => Real.exp (x * (x - 1)^2)) 0
  have hDrec : ∀ m : ℕ, D (m + 3) = D (m + 2) - 4 * (m + 2 : ℝ) * D (m + 1)
      + 3 * (m + 2 : ℝ) * (m + 1 : ℝ) * D m :=
    fun m => putnam_1972_b1_F_deriv_recurrence m
  have hrec : ∀ m : ℕ, (m + 3 : ℝ) * p (m + 3) =
      p (m + 2) - 4 * p (m + 1) + 3 * p m :=
    putnam_1972_b1_coeff_recurrence_of_deriv p D hp_coeffF hDrec
  rintro ⟨n, hn0, hn1, hn2⟩
  have hdesc : ∀ n : ℕ, p n = 0 → p (n + 1) = 0 → p (n + 2) = 0 → p 0 = 0 := by
    intro n
    induction n with
    | zero =>
        intro h0 _ _
        simpa using h0
    | succ n ih =>
        intro hn1' hn2' hn3'
        have hprev : p n = 0 := by
          have hr := hrec n
          nlinarith
        exact ih hprev hn1' hn2'
  have hp00 : p 0 = 0 := hdesc n hn0 hn1 hn2
  nlinarith
