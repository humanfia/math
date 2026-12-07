import Mathlib

open MvPolynomial Real Nat Filter Topology

private lemma putnam_1987_b4_mul_sin_lower {t : ℝ} (ht : |t| ≤ 1) :
    t ^ 2 - t ^ 4 / 4 ≤ t * sin t := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have hpos : 0 < |t| := abs_pos.mpr ht0
  have hsin : |t| - |t| ^ 3 / 4 ≤ sin |t| := by
    have h6 := Real.sin_gt_sub_cube hpos
    have h3 : 0 ≤ |t| ^ 3 := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsin (abs_nonneg t)
  have hprod : t * sin t = |t| * sin |t| := by
    rcases le_total 0 t with ht_nonneg | ht_nonpos
    · simp [abs_of_nonneg ht_nonneg]
    · have hneg_abs : |t| = -t := abs_of_nonpos ht_nonpos
      calc
        t * sin t = (-t) * sin (-t) := by rw [Real.sin_neg]; ring
        _ = |t| * sin |t| := by rw [hneg_abs]
  have hpoly : |t| * (|t| - |t| ^ 3 / 4) = t ^ 2 - t ^ 4 / 4 := by
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith
  linarith

private lemma putnam_1987_b4_drop_lower {x y : ℝ} (hr : x ^ 2 + y ^ 2 = 1) :
    y ^ 2 / 4 ≤ x - (x * cos y - y * sin y) := by
  have hy2_nonneg : 0 ≤ y ^ 2 := sq_nonneg y
  have hx2_le_one : x ^ 2 ≤ 1 := by nlinarith [hr, hy2_nonneg]
  have hy2_le_one : y ^ 2 ≤ 1 := by nlinarith [hr, sq_nonneg x]
  have hx_abs : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).mp hx2_le_one
  have hy_abs : |y| ≤ 1 := (sq_le_one_iff_abs_le_one y).mp hy2_le_one
  have hx_ge : -1 ≤ x := (abs_le.mp hx_abs).1
  have hcos_nonneg : 0 ≤ 1 - cos y := by linarith [Real.cos_le_one y]
  have hxcos : -(1 - cos y) ≤ x * (1 - cos y) := by
    have := mul_le_mul_of_nonneg_right hx_ge hcos_nonneg
    simpa using this
  have hsin := putnam_1987_b4_mul_sin_lower hy_abs
  have hcos_upper : 1 - cos y ≤ y ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
  have hy4_le_y2 : y ^ 4 ≤ y ^ 2 := by
    have := mul_le_mul_of_nonneg_left hy2_le_one hy2_nonneg
    nlinarith
  calc
    y ^ 2 / 4 ≤ y ^ 2 - y ^ 4 / 4 - (1 - cos y) := by nlinarith
    _ ≤ y * sin y + x * (1 - cos y) := by nlinarith
    _ = x - (x * cos y - y * sin y) := by ring

private theorem putnam_1987_b4_tendsto
    (x y : ℕ → ℝ)
    (hxy0 : (x 0, y 0) = (0.8, 0.6))
    (hx : ∀ n, x (n + 1) = x n * cos (y n) - y n * sin (y n))
    (hy : ∀ n, y (n + 1) = x n * sin (y n) + y n * cos (y n)) :
    Tendsto x atTop (𝓝 (-1)) ∧ Tendsto y atTop (𝓝 0) := by
  have hx0 : x 0 = 0.8 := by
    simpa using congrArg Prod.fst hxy0
  have hy0 : y 0 = 0.6 := by
    simpa using congrArg Prod.snd hxy0
  have hnorm : ∀ n, x n ^ 2 + y n ^ 2 = 1 := by
    intro n
    induction n with
    | zero =>
        norm_num [hx0, hy0]
    | succ n ih =>
        have htrig : cos (y n) ^ 2 + sin (y n) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq (y n)
        rw [hx n, hy n]
        nlinarith
  have hx_ge_neg_one : ∀ n, -1 ≤ x n := by
    intro n
    have hy2_nonneg : 0 ≤ y n ^ 2 := sq_nonneg (y n)
    have hx2_le_one : x n ^ 2 ≤ 1 := by nlinarith [hnorm n, hy2_nonneg]
    exact (abs_le.mp ((sq_le_one_iff_abs_le_one (x n)).mp hx2_le_one)).1
  have hstep : ∀ n, x (n + 1) ≤ x n := by
    intro n
    have hdrop := putnam_1987_b4_drop_lower (hnorm n)
    have hdrop' : y n ^ 2 / 4 ≤ x n - x (n + 1) := by
      simpa [hx n] using hdrop
    nlinarith [sq_nonneg (y n)]
  have hant : Antitone x := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (Set.range x) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hx_ge_neg_one n
  obtain ⟨c, hc⟩ : ∃ c, Tendsto x atTop (𝓝 c) := ⟨_, tendsto_atTop_ciInf hant hbdd⟩
  have hsucc : Tendsto (fun n : ℕ => x (n + 1)) atTop (𝓝 c) :=
    hc.comp (tendsto_add_atTop_nat 1)
  have hdrop0 : Tendsto (fun n : ℕ => x n - x (n + 1)) atTop (𝓝 0) := by
    simpa using hc.sub hsucc
  have hy_sq_div_tendsto :
      Tendsto (fun n : ℕ => y n ^ 2 / 4) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) ?_ hdrop0
    intro n
    have hdrop := putnam_1987_b4_drop_lower (hnorm n)
    simpa [hx n] using hdrop
  have hy_sq_tendsto : Tendsto (fun n : ℕ => y n ^ 2) atTop (𝓝 0) := by
    have h := hy_sq_div_tendsto.const_mul (4 : ℝ)
    convert h using 1
    · ext n
      ring
    · norm_num
  have hy_abs_tendsto : Tendsto (fun n : ℕ => |y n|) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hy_sq_tendsto
    convert h using 1
    · ext n
      exact (Real.sqrt_sq_eq_abs (y n)).symm
    · simp
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    exact (tendsto_zero_iff_abs_tendsto_zero y).mpr hy_abs_tendsto
  have hnorm_tend :
      Tendsto (fun n : ℕ => x n ^ 2 + y n ^ 2) atTop (𝓝 (c ^ 2 + 0 ^ 2)) :=
    (hc.pow 2).add (hy_tendsto.pow 2)
  have hnorm_tend_one :
      Tendsto (fun n : ℕ => x n ^ 2 + y n ^ 2) atTop (𝓝 1) := by
    simp [hnorm]
  have hc_sq : c ^ 2 = 1 := by
    have := tendsto_nhds_unique hnorm_tend hnorm_tend_one
    simpa using this
  have hc_le : c ≤ (4 : ℝ) / 5 := by
    have hc_le_x0 : c ≤ x 0 := by
      refine le_of_tendsto_of_tendsto hc tendsto_const_nhds ?_
      exact Eventually.of_forall fun n => hant (Nat.zero_le n)
    norm_num at hx0
    nlinarith
  have hc_eq : c = -1 := by
    nlinarith
  exact ⟨by simpa [hc_eq] using hc, hy_tendsto⟩

abbrev putnam_1987_b4_solution : Prop × ℝ × Prop × ℝ := (True, -1, True, 0)
-- (True, -1, True, 0)
/--
Let $(x_1,y_1) = (0.8, 0.6)$ and let $x_{n+1} = x_n \cos y_n - y_n \sin y_n$ and $y_{n+1}= x_n \sin y_n + y_n \cos y_n$ for $n=1,2,3,\dots$. For each of $\lim_{n\to \infty} x_n$ and $\lim_{n \to \infty} y_n$, prove that the limit exists and find it or prove that the limit does not exist.
-/
theorem putnam_1987_b4
    (x y : ℕ → ℝ)
    (hxy1 : (x 1, y 1) = (0.8, 0.6))
    (hx : ∀ n ≥ 1, x (n + 1) = (x n) * cos (y n) - (y n) * sin (y n))
    (hy : ∀ n ≥ 1, y (n + 1) = (x n) * sin (y n) + (y n) * cos (y n)) :
    let (existsx, limx, existsy, limy) := putnam_1987_b4_solution
    ((∃ c : ℝ, Tendsto x atTop (𝓝 c)) → existsx) ∧
    (existsx → Tendsto x atTop (𝓝 limx)) ∧
    ((∃ c : ℝ, Tendsto y atTop (𝓝 c)) → existsy) ∧
    (existsy → Tendsto y atTop (𝓝 limy)) :=
  by
  have htail :
      Tendsto (fun n : ℕ => x (n + 1)) atTop (𝓝 (-1)) ∧
        Tendsto (fun n : ℕ => y (n + 1)) atTop (𝓝 0) := by
    refine putnam_1987_b4_tendsto
      (fun n : ℕ => x (n + 1)) (fun n : ℕ => y (n + 1)) ?_ ?_ ?_
    · simpa using hxy1
    · intro n
      simpa [Nat.add_assoc] using hx (n + 1) (by omega)
    · intro n
      simpa [Nat.add_assoc] using hy (n + 1) (by omega)
  have hxlim : Tendsto x atTop (𝓝 (-1)) :=
    (tendsto_add_atTop_iff_nat (f := x) 1).mp htail.1
  have hylim : Tendsto y atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := y) 1).mp htail.2
  dsimp [putnam_1987_b4_solution]
  exact ⟨fun _ => trivial, fun _ => hxlim, fun _ => trivial, fun _ => hylim⟩
