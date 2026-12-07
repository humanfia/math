import Mathlib

open  Real Equiv Polynomial Filter Topology

abbrev putnam_1986_b4_solution : Prop := True
-- True

private lemma putnam_1986_b4_residual_bound (r : ℝ) (hr : 1 ≤ r) :
    let n : ℕ := Nat.floor (r / sqrt 2)
    0 ≤ r ^ 2 - 2 * (n : ℝ) ^ 2 ∧ r ^ 2 - 2 * (n : ℝ) ^ 2 ≤ 3 * r := by
  let s : ℝ := sqrt 2
  let x : ℝ := r / s
  let n : ℕ := Nat.floor x
  have hspos : 0 < s := by
    dsimp [s]
    positivity
  have hsnon : 0 ≤ s := le_of_lt hspos
  have hs_sq : s ^ 2 = 2 := by
    dsimp [s]
    exact Real.sq_sqrt (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt hspos
  have hr0 : 0 ≤ r := by linarith
  have hx0 : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg hr0 hsnon
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_eq : r = x * s := by
    dsimp [x]
    field_simp [hs_ne]
  have hdiff_nonneg : 0 ≤ x - (n : ℝ) := by linarith
  have hdiff_le_one : x - (n : ℝ) ≤ 1 := by linarith
  have hsum_nonneg : 0 ≤ x + (n : ℝ) := by positivity
  have hsum_le : x + (n : ℝ) ≤ 2 * x := by linarith
  have hprod_le : (x - (n : ℝ)) * (x + (n : ℝ)) ≤ 2 * x := by
    calc
      (x - (n : ℝ)) * (x + (n : ℝ)) ≤ 1 * (x + (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hdiff_le_one hsum_nonneg
      _ ≤ 1 * (2 * x) := by
        exact mul_le_mul_of_nonneg_left hsum_le zero_le_one
      _ = 2 * x := by ring
  have hres_eq :
      r ^ 2 - 2 * (n : ℝ) ^ 2 = 2 * ((x - (n : ℝ)) * (x + (n : ℝ))) := by
    nlinarith [hx_eq, hs_sq]
  have hnonneg : 0 ≤ r ^ 2 - 2 * (n : ℝ) ^ 2 := by
    rw [hres_eq]
    positivity
  have h2s_le3 : 2 * s ≤ 3 := by
    nlinarith [hs_sq, hsnon]
  have h4x_eq : 4 * x = 2 * s * r := by
    nlinarith [hx_eq, hs_sq]
  have hupper : r ^ 2 - 2 * (n : ℝ) ^ 2 ≤ 3 * r := by
    calc
      r ^ 2 - 2 * (n : ℝ) ^ 2 = 2 * ((x - (n : ℝ)) * (x + (n : ℝ))) := hres_eq
      _ ≤ 4 * x := by nlinarith [hprod_le]
      _ = 2 * s * r := h4x_eq
      _ ≤ 3 * r := by
        exact mul_le_mul_of_nonneg_right h2s_le3 (by linarith)
  simpa [s, x, n] using And.intro hnonneg hupper

private lemma putnam_1986_b4_square_gap_bound (r : ℝ) (hr : 1 ≤ r) :
    let n : ℕ := Nat.floor (r / sqrt 2)
    let a : ℝ := r ^ 2 - 2 * (n : ℝ) ^ 2
    let m : ℕ := Nat.floor (sqrt a)
    a - (m : ℝ) ^ 2 ≤ 5 * sqrt r := by
  let n : ℕ := Nat.floor (r / sqrt 2)
  let a : ℝ := r ^ 2 - 2 * (n : ℝ) ^ 2
  let m : ℕ := Nat.floor (sqrt a)
  have hr0 : 0 ≤ r := by linarith
  have hres := putnam_1986_b4_residual_bound r hr
  have ha0 : 0 ≤ a := by
    simpa [a, n] using hres.1
  have ha_le : a ≤ 3 * r := by
    simpa [a, n] using hres.2
  have hm_le : (m : ℝ) ≤ sqrt a := Nat.floor_le (Real.sqrt_nonneg a)
  have hm_lt : sqrt a < (m : ℝ) + 1 := Nat.lt_floor_add_one (sqrt a)
  have ha_lt_succ : a < ((m : ℝ) + 1) ^ 2 := by
    exact (Real.sqrt_lt ha0 (by positivity)).mp hm_lt
  have hgap_lt : a - (m : ℝ) ^ 2 < 2 * sqrt a + 1 := by
    have h1 : a - (m : ℝ) ^ 2 < 2 * (m : ℝ) + 1 := by
      nlinarith [ha_lt_succ]
    have h2 : 2 * (m : ℝ) + 1 ≤ 2 * sqrt a + 1 := by
      nlinarith [hm_le]
    exact lt_of_lt_of_le h1 h2
  have hsqrt3 : sqrt (3 * r) ≤ 2 * sqrt r := by
    have hleft_nonneg : 0 ≤ sqrt (3 * r) := Real.sqrt_nonneg _
    have hright_nonneg : 0 ≤ 2 * sqrt r := by positivity
    rw [← (sq_le_sq₀ hleft_nonneg hright_nonneg)]
    rw [Real.sq_sqrt (by positivity : 0 ≤ 3 * r)]
    have hsr := Real.sq_sqrt hr0
    nlinarith
  have hsqrt_a_le : sqrt a ≤ 2 * sqrt r := (Real.sqrt_le_sqrt ha_le).trans hsqrt3
  have hsqrt_r_ge_one : 1 ≤ sqrt r := by
    exact (Real.le_sqrt (by norm_num) hr0).2 (by nlinarith)
  have hgap_le : a - (m : ℝ) ^ 2 ≤ 5 * sqrt r := by
    calc
      a - (m : ℝ) ^ 2 ≤ 2 * sqrt a + 1 := le_of_lt hgap_lt
      _ ≤ 2 * (2 * sqrt r) + 1 := by nlinarith [hsqrt_a_le]
      _ ≤ 5 * sqrt r := by nlinarith [hsqrt_r_ge_one]
  simpa [a, n, m] using hgap_le

private lemma putnam_1986_b4_close_bound (r : ℝ) (hr : 1 ≤ r) :
    let n : ℕ := Nat.floor (r / sqrt 2)
    let a : ℝ := r ^ 2 - 2 * (n : ℝ) ^ 2
    let m : ℕ := Nat.floor (sqrt a)
    |r - sqrt ((m : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2)| ≤ 5 / sqrt r := by
  let n : ℕ := Nat.floor (r / sqrt 2)
  let a : ℝ := r ^ 2 - 2 * (n : ℝ) ^ 2
  let m : ℕ := Nat.floor (sqrt a)
  let q : ℝ := (m : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hres := putnam_1986_b4_residual_bound r hr
  have ha0 : 0 ≤ a := by
    simpa [a, n] using hres.1
  have hm_le : (m : ℝ) ≤ sqrt a := Nat.floor_le (Real.sqrt_nonneg a)
  have hm_sq_le : (m : ℝ) ^ 2 ≤ a := by
    nlinarith [hm_le, Real.sq_sqrt ha0, Real.sqrt_nonneg a]
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq_le_rsq : q ≤ r ^ 2 := by
    dsimp [q, a] at hm_sq_le ⊢
    nlinarith
  have hsqrt_q_le_r : sqrt q ≤ r := by
    exact (Real.sqrt_le_left hr0).2 hq_le_rsq
  have habs : |r - sqrt q| = r - sqrt q := by
    exact abs_of_nonneg (by linarith)
  have hprod_eq : (r - sqrt q) * (r + sqrt q) = r ^ 2 - q := by
    nlinarith [Real.sq_sqrt hq_nonneg]
  have hmul_le_gap : (r - sqrt q) * r ≤ a - (m : ℝ) ^ 2 := by
    calc
      (r - sqrt q) * r ≤ (r - sqrt q) * (r + sqrt q) := by
        exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg q]) (by linarith)
      _ = r ^ 2 - q := hprod_eq
      _ = a - (m : ℝ) ^ 2 := by
        dsimp [a, q]
        ring
  have hdiff_le_gap_div : r - sqrt q ≤ (a - (m : ℝ) ^ 2) / r := by
    exact (le_div_iff₀ hrpos).2 hmul_le_gap
  have hgap := putnam_1986_b4_square_gap_bound r hr
  have hgap' : a - (m : ℝ) ^ 2 ≤ 5 * sqrt r := by
    simpa [a, n, m] using hgap
  have hdiv_le : (a - (m : ℝ) ^ 2) / r ≤ (5 * sqrt r) / r :=
    div_le_div_of_nonneg_right hgap' hr0
  have hdiv_eq : (5 * sqrt r) / r = 5 / sqrt r := by
    have hsr_pos : 0 < sqrt r := Real.sqrt_pos_of_pos hrpos
    have hsr_ne : sqrt r ≠ 0 := ne_of_gt hsr_pos
    have hr_ne : r ≠ 0 := ne_of_gt hrpos
    field_simp [hr_ne, hsr_ne]
    nlinarith [Real.sq_sqrt hr0]
  have hclose : |r - sqrt q| ≤ 5 / sqrt r := by
    calc
      |r - sqrt q| = r - sqrt q := habs
      _ ≤ (a - (m : ℝ) ^ 2) / r := hdiff_le_gap_div
      _ ≤ (5 * sqrt r) / r := hdiv_le
      _ = 5 / sqrt r := hdiv_eq
  simpa [a, n, m, q] using hclose

private lemma putnam_1986_b4_majorant_tendsto :
    Tendsto (fun r : ℝ => (5 : ℝ) / sqrt r) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => (sqrt r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds.mul h :
      Tendsto (fun r : ℝ => (5 : ℝ) * (sqrt r)⁻¹) atTop (𝓝 (5 * 0)))

/--
For a positive real number $r$, let $G(r)$ be the minimum value of $|r - \sqrt{m^2+2n^2}|$ for all integers $m$ and $n$. Prove or disprove the assertion that $\lim_{r\to \infty}G(r)$ exists and equals $0$.
-/
theorem putnam_1986_b4
(G : ℝ → ℝ)
(hGeq : ∀ r : ℝ, ∃ m n : ℤ, G r = |r - sqrt (m ^ 2 + 2 * n ^ 2)|)
(hGlb : ∀ r : ℝ, ∀ m n : ℤ, G r ≤ |r - sqrt (m ^ 2 + 2 * n ^ 2)|)
: (Tendsto G atTop (𝓝 0) ↔ putnam_1986_b4_solution) :=
by
  constructor
  · intro _
    trivial
  · intro _
    have hG_nonneg : ∀ r : ℝ, 0 ≤ G r := by
      intro r
      rcases hGeq r with ⟨m, n, hmn⟩
      rw [hmn]
      exact abs_nonneg _
    refine squeeze_zero' (Filter.Eventually.of_forall hG_nonneg) ?_
      putnam_1986_b4_majorant_tendsto
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    let n : ℕ := Nat.floor (r / sqrt 2)
    let a : ℝ := r ^ 2 - 2 * (n : ℝ) ^ 2
    let m : ℕ := Nat.floor (sqrt a)
    have hclose := putnam_1986_b4_close_bound r hr
    have hGle : G r ≤ |r - sqrt ((m : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2)| := by
      simpa using hGlb r (m : ℤ) (n : ℤ)
    exact hGle.trans (by simpa [a, n, m] using hclose)
