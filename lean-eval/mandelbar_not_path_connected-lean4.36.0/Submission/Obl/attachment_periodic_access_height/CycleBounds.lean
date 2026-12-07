import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.NeutralCritical
import Submission.Obl.attachment_periodic_access_height.AccessTail

/-!
# Bounds on fifth-return cycles; neutral cycles are unique

* `norm_deriv_iterate_ten_eq_prod`: `‖F'(w)‖ = ∏_{j<10} 2 ‖f_c^j(w)‖` for `F = f_c^10`.
* `exists_small_phase`: a non-repelling `f_c^5`-fixed point has a phase `f_c^i(z)` (`i < 5`) of
  norm `≤ 1/2`.
* `norm_iterate_le_two_of_fixed`: for `c ∈ Mandelbar` every point of an `f_c^5`-cycle has norm
  `≤ 2`.
* `neutral_points_same_cycle`: two `F`-fixed points with multiplier `1` lie on one `f_c`-cycle
  (both capture the critical orbit).
-/

open Complex Filter Topology Set Function Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-! ### Escape beyond radius two -/

/-- For `‖c‖ ≤ 2`, a point of norm `> 2` escapes: `‖f^n w‖ ≥ 2 + 4^n (‖w‖ - 2)`. -/
lemma norm_iterate_ge_of_two_lt {c w : ℂ} (hc : ‖c‖ ≤ 2) (hw : 2 < ‖w‖) (n : ℕ) :
    2 + 4 ^ n * (‖w‖ - 2) ≤ ‖(Tantibar c)^[n] w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set v := (Tantibar c)^[n] w with hv
    have hδ : 0 < ‖w‖ - 2 := by linarith
    have hpow : (0 : ℝ) < 4 ^ n * (‖w‖ - 2) := by positivity
    have hvn : 2 < ‖v‖ := by linarith
    have h1 : ‖v‖ ^ 2 - ‖c‖ ≤ ‖Tantibar c v‖ := by
      have h2 : ‖(starRingEnd ℂ v) ^ 2‖ ≤ ‖Tantibar c v‖ + ‖c‖ := by
        calc ‖(starRingEnd ℂ v) ^ 2‖ = ‖Tantibar c v - c‖ := by
              simp [Tantibar]
          _ ≤ ‖Tantibar c v‖ + ‖c‖ := norm_sub_le _ _
      rw [norm_pow, Complex.norm_conj] at h2
      linarith
    have h3 : 2 + 4 * (‖v‖ - 2) ≤ ‖v‖ ^ 2 - 2 := by nlinarith
    calc 2 + 4 ^ (n + 1) * (‖w‖ - 2) = 2 + 4 * (4 ^ n * (‖w‖ - 2)) := by ring
      _ ≤ 2 + 4 * (‖v‖ - 2) := by linarith
      _ ≤ ‖v‖ ^ 2 - 2 := h3
      _ ≤ ‖v‖ ^ 2 - ‖c‖ := by linarith
      _ ≤ ‖Tantibar c v‖ := h1

/-- For `‖c‖ ≤ 2`, a point with bounded orbit has norm `≤ 2`. -/
lemma norm_le_two_of_bounded_orbit {c w : ℂ} (hc : ‖c‖ ≤ 2)
    (hw : ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M) : ‖w‖ ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨M, hM⟩ := hw
  have hδ : 0 < ‖w‖ - 2 := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((M - 2) / (‖w‖ - 2) + 1) (by norm_num : (1 : ℝ) < 4)
  have h1 := norm_iterate_ge_of_two_lt hc h n
  have h2 := hM n
  have h3 : (M - 2) / (‖w‖ - 2) < 4 ^ n := by linarith
  rw [div_lt_iff₀ hδ] at h3
  linarith

lemma norm_le_two_of_mem_mandelbar {c : ℂ} (hc : c ∈ Mandelbar) : ‖c‖ ≤ 2 := by
  have h := (Submission.Seed.Mandelbar.mem_mandelbar_iff c).mp hc 1
  simpa [Submission.Seed.Mandelbar.orbit, Tantibar] using h

/-- For `c ∈ Mandelbar`, every point of an `f_c^5`-cycle has norm `≤ 2`. -/
lemma norm_iterate_le_two_of_fixed {c z : ℂ} (hc : c ∈ Mandelbar)
    (h5 : (Tantibar c)^[5] z = z) (n : ℕ) : ‖(Tantibar c)^[n] z‖ ≤ 2 := by
  obtain ⟨M, hM⟩ := bounded_orbit_of_fixed h5
  refine norm_le_two_of_bounded_orbit (norm_le_two_of_mem_mandelbar hc) ⟨M, fun m => ?_⟩
  rw [← Function.iterate_add_apply]
  exact hM _

/-! ### The multiplier as a product -/

lemma deriv_iterate_eq_prod {g : ℂ → ℂ} (hg : Differentiable ℂ g) (w : ℂ) (n : ℕ) :
    deriv (g^[n]) w = ∏ i ∈ Finset.range n, deriv g (g^[i] w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', deriv_comp w (hg _) ((hg.iterate n) w), ih,
      Finset.prod_range_succ, mul_comm]

lemma prod_range_two_mul (a : ℕ → ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n), a j = ∏ i ∈ Finset.range n, (a (2 * i) * a (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

/-- `‖F'(w)‖ = ∏_{j<10} 2 ‖f_c^j(w)‖` for `F = f_c^10`. -/
theorem norm_deriv_iterate_ten_eq_prod (c w : ℂ) :
    ‖deriv ((Tantibar c)^[10]) w‖ = ∏ j ∈ Finset.range 10, (2 * ‖(Tantibar c)^[j] w‖) := by
  set g : ℂ → ℂ := fun x => (Submission.Seed.Mandelbar.secondIterate c).eval x with hg
  have hgd : Differentiable ℂ g := Polynomial.differentiable _
  have hgder : ∀ u, ‖deriv g u‖ = (2 * ‖u‖) * (2 * ‖Tantibar c u‖) := by
    intro u
    rw [hg, Polynomial.deriv, Submission.Seed.Mandelbar.derivative_secondIterate]
    have h1 : ‖u ^ 2 + conj c‖ = ‖Tantibar c u‖ := by
      rw [tantibar_eq_conj, Complex.norm_conj]
    simp only [eval_mul, eval_C, eval_X, eval_add, eval_pow, norm_mul, h1]
    norm_num
    ring
  have hgi : ∀ i, g^[i] w = (Tantibar c)^[2 * i] w := by
    intro i
    rw [Submission.Seed.Mandelbar.iterate_two_mul]
  have hF : (Tantibar c)^[10] = g^[5] := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, Submission.Seed.Mandelbar.iterate_two_mul]
  rw [hF, deriv_iterate_eq_prod hgd w 5, norm_prod, show (10 : ℕ) = 2 * 5 from rfl,
    prod_range_two_mul]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [hgder, hgi, ← Function.iterate_succ_apply' (Tantibar c) (2 * i)]

/-- A non-repelling `f_c^5`-fixed point has a phase of norm `≤ 1/2`. -/
theorem exists_small_phase {c z : ℂ} (h5 : (Tantibar c)^[5] z = z)
    (hnr : ‖deriv ((Tantibar c)^[10]) z‖ ≤ 1) :
    ∃ i : ℕ, i < 5 ∧ ‖(Tantibar c)^[i] z‖ ≤ 1 / 2 := by
  by_contra h
  push Not at h
  have hall : ∀ j : ℕ, 1 < 2 * ‖(Tantibar c)^[j] z‖ := by
    intro j
    have hj : (Tantibar c)^[j] z = (Tantibar c)^[j % 5] z := by
      conv_lhs => rw [← Nat.mod_add_div j 5]
      rw [Function.iterate_add_apply]
      congr 1
      induction j / 5 with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, h5, ih]
    rw [hj]
    have := h (j % 5) (Nat.mod_lt j (by norm_num))
    linarith
  have hprod : ∀ n : ℕ, 1 ≤ ∏ j ∈ Finset.range n, (2 * ‖(Tantibar c)^[j] z‖) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have := hall n
      nlinarith
  have h10 : 1 < ∏ j ∈ Finset.range 10, (2 * ‖(Tantibar c)^[j] z‖) := by
    rw [Finset.prod_range_succ]
    have h1 := hprod 9
    have h2 := hall 9
    nlinarith
  rw [← norm_deriv_iterate_ten_eq_prod] at h10
  linarith

/-! ### Uniqueness of the neutral cycle -/

/-- Two `F`-fixed points with multiplier `1` lie on one `f_c`-cycle: both capture the critical
orbit along `f_c^{10m}`. -/
theorem neutral_points_same_cycle {c p q : ℂ} (hp : (Tantibar c)^[10] p = p)
    (hq : (Tantibar c)^[10] q = q) (hp1 : deriv ((Tantibar c)^[10]) p = 1)
    (hq1 : deriv ((Tantibar c)^[10]) q = 1) :
    ∃ k : ℕ, k < 10 ∧ q = (Tantibar c)^[k] p := by
  set f := Tantibar c with hf
  obtain ⟨w₁, hw₁I, hdw₁⟩ := exists_critical_point_neutral hp hp1
  obtain ⟨j₁, hj₁, hjw₁⟩ := exists_iterate_eq_zero_of_deriv_eq_zero hdw₁
  obtain ⟨w₂, hw₂I, hdw₂⟩ := exists_critical_point_neutral hq hq1
  obtain ⟨j₂, hj₂, hjw₂⟩ := exists_iterate_eq_zero_of_deriv_eq_zero hdw₂
  have h1 := tendsto_critical_value_ten (interior_subset hw₁I) hjw₁
  have h2 := tendsto_critical_value_ten (interior_subset hw₂I) hjw₂
  have heq : f^[j₁ + 1] p = f^[j₂ + 1] q := tendsto_nhds_unique h1 h2
  have hpmod : ∀ s : ℕ, f^[s] p = f^[s % 10] p := by
    intro s
    conv_lhs => rw [← Nat.mod_add_div s 10]
    rw [Function.iterate_add_apply]
    congr 1
    induction s / 10 with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]
  refine ⟨(10 + j₁ - j₂) % 10, Nat.mod_lt _ (by norm_num), ?_⟩
  calc q = f^[10] q := hq.symm
    _ = f^[9 - j₂] (f^[j₂ + 1] q) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
    _ = f^[9 - j₂] (f^[j₁ + 1] p) := by rw [heq]
    _ = f^[10 + j₁ - j₂] p := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
    _ = f^[(10 + j₁ - j₂) % 10] p := hpmod _

end Submission.Obl.attachment_periodic_access_height
