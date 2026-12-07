import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.backward_invariant_entire_correspondence_algebraic`

A backward-invariant entire correspondence `W(x, y) = y ^ N + ∑ k < N, a k x * y ^ k` for a pair of
polynomials `(P, Q)` with `2 ≤ deg P` and `deg Q ≤ deg P` is algebraic.

Proof:
1. `root_bound_ball`: over a compact disc the roots `y` of `W(x, ·)` are bounded (Cauchy's bound
   `‖y‖ ≤ 1 + ∑ ‖a k x‖`, `norm_root_le`).
2. `root_growth`: following a zero `(x, y)` backwards (`P x' = x`, `Q y' = y`) until the first
   coordinate enters a fixed disc gives `‖y‖ ≤ B * (1 + ‖x‖) ^ M`. The induction is on `n` with
   `‖x‖ < R₁ * 2 ^ n`, for the statement `max 1 ‖y‖ ≤ (‖x‖ / β) ^ M`.
3. `norm_coeff_le_of_roots` (Vieta, `coeff_bdd_of_roots_le`): the `a k` have polynomial growth.
4. `exists_polynomial_of_growth` (Cauchy estimates and the Taylor series of an entire function):
   an entire function of polynomial growth is a polynomial.
5. `R := X ^ N + ∑ k < N, C (p k) * X ^ k` (`monicPoly`) is monic, and `R(x, y) = W(x, y)`.
-/

namespace Submission.Obl.backward_invariant_entire_correspondence_algebraic

open Polynomial

/-- Cauchy estimates: an entire function bounded by `A * (1 + ‖z‖) ^ D` has vanishing iterated
derivatives of order `> D` at `0`. -/
theorem iteratedDeriv_eq_zero_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A : ℝ} {D : ℕ}
    (hA : ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ D) {n : ℕ} (hn : D < n) :
    iteratedDeriv n f 0 = 0 := by
  have hA0 : 0 ≤ A := by
    have h := hA 0
    have h1 : 0 ≤ ‖f 0‖ := norm_nonneg _
    simp only [norm_zero, add_zero, one_pow, mul_one] at h
    linarith
  have key : ∀ R : ℝ, 1 ≤ R → ‖iteratedDeriv n f 0‖ ≤ n.factorial * (A * 2 ^ D) / R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR0 hf.diffContOnCl
      (c := 0) (C := A * (2 * R) ^ D) (fun z hz => by
        have hz' : ‖z‖ = R := by simpa using hz
        calc ‖f z‖ ≤ A * (1 + ‖z‖) ^ D := hA z
          _ ≤ A * (2 * R) ^ D := by
            gcongr
            rw [hz']; linarith)
    calc ‖iteratedDeriv n f 0‖ ≤ n.factorial * (A * (2 * R) ^ D) / R ^ n := h
      _ ≤ n.factorial * (A * 2 ^ D) / R := by
        rw [div_le_div_iff₀ (by positivity) hR0]
        have h2 : R ^ D * R ≤ R ^ n := by
          rw [← pow_succ]; exact pow_le_pow_right₀ hR hn
        calc (n.factorial : ℝ) * (A * (2 * R) ^ D) * R
            = n.factorial * (A * 2 ^ D) * (R ^ D * R) := by ring
          _ ≤ n.factorial * (A * 2 ^ D) * R ^ n := by gcongr
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε ε₀ => ?_)
  set K := (n.factorial : ℝ) * (A * 2 ^ D) with hKdef
  have hK : 0 ≤ K := by positivity
  calc ‖iteratedDeriv n f 0‖ ≤ K / max 1 (K / ε) := key _ (le_max_left _ _)
    _ ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      calc K = K / ε * ε := by field_simp
        _ ≤ max 1 (K / ε) * ε := by gcongr; exact le_max_right _ _
        _ = ε * max 1 (K / ε) := by ring

/-- An entire function of polynomial growth is a polynomial. -/
theorem exists_polynomial_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A : ℝ} {D : ℕ}
    (hA : ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ D) :
    ∃ p : ℂ[X], ∀ z, f z = p.eval z := by
  refine ⟨∑ n ∈ Finset.range (D + 1),
    C ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * X ^ n, fun z => ?_⟩
  have hs := Complex.hasSum_taylorSeries_of_entire hf 0 z
  have h2 : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0)
      (∑ n ∈ Finset.range (D + 1), (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [iteratedDeriv_eq_zero_of_growth hf hA (by omega)]
    simp
  rw [hs.unique h2, eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, sub_zero]
  ring

/-- Cauchy's bound for the roots of a monic polynomial. -/
theorem norm_root_le {N : ℕ} (hN : 0 < N) (b : ℕ → ℂ) {y : ℂ}
    (hy : y ^ N + ∑ k ∈ Finset.range N, b k * y ^ k = 0) :
    ‖y‖ ≤ 1 + ∑ k ∈ Finset.range N, ‖b k‖ := by
  have hS : 0 ≤ ∑ k ∈ Finset.range N, ‖b k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · linarith
  have hyN : y ^ N = -∑ k ∈ Finset.range N, b k * y ^ k := eq_neg_of_add_eq_zero_left hy
  have h2 : ‖y‖ ^ N ≤ (∑ k ∈ Finset.range N, ‖b k‖) * ‖y‖ ^ (N - 1) := by
    calc ‖y‖ ^ N = ‖y ^ N‖ := (norm_pow _ _).symm
      _ = ‖∑ k ∈ Finset.range N, b k * y ^ k‖ := by rw [hyN, norm_neg]
      _ ≤ ∑ k ∈ Finset.range N, ‖b k * y ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ‖b k‖ * ‖y‖ ^ (N - 1) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, norm_pow]
        gcongr
        · exact h1.le
        · have := Finset.mem_range.1 hk; omega
      _ = (∑ k ∈ Finset.range N, ‖b k‖) * ‖y‖ ^ (N - 1) := by rw [Finset.sum_mul]
  have h3 : ‖y‖ ^ N = ‖y‖ * ‖y‖ ^ (N - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < ‖y‖ ^ (N - 1) := by positivity
  rw [h3] at h2
  have := le_of_mul_le_mul_right h2 hpos
  linarith

theorem degree_sum_range_lt {R : Type*} [Semiring R] (N : ℕ) (b : ℕ → R) :
    degree (∑ k ∈ Finset.range N, C (b k) * X ^ k) < N :=
  (degree_sum_le _ _).trans_lt <|
    (Finset.sup_lt_iff <| WithBot.bot_lt_coe N).2 fun k hk =>
      (degree_C_mul_X_pow_le _ _).trans_lt <| WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk)

/-- The monic polynomial `X ^ N + ∑ k < N, C (b k) * X ^ k`. -/
noncomputable def monicPoly {R : Type*} [Semiring R] (N : ℕ) (b : ℕ → R) : R[X] :=
  X ^ N + ∑ k ∈ Finset.range N, C (b k) * X ^ k

theorem monicPoly_monic {R : Type*} [Semiring R] (N : ℕ) (b : ℕ → R) : (monicPoly N b).Monic :=
  monic_X_pow_add (degree_sum_range_lt N b)

theorem monicPoly_natDegree {R : Type*} [Semiring R] [Nontrivial R] (N : ℕ) (b : ℕ → R) :
    (monicPoly N b).natDegree = N := by
  unfold monicPoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_range_lt N b

theorem monicPoly_eval {R : Type*} [CommSemiring R] (N : ℕ) (b : ℕ → R) (y : R) :
    (monicPoly N b).eval y = y ^ N + ∑ k ∈ Finset.range N, b k * y ^ k := by
  simp [monicPoly, eval_finsetSum]

theorem monicPoly_coeff {R : Type*} [Semiring R] (N : ℕ) (b : ℕ → R) {k : ℕ} (hk : k < N) :
    (monicPoly N b).coeff k = b k := by
  simp [monicPoly, coeff_X_pow, hk.ne, Finset.mem_range, hk]

/-- Vieta: the coefficients of a monic polynomial are bounded in terms of a bound on its roots. -/
theorem norm_coeff_le_of_roots {N : ℕ} (b : ℕ → ℂ) {B : ℝ}
    (hB : ∀ y, y ^ N + ∑ k ∈ Finset.range N, b k * y ^ k = 0 → ‖y‖ ≤ B) {k : ℕ} (hk : k < N) :
    ‖b k‖ ≤ max B 1 ^ N * N.choose (N / 2) := by
  have h := coeff_bdd_of_roots_le (RingHom.id ℂ) (monicPoly_monic N b)
    (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _) (monicPoly_natDegree N b).le
    (B := B) (fun z hz => by
      rw [Polynomial.map_id] at hz
      apply hB
      rw [← monicPoly_eval]
      exact ((mem_roots (monicPoly_monic N b).ne_zero).1 hz).eq_zero) k
  rwa [Polynomial.map_id, monicPoly_coeff N b hk] at h


/-- Upper bound for a polynomial: `‖p.eval w‖ ≤ (∑ ‖coeff‖) * max 1 ‖w‖ ^ natDegree p`. -/
theorem norm_eval_le (p : ℂ[X]) (w : ℂ) :
    ‖p.eval w‖ ≤
      (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * max 1 ‖w‖ ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  gcongr
  calc ‖w‖ ^ i ≤ max 1 ‖w‖ ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i
    _ ≤ max 1 ‖w‖ ^ p.natDegree := pow_le_pow_right₀ (le_max_left _ _) hi'

/-- Lower bound for a polynomial of positive degree near infinity. -/
theorem norm_eval_ge (p : ℂ[X]) (hp : 1 ≤ p.natDegree) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w : ℂ, R₀ ≤ ‖w‖ →
      ‖p.leadingCoeff‖ / 2 * ‖w‖ ^ p.natDegree ≤ ‖p.eval w‖ := by
  set d := p.natDegree with hd
  set S := ∑ i ∈ Finset.range d, ‖p.coeff i‖ with hSdef
  have hlc : 0 < ‖p.leadingCoeff‖ := by
    rw [norm_pos_iff, Ne, leadingCoeff_eq_zero]; rintro rfl; simp [d] at hp
  refine ⟨max 1 (2 * S / ‖p.leadingCoeff‖), le_max_left _ _, fun w hw => ?_⟩
  have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hw
  have hw2 : 2 * S / ‖p.leadingCoeff‖ ≤ ‖w‖ := le_trans (le_max_right _ _) hw
  have hS : 2 * S ≤ ‖p.leadingCoeff‖ * ‖w‖ := by
    rw [div_le_iff₀ hlc] at hw2; linarith
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  have hlow : ‖∑ i ∈ Finset.range d, p.coeff i * w ^ i‖ ≤ S * ‖w‖ ^ (d - 1) := by
    rw [hSdef, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw1 (by have := Finset.mem_range.1 hi; omega)) (norm_nonneg _)
  have htop : ‖p.coeff d * w ^ d‖ = ‖p.leadingCoeff‖ * ‖w‖ ^ d := by
    rw [norm_mul, norm_pow]; rfl
  have h4 : ‖p.coeff d * w ^ d‖ - ‖∑ i ∈ Finset.range d, p.coeff i * w ^ i‖ ≤
      ‖∑ i ∈ Finset.range d, p.coeff i * w ^ i + p.coeff d * w ^ d‖ := by
    have := norm_sub_norm_le (p.coeff d * w ^ d) (-(∑ i ∈ Finset.range d, p.coeff i * w ^ i))
    rwa [sub_neg_eq_add, norm_neg, add_comm] at this
  have hpow : ‖w‖ ^ d = ‖w‖ * ‖w‖ ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  rw [htop, hpow] at h4
  rw [hpow]
  have h5 : 2 * S * ‖w‖ ^ (d - 1) ≤ ‖p.leadingCoeff‖ * ‖w‖ * ‖w‖ ^ (d - 1) :=
    mul_le_mul_of_nonneg_right hS (by positivity)
  nlinarith

/-- Bounds on the roots over a compact disc. -/
theorem root_bound_ball {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ → ℂ) (ha : ∀ k, Continuous (a k))
    (r : ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ x y : ℂ, ‖x‖ ≤ r →
      y ^ N + ∑ k ∈ Finset.range N, a k x * y ^ k = 0 → ‖y‖ ≤ B := by
  have hcont : Continuous fun x => ∑ k ∈ Finset.range N, ‖a k x‖ :=
    continuous_finsetSum _ fun k _ => (ha k).norm
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 (1 + C), le_max_left _ _, fun x y hx hy => ?_⟩
  have h1 := norm_root_le hN (fun k => a k x) hy
  have h2 := hC x (by simpa using hx)
  rw [Real.norm_eq_abs] at h2
  have h3 := le_abs_self (∑ k ∈ Finset.range N, ‖a k x‖)
  calc ‖y‖ ≤ 1 + ∑ k ∈ Finset.range N, ‖a k x‖ := h1
    _ ≤ 1 + C := by linarith
    _ ≤ max 1 (1 + C) := le_max_right _ _

/-- Growth of the zeros of a backward-invariant entire correspondence: `|y| ≤ B (1 + |x|) ^ M`. -/
theorem root_growth (P Q : ℂ[X]) (N : ℕ) (a : ℕ → ℂ → ℂ)
    (hP : 2 ≤ P.natDegree) (hQ : Q.natDegree ≤ P.natDegree) (hN : 0 < N)
    (ha : ∀ k, Continuous (a k))
    (hinv : ∀ x y : ℂ, y ^ N + ∑ k ∈ Finset.range N, a k x * y ^ k = 0 →
      ∃ x' y' : ℂ, y' ^ N + ∑ k ∈ Finset.range N, a k x' * y' ^ k = 0 ∧
        P.eval x' = x ∧ Q.eval y' = y) :
    ∃ B : ℝ, ∃ M : ℕ, ∀ x y : ℂ, y ^ N + ∑ k ∈ Finset.range N, a k x * y ^ k = 0 →
      ‖y‖ ≤ B * (1 + ‖x‖) ^ M := by
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 1) (by omega)
  set d := P.natDegree with hd
  -- lower bound for `P` near infinity
  obtain ⟨c, hc, R₀, hR₀1, hR₀⟩ : ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w : ℂ, R₀ ≤ ‖w‖ →
      c * ‖w‖ ^ d ≤ ‖P.eval w‖ ∧ 2 * ‖w‖ ≤ ‖P.eval w‖ := by
    obtain ⟨R₀', hR₀'1, hR₀'⟩ := norm_eval_ge P (by omega)
    have hc : 0 < ‖P.leadingCoeff‖ / 2 := by
      have := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hP0)
      positivity
    refine ⟨_, hc, max R₀' (2 / (‖P.leadingCoeff‖ / 2)), le_trans hR₀'1 (le_max_left _ _),
      fun w hw => ⟨hR₀' w (le_trans (le_max_left _ _) hw), ?_⟩⟩
    have h1 := hR₀' w (le_trans (le_max_left _ _) hw)
    have hw1 : 1 ≤ ‖w‖ := le_trans hR₀'1 (le_trans (le_max_left _ _) hw)
    have hw2 := le_trans (le_max_right _ _) hw
    have hcw : 2 ≤ ‖P.leadingCoeff‖ / 2 * ‖w‖ := by rwa [div_le_iff₀ hc, mul_comm] at hw2
    have hsq : ‖w‖ ^ 2 ≤ ‖w‖ ^ d := pow_le_pow_right₀ hw1 hP
    nlinarith
  -- upper bound for `P` on the disc of radius `R₀`
  obtain ⟨CP, hCP⟩ : ∃ CP : ℝ, ∀ w : ℂ, ‖w‖ ≤ R₀ → ‖P.eval w‖ ≤ CP := by
    refine ⟨(∑ i ∈ Finset.range (d + 1), ‖P.coeff i‖) * max 1 R₀ ^ d, fun w hw => ?_⟩
    refine (norm_eval_le P w).trans ?_
    gcongr
  -- upper bound for `Q`
  obtain ⟨CQ, hCQ1, hCQ⟩ : ∃ CQ : ℝ, 1 ≤ CQ ∧ ∀ w : ℂ, max 1 ‖Q.eval w‖ ≤ CQ * max 1 ‖w‖ ^ d := by
    have hS : 0 ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨(∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) + 1, by linarith, fun w => ?_⟩
    have hm : 1 ≤ max 1 ‖w‖ ^ d := one_le_pow₀ (le_max_left _ _)
    have h1 := norm_eval_le Q w
    have h2 : max 1 ‖w‖ ^ Q.natDegree ≤ max 1 ‖w‖ ^ d := pow_le_pow_right₀ (le_max_left _ _) hQ
    apply max_le
    · nlinarith
    · nlinarith
  -- the scale `β`
  obtain ⟨β, hβ1, hβ⟩ : ∃ β : ℝ, 1 ≤ β ∧ 2 * β ≤ c * β ^ d := by
    refine ⟨max 1 (2 / c), le_max_left _ _, ?_⟩
    have hβ1 : (1 : ℝ) ≤ max 1 (2 / c) := le_max_left _ _
    have h2 : 2 ≤ c * max 1 (2 / c) := by
      have : 2 / c ≤ max 1 (2 / c) := le_max_right _ _
      rwa [div_le_iff₀ hc, mul_comm] at this
    have hsq : max 1 (2 / c) ^ 2 ≤ max 1 (2 / c) ^ d := pow_le_pow_right₀ hβ1 hP
    nlinarith
  have hβ0 : 0 < β := by linarith
  -- the radius `R₁` beyond which we follow zeros backwards
  obtain ⟨R₁, hR₁R₀, hR₁CP, hR₁β⟩ : ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ CP < R₁ ∧ 2 * β ≤ R₁ :=
    ⟨max (max R₀ (CP + 1)) (2 * β), le_trans (le_max_left _ _) (le_max_left _ _),
      lt_of_lt_of_le (lt_add_one CP) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_max_right _ _⟩
  have hR₁0 : 0 < R₁ := by linarith
  obtain ⟨B, hB1, hB⟩ := root_bound_ball hN a ha R₁
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (CQ * B ^ d) (one_lt_two : (1 : ℝ) < 2)
  have hBd : 1 ≤ B ^ d := one_le_pow₀ hB1
  have hCQM : CQ ≤ 2 ^ M := by nlinarith
  have claim : ∀ n : ℕ, ∀ x y : ℂ, y ^ N + ∑ k ∈ Finset.range N, a k x * y ^ k = 0 →
      R₁ ≤ ‖x‖ → ‖x‖ < R₁ * 2 ^ n → max 1 ‖y‖ ≤ (‖x‖ / β) ^ M := by
    intro n
    induction n with
    | zero =>
      intro x y _ h1 h2
      simp only [pow_zero, mul_one] at h2
      linarith
    | succ n ih =>
      intro x y hW h1 h2
      obtain ⟨x', y', hW', rfl, rfl⟩ := hinv x y hW
      have hx'R₀ : R₀ ≤ ‖x'‖ := by
        by_contra h
        have := hCP x' (not_le.1 h).le
        linarith
      obtain ⟨hlow, h2x⟩ := hR₀ x' hx'R₀
      have ht2 : 2 ≤ ‖P.eval x'‖ / β := by
        rw [le_div_iff₀ hβ0]; linarith
      rcases le_or_gt R₁ ‖x'‖ with hcase | hcase
      · have ih' := ih x' y' hW' hcase (by rw [pow_succ] at h2; linarith)
        have hst : (‖x'‖ / β) ^ d ≤ ‖P.eval x'‖ / β / 2 := by
          rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hx'd : 0 ≤ ‖x'‖ ^ d := by positivity
          have hβd : 0 ≤ β ^ d := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hβ hx'd, mul_le_mul_of_nonneg_right hlow hβd]
        have hy0 : 0 ≤ max 1 ‖y'‖ := le_trans zero_le_one (le_max_left _ _)
        have hxb : 0 ≤ ‖x'‖ / β := by positivity
        calc max 1 ‖Q.eval y'‖ ≤ CQ * max 1 ‖y'‖ ^ d := hCQ y'
          _ ≤ CQ * ((‖x'‖ / β) ^ M) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 ih' d) (by linarith)
          _ = CQ * ((‖x'‖ / β) ^ d) ^ M := by rw [pow_right_comm]
          _ ≤ CQ * (‖P.eval x'‖ / β / 2) ^ M := by gcongr
          _ = CQ / 2 ^ M * (‖P.eval x'‖ / β) ^ M := by rw [div_pow]; ring
          _ ≤ 1 * (‖P.eval x'‖ / β) ^ M := by
            gcongr
            rw [div_le_one (by positivity)]; exact hCQM
          _ = (‖P.eval x'‖ / β) ^ M := one_mul _
      · have hy' : ‖y'‖ ≤ B := hB x' y' hcase.le hW'
        calc max 1 ‖Q.eval y'‖ ≤ CQ * max 1 ‖y'‖ ^ d := hCQ y'
          _ ≤ CQ * B ^ d := by gcongr; exact max_le hB1 hy'
          _ ≤ 2 ^ M := hM.le
          _ ≤ (‖P.eval x'‖ / β) ^ M := by gcongr
  refine ⟨B, M, fun x y hW => ?_⟩
  have hx1 : 1 ≤ (1 + ‖x‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg x])
  rcases le_or_gt ‖x‖ R₁ with hx | hx
  · calc ‖y‖ ≤ B := hB x y hx hW
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * (1 + ‖x‖) ^ M := by gcongr
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖x‖ / R₁) (one_lt_two : (1 : ℝ) < 2)
    have h := claim n x y hW hx.le (by rwa [div_lt_iff₀ hR₁0, mul_comm] at hn)
    calc ‖y‖ ≤ max 1 ‖y‖ := le_max_right _ _
      _ ≤ (‖x‖ / β) ^ M := h
      _ ≤ (1 + ‖x‖) ^ M := by
        gcongr
        calc ‖x‖ / β ≤ ‖x‖ := div_le_self (norm_nonneg _) hβ1
          _ ≤ 1 + ‖x‖ := by linarith
      _ = 1 * (1 + ‖x‖) ^ M := (one_mul _).symm
      _ ≤ B * (1 + ‖x‖) ^ M := by gcongr

/-- The coefficients of a backward-invariant entire correspondence are polynomials. -/
theorem exists_polynomial_coeff (P Q : ℂ[X]) (N : ℕ) (a : ℕ → ℂ → ℂ)
    (hP : 2 ≤ P.natDegree) (hQ : Q.natDegree ≤ P.natDegree) (hN : 0 < N)
    (ha : ∀ k, Differentiable ℂ (a k))
    (hinv : ∀ x y : ℂ, y ^ N + ∑ k ∈ Finset.range N, a k x * y ^ k = 0 →
      ∃ x' y' : ℂ, y' ^ N + ∑ k ∈ Finset.range N, a k x' * y' ^ k = 0 ∧
        P.eval x' = x ∧ Q.eval y' = y) (k : ℕ) :
    ∃ p : ℂ[X], k < N → ∀ z, a k z = p.eval z := by
  obtain ⟨B, M, hB⟩ := root_growth P Q N a hP hQ hN (fun k => (ha k).continuous) hinv
  rcases lt_or_ge k N with hk | hk
  · obtain ⟨p, hp⟩ := exists_polynomial_of_growth (ha k)
      (A := max B 1 ^ N * N.choose (N / 2)) (D := M * N) (fun z => by
        have h := norm_coeff_le_of_roots (fun j => a j z) (B := B * (1 + ‖z‖) ^ M)
          (fun y hy => hB z y hy) hk
        have h1 : 1 ≤ (1 + ‖z‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg z])
        have hB1 : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
        have h2 : max (B * (1 + ‖z‖) ^ M) 1 ≤ max B 1 * (1 + ‖z‖) ^ M := by
          apply max_le
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
              _ ≤ max B 1 * (1 + ‖z‖) ^ M := mul_le_mul (le_max_right _ _) h1 zero_le_one hB1
        have h3 : 0 ≤ max (B * (1 + ‖z‖) ^ M) 1 := le_trans zero_le_one (le_max_right _ _)
        calc ‖a k z‖ ≤ max (B * (1 + ‖z‖) ^ M) 1 ^ N * N.choose (N / 2) := h
          _ ≤ (max B 1 * (1 + ‖z‖) ^ M) ^ N * N.choose (N / 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h3 h2 N) (by positivity)
          _ = max B 1 ^ N * N.choose (N / 2) * (1 + ‖z‖) ^ (M * N) := by
            rw [mul_pow, ← pow_mul]; ring)
    exact ⟨p, fun _ => hp⟩
  · exact ⟨0, fun h => absurd h (not_lt.2 hk)⟩

theorem main : ∀ (P Q : Polynomial ℂ) (N : ℕ) (a : ℕ → ℂ → ℂ), 2 ≤ Polynomial.natDegree P → Polynomial.natDegree Q ≤ Polynomial.natDegree P → 0 < N → (∀ k : ℕ, Differentiable ℂ (a k)) → (∀ x y : ℂ, y ^ N + Finset.sum (Finset.range N) (fun k : ℕ => a k x * y ^ k) = 0 → ∃ x' y' : ℂ, y' ^ N + Finset.sum (Finset.range N) (fun k : ℕ => a k x' * y' ^ k) = 0 ∧ Polynomial.eval x' P = x ∧ Polynomial.eval y' Q = y) → ∃ R : Polynomial (Polynomial ℂ), R ≠ 0 ∧ ∀ x y : ℂ, y ^ N + Finset.sum (Finset.range N) (fun k : ℕ => a k x * y ^ k) = 0 → Polynomial.evalEval x y R = 0 := by
  intro P Q N a hP hQ hN ha hinv
  choose p hp using exists_polynomial_coeff P Q N a hP hQ hN ha hinv
  refine ⟨monicPoly N p, (monicPoly_monic N p).ne_zero, fun x y hW => ?_⟩
  have h : (monicPoly N p).evalEval x y = y ^ N + ∑ k ∈ Finset.range N, a k x * y ^ k := by
    simp only [monicPoly, evalEval_add, evalEval_pow, evalEval_X, evalEval_finsetSum,
      evalEval_mul, evalEval_C]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hp k (Finset.mem_range.1 hk) x]
  rw [h, hW]

end Submission.Obl.backward_invariant_entire_correspondence_algebraic

theorem Submission.backward_invariant_entire_correspondence_algebraic : ∀ (P Q : Polynomial ℂ) (N : ℕ) (a : ℕ → ℂ → ℂ), 2 ≤ Polynomial.natDegree P → Polynomial.natDegree Q ≤ Polynomial.natDegree P → 0 < N → (∀ k : ℕ, Differentiable ℂ (a k)) → (∀ x y : ℂ, y ^ N + Finset.sum (Finset.range N) (fun k : ℕ => a k x * y ^ k) = 0 → ∃ x' y' : ℂ, y' ^ N + Finset.sum (Finset.range N) (fun k : ℕ => a k x' * y' ^ k) = 0 ∧ Polynomial.eval x' P = x ∧ Polynomial.eval y' Q = y) → ∃ R : Polynomial (Polynomial ℂ), R ≠ 0 ∧ ∀ x y : ℂ, y ^ N + Finset.sum (Finset.range N) (fun k : ℕ => a k x * y ^ k) = 0 → Polynomial.evalEval x y R = 0 :=
  Submission.Obl.backward_invariant_entire_correspondence_algebraic.main
