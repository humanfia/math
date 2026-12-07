import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ParabolicCriticalOrbit

/-!
# The parabolic data along the cycle

For `F = f_c^10` and a point `p ≠ 0` with `F p = p` and `F'(p) = 1`, the conjugacy
`conj ∘ F ∘ conj ∘ h = h ∘ F` with `h(w) = w² + c̄` gives `F'(f_c p) = 1` and
`F''(f_c p) = conj (F''(p) / (2p))` (`deriv_deriv_iterate_ten_tantibar_apply`). Hence the whole
cycle of a simple parabolic point of `f_c^5` of exact period five carries the same parabolic data,
and with `parabolic_critical_orbit` the point of the cycle attracting the critical value satisfies
every item of the parabolic data except `Im c³ ≠ 0` (`parabolic_data_at_cycle`).
-/

open Complex Filter Topology Set Function Metric Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.normalized_fatou_coordinates_five (exists_Q iterate_ten_eq)

namespace Submission.Obl.attachment_periodic_access_height

lemma eval_map_conj_apply (A : ℂ[X]) (u : ℂ) :
    (A.map (starRingEnd ℂ)).eval u = conj (A.eval (conj u)) := by
  rw [eval_map, ← Complex.conj_conj u, eval₂_at_apply, Complex.conj_conj]

/-- At an `F`-fixed point `p ≠ 0` with `F'(p) = 1`, the second derivative of `F = f_c^10` at `f_c p`
is `conj (F''(p) / (2p))`. -/
lemma deriv_deriv_iterate_ten_tantibar_apply {c p : ℂ} (hp : (Tantibar c)^[10] p = p)
    (hp0 : p ≠ 0) (h1 : deriv ((Tantibar c)^[10]) p = 1) :
    deriv (deriv ((Tantibar c)^[10])) (Tantibar c p) =
      conj (deriv (deriv ((Tantibar c)^[10])) p / (2 * p)) := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  set P : ℂ[X] := (Q.map (starRingEnd ℂ)).comp Q with hPdef
  have hFP : (Tantibar c)^[10] = fun w => P.eval w := iterate_ten_eq hQ
  have hd : deriv ((Tantibar c)^[10]) = fun w => P.derivative.eval w := by
    funext w
    rw [hFP, Polynomial.deriv]
  have hdd : deriv (deriv ((Tantibar c)^[10])) = fun w => P.derivative.derivative.eval w := by
    rw [hd]
    funext w
    rw [Polynomial.deriv]
  have hcommF : ∀ w, P.eval (Tantibar c w) = Tantibar c (P.eval w) := by
    intro w
    have := iterate_ten_tantibar_comm c w
    rw [hFP] at this
    exact this
  rw [hdd]
  rw [hd] at h1
  rw [hFP] at hp
  simp only at h1 hp ⊢
  set Hc : ℂ[X] := X ^ 2 + C (conj c) with hHc
  have hHeval : ∀ w, Hc.eval w = w ^ 2 + conj c := by intro w; simp [hHc]
  have hfH : ∀ w, Tantibar c w = conj (Hc.eval w) := by
    intro w
    rw [hHeval, tantibar_eq_conj]
  have hcomm : (P.map (starRingEnd ℂ)).comp Hc = Hc.comp P := by
    apply Polynomial.funext
    intro w
    rw [eval_comp, eval_comp, eval_map_conj_apply, ← hfH, hcommF, hfH, Complex.conj_conj]
  have hH1 : Hc.derivative = C 2 * X := by
    rw [hHc, derivative_add, derivative_X_pow, derivative_C, add_zero]
    norm_num
  have e1 := congrArg (fun A : ℂ[X] => A.derivative.eval p) hcomm
  have e2 := congrArg (fun A : ℂ[X] => A.derivative.derivative.eval p) hcomm
  simp only [derivative_comp, derivative_mul, derivative_map, hH1, eval_add, eval_mul,
    eval_comp, eval_C, eval_X, eval_map_conj_apply, hp, h1, derivative_C, zero_mul, zero_add,
    derivative_X, mul_one] at e1 e2
  rw [hHeval] at e1 e2
  set q : ℂ := conj (p ^ 2 + conj c) with hq
  have hqf : q = Tantibar c p := by rw [hq, tantibar_eq_conj]
  rw [← hqf]
  have hd1q : conj (P.derivative.eval q) = 1 := by
    have h2p : (2 : ℂ) * p ≠ 0 := mul_ne_zero two_ne_zero hp0
    have : 2 * p * conj (P.derivative.eval q) = 2 * p := by linear_combination e1
    calc conj (P.derivative.eval q) = (2 * p * conj (P.derivative.eval q)) / (2 * p) := by
          field_simp
      _ = 1 := by rw [this, div_self h2p]
  rw [hd1q] at e2
  have h2p : (2 : ℂ) * p ≠ 0 := mul_ne_zero two_ne_zero hp0
  have key2 : p * (conj (P.derivative.derivative.eval q) * (2 * p)) =
      p * P.derivative.derivative.eval p := by
    linear_combination e2 / 2
  have key : conj (P.derivative.derivative.eval q) = P.derivative.derivative.eval p / (2 * p) := by
    rw [eq_div_iff h2p]
    exact mul_left_cancel₀ hp0 key2
  rw [← key, Complex.conj_conj]

/-- The parabolic data propagate along the `f_c`-orbit of a parabolic `F`-fixed point. -/
lemma parabolic_data_iterate {c z : ℂ} (h10 : (Tantibar c)^[10] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (i : ℕ) :
    (Tantibar c)^[10] ((Tantibar c)^[i] z) = (Tantibar c)^[i] z ∧
      (Tantibar c)^[i] z ≠ 0 ∧ deriv ((Tantibar c)^[10]) ((Tantibar c)^[i] z) = 1 ∧
      deriv (deriv ((Tantibar c)^[10])) ((Tantibar c)^[i] z) ≠ 0 := by
  induction i with
  | zero =>
    refine ⟨h10, ?_, hd1, hd2⟩
    intro h0
    rw [Function.iterate_zero_apply] at h0
    rw [h0, deriv_iterate_ten_zero] at hd1
    exact zero_ne_one hd1
  | succ i ih =>
    obtain ⟨hfix, hne, h1, h2⟩ := ih
    have hs : (Tantibar c)^[i + 1] z = Tantibar c ((Tantibar c)^[i] z) :=
      Function.iterate_succ_apply' _ _ _
    have hfix' : (Tantibar c)^[10] ((Tantibar c)^[i + 1] z) = (Tantibar c)^[i + 1] z := by
      rw [hs, iterate_ten_tantibar_comm, hfix]
    have h1' : deriv ((Tantibar c)^[10]) ((Tantibar c)^[i + 1] z) = 1 := by
      rw [hs, deriv_iterate_ten_tantibar_apply hfix hne, h1, map_one]
    refine ⟨hfix', ?_, h1', ?_⟩
    · intro h0
      rw [h0, deriv_iterate_ten_zero] at h1'
      exact zero_ne_one h1'
    · rw [hs, deriv_deriv_iterate_ten_tantibar_apply hfix hne h1]
      have h2p : (2 : ℂ) * (Tantibar c)^[i] z ≠ 0 := mul_ne_zero two_ne_zero hne
      intro h0
      rw [map_eq_zero, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact h2 h0
      · exact h2p h0

/-- Exact period five propagates along the orbit. -/
lemma exact_period_five_iterate {c z : ℂ} (h5 : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z) (i : ℕ) :
    ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] ((Tantibar c)^[i] z) ≠ (Tantibar c)^[i] z := by
  intro n hn hn5 heq
  have hmul : ∀ m : ℕ, (Tantibar c)^[5 * m] z = z := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [show 5 * (m + 1) = 5 + 5 * m by ring, Function.iterate_add_apply, ih, h5]
  apply hper n hn hn5
  calc (Tantibar c)^[n] z = (Tantibar c)^[n] ((Tantibar c)^[5 * i] z) := by rw [hmul]
    _ = (Tantibar c)^[5 * i - i] ((Tantibar c)^[n] ((Tantibar c)^[i] z)) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          ← Function.iterate_add_apply]
        congr 1
        omega
    _ = (Tantibar c)^[5 * i - i] ((Tantibar c)^[i] z) := by rw [heq]
    _ = z := by rw [← Function.iterate_add_apply, show 5 * i - i + i = 5 * i by omega, hmul]

/-- **The parabolic data at the point of the cycle attracting the critical value.** If `z` has
exact period five for `f_c` and is a simple parabolic fixed point of `F = f_c^10`, then some point
`z' = f_c^k(z)` of its cycle satisfies all items of the parabolic data except `Im c³ ≠ 0`. -/
theorem parabolic_data_at_cycle {c z : ℂ} (h5 : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    ∃ k : ℕ, k ≤ 10 ∧
      (Injective (fun n : ℕ => (Tantibar c)^[n] 0) ∧
        (Tantibar c)^[5] ((Tantibar c)^[k] z) = (Tantibar c)^[k] z ∧
        (∀ n : ℕ, 0 < n → n < 5 →
          (Tantibar c)^[n] ((Tantibar c)^[k] z) ≠ (Tantibar c)^[k] z) ∧
        deriv ((Tantibar c)^[10]) ((Tantibar c)^[k] z) = 1 ∧
        deriv (deriv ((Tantibar c)^[10])) ((Tantibar c)^[k] z) ≠ 0 ∧
        Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 ((Tantibar c)^[k] z))) := by
  have h10 : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, h5, h5]
  obtain ⟨hinj, k, hk, htend⟩ := parabolic_critical_orbit h5 hd1 hd2
  obtain ⟨-, -, h1, h2⟩ := parabolic_data_iterate h10 hd1 hd2 k
  have h5k : (Tantibar c)^[5] ((Tantibar c)^[k] z) = (Tantibar c)^[k] z := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h5]
  exact ⟨k, hk, hinj, h5k, exact_period_five_iterate h5 hper k, h1, h2, htend⟩

end Submission.Obl.attachment_periodic_access_height
