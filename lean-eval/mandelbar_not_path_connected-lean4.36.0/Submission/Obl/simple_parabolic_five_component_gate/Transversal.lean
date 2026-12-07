import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.CW
import Submission.Obl.nonsymmetric_parabolic_five_witness.Dynamics
import Submission.Obl.simple_parabolic_five_component_gate.Basic

/-!
# Parameter transversality at a parabolic fifth-return fixed point

Let `f_b(w) = w̄² + b`. For a fixed point `w`, the map `b ↦ f_b^n(w)` has the real
derivative `h ↦ A_n h + B_n h̄` at `a`, with `A_0 = B_0 = 0` and
`A_{n+1} = 1 + e_n B̄_n`, `B_{n+1} = e_n Ā_n`, where `e_n = 2 conj (f_a^n w)`.
Hence `A_{n+2} = 1 + 4 conj (f_a^{n+1} w) f_a^n w A_n`.

Take `w = z = f_a(p)` on the five-cycle of `p`, and write `u_k = f_a^k z`
(`u_4 = p`, `u_{k+5} = u_k`). Then
`A_10 = 1 + 4 p̄ u₃ (1 + 4 ū₂ u₁ (1 + 4 ū₀ p (1 + 4 ū₃ u₂)))`.
The parabolic condition gives `32 ‖p‖ ‖u₀‖ ‖u₁‖ ‖u₂‖ ‖u₃‖ = 1`; with it, `A_10 = 0`
would force
`‖1 + 4 ū₃ u₂ (1 + 4 ū₁ u₀)‖ = 2 ‖u₃‖ ‖1 + 4 ū₂ u₁‖`,
which disk arithmetic along the localized critical orbit rules out
(the left side is about `19.5`, the right side about `7.8`).
-/

open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.simple_parabolic_five_component_gate

/-! ### The parameter derivative along an orbit -/

/-- Coefficients `(A_n, B_n)` of the real parameter derivative `h ↦ A_n h + B_n h̄`
of `b ↦ f_b^n(w)` at `a`. -/
private noncomputable def parCoef (a w : ℂ) : ℕ → ℂ × ℂ
  | 0 => (0, 0)
  | n + 1 => (1 + 2 * conj ((Tantibar a)^[n] w) * conj (parCoef a w n).2,
      2 * conj ((Tantibar a)^[n] w) * conj (parCoef a w n).1)

private theorem hasFDerivAt_param (a w : ℂ) (n : ℕ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun b : ℂ => (Tantibar b)^[n] w) L a ∧
      ∀ h : ℂ, L h = (parCoef a w n).1 * h + (parCoef a w n).2 * conj h := by
  induction n with
  | zero =>
    refine ⟨0, hasFDerivAt_const w a, fun h => ?_⟩
    simp [parCoef]
  | succ n ih =>
    obtain ⟨L, hL, hLh⟩ := ih
    have hc := (Complex.conjCLE.hasFDerivAt (x := (Tantibar a)^[n] w)).comp a hL
    have hsum := (hc.mul hc).add (hasFDerivAt_id a)
    refine ⟨_, hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => ?_),
      fun h => ?_⟩
    · simp [Function.iterate_succ_apply', Tantibar, sq]
    · simp [hLh, parCoef]
      ring

/-- A vanishing real derivative forces `A_n = 0` (evaluate at `1` and at `I`). -/
private theorem parCoef_eq_zero_of_fderiv {a w : ℂ} {n : ℕ}
    (h0 : fderiv ℝ (fun b : ℂ => (Tantibar b)^[n] w) a = 0) : (parCoef a w n).1 = 0 := by
  obtain ⟨L, hL, hLh⟩ := hasFDerivAt_param a w n
  rw [hL.fderiv] at h0
  have e1 : (parCoef a w n).1 * 1 + (parCoef a w n).2 * conj 1 = 0 := by
    rw [← hLh, h0]; rfl
  have e2 : (parCoef a w n).1 * Complex.I + (parCoef a w n).2 * conj Complex.I = 0 := by
    rw [← hLh, h0]; rfl
  rw [map_one] at e1
  rw [Complex.conj_I] at e2
  linear_combination (e1 - Complex.I * e2) / 2 +
    ((parCoef a w n).1 - (parCoef a w n).2) / 2 * Complex.I_mul_I

private theorem parCoef_add_two (a w : ℂ) (n : ℕ) :
    (parCoef a w (n + 2)).1 =
      1 + 4 * conj ((Tantibar a)^[n + 1] w) * (Tantibar a)^[n] w * (parCoef a w n).1 := by
  simp only [parCoef, map_add, map_mul, map_one, map_ofNat, Complex.conj_conj]
  ring

private theorem parCoef_two (a w : ℂ) : (parCoef a w 2).1 = 1 := by
  rw [parCoef_add_two]; simp [parCoef]

private theorem parCoef_ten (a w : ℂ) :
    (parCoef a w 10).1 =
      1 + 4 * conj ((Tantibar a)^[9] w) * (Tantibar a)^[8] w *
        (1 + 4 * conj ((Tantibar a)^[7] w) * (Tantibar a)^[6] w *
          (1 + 4 * conj ((Tantibar a)^[5] w) * (Tantibar a)^[4] w *
            (1 + 4 * conj ((Tantibar a)^[3] w) * (Tantibar a)^[2] w))) := by
  rw [parCoef_add_two, parCoef_add_two, parCoef_add_two, parCoef_add_two, parCoef_two,
    mul_one]

/-! ### The multiplier of the fifth return -/

private theorem norm_jet_a_succ (c z : ℂ) (n : ℕ) :
    ‖(jet c z (n + 1)).a‖ = 2 * ‖(Tantibar c)^[n] z‖ * ‖(jet c z n).a‖ := by
  simp only [jet, norm_mul, Complex.norm_conj, jet_value, Complex.norm_ofNat]

private theorem norm_jet_a_five (c z : ℂ) :
    ‖(jet c z 5).a‖ = 32 * (‖z‖ * ‖(Tantibar c)^[1] z‖ * ‖(Tantibar c)^[2] z‖ *
      ‖(Tantibar c)^[3] z‖ * ‖(Tantibar c)^[4] z‖) := by
  rw [norm_jet_a_succ, norm_jet_a_succ, norm_jet_a_succ, norm_jet_a_succ, norm_jet_a_succ]
  simp only [jet, norm_one, Function.iterate_zero_apply]
  ring

/-- At a parabolic fifth-return fixed point the multiplier of the fifth return has
modulus one. -/
private theorem norm_jet_five_eq_one {c p : ℂ} (hfix : (Tantibar c)^[5] p = p)
    (hpar : deriv ((Tantibar c)^[10]) p = 1) : ‖(jet c p 5).a‖ = 1 := by
  rw [deriv_ten] at hpar
  have hv : (jet c p 5).v = p := by simpa using hfix
  rw [show (10 : ℕ) = 5 + 5 by rfl, jet_slope_add, hv] at hpar
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    Complex.conj_conj] at hpar
  rw [Complex.mul_conj'] at hpar
  have h2 : ‖(jet c p 5).a‖ ^ 2 = 1 := by exact_mod_cast hpar
  have h0 := norm_nonneg (jet c p 5).a
  nlinarith

/-! ### The algebraic reduction -/

/-- If `A_10 = 0` on a cycle of multiplier modulus one, two explicit quantities
along the first four points of the cycle coincide. -/
private theorem key_algebra {q u0 u1 u2 u3 : ℂ}
    (hN : 32 * (‖q‖ * ‖u0‖ * ‖u1‖ * ‖u2‖ * ‖u3‖) = 1)
    (hA : 1 + 4 * conj q * u3 * (1 + 4 * conj u2 * u1 *
      (1 + 4 * conj u0 * q * (1 + 4 * conj u3 * u2))) = 0) :
    ‖1 + 4 * conj u3 * u2 * (1 + 4 * conj u1 * u0)‖ = 2 * ‖u3‖ * ‖1 + 4 * conj u2 * u1‖ := by
  have hC : 1024 * (q * conj q) * (u0 * conj u0) * (u1 * conj u1) * (u2 * conj u2) *
      (u3 * conj u3) = 1 := by
    have h2 : ((32 * (‖q‖ * ‖u0‖ * ‖u1‖ * ‖u2‖ * ‖u3‖) : ℝ) : ℂ) ^ 2 = 1 := by
      rw [hN]; norm_num
    simp only [Complex.mul_conj']
    push_cast at h2
    linear_combination h2
  have hX : 1 + 4 * conj u3 * u2 * (1 + 4 * conj u1 * u0) =
      -(4 * conj q * u3 * (1 + 4 * conj u2 * u1) * (16 * conj u3 * u2 * conj u1 * u0)) := by
    linear_combination (16 * conj u3 * u2 * conj u1 * u0) * hA -
      (1 + 4 * conj u3 * u2) * hC
  rw [hX, norm_neg]
  simp only [norm_mul, Complex.norm_conj, Complex.norm_ofNat]
  linear_combination (2 * ‖u3‖ * ‖1 + 4 * conj u2 * u1‖) * hN

/-! ### Disk arithmetic along the critical orbit -/

private theorem tr_mul_disk {x y x₀ y₀ : ℂ} {ex ey X Y : ℝ}
    (hx : ‖x - x₀‖ ≤ ex) (hy : ‖y - y₀‖ ≤ ey)
    (hX : ‖x₀‖ ≤ X) (hY : ‖y₀‖ ≤ Y) :
    ‖x * y - x₀ * y₀‖ ≤ X * ey + Y * ex + ex * ey := by
  have hex : 0 ≤ ex := (norm_nonneg _).trans hx
  have hey : 0 ≤ ey := (norm_nonneg _).trans hy
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  calc
    _ = ‖x₀ * (y - y₀) + y₀ * (x - x₀) + (x - x₀) * (y - y₀)‖ := by congr 1; ring
    _ ≤ ‖x₀ * (y - y₀)‖ + ‖y₀ * (x - x₀)‖ + ‖(x - x₀) * (y - y₀)‖ := norm_add₃_le
    _ ≤ _ := by simp only [norm_mul]; gcongr

private theorem tr_le_norm_of_sq_le {z : ℂ} {L : ℝ} (h : L ^ 2 ≤ z.re ^ 2 + z.im ^ 2) :
    L ≤ ‖z‖ := by
  have h2 : L ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have h0 := norm_nonneg z
  nlinarith

private theorem tr_le_norm_of_near {u c : ℂ} {r L : ℝ} (h : ‖u - c‖ ≤ r)
    (hc : L + r ≤ ‖c‖) : L ≤ ‖u‖ := by
  have := norm_sub_norm_le c u
  rw [norm_sub_rev] at this
  linarith

private theorem tr_norm_le_of_near {u c : ℂ} {r U : ℝ} (h : ‖u - c‖ ≤ r)
    (hc : ‖c‖ + r ≤ U) : ‖u‖ ≤ U := by
  have := norm_sub_norm_le u c
  linarith

open Submission.Seed.Mandelbar in
/-- Localization of the first four points of the orbit of `p` (after the critical
value) for `‖a - cW‖ ≤ 19/2000` and `‖p‖ ≤ 1/27`. -/
private theorem tr_localize {a p : ℂ} (ha : ‖a - cW‖ ≤ 19 / 2000) (hp : ‖p‖ ≤ 1 / 27) :
    ‖Tantibar a p - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 11 / 1000 ∧
    ‖Tantibar a (Tantibar a p) - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ 9 / 250 ∧
    ‖Tantibar a (Tantibar a (Tantibar a p)) -
      ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤ 7 / 125 ∧
    ‖Tantibar a (Tantibar a (Tantibar a (Tantibar a p))) -
      ⟨543927 / 500000, 41199 / 500000⟩‖ ≤ 1 / 5 := by
  have h0 : ‖p - 0‖ ≤ 1 / 27 := by simpa using hp
  have h1 : ‖Tantibar a p - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 11 / 1000 :=
    disk_step (B := 0) (e := 0) ha h0 (by simp)
      (norm_tantibar_cW_sub_le le_rfl (by norm_num)) (by norm_num)
  have h2 : ‖Tantibar a (Tantibar a p) - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ 9 / 250 :=
    disk_step (B := 297527 / 250000) (e := 1 / 1000000) ha h1
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have h3 : ‖Tantibar a (Tantibar a (Tantibar a p)) -
      ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤ 7 / 125 :=
    disk_step (B := 781 / 1250) (e := 1 / 1000000) ha h2
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have h4 : ‖Tantibar a (Tantibar a (Tantibar a (Tantibar a p))) -
      ⟨543927 / 500000, 41199 / 500000⟩‖ ≤ 1 / 5 :=
    disk_step (B := 376373 / 250000) (e := 1 / 1000000) ha h3
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨h1, h2, h3, h4⟩

open Submission.Seed.Mandelbar in
/-- The two quantities of `key_algebra` are far apart near the centre orbit
(numerically about `7.8` and `19.5`). Certified bounds: `‖u₃‖ ≥ 0.89`, `‖u₂‖ ≥ 1.449`,
`‖1 + 4 ū₁ u₀‖ ≥ 2.807`, `‖1 + 4 ū₂ u₁‖ ≤ 5.13`. -/
private theorem key_ineq {u0 u1 u2 u3 : ℂ}
    (h0 : ‖u0 - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 11 / 1000)
    (h1 : ‖u1 - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ 9 / 250)
    (h2 : ‖u2 - ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤ 7 / 125)
    (h3 : ‖u3 - ⟨543927 / 500000, 41199 / 500000⟩‖ ≤ 1 / 5) :
    2 * ‖u3‖ * ‖1 + 4 * conj u2 * u1‖ <
      ‖1 + 4 * conj u3 * u2 * (1 + 4 * conj u1 * u0)‖ := by
  have hu3 : 89 / 100 ≤ ‖u3‖ := tr_le_norm_of_near h3 (tr_le_norm_of_sq_le (by norm_num))
  have hu2 : 1449 / 1000 ≤ ‖u2‖ := tr_le_norm_of_near h2 (tr_le_norm_of_sq_le (by norm_num))
  have hu2' : ‖u2‖ ≤ 376373 / 250000 + 7 / 125 :=
    tr_norm_le_of_near h2 (by
      have := norm_le_of_sq_le (z := ⟨-1505151 / 1000000, -4003 / 125000⟩)
        (B := 376373 / 250000) (by norm_num) (by norm_num)
      linarith)
  have hu1' : ‖u1‖ ≤ 781 / 1250 + 9 / 250 :=
    tr_norm_le_of_near h1 (by
      have := norm_le_of_sq_le (z := ⟨87909 / 500000, 9368 / 15625⟩)
        (B := 781 / 1250) (by norm_num) (by norm_num)
      linarith)
  -- upper bound for `‖1 + 4 ū₂ u₁‖`
  have hw2 : ‖1 + 4 * conj u2 * u1‖ ≤ 1 + 4 * ((376373 / 250000 + 7 / 125) *
      (781 / 1250 + 9 / 250)) := by
    calc ‖1 + 4 * conj u2 * u1‖ ≤ ‖(1 : ℂ)‖ + ‖4 * conj u2 * u1‖ := norm_add_le _ _
      _ = 1 + 4 * (‖u2‖ * ‖u1‖) := by
        simp only [norm_one, norm_mul, Complex.norm_conj, Complex.norm_ofNat]; ring
      _ ≤ _ := by gcongr
  -- lower bound for `‖1 + 4 ū₁ u₀‖`
  have hc1 : ‖conj u1 - conj ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ 9 / 250 := by
    rw [← map_sub, Complex.norm_conj]; exact h1
  have hm := tr_mul_disk hc1 h0
    (X := 781 / 1250) (Y := 297527 / 250000)
    (by rw [Complex.norm_conj]; exact norm_le_of_sq_le (by norm_num) (by norm_num))
    (norm_le_of_sq_le (by norm_num) (by norm_num))
  have hW : (3008 / 1000 : ℝ) ≤
      ‖1 + 4 * conj (⟨87909 / 500000, 9368 / 15625⟩ : ℂ) * ⟨-5883 / 5000, 447 / 2500⟩‖ := by
    apply tr_le_norm_of_sq_le
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    norm_num
  have hw1 : 3008 / 1000 - 4 * (781 / 1250 * (11 / 1000) + 297527 / 250000 * (9 / 250) +
      9 / 250 * (11 / 1000)) ≤ ‖1 + 4 * conj u1 * u0‖ := by
    refine tr_le_norm_of_near (c := 1 + 4 * conj (⟨87909 / 500000, 9368 / 15625⟩ : ℂ) *
      ⟨-5883 / 5000, 447 / 2500⟩) (r := 4 * (781 / 1250 * (11 / 1000) +
        297527 / 250000 * (9 / 250) + 9 / 250 * (11 / 1000))) ?_ ?_
    · calc _ = ‖(4 : ℂ) * (conj u1 * u0 - conj (⟨87909 / 500000, 9368 / 15625⟩ : ℂ) *
            ⟨-5883 / 5000, 447 / 2500⟩)‖ := by congr 1; ring
        _ = 4 * ‖conj u1 * u0 - conj (⟨87909 / 500000, 9368 / 15625⟩ : ℂ) *
            ⟨-5883 / 5000, 447 / 2500⟩‖ := by
          rw [norm_mul, Complex.norm_ofNat]
        _ ≤ _ := by gcongr
    · linarith
  -- combine
  set t := ‖u3‖
  set s := ‖u2‖
  set m := ‖1 + 4 * conj u1 * u0‖
  set n := ‖1 + 4 * conj u2 * u1‖
  have hX : 4 * t * s * m - 1 ≤ ‖1 + 4 * conj u3 * u2 * (1 + 4 * conj u1 * u0)‖ := by
    have h := norm_sub_le (1 + 4 * conj u3 * u2 * (1 + 4 * conj u1 * u0)) 1
    rw [add_sub_cancel_left, norm_one] at h
    simp only [norm_mul, Complex.norm_conj, Complex.norm_ofNat] at h
    linarith
  have hsm : (1449 / 1000) * (3008 / 1000 - 4 * (781 / 1250 * (11 / 1000) +
      297527 / 250000 * (9 / 250) + 9 / 250 * (11 / 1000))) ≤ s * m :=
    mul_le_mul hu2 hw1 (by norm_num) (norm_nonneg _)
  have ht0 : 0 ≤ t := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hsm ht0, mul_le_mul_of_nonneg_left hw2 ht0]

/-! ### Transversality -/

open Submission.Seed.Mandelbar in
/-- At a parabolic fifth-return fixed point `p` near the critical point, the real
parameter derivative of the tenth iterate at the characteristic point `f_a(p)`
does not vanish. -/
theorem transversal {a p : ℂ} (ha : ‖a - cW‖ ≤ rhoL) (hp : ‖p‖ ≤ r0)
    (hfix : (Tantibar a)^[5] p = p) (hpar : deriv ((Tantibar a)^[10]) p = 1) :
    fderiv ℝ (fun b : ℂ => (Tantibar b)^[10] (Tantibar a p)) a ≠ 0 := by
  intro h0
  have hA := parCoef_eq_zero_of_fderiv h0
  rw [parCoef_ten] at hA
  have hz5 : (Tantibar a)^[5] (Tantibar a p) = Tantibar a p := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]
  have hp4 : (Tantibar a)^[4] (Tantibar a p) = p := by
    rw [← Function.iterate_succ_apply]; exact hfix
  have h9 : (Tantibar a)^[9] (Tantibar a p) = p := by
    rw [show (9 : ℕ) = 4 + 5 from rfl, Function.iterate_add_apply, hz5, hp4]
  have h8 : (Tantibar a)^[8] (Tantibar a p) = (Tantibar a)^[3] (Tantibar a p) := by
    rw [show (8 : ℕ) = 3 + 5 from rfl, Function.iterate_add_apply, hz5]
  have h7 : (Tantibar a)^[7] (Tantibar a p) = (Tantibar a)^[2] (Tantibar a p) := by
    rw [show (7 : ℕ) = 2 + 5 from rfl, Function.iterate_add_apply, hz5]
  have h6 : (Tantibar a)^[6] (Tantibar a p) = (Tantibar a)^[1] (Tantibar a p) := by
    rw [show (6 : ℕ) = 1 + 5 from rfl, Function.iterate_add_apply, hz5]
  rw [h9, h8, h7, h6, hz5, hp4] at hA
  have hN : 32 * (‖p‖ * ‖Tantibar a p‖ * ‖(Tantibar a)^[1] (Tantibar a p)‖ *
      ‖(Tantibar a)^[2] (Tantibar a p)‖ * ‖(Tantibar a)^[3] (Tantibar a p)‖) = 1 := by
    rw [← norm_jet_five_eq_one hfix hpar, norm_jet_a_five]
    rfl
  have hEq := key_algebra hN hA
  have ha' : ‖a - cW‖ ≤ 19 / 2000 := ha
  have hp' : ‖p‖ ≤ 1 / 27 := hp
  obtain ⟨l0, l1, l2, l3⟩ := tr_localize ha' hp'
  have hLt := key_ineq (u0 := Tantibar a p) (u1 := (Tantibar a)^[1] (Tantibar a p))
    (u2 := (Tantibar a)^[2] (Tantibar a p)) (u3 := (Tantibar a)^[3] (Tantibar a p))
    l0 l1 l2 l3
  exact absurd hEq (ne_of_gt hLt)

end Submission.Obl.simple_parabolic_five_component_gate
