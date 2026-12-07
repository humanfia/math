import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.CW
import Submission.Obl.simple_parabolic_five_component_gate.Basic

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Parametrization of the period-five fixed points near `cW`: numerical core

For a fixed initial point `q`, the parameters `b` with `f_b^5 q = q` are the fixed points of
the Newton-type map `Φ_q(b) = b - M (f_b^5 q - q)`, where `M` is a fixed real-linear map close
to the inverse of the real derivative of `b ↦ f_b^5 0` at `cW`.

The contraction estimates use exact divided differences: for two parameters `b, b'`,
`f_b^5 q - f_{b'}^5 q = A h + B h̄` with `h = b - b'`, where `(A, B)` follow the recursion
`A' = 1 + ū B̄`, `B' = ū Ā` along `u = f_b^n q + f_{b'}^n q`. Disk arithmetic encloses `(A, B)`
uniformly for `b, b'` in parameter disks around `cW` and `q` in a disk around `0`.
-/

open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.simple_parabolic_five_component_gate
namespace Param

open Submission.Seed.Mandelbar

/-! ### Rounded critical orbit of `f_cW` and its bounds -/

/-- Rounded `f_cW^2 0`. -/
noncomputable def pc2 : ℂ := ⟨87909 / 500000, 9368 / 15625⟩
/-- Rounded `f_cW^3 0`. -/
noncomputable def pc3 : ℂ := ⟨-1505151 / 1000000, -4003 / 125000⟩
/-- Rounded `f_cW^4 0`. -/
noncomputable def pc4 : ℂ := ⟨543927 / 500000, 41199 / 500000⟩

theorem le_norm_of_sq_le {z : ℂ} {B : ℝ} (h : B ^ 2 ≤ z.re ^ 2 + z.im ^ 2) :
    B ≤ ‖z‖ := by
  have h1 : B ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  by_contra hlt
  have hlt' := not_le.mp hlt
  nlinarith [norm_nonneg z]

theorem norm_cW_le : ‖cW‖ ≤ 297527 / 250000 :=
  norm_le_of_sq_le (by norm_num) (by simp only [cW_re, cW_im]; norm_num)
theorem norm_pc2_le : ‖pc2‖ ≤ 781 / 1250 :=
  norm_le_of_sq_le (by norm_num) (by simp only [pc2]; norm_num)
theorem norm_pc3_le : ‖pc3‖ ≤ 376373 / 250000 :=
  norm_le_of_sq_le (by norm_num) (by simp only [pc3]; norm_num)
theorem norm_pc4_le : ‖pc4‖ ≤ 1090971 / 1000000 :=
  norm_le_of_sq_le (by norm_num) (by simp only [pc4]; norm_num)

theorem cW_norm_ge : 1190107 / 1000000 ≤ ‖cW‖ :=
  le_norm_of_sq_le (by simp only [cW_re, cW_im]; norm_num)
theorem pc2_norm_ge : 624799 / 1000000 ≤ ‖pc2‖ :=
  le_norm_of_sq_le (by simp only [pc2]; norm_num)
theorem pc3_norm_ge : 1505491 / 1000000 ≤ ‖pc3‖ :=
  le_norm_of_sq_le (by simp only [pc3]; norm_num)
theorem pc4_norm_ge : 109097 / 100000 ≤ ‖pc4‖ :=
  le_norm_of_sq_le (by simp only [pc4]; norm_num)

theorem res0 : ‖Tantibar cW 0 - cW‖ ≤ 0 := by
  simp [Tantibar]
theorem res1 : ‖Tantibar cW cW - pc2‖ ≤ 1 / 1000000 :=
  norm_tantibar_cW_sub_le (by norm_num) (by simp only [cW_re, cW_im, pc2]; norm_num)
theorem res2 : ‖Tantibar cW pc2 - pc3‖ ≤ 1 / 1000000 :=
  norm_tantibar_cW_sub_le (by norm_num) (by simp only [pc2, pc3]; norm_num)
theorem res3 : ‖Tantibar cW pc3 - pc4‖ ≤ 1 / 1000000 :=
  norm_tantibar_cW_sub_le (by norm_num) (by simp only [pc3, pc4]; norm_num)
theorem res4 : ‖Tantibar cW pc4 - 0‖ ≤ 119 / 250000 :=
  norm_tantibar_cW_sub_le (by norm_num)
    (by simp only [pc4, Complex.zero_re, Complex.zero_im]; norm_num)

/-! ### Uniform disk enclosures of the first five iterates -/

/-- For `b ∈ closedBall cW δ` and `q ∈ closedBall 0 r`, the iterates `f_b^k q` (`k ≤ 5`)
lie in disks of radii `e_k` around the rounded critical orbit of `f_cW`. -/
def YEnc (δ r e1 e2 e3 e4 e5 : ℝ) : Prop :=
  ∀ b q : ℂ, ‖b - cW‖ ≤ δ → ‖q‖ ≤ r →
    ‖(Tantibar b)^[1] q - cW‖ ≤ e1 ∧ ‖(Tantibar b)^[2] q - pc2‖ ≤ e2 ∧
    ‖(Tantibar b)^[3] q - pc3‖ ≤ e3 ∧ ‖(Tantibar b)^[4] q - pc4‖ ≤ e4 ∧
    ‖(Tantibar b)^[5] q‖ ≤ e5

theorem yEnc_of {δ r e1 e2 e3 e4 e5 : ℝ}
    (h1 : r * (2 * 0 + r) + 0 + δ ≤ e1)
    (h2 : e1 * (2 * (297527 / 250000) + e1) + 1 / 1000000 + δ ≤ e2)
    (h3 : e2 * (2 * (781 / 1250) + e2) + 1 / 1000000 + δ ≤ e3)
    (h4 : e3 * (2 * (376373 / 250000) + e3) + 1 / 1000000 + δ ≤ e4)
    (h5 : e4 * (2 * (1090971 / 1000000) + e4) + 119 / 250000 + δ ≤ e5) :
    YEnc δ r e1 e2 e3 e4 e5 := by
  intro b q hb hq
  have s1 : ‖(Tantibar b)^[1] q - cW‖ ≤ e1 :=
    disk_step (a := 0) hb (by simpa using hq) (by simp) res0 h1
  have s2 : ‖(Tantibar b)^[2] q - pc2‖ ≤ e2 := disk_step hb s1 norm_cW_le res1 h2
  have s3 : ‖(Tantibar b)^[3] q - pc3‖ ≤ e3 := disk_step hb s2 norm_pc2_le res2 h3
  have s4 : ‖(Tantibar b)^[4] q - pc4‖ ≤ e4 := disk_step hb s3 norm_pc3_le res3 h4
  have s5 : ‖(Tantibar b)^[5] q - 0‖ ≤ e5 := disk_step hb s4 norm_pc4_le res4 h5
  exact ⟨s1, s2, s3, s4, by simpa using s5⟩

/-! ### Divided differences in the parameter -/

theorem mul_disk {x y x₀ y₀ : ℂ} {ex ey X Y : ℝ}
    (hx : ‖x - x₀‖ ≤ ex) (hy : ‖y - y₀‖ ≤ ey) (hX : ‖x₀‖ ≤ X) (hY : ‖y₀‖ ≤ Y) :
    ‖x * y - x₀ * y₀‖ ≤ X * ey + Y * ex + ex * ey := by
  have hex : 0 ≤ ex := (norm_nonneg _).trans hx
  have hey : 0 ≤ ey := (norm_nonneg _).trans hy
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  calc
    _ = ‖x₀ * (y - y₀) + y₀ * (x - x₀) + (x - x₀) * (y - y₀)‖ := by congr 1; ring
    _ ≤ ‖x₀ * (y - y₀)‖ + ‖y₀ * (x - x₀)‖ + ‖(x - x₀) * (y - y₀)‖ := norm_add₃_le
    _ ≤ _ := by simp only [norm_mul]; gcongr

/-- One step of the divided-difference recursion, with disk enclosures. -/
theorem dd_step {h d u A B α β υ α' β' : ℂ} {εA εB εu U Aα Bβ rα rβ εA' εB' : ℝ}
    (hd : d = A * h + B * conj h)
    (hA : ‖A - α‖ ≤ εA) (hB : ‖B - β‖ ≤ εB) (hu : ‖u - υ‖ ≤ εu)
    (hU : ‖υ‖ ≤ U) (hAα : ‖α‖ ≤ Aα) (hBβ : ‖β‖ ≤ Bβ)
    (hrα : ‖1 + conj υ * conj β - α'‖ ≤ rα) (hrβ : ‖conj υ * conj α - β'‖ ≤ rβ)
    (hεA : U * εB + Bβ * εu + εu * εB + rα ≤ εA')
    (hεB : U * εA + Aα * εu + εu * εA + rβ ≤ εB') :
    ∃ A' B' : ℂ, conj u * conj d + h = A' * h + B' * conj h ∧
      ‖A' - α'‖ ≤ εA' ∧ ‖B' - β'‖ ≤ εB' := by
  refine ⟨1 + conj u * conj B, conj u * conj A, ?_, ?_, ?_⟩
  · rw [hd]; simp only [map_add, map_mul, Complex.conj_conj]; ring
  · have h1 := mul_disk hu hB hU hBβ
    have h2 : ‖conj u * conj B - conj υ * conj β‖ = ‖u * B - υ * β‖ := by
      rw [← map_mul, ← map_mul, ← map_sub, Complex.norm_conj]
    calc ‖1 + conj u * conj B - α'‖
        = ‖(conj u * conj B - conj υ * conj β) + (1 + conj υ * conj β - α')‖ := by
          congr 1; ring
      _ ≤ ‖conj u * conj B - conj υ * conj β‖ + ‖1 + conj υ * conj β - α'‖ :=
          norm_add_le _ _
      _ ≤ εA' := by rw [h2]; linarith
  · have h1 := mul_disk hu hA hU hAα
    have h2 : ‖conj u * conj A - conj υ * conj α‖ = ‖u * A - υ * α‖ := by
      rw [← map_mul, ← map_mul, ← map_sub, Complex.norm_conj]
    calc ‖conj u * conj A - β'‖
        = ‖(conj u * conj A - conj υ * conj α) + (conj υ * conj α - β')‖ := by
          congr 1; ring
      _ ≤ ‖conj u * conj A - conj υ * conj α‖ + ‖conj υ * conj α - β'‖ :=
          norm_add_le _ _
      _ ≤ εB' := by rw [h2]; linarith

/-- The exact one-step identity for the divided difference of `Tantibar`. -/
theorem tantibar_sub_tantibar (b b' y y' : ℂ) :
    Tantibar b y - Tantibar b' y' = conj (y + y') * conj (y - y') + (b - b') := by
  simp only [Tantibar, map_add, map_sub]; ring

theorem norm_add_sub_le {y y' c : ℂ} {e f : ℝ} (hy : ‖y - c‖ ≤ e)
    (hy' : ‖y' - c‖ ≤ f) :
    ‖(y + y') - (c + c)‖ ≤ e + f := by
  calc ‖(y + y') - (c + c)‖ = ‖(y - c) + (y' - c)‖ := by congr 1; ring
    _ ≤ ‖y - c‖ + ‖y' - c‖ := norm_add_le _ _
    _ ≤ e + f := add_le_add hy hy'

/-- Centres of the divided-difference coefficients. -/
noncomputable def al3 : ℂ := ⟨60133 / 100000, 2947477 / 1000000⟩
noncomputable def al4 : ℂ := ⟨-135331 / 1000000, -3587144 / 1000000⟩
noncomputable def be4 : ℂ := ⟨-1621405 / 1000000, 891131 / 100000⟩
noncomputable def al5 : ℂ := ⟨-999063 / 250000, -19121207 / 1000000⟩
noncomputable def be5 : ℂ := ⟨148353 / 500000, 48918 / 6250⟩

theorem norm_two_cW_le : ‖cW + cW‖ ≤ 297527 / 125000 :=
  norm_le_of_sq_le (by norm_num)
    (by simp only [Complex.add_re, Complex.add_im, cW_re, cW_im]; norm_num)
theorem norm_two_pc2_le : ‖pc2 + pc2‖ ≤ 781 / 625 :=
  norm_le_of_sq_le (by norm_num)
    (by simp only [Complex.add_re, Complex.add_im, pc2]; norm_num)
theorem norm_two_pc3_le : ‖pc3 + pc3‖ ≤ 376373 / 125000 :=
  norm_le_of_sq_le (by norm_num)
    (by simp only [Complex.add_re, Complex.add_im, pc3]; norm_num)
theorem norm_two_pc4_le : ‖pc4 + pc4‖ ≤ 2181941 / 1000000 :=
  norm_le_of_sq_le (by norm_num)
    (by simp only [Complex.add_re, Complex.add_im, pc4]; norm_num)
theorem norm_conj_two_cW_le : ‖conj (cW + cW)‖ ≤ 297527 / 125000 := by
  rw [Complex.norm_conj]; exact norm_two_cW_le
theorem norm_conj_two_pc2_le : ‖conj (pc2 + pc2)‖ ≤ 781 / 625 := by
  rw [Complex.norm_conj]; exact norm_two_pc2_le
theorem norm_al3_le : ‖al3‖ ≤ 47003 / 15625 :=
  norm_le_of_sq_le (by norm_num) (by simp only [al3]; norm_num)
theorem norm_al4_le : ‖al4‖ ≤ 56089 / 15625 :=
  norm_le_of_sq_le (by norm_num) (by simp only [al4]; norm_num)
theorem norm_be4_le : ‖be4‖ ≤ 566101 / 62500 :=
  norm_le_of_sq_le (by norm_num) (by simp only [be4]; norm_num)

theorem rA3 : ‖1 + conj (pc2 + pc2) * conj (conj (cW + cW)) - al3‖ ≤ 1 / 2000000 := by
  apply norm_le_of_sq_le (by norm_num)
  simp only [pc2, al3, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, cW_re, cW_im]
  norm_num
theorem rA4 : ‖1 + conj (pc3 + pc3) * conj (conj (pc2 + pc2)) - al4‖ ≤ 1 / 2000000 := by
  apply norm_le_of_sq_le (by norm_num)
  simp only [pc2, pc3, al4, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  norm_num
theorem rB4 : ‖conj (pc3 + pc3) * conj al3 - be4‖ ≤ 1 / 5000000 := by
  apply norm_le_of_sq_le (by norm_num)
  simp only [pc3, al3, be4, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  norm_num
theorem rA5 : ‖1 + conj (pc4 + pc4) * conj be4 - al5‖ ≤ 1 / 2000000 := by
  apply norm_le_of_sq_le (by norm_num)
  simp only [pc4, be4, al5, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  norm_num
theorem rB5 : ‖conj (pc4 + pc4) * conj al4 - be5‖ ≤ 3 / 10000000 := by
  apply norm_le_of_sq_le (by norm_num)
  simp only [pc4, al4, be5, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  norm_num

/-- Divided differences of the fifth iterate in the parameter, with uniform enclosures. -/
theorem dd_of {δ1 δ2 r e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 a3 a4 b4 a5 b5 : ℝ}
    (E1 : YEnc δ1 r e1 e2 e3 e4 e5) (E2 : YEnc δ2 r f1 f2 f3 f4 f5)
    (h3a : 781 / 625 * (e1 + f1) + 297527 / 125000 * (e2 + f2) + (e2 + f2) * (e1 + f1) +
      1 / 2000000 ≤ a3)
    (h4a : 376373 / 125000 * (e2 + f2) + 781 / 625 * (e3 + f3) + (e3 + f3) * (e2 + f2) +
      1 / 2000000 ≤ a4)
    (h4b : 376373 / 125000 * a3 + 47003 / 15625 * (e3 + f3) + (e3 + f3) * a3 +
      1 / 5000000 ≤ b4)
    (h5a : 2181941 / 1000000 * b4 + 566101 / 62500 * (e4 + f4) + (e4 + f4) * b4 +
      1 / 2000000 ≤ a5)
    (h5b : 2181941 / 1000000 * a4 + 56089 / 15625 * (e4 + f4) + (e4 + f4) * a4 +
      3 / 10000000 ≤ b5)
    {b b' q : ℂ} (hb : ‖b - cW‖ ≤ δ1) (hb' : ‖b' - cW‖ ≤ δ2) (hq : ‖q‖ ≤ r) :
    ∃ A B : ℂ, (Tantibar b)^[5] q - (Tantibar b')^[5] q = A * (b - b') + B * conj (b - b') ∧
      ‖A - al5‖ ≤ a5 ∧ ‖B - be5‖ ≤ b5 := by
  obtain ⟨y1, y2, y3, y4, -⟩ := E1 b q hb hq
  obtain ⟨z1, z2, z3, z4, -⟩ := E2 b' q hb' hq
  have he1 : 0 ≤ e1 + f1 := add_nonneg ((norm_nonneg _).trans y1) ((norm_nonneg _).trans z1)
  have he2 : 0 ≤ e2 + f2 := add_nonneg ((norm_nonneg _).trans y2) ((norm_nonneg _).trans z2)
  set h := b - b' with hh
  have d1 : (Tantibar b)^[1] q - (Tantibar b')^[1] q = 1 * h + 0 * conj h := by
    simp only [Function.iterate_one, Tantibar, hh]; ring
  have step : ∀ n : ℕ, (Tantibar b)^[n + 1] q - (Tantibar b')^[n + 1] q =
      conj ((Tantibar b)^[n] q + (Tantibar b')^[n] q) *
        conj ((Tantibar b)^[n] q - (Tantibar b')^[n] q) + h := by
    intro n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tantibar_sub_tantibar]
  have st1 : (Tantibar b)^[2] q - (Tantibar b')^[2] q =
      conj ((Tantibar b)^[1] q + (Tantibar b')^[1] q) *
        conj ((Tantibar b)^[1] q - (Tantibar b')^[1] q) + h := step 1
  have st2 : (Tantibar b)^[3] q - (Tantibar b')^[3] q =
      conj ((Tantibar b)^[2] q + (Tantibar b')^[2] q) *
        conj ((Tantibar b)^[2] q - (Tantibar b')^[2] q) + h := step 2
  have st3 : (Tantibar b)^[4] q - (Tantibar b')^[4] q =
      conj ((Tantibar b)^[3] q + (Tantibar b')^[3] q) *
        conj ((Tantibar b)^[3] q - (Tantibar b')^[3] q) + h := step 3
  have st4 : (Tantibar b)^[5] q - (Tantibar b')^[5] q =
      conj ((Tantibar b)^[4] q + (Tantibar b')^[4] q) *
        conj ((Tantibar b)^[4] q - (Tantibar b')^[4] q) + h := step 4
  obtain ⟨A2, B2, d2, hA2, hB2⟩ := dd_step (α := 1) (β := 0) (α' := 1)
    (β' := conj (cW + cW)) (εA := 0) (εB := 0) (Aα := 1) (Bβ := 0) (rα := 0) (rβ := 0)
    (εA' := 0) (εB' := e1 + f1) d1
    (by simp) (by simp) (norm_add_sub_le y1 z1) norm_two_cW_le (by simp) (by simp)
    (by simp) (by simp) (by simp) (by linarith)
  obtain ⟨A3, B3, d3, hA3, hB3⟩ := dd_step (α' := al3) (β' := conj (pc2 + pc2))
    (Aα := 1) (rβ := 0) (εA' := a3) (εB' := e2 + f2) (st1.trans d2)
    hA2 hB2 (norm_add_sub_le y2 z2) norm_two_pc2_le (by simp) norm_conj_two_cW_le
    rA3 (by simp) (by linarith) (by linarith)
  obtain ⟨A4, B4, d4, hA4, hB4⟩ := dd_step (εA' := a4) (εB' := b4) (st2.trans d3)
    hA3 hB3 (norm_add_sub_le y3 z3) norm_two_pc3_le norm_al3_le norm_conj_two_pc2_le
    rA4 rB4 h4a h4b
  obtain ⟨A5, B5, d5, hA5, hB5⟩ := dd_step (εA' := a5) (εB' := b5) (st3.trans d4)
    hA4 hB4 (norm_add_sub_le y4 z4) norm_two_pc4_le norm_al4_le norm_be4_le
    rA5 rB5 h5a h5b
  exact ⟨A5, B5, st4.trans d5, hA5, hB5⟩

/-! ### The approximate inverse and the Newton-type map -/

/-- First coefficient of the approximate inverse `M v = m1 v + m2 v̄`. -/
noncomputable def m1 : ℂ := ⟨-1247883 / 100000000, 1492713 / 25000000⟩
/-- Second coefficient of the approximate inverse `M v = m1 v + m2 v̄`. -/
noncomputable def m2 : ℂ := ⟨-1853 / 2000000, -152753 / 6250000⟩

/-- The fixed real-linear map, close to the inverse of the parameter derivative of `f_b^5 0`
at `cW`. -/
noncomputable def Ml (v : ℂ) : ℂ := m1 * v + m2 * conj v

/-- The Newton-type map whose fixed points are the parameters `b` with `f_b^5 q = q`. -/
noncomputable def Phi (q b : ℂ) : ℂ := b - Ml ((Tantibar b)^[5] q - q)

theorem norm_m1_le : ‖m1‖ ≤ 304993 / 5000000 :=
  norm_le_of_sq_le (by norm_num) (by simp only [m1]; norm_num)
theorem norm_m2_le : ‖m2‖ ≤ 244581 / 10000000 :=
  norm_le_of_sq_le (by norm_num) (by simp only [m2]; norm_num)
theorem m1_norm_ge : 609 / 10000 ≤ ‖m1‖ :=
  le_norm_of_sq_le (by simp only [m1]; norm_num)

theorem resP : ‖1 - m1 * al5 - m2 * conj be5‖ ≤ 9 / 100000000 := by
  apply norm_le_of_sq_le (by norm_num)
  simp only [m1, m2, al5, be5, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  norm_num
theorem resQ : ‖m1 * be5 + m2 * conj al5‖ ≤ 1 / 10000000 := by
  apply norm_le_of_sq_le (by norm_num)
  simp only [m1, m2, al5, be5, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  norm_num

theorem Ml_sub (v w : ℂ) : Ml v - Ml w = Ml (v - w) := by
  simp only [Ml, map_sub]; ring

theorem norm_Ml_le (v : ℂ) : ‖Ml v‖ ≤ 8546 / 100000 * ‖v‖ := by
  calc ‖Ml v‖ ≤ ‖m1 * v‖ + ‖m2 * conj v‖ := norm_add_le _ _
    _ = ‖m1‖ * ‖v‖ + ‖m2‖ * ‖v‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
    _ ≤ 304993 / 5000000 * ‖v‖ + 244581 / 10000000 * ‖v‖ := by
      gcongr
      · exact norm_m1_le
      · exact norm_m2_le
    _ ≤ 8546 / 100000 * ‖v‖ := by nlinarith [norm_nonneg v]

theorem Ml_eq_zero {v : ℂ} (h : Ml v = 0) : v = 0 := by
  have h1 : m1 * v = -(m2 * conj v) := eq_neg_of_add_eq_zero_left h
  have h2 : ‖m1‖ * ‖v‖ = ‖m2‖ * ‖v‖ := by
    rw [← norm_mul, h1, norm_neg, norm_mul, Complex.norm_conj]
  have h3 : (‖m1‖ - ‖m2‖) * ‖v‖ = 0 := by rw [sub_mul, h2, sub_self]
  have h4 : ‖m1‖ - ‖m2‖ ≠ 0 := by
    have := m1_norm_ge; have := norm_m2_le; intro h0; linarith
  have h5 : ‖v‖ = 0 := (mul_eq_zero.mp h3).resolve_left h4
  exact norm_eq_zero.mp h5

theorem Phi_eq_self_iff {q b : ℂ} : Phi q b = b ↔ (Tantibar b)^[5] q = q := by
  constructor
  · intro h
    have h1 : Ml ((Tantibar b)^[5] q - q) = 0 := by
      have : b - Ml ((Tantibar b)^[5] q - q) = b := h
      linear_combination -this
    exact sub_eq_zero.mp (Ml_eq_zero h1)
  · intro h
    simp only [Phi, h, sub_self, Ml, map_zero, mul_zero, add_zero, sub_zero]

/-- The uniform contraction estimate for `Φ_q` on a pair of parameter disks. -/
theorem contract_of {δ1 δ2 r e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 a3 a4 b4 a5 b5 θ : ℝ}
    (E1 : YEnc δ1 r e1 e2 e3 e4 e5) (E2 : YEnc δ2 r f1 f2 f3 f4 f5)
    (h3a : 781 / 625 * (e1 + f1) + 297527 / 125000 * (e2 + f2) + (e2 + f2) * (e1 + f1) +
      1 / 2000000 ≤ a3)
    (h4a : 376373 / 125000 * (e2 + f2) + 781 / 625 * (e3 + f3) + (e3 + f3) * (e2 + f2) +
      1 / 2000000 ≤ a4)
    (h4b : 376373 / 125000 * a3 + 47003 / 15625 * (e3 + f3) + (e3 + f3) * a3 +
      1 / 5000000 ≤ b4)
    (h5a : 2181941 / 1000000 * b4 + 566101 / 62500 * (e4 + f4) + (e4 + f4) * b4 +
      1 / 2000000 ≤ a5)
    (h5b : 2181941 / 1000000 * a4 + 56089 / 15625 * (e4 + f4) + (e4 + f4) * a4 +
      3 / 10000000 ≤ b5)
    (hθ : 19 / 100000000 + 8546 / 100000 * (a5 + b5) ≤ θ)
    {q b b' : ℂ} (hq : ‖q‖ ≤ r) (hb : ‖b - cW‖ ≤ δ1) (hb' : ‖b' - cW‖ ≤ δ2) :
    ‖Phi q b - Phi q b'‖ ≤ θ * ‖b - b'‖ := by
  obtain ⟨A, B, hAB, hA, hB⟩ := dd_of E1 E2 h3a h4a h4b h5a h5b hb hb' hq
  have ha5 : 0 ≤ a5 := (norm_nonneg _).trans hA
  have hb5 : 0 ≤ b5 := (norm_nonneg _).trans hB
  have key : Phi q b - Phi q b' =
      (1 - m1 * A - m2 * conj B) * (b - b') + (-(m1 * B + m2 * conj A)) * conj (b - b') := by
    have e1 : Phi q b - Phi q b' =
        (b - b') - Ml ((Tantibar b)^[5] q - (Tantibar b')^[5] q) := by
      simp only [Phi, Ml, map_sub]; ring
    rw [e1, hAB]
    simp only [Ml, map_add, map_mul, Complex.conj_conj]
    ring
  have hP : ‖1 - m1 * A - m2 * conj B‖ ≤
      9 / 100000000 + 304993 / 5000000 * a5 + 244581 / 10000000 * b5 := by
    have e2 : 1 - m1 * A - m2 * conj B =
        (1 - m1 * al5 - m2 * conj be5) - m1 * (A - al5) - m2 * conj (B - be5) := by
      simp only [map_sub]; ring
    rw [e2]
    calc _ ≤ ‖(1 - m1 * al5 - m2 * conj be5) - m1 * (A - al5)‖ + ‖m2 * conj (B - be5)‖ :=
          norm_sub_le _ _
      _ ≤ ‖1 - m1 * al5 - m2 * conj be5‖ + ‖m1 * (A - al5)‖ +
          ‖m2 * conj (B - be5)‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖1 - m1 * al5 - m2 * conj be5‖ + ‖m1‖ * ‖A - al5‖ +
          ‖m2‖ * ‖B - be5‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ _ := by
          gcongr
          · exact resP
          · exact norm_m1_le
          · exact norm_m2_le
  have hQ : ‖-(m1 * B + m2 * conj A)‖ ≤
      1 / 10000000 + 304993 / 5000000 * b5 + 244581 / 10000000 * a5 := by
    have e3 : -(m1 * B + m2 * conj A) =
        -((m1 * be5 + m2 * conj al5) + m1 * (B - be5) + m2 * conj (A - al5)) := by
      simp only [map_sub]; ring
    rw [e3, norm_neg]
    calc _ ≤ ‖m1 * be5 + m2 * conj al5‖ + ‖m1 * (B - be5)‖ + ‖m2 * conj (A - al5)‖ :=
          norm_add₃_le
      _ = ‖m1 * be5 + m2 * conj al5‖ + ‖m1‖ * ‖B - be5‖ + ‖m2‖ * ‖A - al5‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ _ := by
          gcongr
          · exact resQ
          · exact norm_m1_le
          · exact norm_m2_le
  rw [key]
  calc _ ≤ ‖(1 - m1 * A - m2 * conj B) * (b - b')‖ +
        ‖(-(m1 * B + m2 * conj A)) * conj (b - b')‖ := norm_add_le _ _
    _ = ‖1 - m1 * A - m2 * conj B‖ * ‖b - b'‖ +
        ‖-(m1 * B + m2 * conj A)‖ * ‖b - b'‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
    _ ≤ (9 / 100000000 + 304993 / 5000000 * a5 + 244581 / 10000000 * b5) * ‖b - b'‖ +
        (1 / 10000000 + 304993 / 5000000 * b5 + 244581 / 10000000 * a5) * ‖b - b'‖ := by
        gcongr
    _ ≤ θ * ‖b - b'‖ := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith

/-! ### The four instances of the enclosures and of the contraction estimate -/

/-- Radius of the parameter disk on which the fixed points are constructed. -/
noncomputable def rhoP : ℝ := 3 / 400
/-- Radius of the disk of initial points along which the fixed points are constructed. -/
noncomputable def r1 : ℝ := 7 / 200

/-- Parameters in `closedBall cW rhoB`, initial points in `closedBall 0 r0`. -/
theorem yB0 : YEnc rhoB r0 (56859 / 5000000) (371977 / 10000000) (57867 / 1000000)
    (1875863 / 10000000) (4549671 / 10000000) :=
  yEnc_of (by norm_num [rhoB, r0]) (by norm_num [rhoB]) (by norm_num [rhoB])
    (by norm_num [rhoB]) (by norm_num [rhoB])

/-- The parameter `cW`, initial points in `closedBall 0 r0`. -/
theorem y00 : YEnc 0 r0 (6859 / 5000000) (32681 / 10000000) (8191 / 2000000)
    (123493 / 10000000) (13787 / 500000) :=
  yEnc_of (by norm_num [r0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Parameters in `closedBall cW rhoP`, initial points in `closedBall 0 r1`. -/
theorem yP1 : YEnc rhoP r1 (349 / 40000) (141723 / 5000000) (437239 / 10000000)
    (176331 / 1250000) (671341 / 2000000) :=
  yEnc_of (by norm_num [rhoP, r1]) (by norm_num [rhoP]) (by norm_num [rhoP])
    (by norm_num [rhoP]) (by norm_num [rhoP])

/-- The parameter `cW`, initial points in `closedBall 0 r1`. -/
theorem y01 : YEnc 0 r1 (49 / 40000) (29183 / 10000000) (36563 / 10000000)
    (22047 / 2000000) (123251 / 5000000) :=
  yEnc_of (by norm_num [r1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Contraction towards `cW`, used for the localization. -/
theorem contractB0 {q b b' : ℂ} (hq : ‖q‖ ≤ r0) (hb : ‖b - cW‖ ≤ rhoB)
    (hb' : ‖b' - cW‖ ≤ 0) : ‖Phi q b - Phi q b'‖ ≤ 3657 / 10000 * ‖b - b'‖ :=
  contract_of (a3 := 56379 / 500000) (a4 := 201779 / 1000000) (b4 := 106579 / 200000)
    (a5 := 3080231 / 1000000) (b5 := 599161 / 500000) yB0 y00
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hq hb hb'

/-- Contraction on `closedBall cW rhoB`, used for uniqueness. -/
theorem contractBB {q b b' : ℂ} (hq : ‖q‖ ≤ r0) (hb : ‖b - cW‖ ≤ rhoB)
    (hb' : ‖b' - cW‖ ≤ rhoB) : ‖Phi q b - Phi q b'‖ ≤ 441 / 625 * ‖b - b'‖ :=
  contract_of (a3 := 207191 / 1000000) (a4 := 94309 / 250000) (b4 := 995979 / 1000000)
    (a5 := 2972501 / 500000) (b5 := 72231 / 31250) yB0 yB0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hq hb hb'

/-- Contraction towards `cW` on the small disk, used for the self-map property. -/
theorem contractP0 {q b b' : ℂ} (hq : ‖q‖ ≤ r1) (hb : ‖b - cW‖ ≤ rhoP)
    (hb' : ‖b' - cW‖ ≤ 0) : ‖Phi q b - Phi q b'‖ ≤ 2769 / 10000 * ‖b - b'‖ :=
  contract_of (a3 := 43579 / 500000) (a4 := 154821 / 1000000) (b4 := 40909 / 100000)
    (a5 := 1166193 / 500000) (b5 := 226827 / 250000) yP1 y01
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hq hb hb'

/-- Contraction on `closedBall cW rhoP`, used for existence and the Lipschitz estimate. -/
theorem contractPP {q b b' : ℂ} (hq : ‖q‖ ≤ r1) (hb : ‖b - cW‖ ≤ rhoP)
    (hb' : ‖b' - cW‖ ≤ rhoP) : ‖Phi q b - Phi q b'‖ ≤ 5233 / 10000 * ‖b - b'‖ :=
  contract_of (a3 := 4929 / 31250) (a4 := 284923 / 1000000) (b4 := 75177 / 100000)
    (a5 := 4407837 / 1000000) (b5 := 1714831 / 1000000) yP1 yP1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hq hb hb'

end Param
end Submission.Obl.simple_parabolic_five_component_gate
