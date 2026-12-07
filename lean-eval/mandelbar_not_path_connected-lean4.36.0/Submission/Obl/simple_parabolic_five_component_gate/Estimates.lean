import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.CW
import Submission.Obl.nonsymmetric_parabolic_five_witness.Dynamics
import Submission.Obl.simple_parabolic_five_component_gate.Basic

/-!
# Explicit estimates for the fifth return near `cW`

All estimates are disk arithmetic along the critical orbit
`0 → cW → m₂ → m₃ → m₄` of `f_{cW}` (the centres of
`Submission.Seed.Mandelbar.norm_iterate_five_le`), with one parameter disk around `cW`.
Differences of two orbits are controlled by the exact identity
`‖f_c x - f_c x'‖ = ‖x - x'‖ ‖x + x'‖` (`norm_tantibar_sub`), so that
`‖f_c^n x - f_c^n x'‖ = ‖x - x'‖ ∏_{k<n} ‖f_c^k x + f_c^k x'‖`: no Taylor remainder occurs.
The derivative of the tenth iterate at a fifth-return fixed point is
`‖(jet c w 5).a‖² = (32 ∏_{k<5} ‖f_c^k w‖)²`.
-/

open Function Filter Set
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate Topology NNReal

namespace Submission.Obl.simple_parabolic_five_component_gate

open Submission.Obl.nonsymmetric_parabolic_five_witness (jet jet_value deriv_ten jet_slope_add)

section Helpers

open Submission.Seed.Mandelbar

private lemma est_le_norm {z : ℂ} {M : ℝ} (h : M ^ 2 ≤ z.re ^ 2 + z.im ^ 2) :
    M ≤ ‖z‖ := by
  have h1 : M ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  nlinarith [norm_nonneg z]

/-! Norms of the centres `cW, m₂, m₃, m₄`. -/

private lemma est_m1_ge : (11901 / 10000 : ℝ) ≤ ‖(⟨-5883 / 5000, 447 / 2500⟩ : ℂ)‖ :=
  est_le_norm (by norm_num)

private lemma est_m2_ge : (6247 / 10000 : ℝ) ≤ ‖(⟨87909 / 500000, 9368 / 15625⟩ : ℂ)‖ :=
  est_le_norm (by norm_num)

private lemma est_m3_ge : (7527 / 5000 : ℝ) ≤ ‖(⟨-1505151 / 1000000, -4003 / 125000⟩ : ℂ)‖ :=
  est_le_norm (by norm_num)

private lemma est_m4_ge : (10909 / 10000 : ℝ) ≤ ‖(⟨543927 / 500000, 41199 / 500000⟩ : ℂ)‖ :=
  est_le_norm (by norm_num)

private lemma est_m1_le : ‖(⟨-5883 / 5000, 447 / 2500⟩ : ℂ)‖ ≤ 5951 / 5000 :=
  norm_le_of_sq_le (by norm_num) (by norm_num)

private lemma est_m2_le : ‖(⟨87909 / 500000, 9368 / 15625⟩ : ℂ)‖ ≤ 781 / 1250 :=
  norm_le_of_sq_le (by norm_num) (by norm_num)

private lemma est_m3_le : ‖(⟨-1505151 / 1000000, -4003 / 125000⟩ : ℂ)‖ ≤ 3011 / 2000 :=
  norm_le_of_sq_le (by norm_num) (by norm_num)

private lemma est_m4_le : ‖(⟨543927 / 500000, 41199 / 500000⟩ : ℂ)‖ ≤ 1091 / 1000 :=
  norm_le_of_sq_le (by norm_num) (by norm_num)

/-- First step from a small disk around the critical point. -/
private lemma est_first {c z : ℂ} {δ r ρ : ℝ} (hc : ‖c - cW‖ ≤ δ) (hz : ‖z‖ ≤ r)
    (h : r * r + δ ≤ ρ) : ‖Tantibar c z - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ ρ := by
  have e : Tantibar c z - (⟨-5883 / 5000, 447 / 2500⟩ : ℂ) = conj z ^ 2 + (c - cW) := by
    rw [cW_eq_mk]; simp only [Tantibar]; ring
  rw [e]
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  calc ‖conj z ^ 2 + (c - cW)‖ ≤ ‖conj z ^ 2‖ + ‖c - cW‖ := norm_add_le _ _
    _ = ‖z‖ * ‖z‖ + ‖c - cW‖ := by rw [norm_pow, Complex.norm_conj, sq]
    _ ≤ r * r + δ := add_le_add (mul_le_mul hz hz (norm_nonneg _) hr) hc
    _ ≤ ρ := h

/-- The common disk chain `cW → m₂ → m₃ → m₄` (parameter disk of radius `δ` around `cW`). -/
private lemma est_chain {c z : ℂ} {δ ρ1 ρ2 ρ3 ρ4 : ℝ} (hc : ‖c - cW‖ ≤ δ)
    (hz : ‖z - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ ρ1)
    (h2 : ρ1 * (2 * (5951 / 5000) + ρ1) + 1 / 1000000 + δ ≤ ρ2)
    (h3 : ρ2 * (2 * (781 / 1250) + ρ2) + 1 / 1000000 + δ ≤ ρ3)
    (h4 : ρ3 * (2 * (3011 / 2000) + ρ3) + 1 / 1000000 + δ ≤ ρ4) :
    ‖Tantibar c z - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ ρ2 ∧
    ‖Tantibar c (Tantibar c z) - ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤ ρ3 ∧
    ‖Tantibar c (Tantibar c (Tantibar c z)) - ⟨543927 / 500000, 41199 / 500000⟩‖ ≤ ρ4 := by
  have e2 : ‖Tantibar c z - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ ρ2 :=
    disk_step hc hz est_m1_le (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) h2
  have e3 : ‖Tantibar c (Tantibar c z) - ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤ ρ3 :=
    disk_step hc e2 est_m2_le (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) h3
  have e4 : ‖Tantibar c (Tantibar c (Tantibar c z)) -
      ⟨543927 / 500000, 41199 / 500000⟩‖ ≤ ρ4 :=
    disk_step hc e3 est_m3_le (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) h4
  exact ⟨e2, e3, e4⟩

/-- Lower bound for the norm of a point of a disk. -/
private lemma est_point_ge {x m : ℂ} {r M L : ℝ} (hx : ‖x - m‖ ≤ r) (hM : M ≤ ‖m‖)
    (hL : L ≤ M - r) : L ≤ ‖x‖ := by
  have h := norm_sub_norm_le m x
  rw [norm_sub_rev] at h
  linarith

/-- Upper bound for the norm of a point of a disk. -/
private lemma est_point_le {x m : ℂ} {r B U : ℝ} (hx : ‖x - m‖ ≤ r) (hB : ‖m‖ ≤ B)
    (hU : B + r ≤ U) : ‖x‖ ≤ U := by
  have h := norm_le_norm_sub_add x m
  linarith

/-- Lower bound for the sum of two points of disks with the same centre. -/
private lemma est_sum_ge {x x' m : ℂ} {r r' M L : ℝ} (hx : ‖x - m‖ ≤ r) (hx' : ‖x' - m‖ ≤ r')
    (hM : M ≤ ‖m‖) (hL : L ≤ 2 * M - r - r') : L ≤ ‖x + x'‖ := by
  have h1 : ‖(2 : ℂ) * m‖ ≤ ‖x + x'‖ + ‖x - m‖ + ‖x' - m‖ := by
    calc ‖(2 : ℂ) * m‖ = ‖(x + x') - (x - m) - (x' - m)‖ := by congr 1; ring
      _ ≤ ‖(x + x') - (x - m)‖ + ‖x' - m‖ := norm_sub_le _ _
      _ ≤ ‖x + x'‖ + ‖x - m‖ + ‖x' - m‖ := by
        gcongr
        exact norm_sub_le _ _
  rw [norm_mul] at h1
  norm_num at h1
  linarith

/-- Upper bound for the sum of two points of disks with the same centre. -/
private lemma est_sum_le {x x' m : ℂ} {r r' B U : ℝ} (hx : ‖x - m‖ ≤ r) (hx' : ‖x' - m‖ ≤ r')
    (hB : ‖m‖ ≤ B) (hU : 2 * B + r + r' ≤ U) : ‖x + x'‖ ≤ U := by
  have h1 : ‖x + x'‖ ≤ ‖(2 : ℂ) * m‖ + ‖x - m‖ + ‖x' - m‖ := by
    calc ‖x + x'‖ = ‖(2 : ℂ) * m + (x - m) + (x' - m)‖ := by congr 1; ring
      _ ≤ _ := norm_add₃_le
  rw [norm_mul] at h1
  norm_num at h1
  linarith

/-- One step of the difference of two orbits, from below. -/
private lemma est_step_ge {c x x' : ℂ} {D L D' : ℝ} (hD : D ≤ ‖x - x'‖) (hL : L ≤ ‖x + x'‖)
    (hD0 : 0 ≤ D) (hL0 : 0 ≤ L) (h : D' ≤ D * L) :
    D' ≤ ‖Tantibar c x - Tantibar c x'‖ := by
  rw [norm_tantibar_sub]
  exact h.trans (mul_le_mul hD hL hL0 (hD0.trans hD))

/-- One step of the difference of two orbits, from above. -/
private lemma est_step_le {c x x' : ℂ} {D U D' : ℝ} (hD : ‖x - x'‖ ≤ D) (hU : ‖x + x'‖ ≤ U)
    (h : D * U ≤ D') : ‖Tantibar c x - Tantibar c x'‖ ≤ D' := by
  rw [norm_tantibar_sub]
  exact (mul_le_mul hD hU (norm_nonneg _) ((norm_nonneg _).trans hD)).trans h

/-- `f_c(0) = c`. -/
private lemma est_tantibar_zero (c : ℂ) : Tantibar c 0 = c := by
  simp [Tantibar]

/-- `‖c - f_c(z)‖ = ‖z‖²`. -/
private lemma est_norm_sub_tantibar (c z : ℂ) : ‖c - Tantibar c z‖ = ‖z‖ ^ 2 := by
  have e : c - Tantibar c z = -(conj z ^ 2) := by simp only [Tantibar]; ring
  rw [e, norm_neg, norm_pow, Complex.norm_conj]

/-- The first jet coefficient of the fifth iterate is the product of the doubled orbit. -/
private lemma est_norm_jet_five (c z : ℂ) :
    ‖(jet c z 5).a‖ = 32 * ‖z‖ * ‖Tantibar c z‖ * ‖Tantibar c (Tantibar c z)‖ *
      ‖Tantibar c (Tantibar c (Tantibar c z))‖ *
      ‖Tantibar c (Tantibar c (Tantibar c (Tantibar c z)))‖ := by
  have h : ∀ n : ℕ, ‖(jet c z (n + 1)).a‖ = 2 * ‖(jet c z n).v‖ * ‖(jet c z n).a‖ := by
    intro n
    show ‖2 * conj (jet c z n).v * conj (jet c z n).a‖ = _
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    norm_num
  have h0 : ‖(jet c z 0).a‖ = 1 := by simp [jet]
  have h5 : ‖(jet c z 5).a‖ = 2 * ‖(jet c z 4).v‖ * (2 * ‖(jet c z 3).v‖ *
      (2 * ‖(jet c z 2).v‖ * (2 * ‖(jet c z 1).v‖ * (2 * ‖(jet c z 0).v‖ *
        ‖(jet c z 0).a‖)))) := by
    rw [h 4, h 3, h 2, h 1, h 0]
  rw [h5, h0]
  show 2 * ‖Tantibar c (Tantibar c (Tantibar c (Tantibar c z)))‖ *
      (2 * ‖Tantibar c (Tantibar c (Tantibar c z))‖ * (2 * ‖Tantibar c (Tantibar c z)‖ *
        (2 * ‖Tantibar c z‖ * (2 * ‖z‖ * 1)))) = _
  ring

/-- At a fifth-return fixed point the tenth-return multiplier is `‖(jet c z 5).a‖²`. -/
private lemma est_norm_deriv_ten {c z : ℂ} (hz : (Tantibar c)^[5] z = z) :
    ‖deriv ((Tantibar c)^[10]) z‖ = ‖(jet c z 5).a‖ ^ 2 := by
  rw [deriv_ten, show (10 : ℕ) = 5 + 5 by rfl, jet_slope_add]
  have hv : (jet c z 5).v = z := by rw [jet_value, hz]
  rw [hv, norm_mul]
  have hc : ‖(conj : ℂ → ℂ)^[5] (jet c z 5).a‖ = ‖(jet c z 5).a‖ := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Complex.norm_conj]
  rw [hc, sq]

/-- Lower bounds for `‖f_a^k w‖`, `k = 1, …, 4`, on a disk `‖w‖ ≤ R`. -/
private lemma est_lower4 {a w : ℂ} {R ρ1 ρ2 ρ3 ρ4 L1 L2 L3 L4 : ℝ}
    (ha : ‖a - cW‖ ≤ 1 / 100) (hw : ‖w‖ ≤ R)
    (h1 : R * R + 1 / 100 ≤ ρ1)
    (h2 : ρ1 * (2 * (5951 / 5000) + ρ1) + 1 / 1000000 + 1 / 100 ≤ ρ2)
    (h3 : ρ2 * (2 * (781 / 1250) + ρ2) + 1 / 1000000 + 1 / 100 ≤ ρ3)
    (h4 : ρ3 * (2 * (3011 / 2000) + ρ3) + 1 / 1000000 + 1 / 100 ≤ ρ4)
    (hL1 : L1 ≤ 11901 / 10000 - ρ1) (hL2 : L2 ≤ 6247 / 10000 - ρ2)
    (hL3 : L3 ≤ 7527 / 5000 - ρ3) (hL4 : L4 ≤ 10909 / 10000 - ρ4) :
    L1 ≤ ‖Tantibar a w‖ ∧ L2 ≤ ‖Tantibar a (Tantibar a w)‖ ∧
      L3 ≤ ‖Tantibar a (Tantibar a (Tantibar a w))‖ ∧
      L4 ≤ ‖Tantibar a (Tantibar a (Tantibar a (Tantibar a w)))‖ := by
  have e1 := est_first ha hw h1
  obtain ⟨e2, e3, e4⟩ := est_chain ha e1 h2 h3 h4
  exact ⟨est_point_ge e1 est_m1_ge hL1, est_point_ge e2 est_m2_ge hL2,
    est_point_ge e3 est_m3_ge hL3, est_point_ge e4 est_m4_ge hL4⟩

/-- From the product inequality `32 x y₁ y₂ y₃ y₄ ≤ 1` and lower bounds for the `yᵢ`. -/
private lemma est_radius {x y1 y2 y3 y4 L1 L2 L3 L4 R : ℝ} (hx : 0 ≤ x)
    (h : 32 * x * y1 * y2 * y3 * y4 ≤ 1)
    (h1 : L1 ≤ y1) (h2 : L2 ≤ y2) (h3 : L3 ≤ y3) (h4 : L4 ≤ y4)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hL3 : 0 < L3) (hL4 : 0 < L4)
    (hR : 1 ≤ 32 * L1 * L2 * L3 * L4 * R) : x ≤ R := by
  have hK : 0 < 32 * L1 * L2 * L3 * L4 := by positivity
  have hy1 : 0 ≤ y1 := by linarith
  have hy2 : 0 ≤ y2 := by linarith
  have hy3 : 0 ≤ y3 := by linarith
  have hle : 32 * x * L1 * L2 * L3 * L4 ≤ 32 * x * y1 * y2 * y3 * y4 := by gcongr
  have hKx : (32 * L1 * L2 * L3 * L4) * x ≤ (32 * L1 * L2 * L3 * L4) * R := by
    have e : (32 * L1 * L2 * L3 * L4) * x = 32 * x * L1 * L2 * L3 * L4 := by ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left hKx hK

end Helpers

/-! ### The estimates -/

open Submission.Seed.Mandelbar in
theorem quad_margin {a w : ℂ} (ha : ‖a - cW‖ ≤ rhoL)
    (hg : ‖(Tantibar a)^[5] 0‖ ≤ gB) (hw : ‖w‖ = rV) :
    rV < ‖(Tantibar a)^[5] w‖ := by
  rw [show rhoL = 19 / 2000 from rfl] at ha
  rw [show gB = 2 / 25 from rfl] at hg
  rw [show rV = 3 / 20 from rfl] at hw ⊢
  have hz0 : ‖a - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 19 / 2000 := ha
  have hz0' : ‖Tantibar a w - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 4 / 125 :=
    est_first ha hw.le (by norm_num)
  obtain ⟨a1, a2, a3⟩ := est_chain (ρ2 := 16103 / 500000) (ρ3 := 50783 / 1000000)
    (ρ4 := 41247 / 250000) ha hz0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2, b3⟩ := est_chain (ρ2 := 43349 / 500000) (ρ3 := 31339 / 250000)
    (ρ4 := 402663 / 1000000) ha hz0' (by norm_num) (by norm_num) (by norm_num)
  have L0 : (23387 / 10000 : ℝ) ≤ ‖a + Tantibar a w‖ :=
    est_sum_ge hz0 hz0' est_m1_ge (by norm_num)
  have L1 : (11304 / 10000 : ℝ) ≤ ‖Tantibar a a + Tantibar a (Tantibar a w)‖ :=
    est_sum_ge a1 b1 est_m2_ge (by norm_num)
  have L2 : (28346 / 10000 : ℝ) ≤
      ‖Tantibar a (Tantibar a a) + Tantibar a (Tantibar a (Tantibar a w))‖ :=
    est_sum_ge a2 b2 est_m3_ge (by norm_num)
  have L3 : (16141 / 10000 : ℝ) ≤ ‖Tantibar a (Tantibar a (Tantibar a a)) +
      Tantibar a (Tantibar a (Tantibar a (Tantibar a w)))‖ :=
    est_sum_ge a3 b3 est_m4_ge (by norm_num)
  have D0 : (9 / 400 : ℝ) ≤ ‖a - Tantibar a w‖ := by
    rw [est_norm_sub_tantibar, hw]; norm_num
  have D1 := est_step_ge (c := a) (D' := 526 / 10000) D0 L0 (by norm_num) (by norm_num)
    (by norm_num)
  have D2 := est_step_ge (c := a) (D' := 594 / 10000) D1 L1 (by norm_num) (by norm_num)
    (by norm_num)
  have D3 := est_step_ge (c := a) (D' := 1683 / 10000) D2 L2 (by norm_num) (by norm_num)
    (by norm_num)
  have D4 := est_step_ge (c := a) (D' := 2716 / 10000) D3 L3 (by norm_num) (by norm_num)
    (by norm_num)
  have e0 : (Tantibar a)^[5] 0 = Tantibar a (Tantibar a (Tantibar a (Tantibar a a))) := by
    show Tantibar a (Tantibar a (Tantibar a (Tantibar a (Tantibar a 0)))) = _
    rw [est_tantibar_zero]
  rw [e0] at hg
  show 3 / 20 < ‖Tantibar a (Tantibar a (Tantibar a (Tantibar a (Tantibar a w))))‖
  have hs := norm_sub_le (Tantibar a (Tantibar a (Tantibar a (Tantibar a a))))
    (Tantibar a (Tantibar a (Tantibar a (Tantibar a (Tantibar a w)))))
  linarith

open Submission.Seed.Mandelbar in
theorem leave_disk {a w : ℂ} (ha : ‖a - cW‖ ≤ rhoB) (hw : ‖w‖ ≤ rV)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : rV < ‖(Tantibar a)^[k] w‖ := by
  rw [show rhoB = 1 / 100 from rfl] at ha
  rw [show rV = 3 / 20 from rfl] at hw ⊢
  obtain ⟨l1, l2, l3, l4⟩ := est_lower4 (ρ1 := 13 / 400) (ρ2 := 88421 / 1000000)
    (ρ3 := 128311 / 1000000) (ρ4 := 41281 / 100000) (L1 := 11576 / 10000)
    (L2 := 5362 / 10000) (L3 := 13770 / 10000) (L4 := 6780 / 10000) ha hw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  interval_cases k
  · exact lt_of_lt_of_le (by norm_num) l1
  · exact lt_of_lt_of_le (by norm_num) l2
  · exact lt_of_lt_of_le (by norm_num) l3
  · exact lt_of_lt_of_le (by norm_num) l4

open Submission.Seed.Mandelbar in
theorem nonrepelling_small {a w : ℂ} (ha : ‖a - cW‖ ≤ rhoB) (hw : ‖w‖ ≤ rV)
    (hfix : (Tantibar a)^[5] w = w) (hm : ‖deriv ((Tantibar a)^[10]) w‖ ≤ 1) :
    ‖w‖ ≤ 9 / 250 := by
  rw [show rhoB = 1 / 100 from rfl] at ha
  rw [show rV = 3 / 20 from rfl] at hw
  rw [est_norm_deriv_ten hfix] at hm
  have hj : ‖(jet a w 5).a‖ ≤ 1 := by nlinarith [norm_nonneg (jet a w 5).a]
  rw [est_norm_jet_five] at hj
  -- first stage: `‖w‖ ≤ 3/20` gives `‖w‖ ≤ 27/500`
  obtain ⟨l1, l2, l3, l4⟩ := est_lower4 (ρ1 := 13 / 400) (ρ2 := 88421 / 1000000)
    (ρ3 := 128311 / 1000000) (ρ4 := 41281 / 100000) (L1 := 11576 / 10000)
    (L2 := 5362 / 10000) (L3 := 13770 / 10000) (L4 := 6780 / 10000) ha hw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hw1 : ‖w‖ ≤ 27 / 500 :=
    est_radius (norm_nonneg w) hj l1 l2 l3 l4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  -- second stage: `‖w‖ ≤ 27/500` gives `‖w‖ ≤ 9/250`
  obtain ⟨k1, k2, k3, k4⟩ := est_lower4 (ρ1 := 3229 / 250000) (ρ2 := 20457 / 500000)
    (ρ3 := 31401 / 500000) (ρ4 := 101521 / 500000) (L1 := 11771 / 10000)
    (L2 := 5837 / 10000) (L3 := 14425 / 10000) (L4 := 8878 / 10000) ha hw1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact est_radius (norm_nonneg w) hj k1 k2 k3 k4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

open Submission.Seed.Mandelbar in
theorem g0_small {a p : ℂ} (ha : ‖a - cW‖ ≤ rhoB) (hp : ‖p‖ ≤ r0)
    (hfix : (Tantibar a)^[5] p = p) : ‖(Tantibar a)^[5] 0‖ ≤ gB := by
  rw [show rhoB = 1 / 100 from rfl] at ha
  rw [show r0 = 1 / 27 from rfl] at hp
  rw [show gB = 2 / 25 from rfl]
  have hz0 : ‖a - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 1 / 100 := ha
  have hz0' : ‖Tantibar a p - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 2843 / 250000 :=
    est_first ha hp (by norm_num)
  obtain ⟨a1, a2, a3⟩ := est_chain (ρ2 := 6781 / 200000) (ρ3 := 53519 / 1000000)
    (ρ4 := 174011 / 1000000) ha hz0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2, b3⟩ := est_chain (ρ2 := 37201 / 1000000) (ρ3 := 3617 / 62500)
    (ρ4 := 187603 / 1000000) ha hz0' (by norm_num) (by norm_num) (by norm_num)
  have U0 : ‖a + Tantibar a p‖ ≤ 24018 / 10000 :=
    est_sum_le hz0 hz0' est_m1_le (by norm_num)
  have U1 : ‖Tantibar a a + Tantibar a (Tantibar a p)‖ ≤ 13208 / 10000 :=
    est_sum_le a1 b1 est_m2_le (by norm_num)
  have U2 : ‖Tantibar a (Tantibar a a) + Tantibar a (Tantibar a (Tantibar a p))‖ ≤
      31224 / 10000 :=
    est_sum_le a2 b2 est_m3_le (by norm_num)
  have U3 : ‖Tantibar a (Tantibar a (Tantibar a a)) +
      Tantibar a (Tantibar a (Tantibar a (Tantibar a p)))‖ ≤ 25437 / 10000 :=
    est_sum_le a3 b3 est_m4_le (by norm_num)
  have D0 : ‖a - Tantibar a p‖ ≤ 1 / 729 := by
    rw [est_norm_sub_tantibar]
    calc ‖p‖ ^ 2 ≤ (1 / 27) ^ 2 := by gcongr
      _ = 1 / 729 := by norm_num
  have D1 := est_step_le (c := a) (D' := 3295 / 1000000) D0 U0 (by norm_num)
  have D2 := est_step_le (c := a) (D' := 4353 / 1000000) D1 U1 (by norm_num)
  have D3 := est_step_le (c := a) (D' := 13593 / 1000000) D2 U2 (by norm_num)
  have D4 := est_step_le (c := a) (D' := 3458 / 100000) D3 U3 (by norm_num)
  have e0 : (Tantibar a)^[5] 0 = Tantibar a (Tantibar a (Tantibar a (Tantibar a a))) := by
    show Tantibar a (Tantibar a (Tantibar a (Tantibar a (Tantibar a 0)))) = _
    rw [est_tantibar_zero]
  have e1 : Tantibar a (Tantibar a (Tantibar a (Tantibar a (Tantibar a p)))) = p := hfix
  rw [e0]
  rw [e1] at D4
  have hs := norm_le_norm_sub_add (Tantibar a (Tantibar a (Tantibar a (Tantibar a a)))) p
  linarith

open Submission.Seed.Mandelbar in
theorem base_attracting : ∃ p : ℂ, ‖p‖ ≤ 1 / 100 ∧ (Tantibar cW)^[5] p = p ∧
    ‖deriv ((Tantibar cW)^[10]) p‖ < 1 ∧
    Filter.Tendsto (fun n : ℕ => (Tantibar cW)^[5 * n] 0) Filter.atTop (nhds p) ∧
    ∀ n : ℕ, ‖(Tantibar cW)^[5 * n] 0‖ ≤ 1 / 100 := by
  have hcW : ‖cW - cW‖ ≤ 0 := by simp
  have hcW' : ‖cW - cW‖ ≤ 1 / 10000 := by simp
  -- disks along the orbit of any point of `closedBall 0 (1/100)`
  have hdisks : ∀ w : ℂ, ‖w‖ ≤ 1 / 100 →
      ‖Tantibar cW w - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 1 / 10000 ∧
      ‖Tantibar cW (Tantibar cW w) - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ 3 / 12500 ∧
      ‖Tantibar cW (Tantibar cW (Tantibar cW w)) -
        ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤ 301 / 1000000 ∧
      ‖Tantibar cW (Tantibar cW (Tantibar cW (Tantibar cW w))) -
        ⟨543927 / 500000, 41199 / 500000⟩‖ ≤ 227 / 250000 := by
    intro w hw
    have e1 := est_first hcW hw (ρ := 1 / 10000) (by norm_num)
    obtain ⟨e2, e3, e4⟩ := est_chain (ρ2 := 3 / 12500) (ρ3 := 301 / 1000000)
      (ρ4 := 227 / 250000) hcW e1 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨e1, e2, e3, e4⟩
  -- the fifth iterate is a contraction of `closedBall 0 (1/100)`
  have hlip : ∀ w w' : ℂ, ‖w‖ ≤ 1 / 100 → ‖w'‖ ≤ 1 / 100 →
      ‖(Tantibar cW)^[5] w - (Tantibar cW)^[5] w'‖ ≤ 1 / 2 * ‖w - w'‖ := by
    intro w w' hw hw'
    obtain ⟨a1, a2, a3, a4⟩ := hdisks w hw
    obtain ⟨b1, b2, b3, b4⟩ := hdisks w' hw'
    have U0 : ‖w + w'‖ ≤ 2 / 100 := (norm_add_le w w').trans (by linarith)
    have U1 := est_sum_le (U := 23806 / 10000) a1 b1 est_m1_le (by norm_num)
    have U2 := est_sum_le (U := 125008 / 100000) a2 b2 est_m2_le (by norm_num)
    have U3 := est_sum_le (U := 3011602 / 1000000) a3 b3 est_m3_le (by norm_num)
    have U4 := est_sum_le (U := 2183816 / 1000000) a4 b4 est_m4_le (by norm_num)
    have D1 := est_step_le (c := cW) le_rfl U0 le_rfl
    have D2 := est_step_le (c := cW) D1 U1 le_rfl
    have D3 := est_step_le (c := cW) D2 U2 le_rfl
    have D4 := est_step_le (c := cW) D3 U3 le_rfl
    have D5 := est_step_le (c := cW) D4 U4 le_rfl
    show ‖Tantibar cW (Tantibar cW (Tantibar cW (Tantibar cW (Tantibar cW w)))) -
      Tantibar cW (Tantibar cW (Tantibar cW (Tantibar cW (Tantibar cW w'))))‖ ≤ _
    have hn := norm_nonneg (w - w')
    nlinarith
  have hmaps : Set.MapsTo ((Tantibar cW)^[5]) (Metric.closedBall (0 : ℂ) (1 / 100))
      (Metric.closedBall (0 : ℂ) (1 / 100)) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    exact norm_iterate_five_le hcW' hw
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict _ (Metric.closedBall (0 : ℂ) (1 / 100))
        (Metric.closedBall (0 : ℂ) (1 / 100))) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx : ‖(x : ℂ)‖ ≤ 1 / 100 := mem_closedBall_zero_iff.mp x.2
    have hy : ‖(y : ℂ)‖ ≤ 1 / 100 := mem_closedBall_zero_iff.mp y.2
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
      Set.MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
    have := hlip x y hx hy
    simpa using this
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 100) := by
    rw [mem_closedBall_zero_iff, norm_zero]; norm_num
  obtain ⟨p, hps, hfix, htend, -⟩ :=
    hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps h0 (edist_ne_top _ _)
  have hp : ‖p‖ ≤ 1 / 100 := mem_closedBall_zero_iff.mp hps
  have hfix' : (Tantibar cW)^[5] p = p := hfix
  refine ⟨p, hp, hfix', ?_, ?_, fun n => orbit_five_mul_le hcW' n⟩
  · rw [est_norm_deriv_ten hfix', est_norm_jet_five]
    obtain ⟨a1, a2, a3, a4⟩ := hdisks p hp
    have n1 := est_point_le (U := 11903 / 10000) a1 est_m1_le (by norm_num)
    have n2 := est_point_le (U := 62504 / 100000) a2 est_m2_le (by norm_num)
    have n3 := est_point_le (U := 1505801 / 1000000) a3 est_m3_le (by norm_num)
    have n4 := est_point_le (U := 1091908 / 1000000) a4 est_m4_le (by norm_num)
    have hprod : 32 * ‖p‖ * ‖Tantibar cW p‖ * ‖Tantibar cW (Tantibar cW p)‖ *
        ‖Tantibar cW (Tantibar cW (Tantibar cW p))‖ *
        ‖Tantibar cW (Tantibar cW (Tantibar cW (Tantibar cW p)))‖ ≤
        32 * (1 / 100) * (11903 / 10000) * (62504 / 100000) * (1505801 / 1000000) *
          (1091908 / 1000000) := by
      gcongr
    have hnn : 0 ≤ 32 * ‖p‖ * ‖Tantibar cW p‖ * ‖Tantibar cW (Tantibar cW p)‖ *
        ‖Tantibar cW (Tantibar cW (Tantibar cW p))‖ *
        ‖Tantibar cW (Tantibar cW (Tantibar cW (Tantibar cW p)))‖ := by positivity
    have hlt : 32 * (1 / 100 : ℝ) * (11903 / 10000) * (62504 / 100000) *
        (1505801 / 1000000) * (1091908 / 1000000) < 1 := by norm_num
    nlinarith
  · have he : (fun n : ℕ => (Tantibar cW)^[5 * n] 0) =
        fun n : ℕ => ((Tantibar cW)^[5])^[n] 0 := by
      funext n
      rw [Function.iterate_mul]
    rw [he]
    exact htend

end Submission.Obl.simple_parabolic_five_component_gate
