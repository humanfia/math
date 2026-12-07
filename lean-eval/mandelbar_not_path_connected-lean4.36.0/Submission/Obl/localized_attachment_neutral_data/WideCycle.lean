import Submission.Port.RealIrreducible
import Submission.Obl.simple_parabolic_five_component_gate.Assembly

-- v4.36 port: noncomputable section
noncomputable section


/-! Shrinking a neutral two-cycle of the fifth return from a wide central disk. -/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.localized_attachment_neutral_data
namespace WideCycle

open Submission.Seed.Mandelbar
open Submission.Obl.simple_parabolic_five_component_gate
open Submission.Obl.simple_parabolic_five_component_gate.Param
open Submission.Obl.nonsymmetric_parabolic_five_witness

private theorem point_lower {w m : ℂ} {e L : ℝ}
    (hw : ‖w - m‖ ≤ e) (hL : L + e ≤ ‖m‖) : L ≤ ‖w‖ := by
  have hh := norm_sub_norm_le m w
  rw [norm_sub_rev] at hh
  linarith

private theorem sum_lower {w v m : ℂ} {e L : ℝ}
    (hw : ‖w - m‖ ≤ e) (hv : ‖v - m‖ ≤ e) (hL : L + e ≤ ‖m‖) :
    2 * L ≤ ‖w + v‖ := by
  have he : (2 : ℂ) * m = (w + v) - (w - m) - (v - m) := by ring
  have hh := (norm_sub_le ((w + v) - (w - m)) (v - m)).trans
    (add_le_add (norm_sub_le (w + v) (w - m)) le_rfl)
  rw [← he, norm_mul] at hh
  norm_num at hh
  linarith

/-- The norms of four successive noncentral orbit phases. -/
def Lower4 (c q : ℂ) (L1 L2 L3 L4 : ℝ) : Prop :=
  L1 ≤ ‖(Tantibar c)^[1] q‖ ∧ L2 ≤ ‖(Tantibar c)^[2] q‖ ∧
  L3 ≤ ‖(Tantibar c)^[3] q‖ ∧ L4 ≤ ‖(Tantibar c)^[4] q‖

/-- The sums of two orbits in the four common noncentral phase disks. -/
def Sum4 (c q r : ℂ) (L1 L2 L3 L4 : ℝ) : Prop :=
  2 * L1 ≤ ‖(Tantibar c)^[1] q + (Tantibar c)^[1] r‖ ∧
  2 * L2 ≤ ‖(Tantibar c)^[2] q + (Tantibar c)^[2] r‖ ∧
  2 * L3 ≤ ‖(Tantibar c)^[3] q + (Tantibar c)^[3] r‖ ∧
  2 * L4 ≤ ‖(Tantibar c)^[4] q + (Tantibar c)^[4] r‖

private theorem lower_of_enclosure {c q : ℂ} {R e1 e2 e3 e4 e5 L1 L2 L3 L4 : ℝ}
    (henc : YEnc (1 / 100) R e1 e2 e3 e4 e5)
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ R)
    (h1 : L1 + e1 ≤ 1190107 / 1000000)
    (h2 : L2 + e2 ≤ 624799 / 1000000)
    (h3 : L3 + e3 ≤ 1505491 / 1000000)
    (h4 : L4 + e4 ≤ 109097 / 100000) : Lower4 c q L1 L2 L3 L4 := by
  obtain ⟨hq1, hq2, hq3, hq4, -⟩ := henc c q hc hq
  exact ⟨point_lower hq1 (h1.trans cW_norm_ge), point_lower hq2 (h2.trans pc2_norm_ge),
    point_lower hq3 (h3.trans pc3_norm_ge), point_lower hq4 (h4.trans pc4_norm_ge)⟩

private theorem sums_of_enclosure {c q r : ℂ} {R e1 e2 e3 e4 e5 L1 L2 L3 L4 : ℝ}
    (henc : YEnc (1 / 100) R e1 e2 e3 e4 e5)
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ R) (hr : ‖r‖ ≤ R)
    (h1 : L1 + e1 ≤ 1190107 / 1000000)
    (h2 : L2 + e2 ≤ 624799 / 1000000)
    (h3 : L3 + e3 ≤ 1505491 / 1000000)
    (h4 : L4 + e4 ≤ 109097 / 100000) : Sum4 c q r L1 L2 L3 L4 := by
  obtain ⟨hq1, hq2, hq3, hq4, -⟩ := henc c q hc hq
  obtain ⟨hr1, hr2, hr3, hr4, -⟩ := henc c r hc hr
  exact ⟨sum_lower hq1 hr1 (h1.trans cW_norm_ge), sum_lower hq2 hr2 (h2.trans pc2_norm_ge),
    sum_lower hq3 hr3 (h3.trans pc3_norm_ge), sum_lower hq4 hr4 (h4.trans pc4_norm_ge)⟩

private theorem enclosure_wide :
    YEnc (1 / 100) (3 / 20) (13 / 400) (88421 / 1000000)
      (128311 / 1000000) (41281 / 100000) 2 :=
  yEnc_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem wide_lower {c q : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20) :
    Lower4 c q (11576 / 10000) (5362 / 10000) (13770 / 10000) (6780 / 10000) :=
  lower_of_enclosure enclosure_wide hc hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem wide_sums {c q r : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20) (hr : ‖r‖ ≤ 3 / 20) :
    Sum4 c q r (11576 / 10000) (5362 / 10000) (13770 / 10000) (6780 / 10000) :=
  sums_of_enclosure enclosure_wide hc hq hr
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem backward_difference {c q r : ℂ} {j : ℕ} {L D E : ℝ}
    (hL : 0 < L) (hs : 2 * L ≤ ‖(Tantibar c)^[j] q + (Tantibar c)^[j] r‖)
    (hd : ‖(Tantibar c)^[j + 1] q - (Tantibar c)^[j + 1] r‖ ≤ D)
    (hDE : D ≤ E * (2 * L)) : ‖(Tantibar c)^[j] q - (Tantibar c)^[j] r‖ ≤ E := by
  rw [iterate_succ_apply', iterate_succ_apply', norm_tantibar_sub] at hd
  have hh := mul_le_mul_of_nonneg_left hs (norm_nonneg ((Tantibar c)^[j] q - (Tantibar c)^[j] r))
  nlinarith

/-- A two-cycle in the central disk has very close noncentral phases. -/
private theorem wide_differences {c q r : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20) (hr : ‖r‖ ≤ 3 / 20)
    (hqr : (Tantibar c)^[5] q = r) (hrq : (Tantibar c)^[5] r = q) :
    ‖(Tantibar c)^[1] q - (Tantibar c)^[1] r‖ ≤ 33 / 1000 ∧
    ‖(Tantibar c)^[2] q - (Tantibar c)^[2] r‖ ≤ 76 / 1000 ∧
    ‖(Tantibar c)^[3] q - (Tantibar c)^[3] r‖ ≤ 81 / 1000 ∧
    ‖(Tantibar c)^[4] q - (Tantibar c)^[4] r‖ ≤ 222 / 1000 := by
  obtain ⟨h1, h2, h3, h4⟩ := wide_sums hc hq hr
  have h5 : ‖(Tantibar c)^[5] q - (Tantibar c)^[5] r‖ ≤ 3 / 10 := by
    rw [hqr, hrq]
    exact (norm_sub_le r q).trans (by linarith)
  have hd4 := backward_difference (by norm_num) h4 h5 (by norm_num : (3 / 10 : ℝ) ≤ 222 / 1000 * (2 * (6780 / 10000)))
  have hd3 := backward_difference (by norm_num) h3 hd4 (by norm_num : (222 / 1000 : ℝ) ≤ 81 / 1000 * (2 * (13770 / 10000)))
  have hd2 := backward_difference (by norm_num) h2 hd3 (by norm_num : (81 / 1000 : ℝ) ≤ 76 / 1000 * (2 * (5362 / 10000)))
  have hd1 := backward_difference (by norm_num) h1 hd2 (by norm_num : (76 / 1000 : ℝ) ≤ 33 / 1000 * (2 * (11576 / 10000)))
  exact ⟨hd1, hd2, hd3, hd4⟩

private theorem ratio_near_one {q r : ℂ} {L D e : ℝ}
    (hL : 0 < L) (hq : L ≤ ‖q‖) (hd : ‖q - r‖ ≤ D)
    (he : 0 ≤ e) (hDe : D ≤ e * L) : ‖r / q - 1‖ ≤ e := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (hL.trans_le hq)
  have hsub : r / q - 1 = (r - q) / q := by field_simp
  rw [hsub, norm_div, norm_sub_rev]
  apply (div_le_iff₀ (hL.trans_le hq)).mpr
  exact hd.trans (hDe.trans (mul_le_mul_of_nonneg_left hq he))

private theorem conj_near_one {a : ℂ} {e : ℝ} (ha : ‖a - 1‖ ≤ e) : ‖conj a - 1‖ ≤ e := by
  have he : conj a - 1 = conj (a - 1) := by simp
  rwa [he, Complex.norm_conj]

private theorem prod4_near_one {a b d e : ℂ}
    (ha : ‖a - 1‖ ≤ 3 / 100) (hb : ‖b - 1‖ ≤ 15 / 100)
    (hd : ‖d - 1‖ ≤ 6 / 100) (he : ‖e - 1‖ ≤ 33 / 100) :
    ‖a * b * d * e - 1‖ ≤ 3 / 4 := by
  have hab : ‖a * b - 1‖ ≤ 1 / 5 := by
    have hh := mul_disk ha hb (by norm_num : ‖(1 : ℂ)‖ ≤ 1) (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
    norm_num at hh ⊢
    linarith
  have habd : ‖a * b * d - 1‖ ≤ 7 / 25 := by
    have hh := mul_disk hab hd (by norm_num : ‖(1 : ℂ)‖ ≤ 1) (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
    norm_num at hh ⊢
    linarith
  have hh := mul_disk habd he (by norm_num : ‖(1 : ℂ)‖ ≤ 1) (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
  norm_num at hh ⊢
  linarith

noncomputable def tailSlope (c q : ℂ) : ℂ :=
  (Tantibar c)^[1] q * conj ((Tantibar c)^[2] q) *
    (Tantibar c)^[3] q * conj ((Tantibar c)^[4] q)

private theorem tailSlope_ne_zero {c q : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20) : tailSlope c q ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := wide_lower hc hq
  have q1 : (Tantibar c)^[1] q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h1)
  have q2 : (Tantibar c)^[2] q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h2)
  have q3 : (Tantibar c)^[3] q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h3)
  have q4 : (Tantibar c)^[4] q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h4)
  simpa only [tailSlope, ne_eq, mul_eq_zero, map_eq_zero, not_or] using
    And.intro (And.intro (And.intro q1 q2) q3) q4

/-- The noncentral slope products of the two phases have quotient close to one. -/
private theorem tail_ratio_bound {c q r : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20) (hr : ‖r‖ ≤ 3 / 20)
    (hqr : (Tantibar c)^[5] q = r) (hrq : (Tantibar c)^[5] r = q) :
    ‖tailSlope c r / tailSlope c q - 1‖ ≤ 3 / 4 := by
  obtain ⟨hl1, hl2, hl3, hl4⟩ := wide_lower hc hq
  obtain ⟨hd1, hd2, hd3, hd4⟩ := wide_differences hc hq hr hqr hrq
  have h1 := ratio_near_one (by norm_num) hl1 hd1
    (by norm_num : (0 : ℝ) ≤ 3 / 100) (by norm_num)
  have h2 := ratio_near_one (by norm_num) hl2 hd2
    (by norm_num : (0 : ℝ) ≤ 15 / 100) (by norm_num)
  have h3 := ratio_near_one (by norm_num) hl3 hd3
    (by norm_num : (0 : ℝ) ≤ 6 / 100) (by norm_num)
  have h4 := ratio_near_one (by norm_num) hl4 hd4
    (by norm_num : (0 : ℝ) ≤ 33 / 100) (by norm_num)
  simpa only [tailSlope, map_div₀, div_mul_div_comm] using
    prod4_near_one h1 (conj_near_one h2) h3 (conj_near_one h4)

private theorem tail_pair_re_pos {c q r : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20) (hr : ‖r‖ ≤ 3 / 20)
    (hqr : (Tantibar c)^[5] q = r) (hrq : (Tantibar c)^[5] r = q) :
    0 < (tailSlope c r * conj (tailSlope c q)).re := by
  have hb := tail_ratio_bound hc hq hr hqr hrq
  have hre := Complex.re_le_norm (1 - tailSlope c r / tailSlope c q)
  rw [norm_sub_rev] at hre
  simp only [Complex.sub_re, Complex.one_re] at hre
  have hpos : 0 < (tailSlope c r / tailSlope c q).re := by linarith
  have hq0 := tailSlope_ne_zero hc hq
  have he : tailSlope c r * conj (tailSlope c q) =
      (tailSlope c r / tailSlope c q) * (Complex.normSq (tailSlope c q) : ℂ) := by
    rw [← Complex.mul_conj]
    field_simp
  rw [he, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_pos hpos (Complex.normSq_pos.mpr hq0)

private theorem jet_five_tail (c q : ℂ) :
    (jet c q 5).a = 32 * conj q * tailSlope c q := by
  have hrec (n : ℕ) : (jet c q (n + 1)).a =
      2 * conj ((Tantibar c)^[n] q) * conj (jet c q n).a := by
    change 2 * conj (jet c q n).v * conj (jet c q n).a = _
    rw [jet_value]
  rw [hrec 4, hrec 3, hrec 2, hrec 1, hrec 0]
  simp only [map_mul, map_ofNat, Complex.conj_conj, iterate_zero_apply,
    show (jet c q 0).a = 1 from rfl, map_one, mul_one, tailSlope]
  ring

private theorem neutral_split {c q r : ℂ} (hqr : (Tantibar c)^[5] q = r)
    (hd : deriv ((Tantibar c)^[10]) q = 1) :
    (q * conj r) * (1024 * (tailSlope c r * conj (tailSlope c q))) = 1 := by
  rw [deriv_ten, show (10 : ℕ) = 5 + 5 from rfl, jet_slope_add, jet_value, hqr,
    jet_five_tail, jet_five_tail] at hd
  simp only [iterate_succ_apply', iterate_zero_apply, Complex.conj_conj,
    map_mul, map_ofNat] at hd
  convert hd using 1
  ring

/-- The central phases of a multiplier-one two-cycle have nonnegative real
scalar product. -/
theorem central_re_nonneg {c q r : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20) (hr : ‖r‖ ≤ 3 / 20)
    (hqr : (Tantibar c)^[5] q = r) (hrq : (Tantibar c)^[5] r = q)
    (hd : deriv ((Tantibar c)^[10]) q = 1) : 0 ≤ (q * conj r).re := by
  have hp := tail_pair_re_pos hc hq hr hqr hrq
  have hprod := neutral_split hqr hd
  let B := 1024 * (tailSlope c r * conj (tailSlope c q))
  have hBr : 0 < B.re := by
    change 0 < ((1024 : ℂ) * (tailSlope c r * conj (tailSlope c q))).re
    norm_num [Complex.mul_re] at hp ⊢
    linarith
  have hB0 : B ≠ 0 := by intro h; rw [h, Complex.zero_re] at hBr; exact lt_irrefl 0 hBr
  have he : q * conj r = B⁻¹ := by
    apply (mul_right_cancel₀ hB0)
    rw [inv_mul_cancel₀ hB0]
    exact hprod
  rw [he, Complex.inv_re]
  exact div_nonneg hBr.le (Complex.normSq_nonneg B)

private theorem norms_le_sum {q r : ℂ} (hre : 0 ≤ (q * conj r).re) :
    ‖q‖ ≤ ‖q + r‖ ∧ ‖r‖ ≤ ‖q + r‖ := by
  have he : ‖q + r‖ ^ 2 = ‖q‖ ^ 2 + ‖r‖ ^ 2 + 2 * (q * conj r).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  constructor <;> nlinarith [norm_nonneg q, norm_nonneg r, norm_nonneg (q + r),
    sq_nonneg ‖q‖, sq_nonneg ‖r‖]

private theorem cycle_sum_product {c q r : ℂ}
    (hqr : (Tantibar c)^[5] q = r) (hrq : (Tantibar c)^[5] r = q) (hne : q ≠ r) :
    ‖q + r‖ * ‖(Tantibar c)^[1] q + (Tantibar c)^[1] r‖ *
      ‖(Tantibar c)^[2] q + (Tantibar c)^[2] r‖ *
      ‖(Tantibar c)^[3] q + (Tantibar c)^[3] r‖ *
      ‖(Tantibar c)^[4] q + (Tantibar c)^[4] r‖ = 1 := by
  have hh := norm_iterate_sub c q r 5
  rw [hqr, hrq, norm_sub_rev r q] at hh
  have hnorm : ‖q - r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hp : ∏ k ∈ Finset.range 5, ‖(Tantibar c)^[k] q + (Tantibar c)^[k] r‖ = 1 := by
    apply mul_left_cancel₀ hnorm
    simpa only [mul_one] using hh.symm
  simpa only [Finset.prod_range_succ, Finset.prod_range_zero, iterate_zero_apply, one_mul] using hp

private theorem shrink_from_sums {c q r : ℂ} {L1 L2 L3 L4 R : ℝ}
    (hqr : (Tantibar c)^[5] q = r) (hrq : (Tantibar c)^[5] r = q) (hne : q ≠ r)
    (hre : 0 ≤ (q * conj r).re) (hs : Sum4 c q r L1 L2 L3 L4)
    (h1 : 0 < L1) (h2 : 0 < L2) (h3 : 0 < L3) (h4 : 0 < L4)
    (hR : 1 ≤ 16 * L1 * L2 * L3 * L4 * R) : ‖q‖ ≤ R ∧ ‖r‖ ≤ R := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
  have hp := cycle_sum_product hqr hrq hne
  have hb : ‖q + r‖ * (2 * L1) * (2 * L2) * (2 * L3) * (2 * L4) ≤ 1 := by
    calc
      _ ≤ ‖q + r‖ * ‖(Tantibar c)^[1] q + (Tantibar c)^[1] r‖ *
          ‖(Tantibar c)^[2] q + (Tantibar c)^[2] r‖ *
          ‖(Tantibar c)^[3] q + (Tantibar c)^[3] r‖ *
          ‖(Tantibar c)^[4] q + (Tantibar c)^[4] r‖ := by gcongr
      _ = 1 := hp
  let P := 16 * L1 * L2 * L3 * L4
  have hP : 0 < P := by dsimp [P]; positivity
  have hb' : ‖q + r‖ * P ≤ 1 := by
    convert hb using 1
    dsimp [P]
    ring
  have hPR : 1 ≤ P * R := hR
  have hsR : ‖q + r‖ ≤ R := by nlinarith
  exact ⟨(norms_le_sum hre).1.trans hsR, (norms_le_sum hre).2.trans hsR⟩

private theorem shrink_from_enclosure {c q r : ℂ} {R T e1 e2 e3 e4 : ℝ}
    (henc : YEnc (1 / 100) R e1 e2 e3 e4 2)
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ R) (hr : ‖r‖ ≤ R)
    (hqr : (Tantibar c)^[5] q = r) (hrq : (Tantibar c)^[5] r = q) (hne : q ≠ r)
    (hre : 0 ≤ (q * conj r).re)
    (h1 : e1 < 1190107 / 1000000) (h2 : e2 < 624799 / 1000000)
    (h3 : e3 < 1505491 / 1000000) (h4 : e4 < 109097 / 100000)
    (hT : 1 ≤ 16 * (1190107 / 1000000 - e1) * (624799 / 1000000 - e2) *
      (1505491 / 1000000 - e3) * (109097 / 100000 - e4) * T) :
    ‖q‖ ≤ T ∧ ‖r‖ ≤ T := by
  apply shrink_from_sums hqr hrq hne hre
    (sums_of_enclosure henc hc hq hr (by linarith) (by linarith) (by linarith) (by linarith))
    (sub_pos.mpr h1) (sub_pos.mpr h2) (sub_pos.mpr h3) (sub_pos.mpr h4) hT

private theorem enclosure_11 : YEnc (1 / 100) (11 / 100) (221 / 10000)
    (63093 / 1000000) (92823 / 1000000) (149053 / 500000) 2 :=
  yEnc_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem enclosure_09 : YEnc (1 / 100) (9 / 100) (181 / 10000)
    (53411 / 1000000) (79597 / 1000000) (128001 / 500000) 2 :=
  yEnc_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem enclosure_08 : YEnc (1 / 100) (2 / 25) (41 / 2500)
    (24653 / 500000) (14809 / 200000) (7451 / 31250) 2 :=
  yEnc_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem enclosure_076 : YEnc (1 / 100) (19 / 250) (493 / 31250)
    (47801 / 1000000) (72019 / 1000000) (58009 / 250000) 2 :=
  yEnc_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The wide central disk of radius `3/20` can be replaced by radius `3/40`
for a multiplier-one two-cycle of the fifth return. -/
theorem neutral_pair_small {c q r : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20) (hr : ‖r‖ ≤ 3 / 20)
    (hqr : (Tantibar c)^[5] q = r) (hrq : (Tantibar c)^[5] r = q)
    (hd : deriv ((Tantibar c)^[10]) q = 1) : ‖q‖ ≤ 3 / 40 ∧ ‖r‖ ≤ 3 / 40 := by
  by_cases heq : q = r
  · have hfix5 : (Tantibar c)^[5] q = q := hqr.trans heq.symm
    have hsmall := nonrepelling_small hc hq hfix5 (by rw [hd, norm_one])
    have hqsmall : ‖q‖ ≤ 3 / 40 := hsmall.trans (by norm_num)
    exact ⟨hqsmall, heq ▸ hqsmall⟩
  have hre := central_re_nonneg hc hq hr hqr hrq hd
  have h11 : ‖q‖ ≤ 11 / 100 ∧ ‖r‖ ≤ 11 / 100 :=
    shrink_from_enclosure enclosure_wide hc hq hr hqr hrq heq hre
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h09 : ‖q‖ ≤ 9 / 100 ∧ ‖r‖ ≤ 9 / 100 :=
    shrink_from_enclosure enclosure_11 hc h11.1 h11.2 hqr hrq heq hre
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h08 : ‖q‖ ≤ 2 / 25 ∧ ‖r‖ ≤ 2 / 25 :=
    shrink_from_enclosure enclosure_09 hc h09.1 h09.2 hqr hrq heq hre
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h076 : ‖q‖ ≤ 19 / 250 ∧ ‖r‖ ≤ 19 / 250 :=
    shrink_from_enclosure enclosure_08 hc h08.1 h08.2 hqr hrq heq hre
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact shrink_from_enclosure enclosure_076 hc h076.1 h076.2 hqr hrq heq hre
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A neutral tenth-return orbit with both central phases in radius `3/20`
has both phases in radius `3/40`. -/
theorem neutral_ten_pair_small {c q : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 20)
    (hr : ‖(Tantibar c)^[5] q‖ ≤ 3 / 20)
    (hfix : (Tantibar c)^[10] q = q)
    (hd : deriv ((Tantibar c)^[10]) q = 1) :
    ‖q‖ ≤ 3 / 40 ∧ ‖(Tantibar c)^[5] q‖ ≤ 3 / 40 := by
  apply neutral_pair_small hc hq hr rfl _ hd
  rw [← iterate_add_apply]
  exact hfix

end WideCycle
end Submission.Obl.localized_attachment_neutral_data
