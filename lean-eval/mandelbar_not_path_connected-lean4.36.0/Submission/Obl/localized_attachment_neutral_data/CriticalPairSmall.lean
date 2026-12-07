import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.CentralOrbit
import Submission.Obl.localized_attachment_neutral_data.CuspTwoCycle

-- v4.36 port: noncomputable section
noncomputable section


/-! **Both critical phases of a confined neutral pair are small.**

Let `‖a - cW‖ ≤ 1/100` and let `x, y` be exchanged by the fifth return (`f^5 x = y`, `f^5 y = x`)
with neutral tenth-return multiplier `‖(f^10)' x‖ = 1`. Suppose that the first four iterates of
both `x` and `y` lie in the cyclic disks `closedBall cW (79/1000)`, `closedBall pc2 (17/100)`,
`closedBall pc3 (17/100)`, `closedBall pc4 (47/100)` around the rounded critical orbit of `f_cW`
(the centres used are those of the marked ray certificate, within `10⁻⁶` of o065's `pc2..pc4`).
Then `‖x‖ ≤ 3/20` and `‖y‖ ≤ 3/20`.

The multiplier identity `‖(f^10)' x‖ = 32 ‖x‖ ∏ ‖f^j x‖ · 32 ‖y‖ ∏ ‖f^j y‖` and the disk lower bounds
give `‖x‖ ‖y‖ ≤ 1/(1024 · 0.419²)`, so the smaller phase, say `x`, has `‖x‖ ≤ 0.0747`. The product
formula of `CentralOrbit` then gives `‖y - f^5 0‖ ≤ 25.98 ‖x‖²`, while along the disks
`‖x - f^5 0‖ = ‖y‖² ∏ ‖f^j y + f^j 0‖ ≥ 10.27 ‖y‖²`; these are incompatible with `‖y‖ ≥ 3/20`. -/

open Complex Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data

open Submission.Obl.simple_parabolic_five_component_gate.Param

/-- Forward enclosure of the critical orbit on `closedBall cW (1/100)`. -/
theorem critical_orbit_forward {a : ℂ} (ha : ‖a - cW‖ ≤ 1 / 100) :
    ‖(Tantibar a)^[1] 0 - cW‖ ≤ 1 / 100 ∧ ‖(Tantibar a)^[2] 0 - pc2‖ ≤ 3391 / 100000 ∧
      ‖(Tantibar a)^[3] 0 - pc3‖ ≤ 5353 / 100000 ∧
      ‖(Tantibar a)^[4] 0 - pc4‖ ≤ 3481 / 20000 := by
  have o1 : (Tantibar a)^[1] 0 = a := by simp [tantibar_zero]
  have e1 : ‖(Tantibar a)^[1] 0 - cW‖ ≤ 1 / 100 := by rw [o1]; exact ha
  have s2 : (Tantibar a)^[2] 0 = Tantibar a ((Tantibar a)^[1] 0) :=
    Function.iterate_succ_apply' _ _ _
  have s3 : (Tantibar a)^[3] 0 = Tantibar a ((Tantibar a)^[2] 0) :=
    Function.iterate_succ_apply' _ _ _
  have s4 : (Tantibar a)^[4] 0 = Tantibar a ((Tantibar a)^[3] 0) :=
    Function.iterate_succ_apply' _ _ _
  have e2 : ‖(Tantibar a)^[2] 0 - pc2‖ ≤ 3391 / 100000 := by
    rw [s2]
    have := orbit_forward_step e1 norm_cW_le res1 ha
    linarith
  have e3 : ‖(Tantibar a)^[3] 0 - pc3‖ ≤ 5353 / 100000 := by
    rw [s3]
    have := orbit_forward_step e2 norm_pc2_le res2 ha
    linarith
  have e4 : ‖(Tantibar a)^[4] 0 - pc4‖ ≤ 3481 / 20000 := by
    rw [s4]
    have := orbit_forward_step e3 norm_pc3_le res3 ha
    linarith
  exact ⟨e1, e2, e3, e4⟩

/-- Critical moduli on the whole disk `closedBall cW (1/100)`. -/
theorem criticalModuli_wide {a : ℂ} (ha : ‖a - cW‖ ≤ 1 / 100) :
    CriticalModuli a (11801 / 10000) (1477 / 2500) (14519 / 10000) (9169 / 10000)
      (6001 / 5000) (1647 / 2500) (15591 / 10000) (12651 / 10000) := by
  obtain ⟨h1, h2, h3, h4⟩ := critical_orbit_forward ha
  obtain ⟨l1, u1⟩ := norm_bounds_of_dist h1 cW_norm_ge norm_cW_le
  obtain ⟨l2, u2⟩ := norm_bounds_of_dist h2 pc2_norm_ge norm_pc2_le
  obtain ⟨l3, u3⟩ := norm_bounds_of_dist h3 pc3_norm_ge norm_pc3_le
  obtain ⟨l4, u4⟩ := norm_bounds_of_dist h4 pc4_norm_ge norm_pc4_le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Centres of the cyclic disks of the marked ray certificate (rounded critical orbit of `f_cW`). -/
noncomputable def diskC2 : ℂ := ⟨175818120 / 1000000000, 599552160 / 1000000000⟩
noncomputable def diskC3 : ℂ := ⟨-1505150781 / 1000000000, -32024267 / 1000000000⟩
noncomputable def diskC4 : ℂ := ⟨1087853321 / 1000000000, 82397298 / 1000000000⟩

lemma diskC2_norm_ge : 624799 / 1000000 ≤ ‖diskC2‖ := le_norm_of_sq_le (by simp only [diskC2]; norm_num)
lemma diskC3_norm_ge : 1505491 / 1000000 ≤ ‖diskC3‖ := le_norm_of_sq_le (by simp only [diskC3]; norm_num)
lemma diskC4_norm_ge : 1090969 / 1000000 ≤ ‖diskC4‖ := le_norm_of_sq_le (by simp only [diskC4]; norm_num)

lemma pc2_sub_diskC2 : ‖pc2 - diskC2‖ ≤ 1 / 1000000 :=
  norm_le_of_sq_le (by norm_num) (by simp only [pc2, diskC2, Complex.sub_re, Complex.sub_im]; norm_num)
lemma pc3_sub_diskC3 : ‖pc3 - diskC3‖ ≤ 1 / 1000000 :=
  norm_le_of_sq_le (by norm_num) (by simp only [pc3, diskC3, Complex.sub_re, Complex.sub_im]; norm_num)
lemma pc4_sub_diskC4 : ‖pc4 - diskC4‖ ≤ 1 / 1000000 :=
  norm_le_of_sq_le (by norm_num) (by simp only [pc4, diskC4, Complex.sub_re, Complex.sub_im]; norm_num)

/-- Confinement of the first four iterates of `x` to the cyclic disks of the marked ray
certificate (centres `cW`, `diskC2`, `diskC3`, `diskC4`; radii `79/1000`, `17/100`, `17/100`,
`47/100`). -/
def CycleDisks (a x : ℂ) : Prop :=
  ‖(Tantibar a)^[1] x - cW‖ ≤ 79 / 1000 ∧ ‖(Tantibar a)^[2] x - diskC2‖ ≤ 17 / 100 ∧
    ‖(Tantibar a)^[3] x - diskC3‖ ≤ 17 / 100 ∧ ‖(Tantibar a)^[4] x - diskC4‖ ≤ 47 / 100

/-- The tenth-return multiplier along an exchanged pair. -/
lemma norm_deriv_ten_pair {a x y : ℂ} (hxy : (Tantibar a)^[5] x = y) :
    ‖deriv ((Tantibar a)^[10]) x‖ = (32 * (‖x‖ * Nprod a x)) * (32 * (‖y‖ * Nprod a y)) := by
  rw [norm_deriv_ten_of_five_image hxy, norm_mul, holomorphicFive_derivative,
    holomorphicFive_derivative, Complex.norm_conj, Complex.norm_conj, norm_jet_a, norm_jet_a]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nprod, Function.iterate_zero_apply]
  ring

lemma nprod_lower_of_disks {a x : ℂ} (h : CycleDisks a x) : 419 / 1000 ≤ Nprod a x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l1 := (norm_bounds_of_dist h1 cW_norm_ge le_rfl).1
  have l2 := (norm_bounds_of_dist h2 diskC2_norm_ge le_rfl).1
  have l3 := (norm_bounds_of_dist h3 diskC3_norm_ge le_rfl).1
  have l4 := (norm_bounds_of_dist h4 diskC4_norm_ge le_rfl).1
  unfold Nprod
  have p1 : (0 : ℝ) ≤ 1190107 / 1000000 - 79 / 1000 := by norm_num
  have p2 : (0 : ℝ) ≤ 624799 / 1000000 - 17 / 100 := by norm_num
  have p3 : (0 : ℝ) ≤ 1505491 / 1000000 - 17 / 100 := by norm_num
  have p4 : (0 : ℝ) ≤ 1090969 / 1000000 - 47 / 100 := by norm_num
  have m12 := mul_le_mul l1 l2 p2 (norm_nonneg _)
  have m123 := mul_le_mul m12 l3 p3 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have m1234 := mul_le_mul m123 l4 p4
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  refine le_trans ?_ m1234
  norm_num

lemma sum_lower_of_disks {u v w : ℂ} {r e L : ℝ} (hu : ‖u - w‖ ≤ r) (hv : ‖v - w‖ ≤ e)
    (hw : L ≤ ‖w‖) : 2 * L - r - e ≤ ‖u + v‖ := by
  have h : (2 : ℂ) * w = (u + v) - (u - w) - (v - w) := by ring
  have h2 : 2 * ‖w‖ ≤ ‖u + v‖ + ‖u - w‖ + ‖v - w‖ := by
    calc 2 * ‖w‖ = ‖(2 : ℂ) * w‖ := by rw [norm_mul]; norm_num
      _ = ‖(u + v) - (u - w) - (v - w)‖ := by rw [h]
      _ ≤ ‖(u + v) - (u - w)‖ + ‖v - w‖ := norm_sub_le _ _
      _ ≤ ‖u + v‖ + ‖u - w‖ + ‖v - w‖ := by gcongr; exact norm_sub_le _ _
  linarith

/-- Along the cyclic disks the product formula has a uniform lower bound. -/
lemma factor_lower_of_disks {a y : ℂ} (ha : ‖a - cW‖ ≤ 1 / 100) (h : CycleDisks a y) :
    1027 / 100 ≤ ‖(Tantibar a)^[1] y + (Tantibar a)^[1] 0‖ *
      ‖(Tantibar a)^[2] y + (Tantibar a)^[2] 0‖ * ‖(Tantibar a)^[3] y + (Tantibar a)^[3] 0‖ *
      ‖(Tantibar a)^[4] y + (Tantibar a)^[4] 0‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨o1, o2, o3, o4⟩ := critical_orbit_forward ha
  have shift : ∀ {o pc v : ℂ} {e : ℝ}, ‖o - pc‖ ≤ e → ‖pc - v‖ ≤ 1 / 1000000 →
      ‖o - v‖ ≤ e + 1 / 1000000 := fun {o pc v e} h1 h2 => by
    have := norm_sub_le_norm_sub_add_norm_sub o pc v
    linarith
  have f1 := sum_lower_of_disks h1 o1 cW_norm_ge
  have f2 := sum_lower_of_disks h2 (shift o2 pc2_sub_diskC2) diskC2_norm_ge
  have f3 := sum_lower_of_disks h3 (shift o3 pc3_sub_diskC3) diskC3_norm_ge
  have f4 := sum_lower_of_disks h4 (shift o4 pc4_sub_diskC4) diskC4_norm_ge
  have p2 : (0 : ℝ) ≤ 2 * (624799 / 1000000) - 17 / 100 - (3391 / 100000 + 1 / 1000000) := by
    norm_num
  have p3 : (0 : ℝ) ≤ 2 * (1505491 / 1000000) - 17 / 100 - (5353 / 100000 + 1 / 1000000) := by
    norm_num
  have p4 : (0 : ℝ) ≤ 2 * (1090969 / 1000000) - 47 / 100 - (3481 / 20000 + 1 / 1000000) := by
    norm_num
  have m12 := mul_le_mul f1 f2 p2 (norm_nonneg _)
  have m123 := mul_le_mul m12 f3 p3 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have m1234 := mul_le_mul m123 f4 p4
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  refine le_trans ?_ m1234
  norm_num

/-- The ordered case: if `‖x‖ ≤ ‖y‖`, then `‖y‖ < 3/20`. -/
theorem confined_pair_small_ordered {a x y : ℂ} (ha : ‖a - cW‖ ≤ 1 / 100)
    (hxy : (Tantibar a)^[5] x = y) (hyx : (Tantibar a)^[5] y = x)
    (hd : ‖deriv ((Tantibar a)^[10]) x‖ = 1)
    (hx : CycleDisks a x) (hy : CycleDisks a y) (hle : ‖x‖ ≤ ‖y‖) :
    ‖y‖ < 3 / 20 := by
  have hN := norm_deriv_ten_pair hxy
  rw [hd] at hN
  have nx := nprod_lower_of_disks hx
  have ny := nprod_lower_of_disks hy
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  -- the product bound `1024 · 0.419² · ‖x‖ ‖y‖ ≤ 1`
  have hprod : 1024 * (419 / 1000) ^ 2 * (‖x‖ * ‖y‖) ≤ 1 := by
    have h1 : 32 * (‖x‖ * (419 / 1000)) ≤ 32 * (‖x‖ * Nprod a x) := by gcongr
    have h2 : 32 * (‖y‖ * (419 / 1000)) ≤ 32 * (‖y‖ * Nprod a y) := by gcongr
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  -- the smaller phase is at most `0.0747`
  have hxs : ‖x‖ ≤ 747 / 10000 := by
    by_contra hcon
    push Not at hcon
    have hxx : (747 / 10000) ^ 2 < ‖x‖ * ‖y‖ := by nlinarith
    nlinarith
  -- central upper bound at the smaller phase
  have hM := criticalModuli_wide ha
  have hup := (central_return_bounds (d2 := 1343 / 100000) (d3 := 447 / 25000)
    (d4 := 701 / 12500) hxs hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  have hM' : ((2 * (6001 / 5000) + (747 / 10000) ^ 2) * (2 * (1647 / 2500) + 1343 / 100000) *
      (2 * (15591 / 10000) + 447 / 25000) * (2 * (12651 / 10000) + 701 / 12500) : ℝ) ≤
      1299 / 50 := by norm_num
  have hup' : ‖y - (Tantibar a)^[5] 0‖ ≤ ‖x‖ ^ 2 * (1299 / 50) := by
    rw [← hxy]
    exact hup.trans (mul_le_mul_of_nonneg_left hM' (sq_nonneg _))
  -- lower bound along the disks for the larger phase
  have hlow : ‖y‖ ^ 2 * (1027 / 100) ≤ ‖x - (Tantibar a)^[5] 0‖ := by
    rw [← hyx, norm_five_sub_eq]
    exact mul_le_mul_of_nonneg_left (factor_lower_of_disks ha hy) (sq_nonneg _)
  have htri1 : ‖x - (Tantibar a)^[5] 0‖ ≤ ‖x‖ + ‖(Tantibar a)^[5] 0‖ := norm_sub_le _ _
  have htri2 : ‖(Tantibar a)^[5] 0‖ ≤ ‖y‖ + ‖y - (Tantibar a)^[5] 0‖ := by
    have := norm_le_norm_add_norm_sub' ((Tantibar a)^[5] 0) y
    rw [norm_sub_rev] at this
    linarith
  by_contra hcon
  push Not at hcon
  -- `‖x‖ ≤ 0.03709` from the product bound and `‖y‖ ≥ 3/20`
  have hxu : ‖x‖ ≤ 3709 / 100000 := by
    have h1 : 3 / 20 * ‖x‖ ≤ ‖x‖ * ‖y‖ := by nlinarith
    nlinarith
  have hx2 : ‖x‖ ^ 2 ≤ (3709 / 100000) ^ 2 := pow_le_pow_left₀ hx0 hxu 2
  have hy2 : 3 / 20 * ‖y‖ ≤ ‖y‖ ^ 2 := by nlinarith
  nlinarith

/-- **Both critical phases of a confined neutral pair are small.** -/
theorem confined_pair_small {a x y : ℂ} (ha : ‖a - cW‖ ≤ 1 / 100)
    (hxy : (Tantibar a)^[5] x = y) (hyx : (Tantibar a)^[5] y = x)
    (hd : ‖deriv ((Tantibar a)^[10]) x‖ = 1)
    (hx : CycleDisks a x) (hy : CycleDisks a y) :
    ‖x‖ ≤ 3 / 20 ∧ ‖y‖ ≤ 3 / 20 := by
  have hd' : ‖deriv ((Tantibar a)^[10]) y‖ = 1 := by
    rw [norm_deriv_ten_pair hyx, ← hd, norm_deriv_ten_pair hxy]
    ring
  rcases le_total ‖x‖ ‖y‖ with hle | hle
  · have h := confined_pair_small_ordered ha hxy hyx hd hx hy hle
    exact ⟨by linarith, h.le⟩
  · have h := confined_pair_small_ordered ha hyx hxy hd' hy hx hle
    exact ⟨h.le, by linarith⟩

end Submission.Obl.localized_attachment_neutral_data
