import Submission.Port.RealIrreducible
import Submission.Obl.simple_parabolic_five_component_gate.Param

-- v4.36 port: noncomputable section
noncomputable section


/-! Modulus estimates for the fifth return near the critical point.

For `f = f_a` the identity `f u - f v = conj ((u - v) * (u + v))` gives, along the orbits of `w`
and of the critical point `0`,
`‖f^5 w - f^5 0‖ = ‖w‖ ^ 2 * ∏_{j=1}^4 ‖f^j w + f^j 0‖`.
Measured against the parameter's own critical orbit, whose moduli are enclosed as soon as
`‖a - cW‖ ≤ 19/2000` and the fifth critical iterate is small, this gives two-sided bounds
`‖w‖ ^ 2 * m ≤ ‖f^5 w - f^5 0‖ ≤ ‖w‖ ^ 2 * M` on every disk `‖w‖ ≤ ρ`.
Only moduli enter: no phase information is used. -/

open Complex Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data

open Submission.Obl.simple_parabolic_five_component_gate.Param

lemma tantibar_sub_tantibar_conj (a u v : ℂ) :
    Tantibar a u - Tantibar a v = conj ((u - v) * (u + v)) := by
  simp only [Tantibar, map_mul, map_sub, map_add]
  ring

lemma norm_tantibar_sub_tantibar (a u v : ℂ) :
    ‖Tantibar a u - Tantibar a v‖ = ‖u - v‖ * ‖u + v‖ := by
  rw [tantibar_sub_tantibar_conj, Complex.norm_conj, norm_mul]

lemma tantibar_param_shift (a b w : ℂ) : Tantibar a w = Tantibar b w + (a - b) := by
  simp only [Tantibar]
  ring

lemma norm_add_le_two_mul_add {x y : ℂ} {e B : ℝ} (hx : ‖x - y‖ ≤ e) (hy : ‖y‖ ≤ B) :
    ‖x + y‖ ≤ 2 * B + e := by
  have h : x + y = (x - y) + 2 * y := by ring
  rw [h]
  calc ‖(x - y) + 2 * y‖ ≤ ‖x - y‖ + ‖(2 : ℂ) * y‖ := norm_add_le _ _
    _ = ‖x - y‖ + 2 * ‖y‖ := by rw [norm_mul]; norm_num
    _ ≤ 2 * B + e := by linarith

lemma two_mul_sub_le_norm_add {x y : ℂ} {e L : ℝ} (hx : ‖x - y‖ ≤ e) (hy : L ≤ ‖y‖) :
    2 * L - e ≤ ‖x + y‖ := by
  have h : (2 : ℂ) * y = (x + y) - (x - y) := by ring
  have h2 : 2 * ‖y‖ ≤ ‖x + y‖ + ‖x - y‖ := by
    calc 2 * ‖y‖ = ‖(2 : ℂ) * y‖ := by rw [norm_mul]; norm_num
      _ = ‖(x + y) - (x - y)‖ := by rw [h]
      _ ≤ ‖x + y‖ + ‖x - y‖ := norm_sub_le _ _
  linarith

/-- One forward step of the critical-orbit enclosure. -/
lemma orbit_forward_step {a x y y' : ℂ} {e B ε δ : ℝ} (hx : ‖x - y‖ ≤ e) (hy : ‖y‖ ≤ B)
    (hcW : ‖Tantibar cW y - y'‖ ≤ ε) (ha : ‖a - cW‖ ≤ δ) :
    ‖Tantibar a x - y'‖ ≤ e * (2 * B + e) + ε + δ := by
  have h1 : Tantibar a x - y' =
      (Tantibar a x - Tantibar a y) + (Tantibar cW y - y') + (a - cW) := by
    rw [tantibar_param_shift a cW y]
    ring
  have h2 := norm_add_le_two_mul_add hx hy
  have he : 0 ≤ e := (norm_nonneg _).trans hx
  have h3 : ‖Tantibar a x - Tantibar a y‖ ≤ e * (2 * B + e) := by
    rw [norm_tantibar_sub_tantibar]
    exact mul_le_mul hx h2 (norm_nonneg _) he
  rw [h1]
  calc ‖(Tantibar a x - Tantibar a y) + (Tantibar cW y - y') + (a - cW)‖
      ≤ ‖Tantibar a x - Tantibar a y‖ + ‖Tantibar cW y - y'‖ + ‖a - cW‖ := norm_add₃_le
    _ ≤ e * (2 * B + e) + ε + δ := by linarith

/-- One backward step: a small next iterate forces a small deviation. -/
lemma orbit_backward_step {a x y y'' : ℂ} {e L β ε δ b : ℝ} (hx : ‖x - y‖ ≤ e)
    (hy : L ≤ ‖y‖) (hnext : ‖Tantibar a x - y''‖ ≤ β) (hcW : ‖Tantibar cW y - y''‖ ≤ ε)
    (ha : ‖a - cW‖ ≤ δ) (hpos : e < 2 * L) (hb : β + ε + δ ≤ b * (2 * L - e)) :
    ‖x - y‖ ≤ b := by
  have h1 : Tantibar a x - Tantibar a y =
      (Tantibar a x - y'') - (Tantibar cW y - y'') - (a - cW) := by
    rw [tantibar_param_shift a cW y]
    ring
  have h2 : ‖x - y‖ * ‖x + y‖ ≤ β + ε + δ := by
    rw [← norm_tantibar_sub_tantibar a, h1]
    calc ‖(Tantibar a x - y'') - (Tantibar cW y - y'') - (a - cW)‖
        ≤ ‖(Tantibar a x - y'') - (Tantibar cW y - y'')‖ + ‖a - cW‖ := norm_sub_le _ _
      _ ≤ ‖Tantibar a x - y''‖ + ‖Tantibar cW y - y''‖ + ‖a - cW‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ β + ε + δ := by linarith
  have h3 := two_mul_sub_le_norm_add hx hy
  have h4 : ‖x - y‖ * (2 * L - e) ≤ b * (2 * L - e) := by
    calc ‖x - y‖ * (2 * L - e) ≤ ‖x - y‖ * ‖x + y‖ :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ ≤ β + ε + δ := h2
      _ ≤ b * (2 * L - e) := hb
  exact le_of_mul_le_mul_right h4 (by linarith)

lemma tantibar_zero (a : ℂ) : Tantibar a 0 = a := by
  simp [Tantibar]

/-- Enclosure of the critical orbit by the rounded orbit of `f_cW`, tightened backwards from a
small fifth iterate. -/
theorem critical_orbit_enclosure {a : ℂ} {g b2 b3 b4 : ℝ} (ha : ‖a - cW‖ ≤ 19 / 2000)
    (hg : ‖(Tantibar a)^[5] 0‖ ≤ g)
    (hb4 : g + 119 / 250000 + 19 / 2000 ≤ b4 * (2 * (109097 / 100000) - 1657 / 10000))
    (hb3 : b4 + 1 / 1000000 + 19 / 2000 ≤ b3 * (2 * (1505491 / 1000000) - 51 / 1000))
    (hb2 : b3 + 1 / 1000000 + 19 / 2000 ≤ b2 * (2 * (624799 / 1000000) - 323 / 10000)) :
    ‖(Tantibar a)^[1] 0 - cW‖ ≤ 19 / 2000 ∧ ‖(Tantibar a)^[2] 0 - pc2‖ ≤ b2 ∧
      ‖(Tantibar a)^[3] 0 - pc3‖ ≤ b3 ∧ ‖(Tantibar a)^[4] 0 - pc4‖ ≤ b4 := by
  have o1 : (Tantibar a)^[1] 0 = a := by simp [tantibar_zero]
  have e1 : ‖(Tantibar a)^[1] 0 - cW‖ ≤ 19 / 2000 := by rw [o1]; exact ha
  have s2 : (Tantibar a)^[2] 0 = Tantibar a ((Tantibar a)^[1] 0) :=
    Function.iterate_succ_apply' _ _ _
  have s3 : (Tantibar a)^[3] 0 = Tantibar a ((Tantibar a)^[2] 0) :=
    Function.iterate_succ_apply' _ _ _
  have s4 : (Tantibar a)^[4] 0 = Tantibar a ((Tantibar a)^[3] 0) :=
    Function.iterate_succ_apply' _ _ _
  have s5 : (Tantibar a)^[5] 0 = Tantibar a ((Tantibar a)^[4] 0) :=
    Function.iterate_succ_apply' _ _ _
  have e2 : ‖(Tantibar a)^[2] 0 - pc2‖ ≤ 323 / 10000 := by
    rw [s2]
    have := orbit_forward_step e1 norm_cW_le res1 ha
    linarith
  have e3 : ‖(Tantibar a)^[3] 0 - pc3‖ ≤ 51 / 1000 := by
    rw [s3]
    have := orbit_forward_step e2 norm_pc2_le res2 ha
    linarith
  have e4 : ‖(Tantibar a)^[4] 0 - pc4‖ ≤ 1657 / 10000 := by
    rw [s4]
    have := orbit_forward_step e3 norm_pc3_le res3 ha
    linarith
  have hg' : ‖Tantibar a ((Tantibar a)^[4] 0) - 0‖ ≤ g := by rw [sub_zero, ← s5]; exact hg
  have c4 : ‖(Tantibar a)^[4] 0 - pc4‖ ≤ b4 :=
    orbit_backward_step e4 pc4_norm_ge hg' res4 ha (by norm_num) hb4
  have hn4 : ‖Tantibar a ((Tantibar a)^[3] 0) - pc4‖ ≤ b4 := by rw [← s4]; exact c4
  have c3 : ‖(Tantibar a)^[3] 0 - pc3‖ ≤ b3 :=
    orbit_backward_step e3 pc3_norm_ge hn4 res3 ha (by norm_num) hb3
  have hn3 : ‖Tantibar a ((Tantibar a)^[2] 0) - pc3‖ ≤ b3 := by rw [← s3]; exact c3
  have c2 : ‖(Tantibar a)^[2] 0 - pc2‖ ≤ b2 :=
    orbit_backward_step e2 pc2_norm_ge hn3 res2 ha (by norm_num) hb2
  exact ⟨e1, c2, c3, c4⟩

/-- Two-sided moduli bounds for the first four critical iterates. -/
def CriticalModuli (a : ℂ) (L1 L2 L3 L4 U1 U2 U3 U4 : ℝ) : Prop :=
  (L1 ≤ ‖(Tantibar a)^[1] 0‖ ∧ ‖(Tantibar a)^[1] 0‖ ≤ U1) ∧
  (L2 ≤ ‖(Tantibar a)^[2] 0‖ ∧ ‖(Tantibar a)^[2] 0‖ ≤ U2) ∧
  (L3 ≤ ‖(Tantibar a)^[3] 0‖ ∧ ‖(Tantibar a)^[3] 0‖ ≤ U3) ∧
  (L4 ≤ ‖(Tantibar a)^[4] 0‖ ∧ ‖(Tantibar a)^[4] 0‖ ≤ U4)

lemma norm_bounds_of_dist {x y : ℂ} {b l u : ℝ} (hxy : ‖x - y‖ ≤ b) (hl : l ≤ ‖y‖)
    (hu : ‖y‖ ≤ u) : l - b ≤ ‖x‖ ∧ ‖x‖ ≤ u + b := by
  have h1 := norm_sub_norm_le y x
  have h2 := norm_sub_norm_le x y
  rw [norm_sub_rev] at h1
  constructor <;> linarith

theorem criticalModuli_of_enclosure {a : ℂ} {b2 b3 b4 L1 L2 L3 L4 U1 U2 U3 U4 : ℝ}
    (h : ‖(Tantibar a)^[1] 0 - cW‖ ≤ 19 / 2000 ∧ ‖(Tantibar a)^[2] 0 - pc2‖ ≤ b2 ∧
      ‖(Tantibar a)^[3] 0 - pc3‖ ≤ b3 ∧ ‖(Tantibar a)^[4] 0 - pc4‖ ≤ b4)
    (hL1 : L1 ≤ 1190107 / 1000000 - 19 / 2000) (hU1 : 297527 / 250000 + 19 / 2000 ≤ U1)
    (hL2 : L2 ≤ 624799 / 1000000 - b2) (hU2 : 781 / 1250 + b2 ≤ U2)
    (hL3 : L3 ≤ 1505491 / 1000000 - b3) (hU3 : 376373 / 250000 + b3 ≤ U3)
    (hL4 : L4 ≤ 109097 / 100000 - b4) (hU4 : 1090971 / 1000000 + b4 ≤ U4) :
    CriticalModuli a L1 L2 L3 L4 U1 U2 U3 U4 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨l1, u1⟩ := norm_bounds_of_dist h1 cW_norm_ge norm_cW_le
  obtain ⟨l2, u2⟩ := norm_bounds_of_dist h2 pc2_norm_ge norm_pc2_le
  obtain ⟨l3, u3⟩ := norm_bounds_of_dist h3 pc3_norm_ge norm_pc3_le
  obtain ⟨l4, u4⟩ := norm_bounds_of_dist h4 pc4_norm_ge norm_pc4_le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Critical moduli for the parameters localized by `simple_parabolic_five_component_gate`
(`‖f_a^5 0‖ ≤ 2/25`). -/
theorem criticalModuli_coarse {a : ℂ} (ha : ‖a - cW‖ ≤ 19 / 2000)
    (hg : ‖(Tantibar a)^[5] 0‖ ≤ 2 / 25) :
    CriticalModuli a (11806 / 10000) (6017 / 10000) (14870 / 10000) (10462 / 10000)
      (11997 / 10000) (6479 / 10000) (15239 / 10000) (11357 / 10000) :=
  criticalModuli_of_enclosure
    (critical_orbit_enclosure (b2 := 23 / 1000) (b3 := 23 / 1250) (b4 := 447 / 10000) ha hg
      (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Critical moduli for parameters with `‖f_a^5 0‖ ≤ 1/20`. -/
theorem criticalModuli_fine {a : ℂ} (ha : ‖a - cW‖ ≤ 19 / 2000)
    (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20) :
    CriticalModuli a (11806 / 10000) (6059 / 10000) (14921 / 10000) (10611 / 10000)
      (11997 / 10000) (6437 / 10000) (15188 / 10000) (11208 / 10000) :=
  criticalModuli_of_enclosure
    (critical_orbit_enclosure (b2 := 47 / 2500) (b3 := 133 / 10000) (b4 := 149 / 5000) ha hg
      (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The deviation recursion along two orbits. -/
lemma norm_iterate_sub_succ (a w v : ℂ) (n : ℕ) :
    ‖(Tantibar a)^[n + 1] w - (Tantibar a)^[n + 1] v‖ =
      ‖(Tantibar a)^[n] w - (Tantibar a)^[n] v‖ * ‖(Tantibar a)^[n] w + (Tantibar a)^[n] v‖ := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact norm_tantibar_sub_tantibar a _ _

lemma norm_iterate_one_sub (a w : ℂ) :
    ‖(Tantibar a)^[1] w - (Tantibar a)^[1] 0‖ = ‖w‖ ^ 2 := by
  show ‖Tantibar a w - Tantibar a 0‖ = ‖w‖ ^ 2
  rw [norm_tantibar_sub_tantibar, sub_zero, add_zero, sq]

/-- **Product formula** for the fifth return. -/
theorem norm_five_sub_eq (a w : ℂ) :
    ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ = ‖w‖ ^ 2 *
      (‖(Tantibar a)^[1] w + (Tantibar a)^[1] 0‖ * ‖(Tantibar a)^[2] w + (Tantibar a)^[2] 0‖ *
        ‖(Tantibar a)^[3] w + (Tantibar a)^[3] 0‖ *
        ‖(Tantibar a)^[4] w + (Tantibar a)^[4] 0‖) := by
  rw [norm_iterate_sub_succ a w 0 4, norm_iterate_sub_succ a w 0 3,
    norm_iterate_sub_succ a w 0 2, norm_iterate_sub_succ a w 0 1, norm_iterate_one_sub]
  ring

/-- Deviations of the first four iterates of a point of `closedBall 0 ρ` from the critical
orbit, and the resulting two-sided bounds for the factors of the product formula. -/
theorem central_deviation {a w : ℂ} {ρ d2 d3 d4 L1 L2 L3 L4 U1 U2 U3 U4 : ℝ}
    (hw : ‖w‖ ≤ ρ) (hM : CriticalModuli a L1 L2 L3 L4 U1 U2 U3 U4)
    (hd2 : ρ ^ 2 * (2 * U1 + ρ ^ 2) ≤ d2) (hd3 : d2 * (2 * U2 + d2) ≤ d3)
    (hd4 : d3 * (2 * U3 + d3) ≤ d4) :
    ‖(Tantibar a)^[1] w - (Tantibar a)^[1] 0‖ ≤ ρ ^ 2 ∧
      ‖(Tantibar a)^[2] w - (Tantibar a)^[2] 0‖ ≤ d2 ∧
      ‖(Tantibar a)^[3] w - (Tantibar a)^[3] 0‖ ≤ d3 ∧
      ‖(Tantibar a)^[4] w - (Tantibar a)^[4] 0‖ ≤ d4 := by
  obtain ⟨⟨-, u1⟩, ⟨-, u2⟩, ⟨-, u3⟩, -⟩ := hM
  have s1 : ‖(Tantibar a)^[1] w - (Tantibar a)^[1] 0‖ ≤ ρ ^ 2 := by
    rw [norm_iterate_one_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hρ : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have step : ∀ (n : ℕ) (d U d' : ℝ), ‖(Tantibar a)^[n] w - (Tantibar a)^[n] 0‖ ≤ d →
      ‖(Tantibar a)^[n] 0‖ ≤ U → d * (2 * U + d) ≤ d' →
      ‖(Tantibar a)^[n + 1] w - (Tantibar a)^[n + 1] 0‖ ≤ d' := by
    intro n d U d' hd hU hd'
    rw [norm_iterate_sub_succ]
    have := norm_add_le_two_mul_add hd hU
    have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
    calc _ ≤ d * (2 * U + d) := mul_le_mul hd this (norm_nonneg _) hd0
      _ ≤ d' := hd'
  have s2 := step 1 _ _ _ s1 u1 hd2
  have s3 := step 2 _ _ _ s2 u2 hd3
  have s4 := step 3 _ _ _ s3 u3 hd4
  exact ⟨s1, s2, s3, s4⟩

/-- **Two-sided central bounds** `‖w‖² m ≤ ‖f^5 w - f^5 0‖ ≤ ‖w‖² M` on `closedBall 0 ρ`. -/
theorem central_return_bounds {a w : ℂ} {ρ d2 d3 d4 L1 L2 L3 L4 U1 U2 U3 U4 : ℝ}
    (hw : ‖w‖ ≤ ρ) (hM : CriticalModuli a L1 L2 L3 L4 U1 U2 U3 U4)
    (hd2 : ρ ^ 2 * (2 * U1 + ρ ^ 2) ≤ d2) (hd3 : d2 * (2 * U2 + d2) ≤ d3)
    (hd4 : d3 * (2 * U3 + d3) ≤ d4)
    (hp1 : ρ ^ 2 ≤ 2 * L1) (hp2 : d2 ≤ 2 * L2) (hp3 : d3 ≤ 2 * L3) (hp4 : d4 ≤ 2 * L4) :
    ‖w‖ ^ 2 * ((2 * L1 - ρ ^ 2) * (2 * L2 - d2) * (2 * L3 - d3) * (2 * L4 - d4)) ≤
        ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ ∧
      ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ ≤
        ‖w‖ ^ 2 * ((2 * U1 + ρ ^ 2) * (2 * U2 + d2) * (2 * U3 + d3) * (2 * U4 + d4)) := by
  obtain ⟨s1, s2, s3, s4⟩ := central_deviation hw hM hd2 hd3 hd4
  obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩⟩ := hM
  have t1l := two_mul_sub_le_norm_add s1 l1
  have t1u := norm_add_le_two_mul_add s1 u1
  have t2l := two_mul_sub_le_norm_add s2 l2
  have t2u := norm_add_le_two_mul_add s2 u2
  have t3l := two_mul_sub_le_norm_add s3 l3
  have t3u := norm_add_le_two_mul_add s3 u3
  have t4l := two_mul_sub_le_norm_add s4 l4
  have t4u := norm_add_le_two_mul_add s4 u4
  rw [norm_five_sub_eq]
  have hw2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  constructor
  · apply mul_le_mul_of_nonneg_left _ hw2
    have q1 : 0 ≤ 2 * L1 - ρ ^ 2 := by linarith
    have q2 : 0 ≤ 2 * L2 - d2 := by linarith
    have q3 : 0 ≤ 2 * L3 - d3 := by linarith
    have q4 : 0 ≤ 2 * L4 - d4 := by linarith
    have m12 := mul_le_mul t1l t2l q2 (norm_nonneg _)
    have m123 := mul_le_mul m12 t3l q3 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact mul_le_mul m123 t4l q4
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  · apply mul_le_mul_of_nonneg_left _ hw2
    have m12 := mul_le_mul t1u t2u (norm_nonneg _) (by linarith [norm_nonneg ((Tantibar a)^[1] w + (Tantibar a)^[1] 0)])
    have m123 := mul_le_mul m12 t3u (norm_nonneg _)
      (mul_nonneg (by linarith [norm_nonneg ((Tantibar a)^[1] w + (Tantibar a)^[1] 0)])
        (by linarith [norm_nonneg ((Tantibar a)^[2] w + (Tantibar a)^[2] 0)]))
    exact mul_le_mul m123 t4u (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith [norm_nonneg ((Tantibar a)^[1] w + (Tantibar a)^[1] 0)])
        (by linarith [norm_nonneg ((Tantibar a)^[2] w + (Tantibar a)^[2] 0)]))
        (by linarith [norm_nonneg ((Tantibar a)^[3] w + (Tantibar a)^[3] 0)]))

/-- Lower bounds for the moduli of the first four iterates themselves. -/
theorem central_iterate_lower {a w : ℂ} {ρ d2 d3 d4 L1 L2 L3 L4 U1 U2 U3 U4 : ℝ}
    (hw : ‖w‖ ≤ ρ) (hM : CriticalModuli a L1 L2 L3 L4 U1 U2 U3 U4)
    (hd2 : ρ ^ 2 * (2 * U1 + ρ ^ 2) ≤ d2) (hd3 : d2 * (2 * U2 + d2) ≤ d3)
    (hd4 : d3 * (2 * U3 + d3) ≤ d4) :
    L1 - ρ ^ 2 ≤ ‖(Tantibar a)^[1] w‖ ∧ L2 - d2 ≤ ‖(Tantibar a)^[2] w‖ ∧
      L3 - d3 ≤ ‖(Tantibar a)^[3] w‖ ∧ L4 - d4 ≤ ‖(Tantibar a)^[4] w‖ := by
  obtain ⟨s1, s2, s3, s4⟩ := central_deviation hw hM hd2 hd3 hd4
  obtain ⟨⟨l1, -⟩, ⟨l2, -⟩, ⟨l3, -⟩, ⟨l4, -⟩⟩ := hM
  have k1 := norm_sub_norm_le ((Tantibar a)^[1] 0) ((Tantibar a)^[1] w)
  have k2 := norm_sub_norm_le ((Tantibar a)^[2] 0) ((Tantibar a)^[2] w)
  have k3 := norm_sub_norm_le ((Tantibar a)^[3] 0) ((Tantibar a)^[3] w)
  have k4 := norm_sub_norm_le ((Tantibar a)^[4] 0) ((Tantibar a)^[4] w)
  rw [norm_sub_rev] at k1 k2 k3 k4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Submission.Obl.localized_attachment_neutral_data
