import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.nonsymmetric_parabolic_five_witness.Dynamics
import Submission.Obl.simple_parabolic_five_component_gate.Dynamics
import Submission.Obl.simple_parabolic_five_component_gate.ParamCore
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# Parametrization of the period-five fixed points near `cW`

With the contraction estimates of `ParamCore`:

* `param_localize`: a parameter `a ∈ closedBall cW rhoB` with `f_a^5 p = p` for some
  `p ∈ closedBall 0 r0` lies in `closedBall cW rhoL`;
* for `‖q‖ ≤ r1` the Newton-type map `Φ_q` is a contraction of `closedBall cW rhoP`; its fixed
  point `A(q)` is the unique parameter in `closedBall cW rhoB` at which `q` is a fixed point of
  the fifth return, and `q ↦ A(q)` is Lipschitz;
* `exists_center_joined`: if moreover `p` is attracting, then `p` is small, `a = A(p)`, and the
  path `t ↦ A(t p)` stays in the attracting locus (the multiplier at `A(t p)` is
  `(32 ‖t p‖ ∏_{k=1}^{4} ‖f^k(t p)‖)²`, controlled by a Lipschitz estimate of the product); it
  joins `a` to the centre `A(0)`.
-/

open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.simple_parabolic_five_component_gate
namespace Param

open Submission.Seed.Mandelbar

/-! ### Localization -/

theorem Phi_cW_sub (q : ℂ) : Phi q cW - cW = -Ml ((Tantibar cW)^[5] q - q) := by
  simp only [Phi]; ring

theorem K0_r0 {q : ℂ} (hq : ‖q‖ ≤ r0) :
    ‖Phi q cW - cW‖ ≤ 8546 / 100000 * (13787 / 500000 + 1 / 27) := by
  have h5 := (y00 cW q (by simp) hq).2.2.2.2
  rw [Phi_cW_sub, norm_neg]
  calc _ ≤ 8546 / 100000 * ‖(Tantibar cW)^[5] q - q‖ := norm_Ml_le _
    _ ≤ 8546 / 100000 * (‖(Tantibar cW)^[5] q‖ + ‖q‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by
      have : ‖q‖ ≤ 1 / 27 := by simpa [r0] using hq
      gcongr

theorem K0_r1 {q : ℂ} (hq : ‖q‖ ≤ r1) :
    ‖Phi q cW - cW‖ ≤ 8546 / 100000 * (123251 / 5000000 + 7 / 200) := by
  have h5 := (y01 cW q (by simp) hq).2.2.2.2
  rw [Phi_cW_sub, norm_neg]
  calc _ ≤ 8546 / 100000 * ‖(Tantibar cW)^[5] q - q‖ := norm_Ml_le _
    _ ≤ 8546 / 100000 * (‖(Tantibar cW)^[5] q‖ + ‖q‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by
      have : ‖q‖ ≤ 7 / 200 := by simpa [r1] using hq
      gcongr

theorem localize {a p : ℂ} (ha : ‖a - cW‖ ≤ rhoB) (hp : ‖p‖ ≤ r0)
    (hfix : (Tantibar a)^[5] p = p) : ‖a - cW‖ ≤ rhoL := by
  have h1 : Phi p a = a := Phi_eq_self_iff.mpr hfix
  have h2 := contractB0 hp ha (b' := cW) (by simp)
  have h3 := K0_r0 hp
  have h4 : ‖a - cW‖ ≤
      3657 / 10000 * ‖a - cW‖ + 8546 / 100000 * (13787 / 500000 + 1 / 27) := by
    calc ‖a - cW‖ = ‖(Phi p a - Phi p cW) + (Phi p cW - cW)‖ := by rw [h1]; congr 1; ring
      _ ≤ ‖Phi p a - Phi p cW‖ + ‖Phi p cW - cW‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h2 h3
  rw [rhoL]
  linarith

/-! ### Existence and uniqueness of the parameter -/

theorem Phi_mapsTo {q : ℂ} (hq : ‖q‖ ≤ r1) :
    Set.MapsTo (Phi q) (Metric.closedBall cW rhoP) (Metric.closedBall cW rhoP) := by
  intro b hb
  rw [Metric.mem_closedBall, dist_eq_norm] at hb ⊢
  have h1 := contractP0 hq hb (b' := cW) (by simp)
  have h2 := K0_r1 hq
  calc ‖Phi q b - cW‖ = ‖(Phi q b - Phi q cW) + (Phi q cW - cW)‖ := by congr 1; ring
    _ ≤ ‖Phi q b - Phi q cW‖ + ‖Phi q cW - cW‖ := norm_add_le _ _
    _ ≤ 2769 / 10000 * ‖b - cW‖ + 8546 / 100000 * (123251 / 5000000 + 7 / 200) :=
      add_le_add h1 h2
    _ ≤ rhoP := by rw [rhoP] at hb ⊢; nlinarith

theorem exists_root {q : ℂ} (hq : ‖q‖ ≤ r1) :
    ∃ b : ℂ, ‖b - cW‖ ≤ rhoP ∧ (Tantibar b)^[5] q = q := by
  have hmaps := Phi_mapsTo hq
  have hcontr : ContractingWith (Real.toNNReal (5233 / 10000))
      (hmaps.restrict (Phi q) (Metric.closedBall cW rhoP) (Metric.closedBall cW rhoP)) := by
    refine ⟨by rw [Real.toNNReal_lt_one]; norm_num, ?_⟩
    apply LipschitzWith.of_dist_le'
    intro x y
    have hx := x.2
    have hy := y.2
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm]
    exact contractPP hq hx hy
  obtain ⟨y, hys, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hmaps hcontr
    (Metric.mem_closedBall_self (by norm_num [rhoP])) (edist_ne_top _ _)
  refine ⟨y, by simpa [dist_eq_norm] using hys, ?_⟩
  exact Phi_eq_self_iff.mp hfix

theorem root_unique {q b b' : ℂ} (hq : ‖q‖ ≤ r0) (hb : ‖b - cW‖ ≤ rhoB)
    (hb' : ‖b' - cW‖ ≤ rhoB) (hfb : (Tantibar b)^[5] q = q)
    (hfb' : (Tantibar b')^[5] q = q) : b = b' := by
  have h := contractBB hq hb hb'
  rw [Phi_eq_self_iff.mpr hfb, Phi_eq_self_iff.mpr hfb'] at h
  have h0 : ‖b - b'‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (b - b')]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The parameter at which `q` is a fifth-return fixed point (for `‖q‖ ≤ r1`). -/
noncomputable def Apar (q : ℂ) : ℂ :=
  if h : ‖q‖ ≤ r1 then Classical.choose (exists_root h) else cW

theorem Apar_spec {q : ℂ} (hq : ‖q‖ ≤ r1) :
    ‖Apar q - cW‖ ≤ rhoP ∧ (Tantibar (Apar q))^[5] q = q := by
  simp only [Apar, hq, ↓reduceDIte]
  exact Classical.choose_spec (exists_root hq)

theorem rhoP_le_rhoB : rhoP ≤ rhoB := by norm_num [rhoP, rhoB]
theorem r1_le_r0 : r1 ≤ r0 := by norm_num [r1, r0]

theorem Apar_eq {a q : ℂ} (hq : ‖q‖ ≤ r1) (ha : ‖a - cW‖ ≤ rhoB)
    (hfix : (Tantibar a)^[5] q = q) : Apar q = a :=
  root_unique (hq.trans r1_le_r0) ((Apar_spec hq).1.trans rhoP_le_rhoB) ha (Apar_spec hq).2 hfix

/-! ### Bounds on the orbit and Lipschitz estimates -/

theorem upper_of {y c : ℂ} {e B Y : ℝ} (hy : ‖y - c‖ ≤ e) (hc : ‖c‖ ≤ B) (h : B + e ≤ Y) :
    ‖y‖ ≤ Y := by
  have := norm_sub_norm_le y c
  linarith

theorem lower_of {y c : ℂ} {e L Y : ℝ} (hy : ‖y - c‖ ≤ e) (hc : L ≤ ‖c‖) (h : Y ≤ L - e) :
    Y ≤ ‖y‖ := by
  have := norm_sub_norm_le c y
  rw [norm_sub_rev] at this
  linarith

theorem ybounds {b q : ℂ} (hb : ‖b - cW‖ ≤ rhoP) (hq : ‖q‖ ≤ r1) :
    ‖(Tantibar b)^[1] q‖ ≤ 1199 / 1000 ∧ ‖(Tantibar b)^[2] q‖ ≤ 327 / 500 ∧
    ‖(Tantibar b)^[3] q‖ ≤ 31 / 20 ∧ ‖(Tantibar b)^[4] q‖ ≤ 1233 / 1000 := by
  obtain ⟨y1, y2, y3, y4, -⟩ := yP1 b q hb hq
  exact ⟨upper_of y1 norm_cW_le (by norm_num), upper_of y2 norm_pc2_le (by norm_num),
    upper_of y3 norm_pc3_le (by norm_num), upper_of y4 norm_pc4_le (by norm_num)⟩

theorem ylowerP {b q : ℂ} (hb : ‖b - cW‖ ≤ rhoP) (hq : ‖q‖ ≤ r1) :
    1181 / 1000 ≤ ‖(Tantibar b)^[1] q‖ ∧ 596 / 1000 ≤ ‖(Tantibar b)^[2] q‖ ∧
    1461 / 1000 ≤ ‖(Tantibar b)^[3] q‖ ∧ 949 / 1000 ≤ ‖(Tantibar b)^[4] q‖ := by
  obtain ⟨y1, y2, y3, y4, -⟩ := yP1 b q hb hq
  exact ⟨lower_of y1 cW_norm_ge (by norm_num), lower_of y2 pc2_norm_ge (by norm_num),
    lower_of y3 pc3_norm_ge (by norm_num), lower_of y4 pc4_norm_ge (by norm_num)⟩

theorem ylowerB {b q : ℂ} (hb : ‖b - cW‖ ≤ rhoB) (hq : ‖q‖ ≤ r0) :
    1178 / 1000 ≤ ‖(Tantibar b)^[1] q‖ ∧ 587 / 1000 ≤ ‖(Tantibar b)^[2] q‖ ∧
    1447 / 1000 ≤ ‖(Tantibar b)^[3] q‖ ∧ 903 / 1000 ≤ ‖(Tantibar b)^[4] q‖ := by
  obtain ⟨y1, y2, y3, y4, -⟩ := yB0 b q hb hq
  exact ⟨lower_of y1 cW_norm_ge (by norm_num), lower_of y2 pc2_norm_ge (by norm_num),
    lower_of y3 pc3_norm_ge (by norm_num), lower_of y4 pc4_norm_ge (by norm_num)⟩

theorem tantibar_lip (b b' z z' : ℂ) :
    ‖Tantibar b z - Tantibar b' z'‖ ≤ ‖z - z'‖ * (‖z‖ + ‖z'‖) + ‖b - b'‖ := by
  rw [tantibar_sub_tantibar]
  calc _ ≤ ‖conj (z + z') * conj (z - z')‖ + ‖b - b'‖ := norm_add_le _ _
    _ = ‖z + z'‖ * ‖z - z'‖ + ‖b - b'‖ := by
        rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
    _ ≤ (‖z‖ + ‖z'‖) * ‖z - z'‖ + ‖b - b'‖ := by
        gcongr; exact norm_add_le _ _
    _ = _ := by ring

theorem lip_step {b b' z z' : ℂ} {Z D E D' d : ℝ} (hz : ‖z‖ ≤ Z) (hz' : ‖z'‖ ≤ Z)
    (hd : ‖z - z'‖ ≤ D * d) (hE : ‖b - b'‖ ≤ E * d) (hd0 : 0 ≤ d)
    (hD : D * (2 * Z) + E ≤ D') :
    ‖Tantibar b z - Tantibar b' z'‖ ≤ D' * d := by
  have h1 := tantibar_lip b b' z z'
  have hDd : 0 ≤ D * d := (norm_nonneg _).trans hd
  have h2 : ‖z - z'‖ * (‖z‖ + ‖z'‖) ≤ (D * d) * (2 * Z) :=
    mul_le_mul hd (by linarith) (by positivity) hDd
  calc _ ≤ (D * d) * (2 * Z) + E * d := by linarith
    _ = (D * (2 * Z) + E) * d := by ring
    _ ≤ D' * d := mul_le_mul_of_nonneg_right hD hd0

/-- Lipschitz dependence of the orbit on the initial point and the parameter. -/
theorem orbit_lip {b b' q q' : ℂ} {E : ℝ} (hb : ‖b - cW‖ ≤ rhoP) (hb' : ‖b' - cW‖ ≤ rhoP)
    (hq : ‖q‖ ≤ r1) (hq' : ‖q'‖ ≤ r1) (hbb : ‖b - b'‖ ≤ E * ‖q - q'‖)
    {D1 D2 D3 D4 D5 : ℝ} (h1 : 1 * (2 * (7 / 200)) + E ≤ D1)
    (h2 : D1 * (2 * (1199 / 1000)) + E ≤ D2) (h3 : D2 * (2 * (327 / 500)) + E ≤ D3)
    (h4 : D3 * (2 * (31 / 20)) + E ≤ D4) (h5 : D4 * (2 * (1233 / 1000)) + E ≤ D5) :
    ‖(Tantibar b)^[1] q - (Tantibar b')^[1] q'‖ ≤ D1 * ‖q - q'‖ ∧
    ‖(Tantibar b)^[2] q - (Tantibar b')^[2] q'‖ ≤ D2 * ‖q - q'‖ ∧
    ‖(Tantibar b)^[3] q - (Tantibar b')^[3] q'‖ ≤ D3 * ‖q - q'‖ ∧
    ‖(Tantibar b)^[4] q - (Tantibar b')^[4] q'‖ ≤ D4 * ‖q - q'‖ ∧
    ‖(Tantibar b)^[5] q - (Tantibar b')^[5] q'‖ ≤ D5 * ‖q - q'‖ := by
  obtain ⟨u1, u2, u3, u4⟩ := ybounds hb hq
  obtain ⟨v1, v2, v3, v4⟩ := ybounds hb' hq'
  have hd0 : 0 ≤ ‖q - q'‖ := norm_nonneg _
  have hr1 : r1 = 7 / 200 := rfl
  have s1 : ‖(Tantibar b)^[1] q - (Tantibar b')^[1] q'‖ ≤ D1 * ‖q - q'‖ :=
    lip_step (D := 1) (hr1 ▸ hq) (hr1 ▸ hq') (by rw [one_mul]) hbb hd0 h1
  have s2 : ‖(Tantibar b)^[2] q - (Tantibar b')^[2] q'‖ ≤ D2 * ‖q - q'‖ :=
    lip_step u1 v1 s1 hbb hd0 h2
  have s3 : ‖(Tantibar b)^[3] q - (Tantibar b')^[3] q'‖ ≤ D3 * ‖q - q'‖ :=
    lip_step u2 v2 s2 hbb hd0 h3
  have s4 : ‖(Tantibar b)^[4] q - (Tantibar b')^[4] q'‖ ≤ D4 * ‖q - q'‖ :=
    lip_step u3 v3 s3 hbb hd0 h4
  have s5 : ‖(Tantibar b)^[5] q - (Tantibar b')^[5] q'‖ ≤ D5 * ‖q - q'‖ :=
    lip_step u4 v4 s4 hbb hd0 h5
  exact ⟨s1, s2, s3, s4, s5⟩

theorem Apar_lip {q q' : ℂ} (hq : ‖q‖ ≤ r1) (hq' : ‖q'‖ ≤ r1) :
    ‖Apar q - Apar q'‖ ≤ 49 / 100 * ‖q - q'‖ := by
  obtain ⟨hb, hfb⟩ := Apar_spec hq
  obtain ⟨hb', hfb'⟩ := Apar_spec hq'
  have h1 : Phi q (Apar q) = Apar q := Phi_eq_self_iff.mpr hfb
  have h2 := contractPP hq hb hb'
  have h3 : Apar q' - Phi q (Apar q') = Ml ((Tantibar (Apar q'))^[5] q - q) := by
    simp only [Phi]; ring
  have hk := (orbit_lip (E := 0) hb' hb' hq hq' (by simp) (D1 := 7 / 100)
    (D2 := 16786 / 100000) (D3 := 21957 / 100000) (D4 := 68067 / 100000) (D5 := 16786 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
  have h4 : ‖(Tantibar (Apar q'))^[5] q - q‖ ≤ (16786 / 10000 + 1) * ‖q - q'‖ := by
    calc ‖(Tantibar (Apar q'))^[5] q - q‖ =
        ‖((Tantibar (Apar q'))^[5] q - (Tantibar (Apar q'))^[5] q') - (q - q')‖ := by
          rw [hfb']; congr 1; ring
      _ ≤ ‖(Tantibar (Apar q'))^[5] q - (Tantibar (Apar q'))^[5] q'‖ + ‖q - q'‖ :=
          norm_sub_le _ _
      _ ≤ 16786 / 10000 * ‖q - q'‖ + ‖q - q'‖ := by linarith
      _ = _ := by ring
  have h5 : ‖Apar q - Apar q'‖ ≤
      5233 / 10000 * ‖Apar q - Apar q'‖ + 8546 / 100000 * ((16786 / 10000 + 1) * ‖q - q'‖) := by
    calc ‖Apar q - Apar q'‖ =
        ‖(Phi q (Apar q) - Phi q (Apar q')) - (Apar q' - Phi q (Apar q'))‖ := by
          rw [h1]; congr 1; ring
      _ ≤ ‖Phi q (Apar q) - Phi q (Apar q')‖ + ‖Apar q' - Phi q (Apar q')‖ := norm_sub_le _ _
      _ ≤ _ := by
          rw [h3]
          gcongr
          exact (norm_Ml_le _).trans (by gcongr)
  nlinarith [norm_nonneg (q - q'), norm_nonneg (Apar q - Apar q')]

/-! ### The multiplier along the path -/

/-- Product of the moduli of the first four iterates. -/
noncomputable def Nprod (b q : ℂ) : ℝ :=
  ‖(Tantibar b)^[1] q‖ * ‖(Tantibar b)^[2] q‖ * ‖(Tantibar b)^[3] q‖ * ‖(Tantibar b)^[4] q‖

theorem Nprod_nonneg (b q : ℂ) : 0 ≤ Nprod b q := by
  unfold Nprod; positivity

theorem prod4_le {x1 x2 x3 x4 y1 y2 y3 y4 X1 X2 X3 X4 c1 c2 c3 c4 : ℝ}
    (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (hX2 : x2 ≤ X2) (hX3 : x3 ≤ X3) (hX4 : x4 ≤ X4)
    (hY1 : y1 ≤ X1) (hY2 : y2 ≤ X2) (hY3 : y3 ≤ X3)
    (h1 : x1 - y1 ≤ c1) (h2 : x2 - y2 ≤ c2) (h3 : x3 - y3 ≤ c3) (h4 : x4 - y4 ≤ c4)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) :
    x1 * x2 * x3 * x4 ≤ y1 * y2 * y3 * y4 +
      (c1 * (X2 * X3 * X4) + X1 * c2 * (X3 * X4) + X1 * X2 * c3 * X4 + X1 * X2 * X3 * c4) := by
  have hX1' : 0 ≤ X1 := hy1.trans hY1
  have hX2' : 0 ≤ X2 := hx2.trans hX2
  have hX3' : 0 ≤ X3 := hx3.trans hX3
  have e : x1 * x2 * x3 * x4 - y1 * y2 * y3 * y4 =
      (x1 - y1) * (x2 * x3 * x4) + y1 * (x2 - y2) * (x3 * x4) +
        y1 * y2 * (x3 - y3) * x4 + y1 * y2 * y3 * (x4 - y4) := by ring
  have p34 : x3 * x4 ≤ X3 * X4 := mul_le_mul hX3 hX4 hx4 hX3'
  have p234 : x2 * x3 * x4 ≤ X2 * X3 * X4 := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul hX2 p34 (by positivity) hX2'
  have t1 : (x1 - y1) * (x2 * x3 * x4) ≤ c1 * (X2 * X3 * X4) :=
    mul_le_mul h1 p234 (by positivity) hc1
  have t2a : y1 * (x2 - y2) ≤ X1 * c2 :=
    (mul_le_mul_of_nonneg_left h2 hy1).trans (mul_le_mul_of_nonneg_right hY1 hc2)
  have t2 : y1 * (x2 - y2) * (x3 * x4) ≤ X1 * c2 * (X3 * X4) :=
    mul_le_mul t2a p34 (by positivity) (by positivity)
  have t3a : y1 * y2 * (x3 - y3) ≤ X1 * X2 * c3 :=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hY1 hY2 hy2 hX1') hc3)
  have t3 : y1 * y2 * (x3 - y3) * x4 ≤ X1 * X2 * c3 * X4 :=
    mul_le_mul t3a hX4 hx4 (by positivity)
  have t4 : y1 * y2 * y3 * (x4 - y4) ≤ X1 * X2 * X3 * c4 :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hY1 hY2 hy2 hX1') hY3 hy3 (by positivity)) hc4)
  linarith

theorem Nprod_lip {b b' q q' : ℂ} (hb : ‖b - cW‖ ≤ rhoP) (hb' : ‖b' - cW‖ ≤ rhoP)
    (hq : ‖q‖ ≤ r1) (hq' : ‖q'‖ ≤ r1) (hbb : ‖b - b'‖ ≤ 49 / 100 * ‖q - q'‖) :
    Nprod b q ≤ Nprod b' q' + 20 * ‖q - q'‖ := by
  obtain ⟨s1, s2, s3, s4, -⟩ := orbit_lip hb hb' hq hq' hbb (D1 := 56 / 100)
    (D2 := 18329 / 10000) (D3 := 28875 / 10000) (D4 := 94413 / 10000) (D5 := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u1, u2, u3, u4⟩ := ybounds hb hq
  obtain ⟨v1, v2, v3, v4⟩ := ybounds hb' hq'
  have hd := norm_nonneg (q - q')
  have h := prod4_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) u2 u3 u4 v1 v2 v3
    ((norm_sub_norm_le _ _).trans s1) ((norm_sub_norm_le _ _).trans s2)
    ((norm_sub_norm_le _ _).trans s3) ((norm_sub_norm_le _ _).trans s4)
    (by positivity) (by positivity) (by positivity) (by positivity)
  unfold Nprod
  refine h.trans ?_
  nlinarith

open Submission.Obl.nonsymmetric_parabolic_five_witness in
theorem norm_jet_a (c z : ℂ) (n : ℕ) :
    ‖(jet c z n).a‖ = 2 ^ n * ∏ k ∈ Finset.range n, ‖(Tantibar c)^[k] z‖ := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    simp only [jet]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, ih, jet_value]
    norm_num
    ring

open Submission.Obl.nonsymmetric_parabolic_five_witness in
theorem norm_deriv_ten_eq {c z : ℂ} (hz : (Tantibar c)^[5] z = z) :
    ‖deriv ((Tantibar c)^[10]) z‖ = (32 * (‖z‖ * Nprod c z)) ^ 2 := by
  rw [deriv_ten, show (10 : ℕ) = 5 + 5 from rfl, jet_slope_add]
  have hv : (jet c z 5).v = z := by rw [jet_value]; exact hz
  rw [hv, norm_mul]
  have hc : ‖(conj : ℂ → ℂ)^[5] (jet c z 5).a‖ = ‖(jet c z 5).a‖ := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Complex.norm_conj]
  rw [hc, norm_jet_a]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nprod, Function.iterate_zero_apply]
  ring

theorem mult_path {t X Np Nq : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hX : 0 ≤ X)
    (hNp : 97 / 100 ≤ Np) (hlip : Nq ≤ Np + 20 * ((1 - t) * X)) (hx : 32 * (X * Np) < 1) :
    32 * (t * X * Nq) < 1 := by
  set x := 32 * (X * Np) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have htX : 0 ≤ t * X := mul_nonneg ht0 hX
  have h1 : 32 * (t * X * Nq) ≤ t * x + 640 * (t * (1 - t)) * X ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlip htX
    nlinarith
  have h2 : 640 * X ^ 2 ≤ x ^ 2 := by
    have hNp2 : (97 / 100) ^ 2 ≤ Np ^ 2 := pow_le_pow_left₀ (by norm_num) hNp 2
    have h6 : (97 / 100) ^ 2 * X ^ 2 ≤ Np ^ 2 * X ^ 2 :=
      mul_le_mul_of_nonneg_right hNp2 (sq_nonneg X)
    have h7 : x ^ 2 = 1024 * (Np ^ 2 * X ^ 2) := by rw [hxdef]; ring
    rw [h7]; nlinarith [sq_nonneg X]
  have h3 : x ^ 2 ≤ x := by nlinarith
  have h4 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have h5 : 640 * (t * (1 - t)) * X ^ 2 ≤ t * (1 - t) * x := by nlinarith
  nlinarith

theorem Nprod_geB {a p : ℂ} (ha : ‖a - cW‖ ≤ rhoB) (hp : ‖p‖ ≤ r0) : 9 / 10 ≤ Nprod a p := by
  obtain ⟨l1, l2, l3, l4⟩ := ylowerB ha hp
  unfold Nprod
  calc (9 : ℝ) / 10 ≤ 1178 / 1000 * (587 / 1000) * (1447 / 1000) * (903 / 1000) := by norm_num
    _ ≤ _ := by gcongr

theorem Nprod_geP {a p : ℂ} (ha : ‖a - cW‖ ≤ rhoP) (hp : ‖p‖ ≤ r1) :
    97 / 100 ≤ Nprod a p := by
  obtain ⟨l1, l2, l3, l4⟩ := ylowerP ha hp
  unfold Nprod
  calc (97 : ℝ) / 100 ≤ 1181 / 1000 * (596 / 1000) * (1461 / 1000) * (949 / 1000) := by
        norm_num
    _ ≤ _ := by gcongr

theorem period_of {b q : ℂ} (hb : ‖b - cW‖ ≤ rhoP) (hq : ‖q‖ ≤ r1) :
    ∀ n : ℕ, 0 < n → n < 5 → (Tantibar b)^[n] q ≠ q := by
  obtain ⟨l1, l2, l3, l4⟩ := ylowerP hb hq
  have hq' : ‖q‖ ≤ 7 / 200 := hq
  intro n hn hn5 heq
  interval_cases n
  · rw [heq] at l1; linarith
  · rw [heq] at l2; linarith
  · rw [heq] at l3; linarith
  · rw [heq] at l4; linarith

end Param

open Param

open Submission.Seed.Mandelbar in
/-- A parameter in `closedBall cW rhoB` with a fifth-return fixed point in `closedBall 0 r0`
lies in `closedBall cW rhoL`. -/
theorem param_localize {a p : ℂ} (ha : ‖a - cW‖ ≤ rhoB) (hp : ‖p‖ ≤ r0)
    (hfix : (Tantibar a)^[5] p = p) : ‖a - cW‖ ≤ rhoL :=
  localize ha hp hfix

open Submission.Seed.Mandelbar in
/-- Every parameter in `closedBall cW rhoB` with an attracting fifth-return fixed point in
`closedBall 0 r0` is joined to the common centre `c₀ = A(0)` (with `f_{c₀}^5 0 = 0`) inside the
attracting locus, along `t ↦ A(t p)`. -/
theorem exists_center_joined : ∃ c₀ : ℂ, ∀ a p : ℂ, ‖a - cW‖ ≤ rhoB → ‖p‖ ≤ r0 →
    (Tantibar a)^[5] p = p → ‖deriv ((Tantibar a)^[10]) p‖ < 1 →
    ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ attractingFive ∧ a ∈ S ∧ c₀ ∈ S := by
  refine ⟨Apar 0, ?_⟩
  intro a p ha hp hfix hatt
  have hNa := Nprod_nonneg a p
  have hx : 32 * (‖p‖ * Nprod a p) < 1 := by
    rw [norm_deriv_ten_eq hfix] at hatt
    have h0 : 0 ≤ 32 * (‖p‖ * Nprod a p) := by positivity
    nlinarith
  have hp1 : ‖p‖ ≤ r1 := by
    have h1 := Nprod_geB ha hp
    have hpn := norm_nonneg p
    show ‖p‖ ≤ 7 / 200
    nlinarith
  have haA : Apar p = a := Apar_eq hp1 ha hfix
  have haP : ‖a - cW‖ ≤ rhoP := haA ▸ (Apar_spec hp1).1
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * p‖ = t * ‖p‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * p‖ ≤ r1 := by
    intro t ht
    rw [hnorm t ht.1]
    nlinarith [ht.2, norm_nonneg p]
  refine ⟨(fun t : ℝ => Apar ((t : ℂ) * p)) '' Set.Icc 0 1, ?_, ?_, ?_, ?_⟩
  · apply isPreconnected_Icc.image
    have hA : ContinuousOn Apar (Metric.closedBall 0 r1) := by
      have hL : LipschitzOnWith (Real.toNNReal (49 / 100)) Apar (Metric.closedBall 0 r1) := by
        apply LipschitzOnWith.of_dist_le'
        intro x hx y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hx hy
        rw [dist_eq_norm, dist_eq_norm]
        exact Apar_lip hx hy
      exact hL.continuousOn
    refine hA.comp (Continuous.continuousOn (by fun_prop)) ?_
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hpath t ht
  · rintro _ ⟨t, ht, rfl⟩
    have hq := hpath t ht
    obtain ⟨hb, hfb⟩ := Apar_spec hq
    refine ⟨(t : ℂ) * p, hfb, period_of hb hq, ?_⟩
    rw [norm_deriv_ten_eq hfb]
    have hlipA := Apar_lip hq hp1
    rw [haA] at hlipA
    have hN := Nprod_lip hb haP hq hp1 hlipA
    have hdist : ‖(t : ℂ) * p - p‖ = (1 - t) * ‖p‖ := by
      have : (t : ℂ) * p - p = ((t - 1 : ℝ) : ℂ) * p := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
      ring
    rw [hdist] at hN
    have key := mult_path ht.1 ht.2 (norm_nonneg p) (Nprod_geP haP hp1) hN hx
    have hNq := Nprod_nonneg (Apar ((t : ℂ) * p)) ((t : ℂ) * p)
    rw [hnorm t ht.1]
    have h0 : 0 ≤ 32 * (t * ‖p‖ * Nprod (Apar ((t : ℂ) * p)) ((t : ℂ) * p)) := by
      have := ht.1; positivity
    have h1 : 32 * (t * ‖p‖ * Nprod (Apar ((t : ℂ) * p)) ((t : ℂ) * p)) < 1 := key
    nlinarith
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [haA]⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

end Submission.Obl.simple_parabolic_five_component_gate
