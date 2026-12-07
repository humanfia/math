import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_simple_root.CentralOrbit
import Submission.Obl.localized_attachment_simple_root.BallCount
import Submission.Obl.localized_attachment_simple_root.AntiPolynomial

-- v4.36 port: noncomputable section
noncomputable section

/-! The tenth return has exactly four fixed points (with multiplicity) in the critical disk.

Write `g = f_a^5 = conj ∘ P` with `P = holomorphicFive a`, and `P* = P.map conj`, so that
`P* u = g (conj u)` and `f_a^10 = P* ∘ P`. Under `‖a - cW‖ ≤ 19/2000` and `‖g 0‖ ≤ 1/20` the
central bounds of `CentralOrbit` give, on the circle `‖p‖ = 21/200`:

* `‖g p‖ > 21/200` (the critical disk maps across itself);
* `‖f_a^10 p‖ > 21/200`, so `f_a^10 - id` and `f_a^10` have the same zero count (Rouché);
* `P - u₀` has exactly two zeros for every `u₀` near `P 0` (Rouché against `P - P 0`, which is
  `w ^ 2` times a unit);
* `P*` has exactly two zeros `ζ₁, ζ₂` in `ball 0 (8/25)`, both near `P 0`, so
  `P* = (X - ζ₁) (X - ζ₂) S` with `S` zero-free there, and `f_a^10 = (P - ζ₁) (P - ζ₂) (S ∘ P)`
  has `2 + 2 + 0 = 4` zeros.
-/

open Complex Function Polynomial Metric Filter Topology Set
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_simple_root

/-! ### Polynomial structure -/

/-- `P*`, with `P* u = f^5 (conj u)`. -/
noncomputable def fiveStar (a : ℂ) : ℂ[X] := (holomorphicFive a).map (starRingEnd ℂ)

lemma fiveStar_eval (a u : ℂ) : (fiveStar a).eval u = (Tantibar a)^[5] (conj u) := by
  rw [fiveStar, eval_conjugate_polynomial, holomorphicFive_eval, Complex.conj_conj]

lemma ten_eq_fiveStar_comp (a p : ℂ) :
    (Tantibar a)^[10] p = (fiveStar a).eval ((holomorphicFive a).eval p) := by
  rw [fiveStar_eval, holomorphicFive_eval, Complex.conj_conj,
    show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]

lemma jet_five_zero_a (a : ℂ) :
    (Submission.Obl.nonsymmetric_parabolic_five_witness.jet a 0 5).a = 0 := by
  have h := Submission.Obl.simple_parabolic_five_component_gate.Param.norm_jet_a a 0 5
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by norm_num : 0 < 5)) (by simp)] at h
  simpa using h

lemma holomorphicFive_coeff_one (a : ℂ) : (holomorphicFive a).coeff 1 = 0 := by
  have h1 : (holomorphicFive a).coeff 1 = (holomorphicFive a).derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [h1, holomorphicFive_derivative, jet_five_zero_a, map_zero]

lemma fiveStar_coeff_one (a : ℂ) : (fiveStar a).coeff 1 = 0 := by
  rw [fiveStar, Polynomial.coeff_map, holomorphicFive_coeff_one, map_zero]

lemma eval_eq_eval_zero_add_sq_mul (p : ℂ[X]) (hp : p.coeff 1 = 0) (w : ℂ) :
    p.eval w = p.eval 0 + w ^ 2 * p.divX.divX.eval w := by
  have h1 := Polynomial.divX_mul_X_add p
  have h2 := Polynomial.divX_mul_X_add p.divX
  rw [Polynomial.coeff_divX, zero_add, hp, map_zero, add_zero] at h2
  conv_lhs => rw [← h1, ← h2]
  simp only [eval_add, eval_mul, eval_X, eval_C, Polynomial.coeff_zero_eq_eval_zero]
  ring

lemma analyticOnNhd_poly (p : ℂ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun w => p.eval w) s := fun z _ =>
  (Polynomial.differentiable p).analyticAt z

lemma norm_holomorphicFive_sub (a w : ℂ) :
    ‖(holomorphicFive a).eval w - (holomorphicFive a).eval 0‖ =
      ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ := by
  rw [holomorphicFive_eval, holomorphicFive_eval, ← map_sub, Complex.norm_conj]

lemma norm_fiveStar_sub (a u : ℂ) :
    ‖(fiveStar a).eval u - (fiveStar a).eval 0‖ =
      ‖(Tantibar a)^[5] (conj u) - (Tantibar a)^[5] 0‖ := by
  rw [fiveStar_eval, fiveStar_eval, map_zero]

/-- A lower bound `‖w‖ ^ 2 * m ≤ ‖p w - p 0‖` on a closed disk bounds the quotient
`(p w - p 0) / w ^ 2` below by `m`, including at the centre. -/
theorem quotient_norm_lower {p : ℂ[X]} (hp : p.coeff 1 = 0) {ρ m : ℝ} (hρ : 0 < ρ)
    (h : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖w‖ ^ 2 * m ≤ ‖p.eval w - p.eval 0‖) :
    ∀ w : ℂ, ‖w‖ ≤ ρ → m ≤ ‖p.divX.divX.eval w‖ := by
  have key : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ ρ → m ≤ ‖p.divX.divX.eval w‖ := by
    intro w hw0 hw
    have h1 := h w hw
    rw [eval_eq_eval_zero_add_sq_mul p hp w, add_sub_cancel_left, norm_mul, norm_pow] at h1
    have hpos : 0 < ‖w‖ ^ 2 := by positivity
    exact le_of_mul_le_mul_left h1 hpos
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0
    have hc : ContinuousAt (fun w => ‖p.divX.divX.eval w‖) 0 :=
      (Polynomial.continuous _).norm.continuousAt
    have ht : Tendsto (fun w => ‖p.divX.divX.eval w‖) (𝓝[≠] (0 : ℂ))
        (𝓝 ‖p.divX.divX.eval 0‖) := hc.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) hρ)] with w hw0 hwb
    exact key w hw0 (by simpa using hwb)
  · exact key w hw0 hw

/-! ### Fine central constants -/

/-- The critical moduli for `‖a - cW‖ ≤ 19/2000` and `‖f_a^5 0‖ ≤ 1/20`. -/
def FineModuli (a : ℂ) : Prop :=
  CriticalModuli a (11806 / 10000) (6059 / 10000) (14921 / 10000) (10611 / 10000)
    (11997 / 10000) (6437 / 10000) (15188 / 10000) (11208 / 10000)

theorem fine_lower {a w : ℂ} (hM : FineModuli a) {ρ d2 d3 d4 m : ℝ} (hw : ‖w‖ ≤ ρ)
    (hd2 : ρ ^ 2 * (2 * (11997 / 10000) + ρ ^ 2) ≤ d2)
    (hd3 : d2 * (2 * (6437 / 10000) + d2) ≤ d3)
    (hd4 : d3 * (2 * (15188 / 10000) + d3) ≤ d4)
    (hp1 : ρ ^ 2 ≤ 2 * (11806 / 10000)) (hp2 : d2 ≤ 2 * (6059 / 10000))
    (hp3 : d3 ≤ 2 * (14921 / 10000)) (hp4 : d4 ≤ 2 * (10611 / 10000))
    (hm : m ≤ (2 * (11806 / 10000) - ρ ^ 2) * (2 * (6059 / 10000) - d2) *
      (2 * (14921 / 10000) - d3) * (2 * (10611 / 10000) - d4)) :
    ‖w‖ ^ 2 * m ≤ ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ :=
  (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans
    (central_return_bounds hw hM hd2 hd3 hd4 hp1 hp2 hp3 hp4).1

theorem fine_upper {a w : ℂ} (hM : FineModuli a) {ρ d2 d3 d4 M : ℝ} (hw : ‖w‖ ≤ ρ)
    (hd2 : ρ ^ 2 * (2 * (11997 / 10000) + ρ ^ 2) ≤ d2)
    (hd3 : d2 * (2 * (6437 / 10000) + d2) ≤ d3)
    (hd4 : d3 * (2 * (15188 / 10000) + d3) ≤ d4)
    (hp1 : ρ ^ 2 ≤ 2 * (11806 / 10000)) (hp2 : d2 ≤ 2 * (6059 / 10000))
    (hp3 : d3 ≤ 2 * (14921 / 10000)) (hp4 : d4 ≤ 2 * (10611 / 10000))
    (hM' : (2 * (11997 / 10000) + ρ ^ 2) * (2 * (6437 / 10000) + d2) *
      (2 * (15188 / 10000) + d3) * (2 * (11208 / 10000) + d4) ≤ M) :
    ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ ≤ ‖w‖ ^ 2 * M :=
  (central_return_bounds hw hM hd2 hd3 hd4 hp1 hp2 hp3 hp4).2.trans
    (mul_le_mul_of_nonneg_left hM' (sq_nonneg _))

/-- `‖g w - g 0‖ ≥ ‖w‖² · 33/2` on the critical disk `‖w‖ ≤ 21/200`. -/
theorem fine_lower_r {a w : ℂ} (hM : FineModuli a) (hw : ‖w‖ ≤ 21 / 200) :
    ‖w‖ ^ 2 * (33 / 2) ≤ ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ :=
  fine_lower (d2 := 1329 / 50000) (d3 := 3493 / 100000) (d4 := 10733 / 100000) hM hw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `‖g w - g 0‖ ≤ ‖w‖² · 23` on the critical disk `‖w‖ ≤ 21/200`. -/
theorem fine_upper_r {a w : ℂ} (hM : FineModuli a) (hw : ‖w‖ ≤ 21 / 200) :
    ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ ≤ ‖w‖ ^ 2 * 23 :=
  fine_upper (d2 := 1329 / 50000) (d3 := 3493 / 100000) (d4 := 10733 / 100000) hM hw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `‖g w - g 0‖ ≥ ‖w‖² · 17/4` on `‖w‖ ≤ 8/25`. -/
theorem fine_lower_c {a w : ℂ} (hM : FineModuli a) (hw : ‖w‖ ≤ 8 / 25) :
    ‖w‖ ^ 2 * (17 / 4) ≤ ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ :=
  fine_lower (d2 := 25619 / 100000) (d3 := 19773 / 50000) (d4 := 33941 / 25000) hM hw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- On the annulus `13/100 ≤ ‖w‖ ≤ 31/100` the fifth return stays outside the critical disk. -/
theorem fine_annulus {a w : ℂ} (hM : FineModuli a) (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20)
    (hw1 : 13 / 100 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 31 / 100) :
    21 / 200 < ‖(Tantibar a)^[5] w‖ := by
  have hsub := norm_sub_le ((Tantibar a)^[5] w) ((Tantibar a)^[5] 0)
  have key : ∀ s m : ℝ, 0 ≤ s → 0 ≤ m → s ≤ ‖w‖ → s ^ 2 * m - 1 / 20 > 21 / 200 →
      ‖w‖ ^ 2 * m ≤ ‖(Tantibar a)^[5] w - (Tantibar a)^[5] 0‖ →
      21 / 200 < ‖(Tantibar a)^[5] w‖ := by
    intro s m hs hm hsw hnum hlow
    have h1 : s ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hs hsw 2
    have h2 : s ^ 2 * m ≤ ‖w‖ ^ 2 * m := mul_le_mul_of_nonneg_right h1 hm
    linarith
  rcases le_or_gt ‖w‖ (16 / 100) with h1 | h1
  · exact key (13 / 100) (144 / 10) (by norm_num) (by norm_num) hw1 (by norm_num)
      (fine_lower (d2 := 194 / 3125) (d3 := 4189 / 50000) (d4 := 26151 / 100000)
        hM h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  rcases le_or_gt ‖w‖ (19 / 100) with h2 | h2
  · exact key (16 / 100) 13 (by norm_num) (by norm_num) h1.le (by norm_num)
      (fine_lower (d2 := 8793 / 100000) (d3 := 6047 / 50000) (d4 := 191 / 500)
        hM h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  rcases le_or_gt ‖w‖ (22 / 100) with h3 | h3
  · exact key (19 / 100) (113 / 10) (by norm_num) (by norm_num) h2.le (by norm_num)
      (fine_lower (d2 := 1481 / 12500) (d3 := 16657 / 100000) (d4 := 13343 / 25000)
        hM h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  rcases le_or_gt ‖w‖ (25 / 100) with h4 | h4
  · exact key (22 / 100) (94 / 10) (by norm_num) (by norm_num) h3.le (by norm_num)
      (fine_lower (d2 := 15387 / 100000) (d3 := 22177 / 100000) (d4 := 18071 / 25000)
        hM h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  rcases le_or_gt ‖w‖ (28 / 100) with h5 | h5
  · exact key (25 / 100) (729 / 100) (by norm_num) (by norm_num) h4.le (by norm_num)
      (fine_lower (d2 := 9713 / 50000) (d3 := 28783 / 100000) (d4 := 23929 / 25000)
        hM h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  · exact key (28 / 100) (504 / 100) (by norm_num) (by norm_num) h5.le (by norm_num)
      (fine_lower (d2 := 11991 / 50000) (d3 := 18313 / 50000) (d4 := 12467 / 10000)
        hM hw2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))

/-- **Barrier**: the critical circle `‖w‖ = 21/200` is mapped outside the critical disk. -/
theorem fine_barrier {a w : ℂ} (hM : FineModuli a) (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20)
    (hw : ‖w‖ = 21 / 200) : 21 / 200 < ‖(Tantibar a)^[5] w‖ := by
  have hl := fine_lower_r hM hw.le
  have hsub := norm_sub_le ((Tantibar a)^[5] w) ((Tantibar a)^[5] 0)
  rw [hw, show ((21 : ℝ) / 200) ^ 2 * (33 / 2) = 14553 / 80000 by norm_num] at hl
  linarith

/-- On the critical circle the image of the fifth return lies in the annulus. -/
theorem fine_circle_image {a w : ℂ} (hM : FineModuli a) (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20)
    (hw : ‖w‖ = 21 / 200) :
    13 / 100 ≤ ‖(Tantibar a)^[5] w‖ ∧ ‖(Tantibar a)^[5] w‖ ≤ 31 / 100 := by
  have hl := fine_lower_r hM hw.le
  have hu := fine_upper_r hM hw.le
  have h1 := norm_sub_le ((Tantibar a)^[5] w) ((Tantibar a)^[5] 0)
  have h2 := norm_le_norm_add_norm_sub' ((Tantibar a)^[5] w) ((Tantibar a)^[5] 0)
  rw [hw, show ((21 : ℝ) / 200) ^ 2 * (33 / 2) = 14553 / 80000 by norm_num] at hl
  rw [hw, show ((21 : ℝ) / 200) ^ 2 * 23 = 10143 / 40000 by norm_num] at hu
  constructor <;> linarith [norm_nonneg ((Tantibar a)^[5] 0)]

/-- On the critical circle the tenth return is far from the origin. -/
theorem fine_ten_circle {a p : ℂ} (hM : FineModuli a) (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20)
    (hp : ‖p‖ = 21 / 200) : 21 / 200 < ‖(Tantibar a)^[10] p‖ := by
  obtain ⟨h1, h2⟩ := fine_circle_image hM hg hp
  rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
  exact fine_annulus hM hg h1 h2

/-! ### Zero counts -/

/-- `P - u₀` has exactly two zeros in the critical disk when `u₀` is close to `P 0`. -/
theorem count_holomorphicFive_sub {a u₀ : ℂ} (hM : FineModuli a)
    (hu : ‖u₀ - (holomorphicFive a).eval 0‖ < (21 / 200) ^ 2 * (33 / 2)) :
    (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200),
      analyticOrderNatAt (fun w => (holomorphicFive a).eval w - u₀) z) = 2 := by
  set P := holomorphicFive a with hP
  set Q := P.divX.divX with hQ
  have hr : (0 : ℝ) < 21 / 200 := by norm_num
  have hlow : ∀ w : ℂ, ‖w‖ ≤ 21 / 200 → ‖w‖ ^ 2 * (33 / 2) ≤ ‖P.eval w - P.eval 0‖ := by
    intro w hw
    rw [hP, norm_holomorphicFive_sub]
    exact fine_lower_r hM hw
  have hQlow := quotient_norm_lower (holomorphicFive_coeff_one a) hr hlow
  have hfeq : (fun w => P.eval w - P.eval 0) = fun w => (w - 0) ^ 2 * Q.eval w := by
    funext w
    rw [eval_eq_eval_zero_add_sq_mul P (holomorphicFive_coeff_one a) w, sub_zero]
    ring
  have hcount0 : (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200),
      analyticOrderNatAt (fun w => P.eval w - P.eval 0) z) = 2 := by
    rw [hfeq]
    refine ballCount_sq_mul hr (analyticOnNhd_poly Q _) fun z hz => ?_
    have := hQlow z (by simpa using hz)
    intro h0
    rw [h0, norm_zero] at this
    norm_num at this
  have hf : AnalyticOnNhd ℂ (fun w => P.eval w - P.eval 0) (closedBall 0 (21 / 200)) :=
    fun z _ => ((Polynomial.differentiable P).sub_const _).analyticAt z
  have hg' : AnalyticOnNhd ℂ (fun w => P.eval w - u₀) (closedBall 0 (21 / 200)) :=
    fun z _ => ((Polynomial.differentiable P).sub_const _).analyticAt z
  have hR := Submission.Seed.TauCeti.rouche hr hf hg' fun z hz => by
    have hz' : ‖z‖ = 21 / 200 := by simpa using hz
    have h1 := hlow z hz'.le
    rw [hz'] at h1
    show ‖(P.eval z - P.eval 0) - (P.eval z - u₀)‖ < ‖P.eval z - P.eval 0‖
    calc ‖(P.eval z - P.eval 0) - (P.eval z - u₀)‖ = ‖u₀ - P.eval 0‖ := by ring_nf
      _ < (21 / 200) ^ 2 * (33 / 2) := hu
      _ ≤ ‖P.eval z - P.eval 0‖ := h1
  exact hR.symm.trans hcount0

/-- `P*` has exactly two zeros in `ball 0 (8/25)`. -/
theorem count_fiveStar {a : ℂ} (hM : FineModuli a) (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20) :
    (∑ᶠ z ∈ ball (0 : ℂ) (8 / 25), analyticOrderNatAt (fun u => (fiveStar a).eval u) z) = 2 := by
  set Ps := fiveStar a with hPs
  set Q := Ps.divX.divX with hQ
  have hr : (0 : ℝ) < 8 / 25 := by norm_num
  have hlow : ∀ u : ℂ, ‖u‖ ≤ 8 / 25 → ‖u‖ ^ 2 * (17 / 4) ≤ ‖Ps.eval u - Ps.eval 0‖ := by
    intro u hu
    rw [hPs, norm_fiveStar_sub]
    have := fine_lower_c hM (w := conj u) (by rwa [Complex.norm_conj])
    rwa [Complex.norm_conj] at this
  have hQlow := quotient_norm_lower (fiveStar_coeff_one a) hr hlow
  have hfeq : (fun u => Ps.eval u - Ps.eval 0) = fun u => (u - 0) ^ 2 * Q.eval u := by
    funext u
    rw [eval_eq_eval_zero_add_sq_mul Ps (fiveStar_coeff_one a) u, sub_zero]
    ring
  have hcount0 : (∑ᶠ z ∈ ball (0 : ℂ) (8 / 25),
      analyticOrderNatAt (fun u => Ps.eval u - Ps.eval 0) z) = 2 := by
    rw [hfeq]
    refine ballCount_sq_mul hr (analyticOnNhd_poly Q _) fun z hz => ?_
    have := hQlow z (by simpa using hz)
    intro h0
    rw [h0, norm_zero] at this
    norm_num at this
  have hPs0 : ‖Ps.eval 0‖ ≤ 1 / 20 := by
    rw [hPs, fiveStar_eval, map_zero]
    exact hg
  have hf : AnalyticOnNhd ℂ (fun u => Ps.eval u - Ps.eval 0) (closedBall 0 (8 / 25)) :=
    fun z _ => ((Polynomial.differentiable Ps).sub_const _).analyticAt z
  have hR := Submission.Seed.TauCeti.rouche hr hf (analyticOnNhd_poly Ps _) fun z hz => by
    have hz' : ‖z‖ = 8 / 25 := by simpa using hz
    have h1 := hlow z hz'.le
    rw [hz'] at h1
    show ‖(Ps.eval z - Ps.eval 0) - Ps.eval z‖ < ‖Ps.eval z - Ps.eval 0‖
    calc ‖(Ps.eval z - Ps.eval 0) - Ps.eval z‖ = ‖Ps.eval 0‖ := by
          rw [show Ps.eval z - Ps.eval 0 - Ps.eval z = -Ps.eval 0 by ring, norm_neg]
      _ ≤ 1 / 20 := hPs0
      _ < (8 / 25) ^ 2 * (17 / 4) := by norm_num
      _ ≤ ‖Ps.eval z - Ps.eval 0‖ := h1
  exact hR.symm.trans hcount0

end Submission.Obl.localized_attachment_simple_root
