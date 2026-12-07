import Submission.Lib.ContactMonopole
import Submission.Obl.Weinstein__interiorSpinorGradients

/-! # First derivatives of the quadratic curvature sources -/

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily

open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole
open Complex Metric
open scoped Topology ContDiff ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In a Hermitian pairing the two connection terms cancel. -/
theorem fderiv_spin_pairing (A : V → V →L[ℝ] ℝ) {α β : V → ℂ} {p : V}
    (hα : DifferentiableAt ℝ α p) (hβ : DifferentiableAt ℝ β p) (v : V) :
    fderiv ℝ (fun x => conj (α x) * β x) p v =
      conj (cov A α p v) * β p + conj (α p) * cov A β p v := by
  have hd := ((conjCLE.hasFDerivAt.comp p hα.hasFDerivAt).mul hβ.hasFDerivAt).fderiv
  change (fderiv ℝ ((conjCLE ∘ α) * β) p) v = _
  rw [hd]
  simp only [cov, add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    map_add, map_mul, conj_I, conj_ofReal]
  ring

private theorem norm_spin_pairing_derivative_le (A : V → V →L[ℝ] ℝ) {α β : V → ℂ} {p : V}
    (hα : DifferentiableAt ℝ α p) (hβ : DifferentiableAt ℝ β p) (v : V) :
    ‖fderiv ℝ (fun x => conj (α x) * β x) p v‖ ≤
      ‖cov A α p v‖ * ‖β p‖ + ‖α p‖ * ‖cov A β p v‖ := by
  rw [fderiv_spin_pairing A hα hβ]
  simpa only [norm_mul, norm_conj] using
    norm_add_le (conj (cov A α p v) * β p) (conj (α p) * cov A β p v)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem self_pairing (α : V → ℂ) :
    (fun x => ‖α x‖ ^ 2) = reCLM ∘ (fun x => conj (α x) * α x) := by
  ext x
  simp only [Function.comp_apply, reCLM_apply, conj_mul', ← Complex.ofReal_pow, ofReal_re]

private theorem norm_sq_derivative_le (A : V → V →L[ℝ] ℝ) {α : V → ℂ} {p : V}
    (hα : DifferentiableAt ℝ α p) (v : V) :
    |fderiv ℝ (fun x => ‖α x‖ ^ 2) p v| ≤ 2 * ‖α p‖ * ‖cov A α p v‖ := by
  have hpair : DifferentiableAt ℝ (fun x => conj (α x) * α x) p :=
    (conjCLE.differentiableAt.comp p hα).mul hα
  rw [self_pairing, fderiv_comp p reCLM.differentiableAt hpair, reCLM.fderiv]
  refine (abs_re_le_norm _).trans ?_
  convert norm_spin_pairing_derivative_le A hα hα v using 1
  ring

private theorem norm_sq_differentiableAt {α : V → ℂ} {p : V} (hα : DifferentiableAt ℝ α p) :
    DifferentiableAt ℝ (fun x => ‖α x‖ ^ 2) p := by
  rw [self_pairing]
  exact reCLM.differentiableAt.comp p ((conjCLE.differentiableAt.comp p hα).mul hα)

/-- The horizontal and mixed quadratic sources in the curvature equation have
derivative scales r sqrt(r) and r respectively on the unit box. The estimates
use only gauge-invariant quantities. -/
theorem curvature_source_derivatives (τ : ℝ) (q : BoxFrame) (K : ℝ)
    (hτ : 0 < τ) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ (r : ℝ) (u : Field), 1 ≤ r → FieldEquations τ q K r u →
      ∀ p ∈ box,
        ‖fderiv ℝ (fun x => r * (‖u.α x‖ ^ 2 - ‖u.β x‖ ^ 2 - 1)) p‖ ≤ C * r * Real.sqrt r ∧
        ‖fderiv ℝ (fun x => (r : ℂ) * (conj (u.α x) * u.β x)) p‖ ≤ C * r := by
  obtain ⟨D, hD, hgrad⟩ := Submission.Weinstein.interiorSpinorGradients τ q K hτ hK
  let B := 1 + K
  let C := 4 * B * D
  refine ⟨C, by dsimp [C, B]; positivity, ?_⟩
  intro r u hr hu p hp
  have hr₀ : 0 < r := by linarith
  have hs := Real.one_le_sqrt.mpr hr
  have hs₀ := Real.sqrt_pos.mpr hr₀
  have hwide : p ∈ wideBox := by
    rw [wideBox, mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨(abs_lt.mpr hp.1).trans (by norm_num),
      (show ‖p.2‖ < 1 by simpa only [mem_ball, dist_zero_right] using hp.2).trans (by norm_num)⟩
  have hnh := (isOpen_ball : IsOpen wideBox).mem_nhds hwide
  have ha := ((hu.1 p hwide).contDiffAt hnh).differentiableAt (by simp)
  have hb := ((hu.2.1 p hwide).contDiffAt hnh).differentiableAt (by simp)
  have hval := hu.2.2.2 p hwide
  have hαB : ‖u.α p‖ ≤ B := hval.1.trans (add_le_add_right (div_le_self hK.le hr) _)
  have hβB : ‖u.β p‖ ≤ B :=
    hval.2.1.trans ((div_le_self hK.le hs).trans (by dsimp [B]; linarith))
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hG := hgrad r u hr hu p hp v
    let X := fderiv ℝ (fun x => ‖u.α x‖ ^ 2) p v
    let Y := fderiv ℝ (fun x => ‖u.β x‖ ^ 2) p v
    have hX : |X| ≤ 2 * B * (D * Real.sqrt r * ‖v‖) :=
      (norm_sq_derivative_le u.A ha v).trans (by gcongr; exact hG.1)
    have hY : |Y| ≤ 2 * B * (D * Real.sqrt r * ‖v‖) := by
      apply (norm_sq_derivative_le u.A hb v).trans
      gcongr
      exact hG.2.trans (by nlinarith [mul_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hs)) (norm_nonneg v)])
    have hda := (norm_sq_differentiableAt ha).hasFDerivAt
    have hdb := (norm_sq_differentiableAt hb).hasFDerivAt
    have hd := (((hda.sub hdb).sub_const (1 : ℝ)).const_mul r).fderiv
    simp only [Pi.sub_apply] at hd
    rw [hd]
    change |r * (X - Y)| ≤ _
    calc
      _ ≤ r * (|X| + |Y|) := by rw [abs_mul, abs_of_nonneg hr₀.le]; gcongr; exact abs_sub _ _
      _ ≤ r * (2 * B * (D * Real.sqrt r * ‖v‖) + 2 * B * (D * Real.sqrt r * ‖v‖)) := by gcongr
      _ = _ := by dsimp [C]; ring
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hG := hgrad r u hr hu p hp v
    have hpairs : DifferentiableAt ℝ (fun x => conj (u.α x) * u.β x) p :=
      (conjCLE.differentiableAt.comp p ha).mul hb
    rw [(hpairs.hasFDerivAt.const_mul (r : ℂ)).fderiv, smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀.le]
    calc
      _ ≤ r * (‖cov u.A u.α p v‖ * ‖u.β p‖ + ‖u.α p‖ * ‖cov u.A u.β p v‖) :=
        mul_le_mul_of_nonneg_left (norm_spin_pairing_derivative_le u.A ha hb v) hr₀.le
      _ ≤ r * (D * Real.sqrt r * ‖v‖ * (K / Real.sqrt r) + B * (D * ‖v‖)) := by
        gcongr <;> first | exact hG.1 | exact hG.2 | exact hval.2.1
      _ = r * (D * K * ‖v‖ + B * (D * ‖v‖)) := by field_simp
      _ ≤ _ := by
        dsimp [C, B]
        nlinarith [mul_nonneg (mul_nonneg hr₀.le hD.le) (norm_nonneg v),
          mul_nonneg (mul_nonneg (mul_nonneg hr₀.le hD.le) hK.le) (norm_nonneg v)]

end

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily
