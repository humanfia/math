import Submission.Obl.k4_contact_affine_residual_candidate_transfer.MeshCalibration
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.SourceGridCaps
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.CoefficientNumerics

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open MeasureTheory Set Filter MvPolynomial
open Submission.Lib.K4ContactNormalization
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4CommonLocalChoice (cell)
open Submission.Obl.k4_critical_switching_state_preparation

/-- The final coefficient envelope is homogeneous in the ORIGINAL true and
native tests. It is uniform over all fixed-power-mass original sources,
all original true tests, and all unbounded affine predictors satisfying
the displayed trace conditions. -/
theorem original_correction_uniform_coefficients (hmesh : MeshCalibration)
    {α : Type} [MeasurableSpace α] (D : Data α) (p : Parameters D)
    (h1 : D.Basic) (h2 : D.Caps) {B : ℝ} (hB : 0 ≤ B) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ k in atTop, ∀ (τ : Measure (α × ℝ)), τ ≤ D.μ k →
      ENNReal.ofReal (D.N k ^ (-B)) ≤ τ univ →
      ∀ (F : MvPolynomial (Fin 4) ℝ) (L : Fin 4 → ℝ) (a : ℝ),
      F.totalDegree ≤ 2 → 0 < a → a ≤ 1 →
      (∀ᵐ x ∂τ, |eval (D.x k x.1 x.2) F| ≤ D.K k * a ∧
        |eval (D.x k x.1 x.2) (pderiv 3 F)| ≤ D.K k ∧
        |eval (D.x k x.1 x.2) (pderiv 3 (pderiv 3 F))| ≤ D.K k / a ∧
        |eval (D.x k x.1 x.2) (affineBase L) - (D.x k x.1 x.2) 3| ≤ a) →
      let Q := baseCalibratedTest F (affineSheetRestriction L F)
      Q.totalDegree ≤ 2 ∧
      (∀ e, |Q.coeff e| ≤ D.N k ^ R * (1 + coeffL1 F + coeffL1 (D.P k)) ^ R) ∧
      pderiv 3 Q = pderiv 3 F ∧ pderiv 3 (pderiv 3 Q) = pderiv 3 (pderiv 3 F) := by
  obtain ⟨C, hC, hcal⟩ := mesh_calibrated_affine_correction hmesh
  have hC₀ : 0 ≤ C := by linarith
  let r₀ : ℝ := 1 + (B + 6) * C + (B + 6) * 6
  have hr₀ : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hrmesh : 0 < r₀ + 1 := by positivity
  refine ⟨r₀ + 3, by linarith, ?_⟩
  filter_upwards [original_base_grid_caps D p h1 h2 hrmesh,
    p.subpower.2 1 (by norm_num), p.scale_limit.eventually (eventually_ge_atTop C)]
    with k hbase hKN hCN
  intro τ hτ hmass F L a hF ha ha₁ htrace
  have hN : 0 < D.N k := by linarith [p.scale k]
  have hN₁ : 1 ≤ D.N k := by linarith [p.scale k]
  have hK : 1 ≤ D.K k := p.subpower.1 k
  have hK₀ : 0 < D.K k := by linarith
  have hKN' : D.K k ≤ D.N k := by simpa only [Real.rpow_one] using hKN
  let β : ℝ := (2 * D.K k + 5) * D.K k
  let m : ℝ := D.N k ^ (-B)
  let δ : ℝ := D.N k ^ (-(r₀ + 1))
  let A : ℝ := C * (1 + D.K k) ^ C * (1 + β / m) ^ (6 : ℕ)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hm : 0 < m := Real.rpow_pos_of_pos hN _
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN _
  have hratio : β / m ≤ D.N k ^ (B + 5) :=
    native_base_ratio_power_bound (p.scale k) hK hKN'
  have hKNbig : D.K k ≤ D.N k ^ (B + 5) := by
    apply hKN'.trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith : (1 : ℝ) ≤ B + 5)
  have hA : A ≤ D.N k ^ r₀ := by
    have hh := mesh_multiplier_bound (B := B + 5) (p.scale k) hC hCN hK₀.le (by positivity) (by linarith)
      hKNbig hratio
    have he : 1 + ((B + 5) + 1) * C + ((B + 5) + 1) * 6 = r₀ := by dsimp [r₀]; ring
    simpa only [he] using hh
  have hsmall : A * δ ≤ 1 / 2 := calibration_absorption (p.scale k) hδ.le hA
    (by dsimp [δ]; apply Real.rpow_le_rpow_of_exponent_le hN₁; linarith)
  letI := basic_incidence_finite D h1 k
  letI := isFiniteMeasure_of_le (D.μ k) hτ
  have hZ : Measurable (fun x : α × ℝ => D.x k x.1 x.2 ∘ Fin.castSucc) := by
    have hb : Measurable (D.b k) := (h1 k).1
    unfold Data.x
    fun_prop
  have hgood : ∀ᵐ x ∂τ, (∀ j : Fin 3, |D.x k x.1 x.2 j.castSucc| ≤ D.K k) ∧
      |eval (D.x k x.1 x.2) F| ≤ D.K k * a ∧
      |eval (D.x k x.1 x.2) (pderiv 3 F)| ≤ D.K k ∧
      |eval (D.x k x.1 x.2) (pderiv 3 (pderiv 3 F))| ≤ D.K k / a ∧
      |eval (D.x k x.1 x.2) (affineBase L) - (D.x k x.1 x.2) 3| ≤ a := by
    filter_upwards [ae_mono hτ (basic_base_bound D p.subpower.1 h1 k), htrace] with x hx ht
    exact ⟨hx, ht⟩
  obtain ⟨hdeg, hcoeff, hd, hdd⟩ := hcal (α × ℝ) τ (fun x => D.x k x.1 x.2) hZ
    (D.K k) β m (D.K k) a δ hK hβ hm hK₀.le ha hδ hsmall hmass
    (fun q => (hτ _).trans (hbase q)) F L hF hgood
  have hE : A * (3 * D.K k * a) ≤ D.N k ^ (r₀ + 3) := by
    have hvalue : 3 * D.K k * a ≤ D.N k ^ (3 : ℕ) :=
      native_trace_value_power_bound (p.scale k) hK₀.le hKN' ha₁
    calc
      _ ≤ D.N k ^ r₀ * D.N k ^ (3 : ℕ) :=
        mul_le_mul hA hvalue (by positivity) (Real.rpow_nonneg hN.le _)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hN]; norm_num
  refine ⟨hdeg, fun e => ?_, hd, hdd⟩
  exact correction_bound_to_homogeneous hN₁ (coeffL1_nonneg F) (coeffL1_nonneg (D.P k))
    (by linarith : 0 ≤ r₀ + 3) le_rfl (by linarith : 1 ≤ r₀ + 3) hE (hcoeff e)

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
