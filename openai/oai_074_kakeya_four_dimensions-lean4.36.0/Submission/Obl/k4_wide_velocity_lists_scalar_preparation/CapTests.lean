import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.FrameCaps
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.Numerics

set_option maxHeartbeats 1000000

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Data.ListFrame

variable {α : Type} [MeasurableSpace α] {cfg : Data α} {k : ℕ} {r v m ε vMin vMax : ℝ}
    (f : ListFrame cfg k r v m ε)

private theorem inverse_hidden_power (hN : 0 < cfg.N k) :
    ((cfg.N k ^ (-r)) ^ cfg.d)⁻¹ = cfg.N k ^ (cfg.d * r) := by
  rw [← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le]
  congr 1
  ring

/-- Every intermediate scalar hidden-depth cap comes from the uniform
original cap, with the exact density N^(d*r). -/
theorem pure_cell_cap
    (h : Valid cfg) (a : ParentGeometry cfg k r) (mesh : FrameMesh f)
    (caps : FineCaps cfg k (100 * m) (r + v) vMin vMax)
    (s : ℝ) (hs : 0 ≤ s) (hsv : s ≤ r + v) (β : Fin 2 → ℤ) (j : ℤ) :
    f.law {p | scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
      ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-s)⌋ = j} ≤
      ENNReal.ofReal (8400 * cfg.K k ^ 3 * cfg.N k ^ (cfg.d * r) *
        (cfg.N k ^ (-m)) ^ 2 * (cfg.N k ^ (-s)) ^ cfg.d) := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hN1 : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.loss_lower k]
  have hbg := mesh.background.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (show -(r + v) ≤ -s by linarith))
  have hh := f.original_scalar_cell_cap h a
    (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _)
    mesh.fine_le_one mesh.mesh_le_transverse (by positivity)
    mesh.cell mesh.transverse mesh.motion_cell mesh.motion_transverse
    mesh.velocity mesh.transverse_velocity hbg (fun _ => True) (by simp) 1
    (by
      intro q j
      simp only [and_true, mul_one]
      exact caps.pure s hs hsv q j)
    β j
  rw [inverse_hidden_power (cfg := cfg) (r := r) hN] at hh
  simpa only [and_true, mul_one] using hh

/-- The same residual cap retains one unchanged original velocity atom. -/
theorem original_velocity_bin_cap
    (h : Valid cfg) (a : ParentGeometry cfg k r) (mesh : FrameMesh f)
    (caps : FineCaps cfg k (100 * m) (r + v) vMin vMax)
    (s θ : ℝ) (hs : 0 ≤ s) (hsv : s ≤ r + v)
    (hθmin : vMin ≤ θ) (hθmax : θ ≤ vMax)
    (β : Fin 2 → ℤ) (j b : ℤ) :
    f.law {p | scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
      ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-s)⌋ = j ∧
      ⌊cfg.b k p.1 3 / cfg.N k ^ (-θ)⌋ = b} ≤
      ENNReal.ofReal (8400 * cfg.K k ^ 3 * cfg.N k ^ (cfg.d * r) *
        (cfg.N k ^ (-m)) ^ 2 * (cfg.N k ^ (-s)) ^ cfg.d) *
        cfg.π k {w | ⌊w / cfg.N k ^ (-θ)⌋ = b} := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hN1 : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.loss_lower k]
  have hb := (h.basic k).1
  have hcond : MeasurableSet {p : α × ℝ | ⌊cfg.b k p.1 3 / cfg.N k ^ (-θ)⌋ = b} :=
    (Int.measurable_floor.comp
      ((((measurable_pi_apply 3).comp hb).comp measurable_fst).div_const _))
        (measurableSet_singleton b)
  have hbg := mesh.background.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (show -(r + v) ≤ -s by linarith))
  have hh := f.original_scalar_cell_cap h a
    (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _)
    mesh.fine_le_one mesh.mesh_le_transverse (by positivity)
    mesh.cell mesh.transverse mesh.motion_cell mesh.motion_transverse
    mesh.velocity mesh.transverse_velocity hbg
    (fun p => ⌊cfg.b k p.1 3 / cfg.N k ^ (-θ)⌋ = b) hcond
    (cfg.π k {w | ⌊w / cfg.N k ^ (-θ)⌋ = b})
    (by
      intro q j
      exact caps.joint s θ hs hsv hθmin hθmax q j b)
    β j
  rw [inverse_hidden_power (cfg := cfg) (r := r) hN] at hh
  exact hh

/-- Translating the original velocity by the frame velocity meets at most
five original bins. The original palette cap then supplies angular decay. -/
theorem translated_velocity_bin_cap
    (h : Valid cfg) (a : ParentGeometry cfg k r) (mesh : FrameMesh f)
    (caps : FineCaps cfg k (100 * m) (r + v) vMin vMax)
    (s θ : ℝ) (hs : 0 ≤ s) (hsv : s ≤ r + v)
    (hθmin : vMin ≤ θ) (hθmax : θ ≤ vMax)
    (β : Fin 2 → ℤ) (j b : ℤ) :
    f.law {p | scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
      ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-s)⌋ = j ∧
      ⌊f.coeff p.1 1 / cfg.N k ^ (-θ)⌋ = b} ≤
      ENNReal.ofReal (42000 * cfg.K k ^ 4 * cfg.N k ^ (cfg.d * r) *
        (cfg.N k ^ (-m)) ^ 2 * (cfg.N k ^ (-s)) ^ cfg.d * cfg.N k ^ (-cfg.S * θ)) := by
  classical
  let χ := cfg.N k ^ (-θ)
  let center := f.zv + (b : ℝ) * χ
  let J : Finset ℤ := (Finset.Icc (-2 : ℤ) 2).image (fun c => ⌊center / χ⌋ + c)
  let target : Set (α × ℝ) := {p | scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
      ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-s)⌋ = j ∧ ⌊f.coeff p.1 1 / χ⌋ = b}
  let E := target ∩ {p | p.1 ∈ f.good}
  let cell (c : ℤ) : Set (α × ℝ) := {p |
    scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
      ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-s)⌋ = j ∧ ⌊cfg.b k p.1 3 / χ⌋ = c}
  let C := 8400 * cfg.K k ^ 4 * cfg.N k ^ (cfg.d * r) *
    (cfg.N k ^ (-m)) ^ 2 * (cfg.N k ^ (-s)) ^ cfg.d * cfg.N k ^ (-cfg.S * θ)
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.loss_lower k]
  have hχ : 0 < χ := Real.rpow_pos_of_pos hN _
  have hJ : J.card ≤ 5 := Finset.card_image_le.trans (by norm_num)
  have hsub : E ⊆ ⋃ c ∈ J, cell c := by
    intro p hp
    have hv := f.velocity_eq p.1 hp.2
    have hlo := (le_div_iff₀ hχ).mp (Int.floor_le (f.coeff p.1 1 / χ))
    have hhi := (div_lt_iff₀ hχ).mp (Int.lt_floor_add_one (f.coeff p.1 1 / χ))
    rw [hp.1.2.2] at hlo hhi
    have hfit : |cfg.b k p.1 3 - center| ≤ 1 * χ := by
      dsimp [center]
      rw [abs_le]
      constructor <;> linarith
    have hoff := Submission.Obl.k4_fixed_budget_quadratic_recovery.floor_offset_mem hχ hfit
    norm_num at hoff
    have hm : ⌊cfg.b k p.1 3 / χ⌋ ∈ J := by
      apply Finset.mem_image.mpr
      refine ⟨⌊cfg.b k p.1 3 / χ⌋ - ⌊center / χ⌋, ?_, by omega⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact mem_iUnion₂.mpr ⟨_, hm, hp.1.1, hp.1.2.1, rfl⟩
  have hcell (c : ℤ) : f.law (cell c) ≤ ENNReal.ofReal C := by
    have hc := f.original_velocity_bin_cap h a mesh caps s θ hs hsv hθmin hθmax β j c
    apply hc.trans
    calc
      _ ≤ ENNReal.ofReal (8400 * cfg.K k ^ 3 * cfg.N k ^ (cfg.d * r) *
            (cfg.N k ^ (-m)) ^ 2 * (cfg.N k ^ (-s)) ^ cfg.d) *
            ENNReal.ofReal (cfg.K k * cfg.N k ^ (-cfg.S * θ)) :=
        mul_le_mul' le_rfl (caps.palette θ hθmin hθmax c)
      _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [C]
        ring
  change f.law target ≤ _
  rw [← measure_inter_conull (t := {ω : α × ℝ | ω.1 ∈ f.good}) (ae_iff.mp f.good_ae)]
  change f.law E ≤ _
  calc
    _ ≤ f.law (⋃ c ∈ J, cell c) := measure_mono hsub
    _ ≤ ∑ c ∈ J, f.law (cell c) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ J, ENNReal.ofReal C := Finset.sum_le_sum (fun c _ => hcell c)
    _ = (J.card : ℝ≥0∞) * ENNReal.ofReal C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 : ℝ≥0∞) * ENNReal.ofReal C := mul_le_mul' (by exact_mod_cast hJ) le_rfl
    _ = _ := by
      rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      dsimp [C]
      ring

end Data.ListFrame

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
