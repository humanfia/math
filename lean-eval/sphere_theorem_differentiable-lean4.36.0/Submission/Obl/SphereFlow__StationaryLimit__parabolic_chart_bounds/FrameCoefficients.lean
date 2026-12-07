import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameBootstrap

/-! Smooth coefficients in a local two-frame. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

noncomputable def frameDet (X Y : R2 → R2) (z : R2) : ℝ :=
  (X z) 0 * (Y z) 1 - (X z) 1 * (Y z) 0

theorem frameDet_ne_zero {X Y : R2 → R2} {z : R2}
    (hlin : LinearIndependent ℝ ![X z, Y z]) : frameDet X Y z ≠ 0 := by
  have hpair := linearIndependent_fin2.mp hlin
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hpair
  intro hd
  dsimp [frameDet] at hd
  by_cases hy0 : (Y z) 0 = 0
  · have hy1 : (Y z) 1 ≠ 0 := by
      intro hy1
      apply hpair.1
      ext i
      fin_cases i <;> simpa using (by assumption)
    have hx0 : (X z) 0 = 0 := by
      rw [hy0, mul_zero, sub_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hy1
    apply hpair.2 ((X z) 1 / (Y z) 1)
    ext i
    fin_cases i
    · simp [hy0, hx0]
    · simp [div_mul_cancel₀ _ hy1]
  · apply hpair.2 ((X z) 0 / (Y z) 0)
    ext i
    fin_cases i
    · simp [div_mul_cancel₀ _ hy0]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      apply (div_mul_eq_mul_div _ _ _).trans
      apply (div_eq_iff hy0).mpr
      exact sub_eq_zero.mp hd

/-- Every smooth vector field has smooth scalar coefficients in an
independent smooth two-frame. -/
theorem exists_smooth_frame_coefficients {Ω : Set R2} (X Y W : R2 → R2)
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) (hlin : ∀ z ∈ Ω, LinearIndependent ℝ ![X z, Y z]) :
    ∃ c d : R2 → ℝ, ContDiffOn ℝ ∞ c Ω ∧ ContDiffOn ℝ ∞ d Ω ∧
      ∀ z ∈ Ω, W z = c z • X z + d z • Y z := by
  let c : R2 → ℝ := fun z => ((W z) 0 * (Y z) 1 - (W z) 1 * (Y z) 0) / frameDet X Y z
  let d : R2 → ℝ := fun z => ((X z) 0 * (W z) 1 - (X z) 1 * (W z) 0) / frameDet X Y z
  have hs (A : R2 → R2) (hA : ContDiffOn ℝ ∞ A Ω) (i : Fin 2) :
      ContDiffOn ℝ ∞ (fun z => (A z) i) Ω :=
    ContDiffOn.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i) hA
  have hdet : ContDiffOn ℝ ∞ (frameDet X Y) Ω :=
    ((hs X hX 0).mul (hs Y hY 1)).sub ((hs X hX 1).mul (hs Y hY 0))
  have hne : ∀ z ∈ Ω, frameDet X Y z ≠ 0 := fun z hz => frameDet_ne_zero (hlin z hz)
  refine ⟨c, d, ?_, ?_, ?_⟩
  · exact (((hs W hW 0).mul (hs Y hY 1)).sub ((hs W hW 1).mul (hs Y hY 0))).div hdet hne
  · exact (((hs X hX 0).mul (hs W hW 1)).sub ((hs X hX 1).mul (hs W hW 0))).div hdet hne
  · intro z hz
    have hd := hne z hz
    ext i
    fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, d]
    all_goals field_simp [hd]; dsimp [frameDet]; ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
