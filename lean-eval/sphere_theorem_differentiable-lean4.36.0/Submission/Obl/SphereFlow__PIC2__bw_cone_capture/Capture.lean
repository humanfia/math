import Submission.Obl.SphereFlow__PIC2__bw_cone_capture.Estimates

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_capture

open scoped BigOperators
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (Vec dot)
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (PIC)
open Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds (qf)

lemma capture (n : ℕ) (hn : 4 ≤ n) (μ B : ℝ) (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α β p : ℝ,
      0 ≤ α → α ≤ ε → 0 ≤ β → β ≤ ε → 0 ≤ p → p ≤ ε →
      ∀ R : Tensor n, PIC (R - μ • round n) →
        (∀ v : Vec n, μ * dot v v ≤ qf (ric R) v) → scal R ≤ B →
        ∃ S : Tensor n, PIC S ∧
          (∀ v : Vec n, p * scal S / (n : ℝ) * dot v v ≤ qf (ric S) v) ∧
          R = deformation α β S := by
  obtain ⟨ε, hε, heps⟩ := small_parameters n μ B hμ
  refine ⟨ε, hε, ?_⟩
  intro α β p hα hαε hβ hβε hp hpε R hpic hric hscal
  have hnpos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hnreal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith
  have hn2 : 0 ≤ (n : ℝ) - 2 := by linarith
  have hκ : 1 + 2 * ((n : ℝ) - 1) * α ≠ 0 := by positivity
  have hρ : 1 + ((n : ℝ) - 2) * β ≠ 0 := by positivity
  have hsmall := heps α β p
    (by simpa only [abs_of_nonneg hα] using hαε)
    (by simpa only [abs_of_nonneg hβ] using hβε)
    (by simpa only [abs_of_nonneg hp] using hpε)
  obtain ⟨hS, hSp⟩ := perturbation hnpos hμ hpic hric hscal hsmall
  refine ⟨deformation (invA n α) (invB n β) R, hS, hSp, ?_⟩
  have ha : invA n α + α + 2 * ((n : ℝ) - 1) * invA n α * α = 0 := by
    dsimp [invA]
    field_simp
    ring
  have hb : invB n β + β + ((n : ℝ) - 2) * invB n β * β = 0 := by
    dsimp [invB]
    field_simp
    ring
  rw [deformation_comp hn0, ha, hb, deformation_zero]

end Submission.Obl.SphereFlow__PIC2__bw_cone_capture
