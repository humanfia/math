import Submission.SieveMoebiusLogarithmic

namespace Submission.SieveMoebiusAnalyticDomain

open Complex Set
open Submission.SieveMoebiusContinuation
open Submission.SieveMoebiusNewman

noncomputable def newmanAnalyticDomain
    (modulus : ℕ) [NeZero modulus] : Set ℂ :=
  {z : ℂ |
    DirichletCharacter.LFunctionTrivChar₁ modulus (1 + z) ≠ 0}

lemma newmanCoprimeMoebius_eq_inv_LFunctionTrivChar₁
    (modulus : ℕ) [NeZero modulus] (z : ℂ) :
    newmanCoprimeMoebius modulus z =
      (DirichletCharacter.LFunctionTrivChar₁ modulus (1 + z))⁻¹ := rfl

theorem isOpen_newmanAnalyticDomain
    (modulus : ℕ) [NeZero modulus] :
    IsOpen (newmanAnalyticDomain modulus) := by
  change IsOpen ((fun z : ℂ =>
    DirichletCharacter.LFunctionTrivChar₁ modulus (1 + z)) ⁻¹' ({0} : Set ℂ)ᶜ)
  apply isOpen_compl_singleton.preimage
  exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ modulus).continuous.comp
    (continuous_const.add continuous_id)

theorem closedRightHalfPlane_subset_newmanAnalyticDomain
    (modulus : ℕ) [NeZero modulus] :
    {z : ℂ | 0 ≤ z.re} ⊆ newmanAnalyticDomain modulus := by
  intro z hz
  exact LFunctionTrivChar₁_ne_zero_of_one_le_re modulus (by simpa using hz)

theorem differentiableOn_newmanAnalyticDomain
    (modulus : ℕ) [NeZero modulus] :
    DifferentiableOn ℂ (newmanCoprimeMoebius modulus)
      (newmanAnalyticDomain modulus) := by
  intro z hz
  change DifferentiableWithinAt ℂ
    (fun z : ℂ =>
      (DirichletCharacter.LFunctionTrivChar₁ modulus (1 + z))⁻¹)
    (newmanAnalyticDomain modulus) z
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.inv
  · exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ modulus (1 + z)).comp z
      (differentiableAt_const (c := (1 : ℂ)) |>.add differentiableAt_id)
  · exact hz

theorem differentiableAt_newmanCoprimeMoebius_of_nonnegative_re
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (newmanCoprimeMoebius modulus) z := by
  change DifferentiableAt ℂ
    (fun z : ℂ =>
      (DirichletCharacter.LFunctionTrivChar₁ modulus (1 + z))⁻¹) z
  apply DifferentiableAt.inv
  · exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ modulus (1 + z)).comp z
      (differentiableAt_const (c := (1 : ℂ)) |>.add differentiableAt_id)
  · exact LFunctionTrivChar₁_ne_zero_of_one_le_re modulus (by simpa using hz)

theorem exists_boundary_ball_differentiableOn
    (modulus : ℕ) [NeZero modulus] (height : ℝ) :
    ∃ radius : ℝ, 0 < radius ∧
      DifferentiableOn ℂ (newmanCoprimeMoebius modulus)
        (Metric.ball ((height : ℂ) * I) radius) := by
  have hCenter : (height : ℂ) * I ∈ newmanAnalyticDomain modulus := by
    apply closedRightHalfPlane_subset_newmanAnalyticDomain modulus
    simp
  obtain ⟨radius, hRadius, hBall⟩ :=
    Metric.isOpen_iff.mp (isOpen_newmanAnalyticDomain modulus)
      ((height : ℂ) * I) hCenter
  exact ⟨radius, hRadius,
    (differentiableOn_newmanAnalyticDomain modulus).mono hBall⟩

lemma zero_mem_newmanAnalyticDomain
    (modulus : ℕ) [NeZero modulus] :
    0 ∈ newmanAnalyticDomain modulus := by
  apply closedRightHalfPlane_subset_newmanAnalyticDomain modulus
  simp

theorem exists_zero_ball_differentiableOn
    (modulus : ℕ) [NeZero modulus] :
    ∃ radius : ℝ, 0 < radius ∧
      DifferentiableOn ℂ (newmanCoprimeMoebius modulus)
        (Metric.ball 0 radius) := by
  simpa using exists_boundary_ball_differentiableOn modulus 0

end Submission.SieveMoebiusAnalyticDomain
