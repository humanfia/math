import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SignedReferenceFloors
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.GraphSecant

/-!
# Whole original reference branches in a common graph window

The packet value bounds and both endpoint derivative floors come from the actual frozen path.
The relative secant tilt is an explicit remaining geometric hypothesis. Its bound must use the
same scale as a later slab estimate; neither a touching point nor saturation supplies it.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

noncomputable section

section

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
/-- A common graph anchor plus a genuine secant tilt bound encloses EVERY original counted
reference point on the same hidden branch, retaining the original hidden unit `B`. -/
theorem original_branch_graph_window (b : Fin p.C) (hB : 0 < B (p.world b))
    (φ : (Fin 3 → ℝ) → ℝ) (sign : Bool) (z₀ : Incidence)
    (hz₀ : z₀ ∈ p.counted b ∩ originalSignBranch (p.test b) sign)
    {η T : ℝ}
    (hanchor : |B (p.world b) * point z₀.1 z₀.2 3 -
      B (p.world b) * φ (fun i : Fin 3 => point z₀.1 z₀.2 i.castSucc)| ≤ η)
    (htilt : ∀ z ∈ p.counted b ∩ originalSignBranch (p.test b) sign,
      |graphSecantTilt (p.test b) φ (point z₀.1 z₀.2) (point z.1 z.2)| ≤
        T * delta Nk (p.r (p.lev b))) :
    ∀ z ∈ p.counted b ∩ originalSignBranch (p.test b) sign,
      |B (p.world b) * point z.1 z.2 3 -
        B (p.world b) * φ (fun i : Fin 3 => point z.1 z.2 i.castSucc)| ≤
          η + p.κ * (2 * p.κ + T) * delta Nk (p.r (p.lev b)) := by
  intro z hz
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hR : (p.test b).totalDegree ≤ 2 := (hp.chart b).2.2.2.2.1
  have hs₀ := hp.counted_support b z₀ hz₀.1
  have hs := hp.counted_support b z hz.1
  have hv₀ := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z₀.1 hs₀.2.1).2.2 z₀.2 hs₀.2.2.1
  have hv := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hf₀ := tangent_hidden_floor (p.test b) hR (point z₀.1 z₀.2) hκ hs₀.2.2.2
  have hf := tangent_hidden_floor (p.test b) hR (point z.1 z.2) hκ hs.2.2.2
  have hd₀ := two_tangentCoefficient (p.test b) hR (point z₀.1 z₀.2) (3 : Fin 4)
  have hd := two_tangentCoefficient (p.test b) hR (point z.1 z.2) (3 : Fin 4)
  have hbits : decide (0 ≤ eval (point z₀.1 z₀.2) (pderiv (3 : Fin 4) (p.test b))) =
      decide (0 ≤ eval (point z.1 z.2) (pderiv (3 : Fin 4) (p.test b))) :=
    hz₀.2.trans hz.2.symm
  have hsign : (B (p.world b) / (2 * p.κ) ≤ tangentCoefficient (p.test b) (point z₀.1 z₀.2) 3 ∧
        B (p.world b) / (2 * p.κ) ≤ tangentCoefficient (p.test b) (point z.1 z.2) 3) ∨
      (tangentCoefficient (p.test b) (point z₀.1 z₀.2) 3 ≤ -(B (p.world b) / (2 * p.κ)) ∧
        tangentCoefficient (p.test b) (point z.1 z.2) 3 ≤ -(B (p.world b) / (2 * p.κ))) := by
    by_cases hpos₀ : 0 ≤ eval (point z₀.1 z₀.2) (pderiv (3 : Fin 4) (p.test b))
    · have hpos : 0 ≤ eval (point z.1 z.2) (pderiv (3 : Fin 4) (p.test b)) := by
        by_contra hn
        simp only [hpos₀, hn, decide_true, decide_false] at hbits
        cases hbits
      have hg₀ : 0 ≤ tangentCoefficient (p.test b) (point z₀.1 z₀.2) 3 := by linarith
      have hg : 0 ≤ tangentCoefficient (p.test b) (point z.1 z.2) 3 := by linarith
      rw [abs_of_nonneg hg₀] at hf₀
      rw [abs_of_nonneg hg] at hf
      exact Or.inl ⟨hf₀, hf⟩
    · have hneg : ¬0 ≤ eval (point z.1 z.2) (pderiv (3 : Fin 4) (p.test b)) := by
        intro hp
        simp only [hpos₀, hp, decide_true, decide_false] at hbits
        cases hbits
      have hg₀ : tangentCoefficient (p.test b) (point z₀.1 z₀.2) 3 ≤ 0 := by linarith
      have hg : tangentCoefficient (p.test b) (point z.1 z.2) 3 ≤ 0 := by linarith
      rw [abs_of_nonpos hg₀] at hf₀
      rw [abs_of_nonpos hg] at hf
      exact Or.inr ⟨by linarith, by linarith⟩
  have hxval : |eval (point z₀.1 z₀.2) (p.test b)| ≤ p.κ * delta Nk (p.r (p.lev b)) := hv₀.2.1
  have hyval : |eval (point z.1 z.2) (p.test b)| ≤ p.κ * delta Nk (p.r (p.lev b)) := hv.2.1
  have hval : |eval (point z.1 z.2) (p.test b) - eval (point z₀.1 z₀.2) (p.test b)| ≤
      2 * p.κ * delta Nk (p.r (p.lev b)) :=
    (abs_sub _ _).trans (by linarith [hxval, hyval])
  have hanchor' : |graphResidual φ (point z₀.1 z₀.2)| ≤ η / B (p.world b) := by
    apply (le_div_iff₀ hB).mpr
    have ha := hanchor
    rw [← mul_sub, abs_mul, abs_of_pos hB] at ha
    change B (p.world b) * |graphResidual φ (point z₀.1 z₀.2)| ≤ η at ha
    simpa only [mul_comm] using ha
  have hwindow := same_branch_graph_window (p.test b) hR φ (point z₀.1 z₀.2)
    (point z.1 z.2) (div_pos hB (by positivity : 0 < 2 * p.κ)) hsign hval (htilt z hz) hanchor'
  calc
    _ = B (p.world b) * |graphResidual φ (point z.1 z.2)| := by
      rw [graphResidual, ← mul_sub, abs_mul, abs_of_pos hB]
    _ ≤ B (p.world b) * (η / B (p.world b) +
        (2 * p.κ * delta Nk (p.r (p.lev b)) + T * delta Nk (p.r (p.lev b))) /
          (2 * (B (p.world b) / (2 * p.κ)))) :=
      mul_le_mul_of_nonneg_left hwindow hB.le
    _ = _ := by field_simp [hB.ne', hκ.ne'] <;> ring

end

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
