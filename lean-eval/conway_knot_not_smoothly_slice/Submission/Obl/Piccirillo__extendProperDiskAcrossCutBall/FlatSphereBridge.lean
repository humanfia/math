import Submission.Obl.Piccirillo__collarTriangulatedRegion.Bend
import ChallengeDeps

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

open Set Filter Topology Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Coordinates)

noncomputable section

/-- Convert an ambient plane germ written in real product coordinates to a
whole open complex-plane chart, preserving the equation of the marked surface. -/
theorem chart_of_flat_germ {Z : Set R3} {x : R3} (e : R3 ≃ₜ Coordinates)
    (at_zero : e x = 0) (germ : ∀ᶠ y in 𝓝 0, e.symm y ∈ Z ↔ y.2 = 0) :
    ∃ c : C(ℂ × ℝ,R3), IsOpenEmbedding c ∧ c (0,0) = x ∧ ∀ q, c q ∈ Z ↔ q.2=0 := by
  let A := Complex.equivRealProdCLM.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  have zeroA : A (0,0) = 0 := rfl
  have zeroProd : A (0:ℂ × ℝ) = 0 := rfl
  have lim : Tendsto A (𝓝 (0,0)) (𝓝 0) := zeroA ▸ A.continuous.continuousAt.tendsto
  have good : ∀ᶠ p in 𝓝 ((0,0):ℂ × ℝ), e.symm (A p) ∈ Z ↔ p.2 = 0 := lim germ
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp good
  let s : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := Homeomorph.smulOfNeZero r hr.ne'
  let v (p : ℂ × ℝ) := s (Homeomorph.unitBall p).val
  have vo : IsOpenEmbedding v := s.isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp
    Homeomorph.unitBall.isOpenEmbedding)
  let g := A.trans e.symm
  refine ⟨⟨g ∘ v,g.continuous.comp vo.continuous⟩,g.isOpenEmbedding.comp vo,?_,?_⟩
  · change e.symm (A (r • (Homeomorph.unitBall (0:ℂ × ℝ)).val)) = x
    simpa only [Homeomorph.unitBall_apply_coe,OpenPartialHomeomorph.univUnitBall_apply,smul_zero,zeroProd] using e.symm_apply_eq.mpr at_zero.symm
  · intro q
    have hv : v q ∈ ball (0:ℂ × ℝ) r := by
      rw [mem_ball_zero_iff]
      change ‖r • (Homeomorph.unitBall q : ℂ × ℝ)‖ < r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      nlinarith [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (Homeomorph.unitBall q).property) hr]
    have eq : (v q).2 = (r * (Real.sqrt (1+‖q‖^2))⁻¹) * q.2 := by
      change (r • (Homeomorph.unitBall q : ℂ × ℝ)).2 = _
      rw [Homeomorph.unitBall_apply_coe,OpenPartialHomeomorph.univUnitBall_apply]
      change r*((Real.sqrt (1+‖q‖^2))⁻¹*q.2) = _
      ring
    change e.symm (A (v q)) ∈ Z ↔ q.2=0
    exact (near hv).trans (by rw [eq,mul_eq_zero,or_iff_right (show r * (Real.sqrt (1+‖q‖^2))⁻¹ ≠ 0 by positivity)])

/-- Pass from a bounded regular open filling to the closed-region formulation. -/
theorem frontier_of_filled_closure {E : Type*} [TopologicalSpace E] {U Z : Set E}
    (op : IsOpen U) (reg : interior (closure U) = U) (fr : frontier U = Z) :
    frontier (closure U) = Z := by
  rw [frontier,closure_closure,reg,←op.frontier_eq,fr]

end
end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
