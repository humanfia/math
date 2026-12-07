import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothApproximation

open Set Function LeanEval.KnotTheory
open scoped ContDiff NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Approximate a list of smooth coordinates taking values in any linear
quotient of ambient space without increasing the chosen error tolerance. -/
theorem approximate_regular_target {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : R3 →L[ℝ] V) (surj : Surjective L)
    {B : Set R3} (cb : IsCompact B) (nb : B.Nonempty) (conv : Convex ℝ B)
    {p : R3 → V} (sp : ContDiff ℝ ∞ p) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ q : R3 → V, Continuous q ∧ AffineFormulasOn q univ ∧
      (∀ x ∈ B, ‖q x-p x‖₊ ≤ δ) ∧ LipschitzOnWith δ (fun x => q x-p x) B := by
  classical
  obtain ⟨I,inv⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional surj
  let d := δ/(‖L‖₊+1)
  have pos : 0 < d := div_pos hδ (by positivity)
  have cost : ‖L‖₊*d ≤ δ := by
    have e : (‖L‖₊+1)*d = δ := mul_div_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (by simp : ‖L‖₊ ≤ ‖L‖₊+1) pos.le).trans_eq e
  obtain ⟨v,cv,⟨A,ha⟩,app,lip⟩ := approximate_smooth_with_small_error cb nb conv (I.contDiff.comp sp) pos
  let q := L ∘ v
  have eq (x : R3) : L (v x - I (p x)) = q x - p x := by rw [map_sub,inv]; rfl
  refine ⟨q,L.continuous.comp cv,⟨A.image (L.toLinearMap.toAffineMap.comp ·),fun x hx => ?_⟩,
    fun x hx => ?_,?_⟩
  · obtain ⟨T,ht,e⟩ := ha x hx
    exact ⟨_,Finset.mem_image_of_mem _ ht,congrArg L e⟩
  · rw [←eq]
    apply (L.le_opNNNorm _).trans
    exact (mul_le_mul_of_nonneg_left (show ‖v x-I (p x)‖₊ ≤ d from by
      change ‖v x-I (p x)‖ ≤ (d:ℝ)
      simpa only [dist_eq_norm,Function.comp_apply] using (app x hx).le) zero_le).trans cost
  · have h := (L.lipschitzWith.comp_lipschitzOnWith lip).weaken cost
    change LipschitzOnWith δ (fun x => L (v x-I (p x))) B at h
    simpa only [eq] using h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
