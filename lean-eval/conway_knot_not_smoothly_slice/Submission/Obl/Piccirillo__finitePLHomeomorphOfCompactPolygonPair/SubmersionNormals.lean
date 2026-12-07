import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SubmersionShift

open Set Function Filter Metric Topology
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- The adjoints of the derivatives form smooth transverse directions for
any finite list of regular defining functions. -/
theorem shift_of_surjective_derivative {p : E → V} (sp : ContDiff ℝ ∞ p)
    {K W : Set E} (ck : IsCompact K) (ow : IsOpen W) (kw : K ⊆ W)
    (regular : ∀ x ∈ K, Surjective (fderiv ℝ p x)) :
    ∃ P : V × E → E, ContDiff ℝ ∞ P ∧ (∀ x, P (0,x) = x) ∧
      (∃ C : Set E, IsCompact C ∧ C ⊆ W ∧ ∀ t x, x ∉ C → P (t,x) = x) ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:V),x), p (P z) = p z.2 + z.1 := by
  let A : (E →L[ℝ] V) →L[ℝ] (V →L[ℝ] E) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun f g => map_add _ f g
      map_smul' := fun c f => by simp
      cont := ContinuousLinearMap.adjoint.continuous }
  apply compact_submersion_shift sp (A.contDiff.comp (sp.fderiv_right (by simp))) ck ow kw
  intro x hx
  let L := fderiv ℝ p x
  apply L.self_comp_adjoint_injective_iff.mpr
  apply LinearMap.ker_eq_bot.mp
  change (ContinuousLinearMap.adjoint L).ker = ⊥
  rw [←L.orthogonal_range,show L.range = ⊤ from LinearMap.range_eq_top.mpr (regular x hx)]
  exact Submodule.top_orthogonal_eq_bot

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
