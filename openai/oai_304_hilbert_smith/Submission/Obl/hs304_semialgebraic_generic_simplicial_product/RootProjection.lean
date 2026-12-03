import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootBounds
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter
open scoped Topology

noncomputable section

/-- The zero set of a polynomial family projects properly wherever its leading
coefficient is nonzero. The parameters may be pulled back continuously from
any Hausdorff compactly coherent space. -/
theorem polynomial_root_projection_isProperMap
    {𝕜 : Type*} [RCLike 𝕜] [ProperSpace 𝕜] {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactlyCoherentSpace X]
    (P : Polynomial (MvPolynomial ι 𝕜)) (A : X → (ι → 𝕜)) (hA : Continuous A)
    (hlead : ∀ x, MvPolynomial.eval (A x) P.leadingCoeff ≠ 0) :
    IsProperMap (fun r : {z : X × 𝕜 //
      Polynomial.eval₂ (MvPolynomial.eval (A z.1)) z.2 P = 0} => r.val.1) := by
  let F : X × 𝕜 → 𝕜 :=
    fun z => Polynomial.eval₂ (MvPolynomial.eval (A z.1)) z.2 P
  let R : Set (X × 𝕜) := {z | F z = 0}
  let B : X → ℝ := fun x =>
    (∑ k ∈ Finset.range P.natDegree, ‖MvPolynomial.eval (A x) (P.coeff k)‖) /
      ‖MvPolynomial.eval (A x) P.leadingCoeff‖ + 1
  have hc (p : MvPolynomial ι 𝕜) : Continuous (fun x => MvPolynomial.eval (A x) p) :=
    p.continuous_eval.comp hA
  have hB : Continuous B := by
    exact ((continuous_finsetSum _ fun k hk => (hc (P.coeff k)).norm).div
      (hc P.leadingCoeff).norm (fun x => norm_ne_zero_iff.mpr (hlead x))).add continuous_const
  have hF : Continuous F :=
    (contDiff_polynomial_family P 1).continuous.comp
      ((hA.comp continuous_fst).prodMk continuous_snd)
  change IsProperMap (fun r : R => r.val.1)
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_fst.comp continuous_subtype_val, ?_⟩
  intro C hC
  obtain ⟨M, hM⟩ := (hC.image hB).bddAbove
  have hT : IsCompact {z : X × 𝕜 | z.1 ∈ C ∧ F z = 0} := by
    apply (hC.prod (isCompact_closedBall (0 : 𝕜) M)).of_isClosed_subset
      ((hC.isClosed.preimage continuous_fst).inter (isClosed_eq hF continuous_const))
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hnorm : ‖z.2‖ ≤ M :=
      (polynomial_family_root_norm_lt P (A z.1) (hlead z.1) z.2 hz.2).le.trans
        (hM (mem_image_of_mem B hz.1))
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
  apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
  have heq : Subtype.val '' {r : R | r.val.1 ∈ C} =
      {z : X × 𝕜 | z.1 ∈ C ∧ F z = 0} := by
    ext z
    constructor
    · rintro ⟨⟨w, hw⟩, hwC, rfl⟩
      exact ⟨hwC, hw⟩
    · rintro ⟨hzC, hzF⟩
      exact ⟨⟨z, hzF⟩, hzC, rfl⟩
  change IsCompact (Subtype.val '' {r : R | r.val.1 ∈ C})
  rw [heq]
  exact hT

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
