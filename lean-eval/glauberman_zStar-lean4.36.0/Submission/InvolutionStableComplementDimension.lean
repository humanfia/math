import Submission.InvolutionStableComplementReduction

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

theorem twice_finrank_range_eq_of_ker_eq_range
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (T : Module.End k V) (h : LinearMap.ker T = LinearMap.range T) :
    2 * Module.finrank k (LinearMap.range T) = Module.finrank k V := by
  have hrank := T.finrank_range_add_finrank_ker
  rw [h] at hrank
  simpa only [two_mul] using hrank

theorem ordinaryCentralizerStableBlockComplementResidueRelativeTrace_twice_finrank
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    2 * Module.finrank BrauerField
        (LinearMap.range
          (ordinaryCentralizerStableBlockComplementResidueRelativeTrace
            χ t hQ)) =
      Module.finrank BrauerField
        (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
          (ordinaryCentralizerStableBlockComplement χ t hQ)) := by
  exact twice_finrank_range_eq_of_ker_eq_range
    (ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ)
    (ordinaryCentralizerStableBlockComplementResidue_relativeTrace_exact
      χ t ht2 hQ)

end

end Submission
