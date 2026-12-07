import Submission.Obl.Mazur__x13_chart_pair_class_transport.Colength
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Module Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
open Mazur__x13_chart_pair_class_transport
attribute [local instance] Mazur__x13_chart_pair_class_transport.affine_isDomain
/-- A nonzero element attaining the colength bound generates the ideal. -/
theorem span_eq_of_norm_degree_le {I : Ideal AffineRing} {z : AffineRing}
    (hz : z ≠ 0) (hm : z ∈ I) (hd : z.norm.natDegree ≤ colength I) : Ideal.span {z} = I := by
  let J := Ideal.span {z}
  have hJ : J ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hz
  have hJI : J ≤ I := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))
  let f := (Ideal.Quotient.factorₐ ℚ hJI).toLinearMap
  have hsur : Function.Surjective f := Ideal.Quotient.factor_surjective hJI
  have := finite_quotient J hJ
  have := Module.Finite.of_surjective f hsur
  have hdim : finrank ℚ (AffineRing ⧸ J) = finrank ℚ (AffineRing ⧸ I) :=
    le_antisymm ((principal_colength hz).le.trans hd) (LinearMap.finrank_le_finrank_of_surjective hsur)
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur
  apply le_antisymm hJI
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr ha).trans (map_zero f).symm
end Submission.Obl.Mazur__x13_affine_two_separation
