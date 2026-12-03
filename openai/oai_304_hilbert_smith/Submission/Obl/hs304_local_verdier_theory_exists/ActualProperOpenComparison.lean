import Submission.Obl.hs304_local_verdier_theory_exists.ActualProperOpen

/-! The coefficient comparisons are exactly the original geometric comparisons. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite Topology
open Geometric
noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]

/-- The raw proper comparison is the ordinary compact-cutoff comparison,
conjugated by the canonical sheafification counit. -/
theorem rawCoefficientProper_compare_hom (q : X ⟶ Y) (hq : IsProperMap q)
    (F : FlasqueSheaf K X) :
    ((rawCoefficientProperBidualityFunctor (K := K) q hq).compare F).hom =
      (flasquePushforward q).map (rawFlasqueCompactDualIso.app (op F)).hom ≫
        (coefficientProperComparison q hq).hom.app (op F) ≫
        (rawFlasqueCompactDualIso.app (op ((flasquePushforward q).obj F))).inv := by
  simp [rawCoefficientProperBidualityFunctor, coefficientRawToCompact,
    coefficientCompactToRaw, BidualityFunctor.identityOfComparison,
    BidualityFunctor.identityOfComparisonSymm, BidualityFunctor.transport,
    BidualityFunctor.comp, BidualityFunctor.compare, BidualityFunctor.ofEvaluationPullback,
    coefficientProperBidualityFunctor, coefficientOpenBidualityFunctor,
    CategoryTheory.Functor.map_id,
    Submission.Lib.HS304CategoricalForms.Biduality.map]

/-- The open comparison uses the same canonical sheafification counit. -/
theorem rawCoefficientOpen_compare_hom (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    (F : FlasqueSheaf K Y) :
    ((rawCoefficientOpenBidualityFunctor (K := K) i hi).compare F).hom =
      (flasqueOpenRestriction i hi).map (rawFlasqueCompactDualIso.app (op F)).hom ≫
        (coefficientOpenComparison i hi).hom.app (op F) ≫
        (rawFlasqueCompactDualIso.app (op ((flasqueOpenRestriction i hi).obj F))).inv := by
  simp [rawCoefficientOpenBidualityFunctor, coefficientRawToCompact,
    coefficientCompactToRaw, BidualityFunctor.identityOfComparison,
    BidualityFunctor.identityOfComparisonSymm, BidualityFunctor.transport,
    BidualityFunctor.comp, BidualityFunctor.compare, BidualityFunctor.ofEvaluationPullback,
    coefficientProperBidualityFunctor, coefficientOpenBidualityFunctor,
    CategoryTheory.Functor.map_id,
    Submission.Lib.HS304CategoricalForms.Biduality.map]

/-- The lifted proper comparison realizes exactly the prescribed raw sheaf
comparison, not merely some duality-preserving isomorphism. -/
theorem rawCoefficientProperComparison_hom (q : X ⟶ Y) (hq : IsProperMap q)
    (F : FlasqueSheaf K X) :
    (flasqueSheaves K Y).ι.map
        ((rawCoefficientProperBidualityFunctor (K := K) q hq).compare F).hom =
      (rawCompactDualProperNatIso (K := K) q hq).inv.app (op F) := by
  rw [rawCoefficientProper_compare_hom, Functor.map_comp, Functor.map_comp,
    coefficientProperComparison_hom]
  rfl

/-- The lifted open comparison likewise realizes the actual raw sheaf comparison. -/
theorem rawCoefficientOpenComparison_hom (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    (F : FlasqueSheaf K Y) :
    (flasqueSheaves K X).ι.map
        ((rawCoefficientOpenBidualityFunctor (K := K) i hi).compare F).hom =
      (rawCompactDualOpenRestrictionNatIso (K := K) i hi).inv.app (op F) := by
  rw [rawCoefficientOpen_compare_hom, Functor.map_comp, Functor.map_comp,
    coefficientOpenComparison_hom]
  rfl

end
end Submission.Obl.hs304_local_verdier_theory_exists
