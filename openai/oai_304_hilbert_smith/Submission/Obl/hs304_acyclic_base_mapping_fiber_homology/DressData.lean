import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.Reduction
import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.Rationalize
import Submission.Obl.hs304_mapping_path_dress_bicomplex

namespace Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

open CategoryTheory Limits AlgebraicTopology
open Submission.Obl.hs304_rational_homology_flat_comparison

noncomputable section

/-- Exact scalar extension transfers both frozen second-page descriptions of o099. -/
def rationalDressData (X B : TopCat.{0}) (x : X) (b : B) (f : ContinuousMap X B)
    (hfb : f x = b) (hX : SimplyConnectedSpace X) : RationalDressData X B b f :=
  Classical.choice (show Nonempty (RationalDressData X B b f) from by
    obtain ⟨D, column, rowVanishing, rowZero⟩ :=
      Submission.hs304_mapping_path_dress_bicomplex X B x b f hfb hX
    refine ⟨{ complex := ratBicomplex D, column := ?_, rowVanishing := ?_, rowZero := ?_ }⟩
    · intro p q
      exact secondPageRatIso D p q ≪≫ rationalize.mapIso (Classical.choice (column p q)) ≪≫
        singularRatIso X _ p ≪≫
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) p).mapIso
          (singularRatIsoQ (TopCat.of (Path b b)) q)).app X
    · intro p q hp
      have := rowVanishing p q hp
      exact ModuleCat.subsingleton_of_isZero
        ((rationalize_isZero (ModuleCat.isZero_of_subsingleton _)).of_iso
          (secondPageRatIso D.flip p q))
    · intro n
      exact secondPageRatIso D.flip 0 n ≪≫
        rationalize.mapIso (Classical.choice (rowZero n)) ≪≫ singularRatIsoQ _ n)

end

end Submission.Obl.hs304_acyclic_base_mapping_fiber_homology
