import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_compactification_image_descent.Calculus

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_proper_germ_quotient_identity

open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compactification_image_descent

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- Restriction of compact-source objects, with its specified duality comparison. -/
abbrev germRestriction {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k) :=
  (T.inclusionDuality X).toDualityFunctor.comp
    (T.localTheory.restrict X N k hk).toDualityFunctor

/-- Proper/open base change identifies a push with the identity on the
specified invariant neighborhood, including its pairing comparison. -/
theorem proper_identity_germ {j : ℕ} (T : Geometry j) (X : TestSpace)
    (g : C(X.top, X.top)) (hg : IsProperMap g)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom k) (𝟙 N.top) (TopCat.ofHom g) (TopCat.ofHom k)) :
    Nonempty (DualityFunctor.CompatibleIso
      ((T.push X X g).comp (germRestriction T X N k hk))
      (germRestriction T X N k hk)) := by
  let I := (T.inclusionDuality X).toDualityFunctor
  let R := (T.localTheory.restrict X N k hk).toDualityFunctor
  let P := (T.localTheory.proper X X g hg).toDualityFunctor
  have hid : IsProperMap (ContinuousMap.id N.top) := isProperMap_id
  let Q := (T.localTheory.proper N N (ContinuousMap.id N.top) hid).toDualityFunctor
  have bc : Compat (P.comp R) (R.comp Q) :=
    T.localTheory.properOpenBaseChange X X N N g (ContinuousMap.id N.top)
      k k hg hid hk hk sq
  have qi : Compat Q (dualityId (T.localTheory.duality N)) :=
    Compat.of_identityComparison (T.localTheory.properIdentity N hid)
  exact Compat.trans (Compat.assoc_symm (T.push X X g) I R)
    (Compat.trans (Compat.whiskerRight (T.inclusionProper X X g hg) R)
      (Compat.trans (Compat.assoc I P R)
        (Compat.trans (Compat.whiskerLeft I bc)
          (Compat.trans (Compat.assoc_symm I R Q)
            (Compat.trans (Compat.whiskerLeft (I.comp R) qi)
              (Compat.compId (I.comp R)))))))

end
end Submission.Obl.hs304_proper_germ_quotient_identity
