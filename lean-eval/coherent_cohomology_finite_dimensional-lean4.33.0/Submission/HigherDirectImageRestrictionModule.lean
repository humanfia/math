import Submission.HigherDirectImageRestrictionScalar
import Submission.HigherDirectImageRestrictionNaturality

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.HigherDirectImage

variable {X Y : Scheme.{0}}

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
noncomputable def cohomologyPresheafRestrictExplicitIso
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens) :
    (presheafRestrictFunctor U).obj (cohomologyPresheaf f M n) ≅
      cohomologyPresheaf (f ∣_ U)
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n :=
  PresheafOfModules.isoMk
    (fun V => cohomologyPresheafRestrictComponentIso f M n U V.unop)
    (by
      intro V W h
      let A := V.unop
      let B := W.unop
      let hBA : B ≤ A := leOfHom h.unop
      let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
      ext x
      change cohomologyPresheafRestrictAddEquiv f M n U B
          (((M.sheaf.cohomologyPresheaf n).map
            (homOfLE (f.preimage_mono (U.ι.image_mono hBA))).op).hom x) =
        ((MU.sheaf.cohomologyPresheaf n).map
          (homOfLE ((f ∣_ U).preimage_mono hBA)).op).hom
            (cohomologyPresheafRestrictAddEquiv f M n U A x)
      trace_state)

end Submission.HigherDirectImage
