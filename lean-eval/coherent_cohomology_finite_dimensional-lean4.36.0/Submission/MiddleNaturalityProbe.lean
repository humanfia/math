import Submission.HigherDirectImageRestrictionNaturality

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.HigherDirectImage

variable {X Y : Scheme.{0}}

example (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    {V W : (U : Scheme).Opens} (h : W ≤ V) :
    let P := f ⁻¹ᵁ U
    let ZV := (f ∣_ U) ⁻¹ᵁ V
    let ZW := (f ∣_ U) ⁻¹ᵁ W
    let DV := f ⁻¹ᵁ (U.ι ''ᵁ V)
    let DW := f ⁻¹ᵁ (U.ι ''ᵁ W)
    let MU := (Scheme.Modules.restrictFunctor P.ι).obj M
    let MV := (Scheme.Modules.restrictFunctor DV.ι).obj M
    let MW := (Scheme.Modules.restrictFunctor DW.ι).obj M
    let NV := (Scheme.Modules.restrictFunctor ZV.ι).obj MU
    let NW := (Scheme.Modules.restrictFunctor ZW.ι).obj MU
    True := by
  dsimp only
  let P := f ⁻¹ᵁ U
  let ZV := (f ∣_ U) ⁻¹ᵁ V
  let ZW := (f ∣_ U) ⁻¹ᵁ W
  let DV := f ⁻¹ᵁ (U.ι ''ᵁ V)
  let DW := f ⁻¹ᵁ (U.ι ''ᵁ W)
  let MU := (Scheme.Modules.restrictFunctor P.ι).obj M
  let MV := (Scheme.Modules.restrictFunctor DV.ι).obj M
  let MW := (Scheme.Modules.restrictFunctor DW.ι).obj M
  let NV := (Scheme.Modules.restrictFunctor ZV.ι).obj MU
  let NW := (Scheme.Modules.restrictFunctor ZW.ι).obj MU
  let kZ := (P : Scheme).homOfLE ((f ∣_ U).preimage_mono h)
  let eV := morphismRestrictPreimageIso f U V
  let eW := morphismRestrictPreimageIso f U W
  let gV : (Scheme.Modules.restrictFunctor eV.hom).obj MV ⟶ NV :=
    (restrictMorphismPreimageIso f M U V).hom
  let gW : (Scheme.Modules.restrictFunctor eW.hom).obj MW ⟶ NW :=
    (restrictMorphismPreimageIso f M U W).hom
  have hsquare :
      (Scheme.Modules.restrictFunctor kZ).map gV ≫
          (restrictMorphismPreimageTargetIso f M U h).hom =
        (restrictMorphismPreimageSourceIso f M U h).hom ≫ gW :=
    restrictMorphismPreimageIso_restrict f M U h
  trace_state
  trivial

end Submission.HigherDirectImage
