-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactSectionNeighborhood
import Submission.Lib.HS304SheafCharacters.CoproductProjectionFaithful
import Submission.Lib.HS304CoefficientSheaf.ExactDirectImage

/-!
# Proper direct image preserves module-sheaf coproducts

Near a compact fiber, a section of a sheaf coproduct has finite support.
Closedness shrinks this to the preimage of a base neighborhood. The finite
sum of coordinate sections gives a local lift through the comparison.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

attribute [local instance] Submission.Lib.HS304CoefficientSheaf.modulePushforward_additive

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X Y : TopCat.{0}} {ι : Type}

/-- The coproduct comparison for a closed map with compact fibers is
locally surjective on sections. -/
theorem closed_compact_sigmaComparison_locallySurjective
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X) :
    TopCat.Presheaf.IsLocallySurjective
      (sigmaComparison (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) F).hom := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) q
  let H : TopCat.Sheaf (ModuleCat.{0} K) X := ∐ F
  let PF : ι → TopCat.Sheaf (ModuleCat.{0} K) Y := fun i => P.obj (F i)
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t y hyU
  let UX : Opens X := (Opens.map q).obj U
  have hKU : q ⁻¹' {y} ⊆ UX := by
    intro x hx
    change q x ∈ U
    rw [hx]
    exact hyU
  obtain ⟨A, O, hOU, hKO, hfix⟩ :=
    section_finite_projector_near_compact F UX t _ (hK y) hKU
  obtain ⟨V, hV, hyV, hVO⟩ :=
    Submission.Lib.HS304CoefficientSheaf.closedMap_exists_open_preimage_subset
      q.hom hq y O O.isOpen hKO
  let V' : Opens Y := ⟨V ∩ (U : Set Y), hV.inter U.isOpen⟩
  have hVU : V' ≤ U := fun z hz => hz.2
  let VX : Opens X := (Opens.map q).obj V'
  have hXO : VX ≤ O := fun x hx => hVO hx.1
  have hXU : VX ≤ UX := hXO.trans hOU
  let s := H.obj.map (homOfLE hXU).op t
  have hsfix : (coproductSubsetProjector (K := K) F (A : Set ι)).hom.app (op VX) s = s := by
    change (coproductSubsetProjector (K := K) F (A : Set ι)).hom.app (op O)
      (H.obj.map (homOfLE hOU).op t) = H.obj.map (homOfLE hOU).op t at hfix
    have hres : H.obj.map (homOfLE hXO).op (H.obj.map (homOfLE hOU).op t) = s := by
      rw [← ConcreteCategory.comp_apply, ← H.obj.map_comp]
      rfl
    have hnat := congrArg (fun f => f (H.obj.map (homOfLE hOU).op t))
      ((coproductSubsetProjector (K := K) F (A : Set ι)).hom.naturality (homOfLE hXO).op)
    change (coproductSubsetProjector (K := K) F (A : Set ι)).hom.app (op VX)
        (H.obj.map (homOfLE hXO).op (H.obj.map (homOfLE hOU).op t)) =
      H.obj.map (homOfLE hXO).op
        ((coproductSubsetProjector (K := K) F (A : Set ι)).hom.app (op O)
          (H.obj.map (homOfLE hOU).op t)) at hnat
    simpa only [hfix, hres] using hnat
  let a : (∐ PF).obj.obj (op V') :=
    ∑ i ∈ A, (Sigma.ι PF i).hom.app (op V') ((coproductProjection F i).hom.app (op VX) s)
  refine ⟨V', hVU, ⟨a, ?_⟩, hyV, hyU⟩
  have hi (i : ι) : (sigmaComparison P F).hom.app (op V')
      ((Sigma.ι PF i).hom.app (op V') ((coproductProjection F i).hom.app (op VX) s)) =
        (Sigma.ι F i).hom.app (op VX) ((coproductProjection F i).hom.app (op VX) s) := by
    have heq := congrArg (fun f => f.hom.app (op V')
      ((coproductProjection F i).hom.app (op VX) s)) (ι_comp_sigmaComparison P F i)
    exact heq
  have hsum : (coproductSubsetProjector (K := K) F (A : Set ι)).hom.app (op VX) s =
      ∑ i ∈ A, (Sigma.ι F i).hom.app (op VX) ((coproductProjection F i).hom.app (op VX) s) := by
    let E : TopCat.Sheaf (ModuleCat.{0} K) X ⥤ ModuleCat.{0} K :=
      TopCat.Sheaf.forget (ModuleCat.{0} K) X ⋙
        (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op VX)
    have : E.Additive := ⟨rfl⟩
    exact coproductFiniteProjector_apply F E A s
  change (sigmaComparison P F).hom.app (op V') a =
    H.obj.map ((Opens.map q).map (homOfLE hVU)).op t
  change (sigmaComparison P F).hom.app (op V')
    (∑ i ∈ A, (Sigma.ι PF i).hom.app (op V') ((coproductProjection F i).hom.app (op VX) s)) = _
  rw [map_sum]
  calc
    _ = ∑ i ∈ A, (Sigma.ι F i).hom.app (op VX) ((coproductProjection F i).hom.app (op VX) s) :=
      Finset.sum_congr rfl (fun i _ => hi i)
    _ = s := hsum.symm.trans hsfix
    _ = _ := rfl

/-- The canonical proper direct-image coproduct comparison is an isomorphism. -/
theorem closed_compact_sigmaComparison_isIso
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X) :
    IsIso (sigmaComparison (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) F) := by
  have := moduleSheaf_sigmaComparison_mono (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) F
  have : Epi (sigmaComparison (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) F) :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
      (closed_compact_sigmaComparison_locallySurjective q hq hK F)
  exact isIso_of_mono_of_epi _

/-- Proper direct image preserves each algebraic sheaf coproduct. -/
theorem closed_compact_pushforward_preservesCoproduct
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X) :
    PreservesColimit (Discrete.functor F) (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) := by
  have := closed_compact_sigmaComparison_isIso q hq hK F
  exact PreservesCoproduct.of_iso_comparison _ F

/-- Proper direct image preserves all coproducts with a fixed index type. -/
theorem closed_compact_pushforward_preservesCoproducts
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y})) :
    PreservesColimitsOfShape (Discrete ι) (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) := by
  have : ∀ F : ι → TopCat.Sheaf (ModuleCat.{0} K) X,
      PreservesColimit (Discrete.functor F) (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) :=
    fun F => closed_compact_pushforward_preservesCoproduct q hq hK F
  exact preservesColimitsOfShape_of_discrete _

end

end Submission.Lib.HS304SheafCharacters
