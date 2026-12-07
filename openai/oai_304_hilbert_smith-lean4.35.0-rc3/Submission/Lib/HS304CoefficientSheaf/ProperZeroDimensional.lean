import Submission.Lib.HS304CoefficientSheaf.CompactSheafLifts
import Submission.Lib.HS304CoefficientSheaf.DerivedExact

/-!
# Direct image along closed maps with compact zero-dimensional fibers

Such maps preserve local surjectivity of module-sheaf morphisms. The proof
constructs local lifts and uses no dimension bound on the base space.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace Opposite Set

set_option backward.isDefEq.respectTransparency false in
/-- A closed map with compact zero-dimensional fibers sends locally
surjective module-sheaf morphisms to locally surjective morphisms. -/
theorem closed_zeroDimensional_pushforward_locallySurjective (R : Type) [Ring R]
    {X Y : TopCat.{0}} [T2Space X] (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (hzero : ∀ y : Y, TotallyDisconnectedSpace (q ⁻¹' {y}))
    {F G : X.Sheaf (ModuleCat.{0} R)} (f : F ⟶ G)
    (hf : TopCat.Presheaf.IsLocallySurjective f.hom) :
    TopCat.Presheaf.IsLocallySurjective
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).map f).hom := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t y hyU
  let UX : Opens X := (Opens.map q).obj U
  have hKU : q ⁻¹' {y} ⊆ UX := by
    intro x hx
    change q x ∈ U
    rw [hx]
    exact hyU
  letI : TotallyDisconnectedSpace (q ⁻¹' {y}) := hzero y
  obtain ⟨O, hOU, hKO, s, hs⟩ :=
    sheaf_lift_near_compact_zeroDimensional R X f hf UX t _ (hK y) hKU
  obtain ⟨V, hV, hyV, hVO⟩ :=
    closedMap_exists_open_preimage_subset q.hom hq y O O.isOpen hKO
  let V' : Opens Y := ⟨V ∩ (U : Set Y), hV.inter U.isOpen⟩
  have hVU : V' ≤ U := fun z hz => hz.2
  let VX : Opens X := (Opens.map q).obj V'
  have hXO : VX ≤ O := fun x hx => hVO hx.1
  refine ⟨V', hVU, ⟨F.obj.map (homOfLE hXO).op s, ?_⟩, hyV, hyU⟩
  change f.hom.app (op VX) (F.obj.map (homOfLE hXO).op s) =
    G.obj.map ((Opens.map q).map (homOfLE hVU)).op t
  rw [← ConcreteCategory.comp_apply, f.hom.naturality, ConcreteCategory.comp_apply, hs]
  rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp]
  rfl

end Submission.Lib.HS304CoefficientSheaf
