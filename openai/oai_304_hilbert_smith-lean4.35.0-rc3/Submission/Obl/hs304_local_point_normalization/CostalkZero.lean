import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Mathlib.Topology.Sheaves.Skyscraper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

/-- A locally constant section supported at a nonisolated point vanishes. -/
theorem locallyConstant_eq_zero_of_point_support
    {X : Type} [TopologicalSpace X] {K : Type} [Zero K]
    (p : X) (hp : ¬ IsOpen ({p} : Set X)) (U : Opens X)
    (s : LocallyConstant U K)
    (hs : ∀ x : U, (x : X) ≠ p → s x = 0) : s = 0 := by
  ext x
  by_contra hx
  have hxp : (x : X) = p := by
    by_contra h
    exact hx (hs x h)
  let V : Set U := {y | s y ≠ 0}
  have hV : IsOpen V := s.isLocallyConstant {0}ᶜ
  have he : Subtype.val '' V = ({p} : Set X) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      apply Set.mem_singleton_iff.mpr
      by_contra h
      exact hz (hs z h)
    · intro hy
      obtain rfl : y = p := Set.mem_singleton_iff.mp hy
      exact ⟨x, hx, hxp⟩
  exact hp (he ▸ U.isOpen.isOpenMap_subtype_val V hV)

/-- Degree-zero local cohomology of a constant sheaf has no sections
supported at a nonisolated closed point. -/
theorem skyscraperHomLocallyConstant_eq_zero
    {X : TopCat.{0}} [T1Space X] {K : Type} [Field K]
    (p : X) (hp : ¬ IsOpen ({p} : Set X)) (M : ModuleCat.{0} K)
    (f : skyscraperSheaf p M ⟶ locallyConstantModuleSheaf K X) : f = 0 := by
  classical
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  ext s
  apply locallyConstant_eq_zero_of_point_support p hp U.unop
  intro x hx
  let W : Opens X := U.unop ⊓ ⟨{p}ᶜ, isOpen_compl_singleton⟩
  have hWp : p ∉ W := fun h => h.2 (Set.mem_singleton p)
  have hZ : IsZero ((skyscraperSheaf p M).obj.obj (op W)) :=
    (isTerminalSkyscraperSheafObjObjOfNotMem hWp).isZero
  let i : W ⟶ U.unop := homOfLE inf_le_left
  have hs : (skyscraperSheaf p M).obj.map i.op s = 0 :=
    (ModuleCat.subsingleton_of_isZero hZ).elim _ _
  have hn := congrArg (fun g => g s) (f.hom.naturality i.op)
  change f.hom.app (op W) ((skyscraperSheaf p M).obj.map i.op s) =
    (locallyConstantModulePresheaf K X).map i.op (f.hom.app U s) at hn
  rw [hs, map_zero] at hn
  have hval := congrArg (fun g : LocallyConstant W K => g ⟨x, x.property, hx⟩) hn
  exact hval.symm

/-- The same vanishing for the canonical sheafification model. -/
theorem skyscraperHomConstant_eq_zero
    {X : TopCat.{0}} [T1Space X] {K : Type} [Field K]
    (p : X) (hp : ¬ IsOpen ({p} : Set X)) (M : ModuleCat.{0} K)
    (f : skyscraperSheaf p M ⟶
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
        (ModuleCat.of K K)) : f = 0 := by
  let e := constantSheafLocallyConstantIso K X
  have hf := skyscraperHomLocallyConstant_eq_zero p hp M (f ≫ e.hom)
  apply (cancel_mono e.hom).mp
  simpa using hf

end

end Submission.Obl.hs304_local_point_normalization
