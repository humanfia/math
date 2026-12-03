import Submission.Lib.HS304CoefficientSheaf.Basic
import Submission.Lib.HS304CoefficientSheaf.CompactCoefficientExtension

/-!
# Compact-fiber base change in degree zero

The restriction map from a direct-image coefficient stalk to locally
constant functions on its fiber is defined using the actual stalk colimit.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace Opposite Set

noncomputable def fiberRestrictionCocone (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    {X Y : TopCat.{0}} (q : X ⟶ Y) (y : Y) :
    Limits.Cocone ((OpenNhds.inclusion y).op ⋙ (locallyConstantPushforward R A q).obj) where
  pt := ModuleCat.of R (LocallyConstant (q ⁻¹' {y}) A)
  ι := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ R (Z := A)
      (show C(q ⁻¹' {y}, q ⁻¹' (U.unop.1 : Set Y)) from
        ⟨fun x => ⟨x.1, by change q x.1 ∈ U.unop.1; rw [x.2]; exact U.unop.2⟩,
          by fun_prop⟩))
    naturality := by intro U V i; ext f x; rfl }

/-- Restriction of a direct-image germ to its compact fiber. The definition
itself does not require compactness or closedness of the map. -/
noncomputable def fiberStalkRestriction (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    {X Y : TopCat.{0}} (q : X ⟶ Y) (y : Y) :
    TopCat.Presheaf.stalk (C := ModuleCat.{0} R) (locallyConstantPushforward R A q).obj y ⟶
      ModuleCat.of R (LocallyConstant (q ⁻¹' {y}) A) :=
  Limits.colimit.desc _ (fiberRestrictionCocone R A q y)

/-- The stalk restriction sends a represented germ to ordinary restriction
of that section to the fiber. -/
theorem fiberStalkRestriction_germ (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    {X Y : TopCat.{0}} (q : X ⟶ Y) (y : Y) (U : Opens Y) (hyU : y ∈ U) :
    TopCat.Presheaf.germ (locallyConstantPushforward R A q).obj U y hyU ≫
      fiberStalkRestriction R A q y =
      (fiberRestrictionCocone R A q y).ι.app (op ⟨U, hyU⟩) :=
  Limits.colimit.ι_desc _ _

theorem fiberStalkRestriction_germ_apply (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    {X Y : TopCat.{0}} (q : X ⟶ Y) (y : Y) (U : Opens Y) (hyU : y ∈ U)
    (s : LocallyConstant (q ⁻¹' (U : Set Y)) A) (x : q ⁻¹' {y}) :
    (fiberStalkRestriction R A q y).hom
      ((TopCat.Presheaf.germ (locallyConstantPushforward R A q).obj U y hyU).hom s) x =
      s ⟨x.1, by change q x.1 ∈ U; rw [x.2]; exact hyU⟩ := by
  have h := ConcreteCategory.congr_hom (fiberStalkRestriction_germ R A q y U hyU) s
  exact congrArg (fun f : LocallyConstant (q ⁻¹' {y}) A => f x) h

/-- Degree-zero proper base change: every locally constant fiber coefficient
function is the restriction of an actual direct-image stalk element. -/
theorem fiberStalkRestriction_surjective (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    {X Y : TopCat.{0}} [T2Space X] (q : X ⟶ Y) (hq : IsClosedMap q)
    (y : Y) (hKy : IsCompact (q ⁻¹' {y})) :
    Function.Surjective (fiberStalkRestriction R A q y).hom := by
  intro f
  obtain ⟨U, hU, hyU, g, hg⟩ := locallyConstant_exists_fiber_extension q.hom hq y hKy f
  refine ⟨(TopCat.Presheaf.germ (locallyConstantPushforward R A q).obj ⟨U, hU⟩ y hyU).hom g, ?_⟩
  ext x
  rw [fiberStalkRestriction_germ_apply]
  exact hg x

/-- A germ of a locally constant section along a fiber of a closed map is
determined by its values on that fiber. -/
theorem fiberStalkRestriction_injective (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    {X Y : TopCat.{0}} (q : X ⟶ Y) (hq : IsClosedMap q) (y : Y) :
    Function.Injective (fiberStalkRestriction R A q y).hom := by
  intro s t hst
  let F := (locallyConstantPushforward R A q).obj
  obtain ⟨U, hyU, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq F s
  obtain ⟨V, hyV, g, rfl⟩ := TopCat.Presheaf.exists_germ_eq F t
  change LocallyConstant (q ⁻¹' (U : Set Y)) A at f
  change LocallyConstant (q ⁻¹' (V : Set Y)) A at g
  have hfiber : ∀ x : q ⁻¹' {y},
      f ⟨x.1, by change q x.1 ∈ U; rw [x.2]; exact hyU⟩ =
        g ⟨x.1, by change q x.1 ∈ V; rw [x.2]; exact hyV⟩ := by
    intro x
    have h := congrArg (fun e : LocallyConstant (q ⁻¹' {y}) A => e x) hst
    exact (fiberStalkRestriction_germ_apply R A q y U hyU f x).symm.trans
      (h.trans (fiberStalkRestriction_germ_apply R A q y V hyV g x))
  let D : Set X := q ⁻¹' ((U ⊓ V : Opens Y) : Set Y)
  have hD : IsOpen D := (U.isOpen.inter V.isOpen).preimage q.hom.continuous
  have hDy : q ⁻¹' {y} ⊆ D := by
    intro x hx
    change q x ∈ U ∧ q x ∈ V
    rw [hx]
    exact ⟨hyU, hyV⟩
  let fD : LocallyConstant D A := f.comap ⟨fun x => ⟨x.1, x.2.1⟩, by fun_prop⟩
  let gD : LocallyConstant D A := g.comap ⟨fun x => ⟨x.1, x.2.2⟩, by fun_prop⟩
  obtain ⟨O, hO, hyO, hOD, heq⟩ :=
    locallyConstant_equal_near_fiber q.hom hq y D hD hDy fD gD hfiber
  let T : Opens Y := ⟨O ∩ ((U ⊓ V : Opens Y) : Set Y), hO.inter (U.isOpen.inter V.isOpen)⟩
  have hyT : y ∈ T := ⟨hyO, hyU, hyV⟩
  have hTU : T ≤ U := fun x hx => hx.2.1
  have hTV : T ≤ V := fun x hx => hx.2.2
  apply TopCat.Presheaf.germ_ext F T hyT (homOfLE hTU) (homOfLE hTV)
  apply LocallyConstant.ext
  intro x
  exact heq ⟨x.1, x.2.1⟩

/-- The actual direct-image coefficient stalk of a closed map with compact
fiber is canonically the module of locally constant functions on the fiber. -/
noncomputable def fiberStalkIso (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    {X Y : TopCat.{0}} [T2Space X] (q : X ⟶ Y) (hq : IsClosedMap q)
    (y : Y) (hKy : IsCompact (q ⁻¹' {y})) :
    TopCat.Presheaf.stalk (C := ModuleCat.{0} R) (locallyConstantPushforward R A q).obj y ≅
      ModuleCat.of R (LocallyConstant (q ⁻¹' {y}) A) :=
  (LinearEquiv.ofBijective (fiberStalkRestriction R A q y).hom
    ⟨fiberStalkRestriction_injective R A q hq y,
      fiberStalkRestriction_surjective R A q hq y hKy⟩).toModuleIso

end Submission.Lib.HS304CoefficientSheaf
