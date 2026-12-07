import Submission.Obl.hs304_semialgebraic_sphere_duality.CoefficientSheaves

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

private theorem pointOpenPreimage_eq_univ {X P : TopCat.{0}} [Subsingleton P]
    (q : X ⟶ P) (U : Opens P) (hU : (U : Set P).Nonempty) :
    q ⁻¹' (U : Set P) = Set.univ := by
  obtain ⟨p, hp⟩ := hU
  apply Set.eq_univ_of_forall
  intro x
  change q x ∈ U
  rw [Subsingleton.elim (q x) p]
  exact hp

/-- Restriction of constants from a connected space to a nonempty subspace
is injective after ordinary direct image to a singleton. -/
theorem pointRestriction_app_injective {X P : TopCat.{0}} [Subsingleton P]
    [PreconnectedSpace X] (q : X ⟶ P) (A : Set X) (hA : A.Nonempty)
    (U : (Opens P)ᵒᵖ) :
    Function.Injective (((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map
      (ambientCoefficientRestriction A)).hom.app U) := by
  classical
  intro f g hfg
  change LocallyConstant ((Opens.map q).obj U.unop) ℝ at f g
  apply LocallyConstant.ext
  intro x
  by_cases hU : (U.unop : Set P).Nonempty
  · have hX : ((Opens.map q).obj U.unop : Set X) = Set.univ :=
      pointOpenPreimage_eq_univ q U.unop hU
    haveI : PreconnectedSpace ((Opens.map q).obj U.unop) :=
      isPreconnected_iff_preconnectedSpace.mp (by rw [hX]; exact isPreconnected_univ)
    obtain ⟨a, ha⟩ := hA
    have haU : q a ∈ U.unop := by
      change a ∈ (q ⁻¹' (U.unop : Set P))
      rw [pointOpenPreimage_eq_univ q U.unop hU]
      trivial
    let aU : {a : A | q (a : X) ∈ U.unop} := ⟨⟨a, ha⟩, haU⟩
    have hval := congrArg (fun t : LocallyConstant {a : A | q (a : X) ∈ U.unop} ℝ => t aU) hfg
    change f ⟨a, haU⟩ = g ⟨a, haU⟩ at hval
    exact (f.apply_eq_of_preconnectedSpace x ⟨a, haU⟩).trans
      (hval.trans (g.apply_eq_of_preconnectedSpace ⟨a, haU⟩ x))
  · exact False.elim (hU ⟨q x.val, x.property⟩)

/-- The same restriction is a monomorphism of actual sheaves on the point. -/
theorem pointRestriction_mono {X P : TopCat.{0}} [Subsingleton P]
    [PreconnectedSpace X] (q : X ⟶ P) (A : Set X) (hA : A.Nonempty) :
    Mono ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map
      (ambientCoefficientRestriction A)) := by
  apply (TopCat.Sheaf.forget (ModuleCat ℝ) P).mono_of_mono_map
  rw [NatTrans.mono_iff_mono_app]
  intro U
  exact (ModuleCat.mono_iff_injective _).mpr (pointRestriction_app_injective q A hA U)

/-- Restriction of constants between nonempty connected spaces becomes an
isomorphism under ordinary direct image to a singleton. -/
theorem pointRestriction_isIso {X P : TopCat.{0}} [Subsingleton P]
    [PreconnectedSpace X] (q : X ⟶ P) (A : Set X) (hA : A.Nonempty)
    [PreconnectedSpace A] :
    IsIso ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map
      (ambientCoefficientRestriction A)) := by
  classical
  rw [← isIso_iff_of_reflects_iso _ (TopCat.Sheaf.forget (ModuleCat ℝ) P),
    NatTrans.isIso_iff_isIso_app]
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨pointRestriction_app_injective q A hA U, ?_⟩
  intro t
  change LocallyConstant {a : A | q (a : X) ∈ U.unop} ℝ at t
  by_cases hU : (U.unop : Set P).Nonempty
  · have hAtop : {a : A | q (a : X) ∈ U.unop} = Set.univ :=
      pointOpenPreimage_eq_univ
        (TopCat.ofHom ⟨fun a : A => q (a : X), q.hom.continuous.comp continuous_subtype_val⟩)
        U.unop hU
    haveI : PreconnectedSpace {a : A | q (a : X) ∈ U.unop} :=
      isPreconnected_iff_preconnectedSpace.mp (by rw [hAtop]; exact isPreconnected_univ)
    obtain ⟨a, ha⟩ := hA
    have haU : q a ∈ U.unop := by
      change a ∈ (q ⁻¹' (U.unop : Set P))
      rw [pointOpenPreimage_eq_univ q U.unop hU]
      trivial
    let aU : {a : A | q (a : X) ∈ U.unop} := ⟨⟨a, ha⟩, haU⟩
    refine ⟨LocallyConstant.const _ (t aU), ?_⟩
    apply LocallyConstant.ext
    intro y
    exact t.apply_eq_of_preconnectedSpace aU y
  · refine ⟨0, ?_⟩
    apply LocallyConstant.ext
    intro y
    exact False.elim (hU ⟨q y.val.val, y.property⟩)


/-- Pullback of locally constant functions, regarded as the canonical ordinary
coefficient map into a direct image. -/
def locallyConstantDirectUnit {X P : TopCat.{0}} (q : X ⟶ P) :
    LC P ⟶ (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).obj (LC X) where
  hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ ℝ
      (show C((Opens.map q).obj U.unop, U.unop) from
        ⟨fun x => ⟨q x.val, x.property⟩, by fun_prop⟩))
    naturality := by intro U V i; ext f x; rfl }

/-- For a nonempty connected source the ordinary coefficient map to a
singleton is invertible. -/
theorem locallyConstantDirectUnit_isIso {X P : TopCat.{0}} [Subsingleton P]
    [PreconnectedSpace X] [Nonempty X] (q : X ⟶ P) :
    IsIso (locallyConstantDirectUnit q) := by
  classical
  rw [← isIso_iff_of_reflects_iso _ (TopCat.Sheaf.forget (ModuleCat ℝ) P),
    NatTrans.isIso_iff_isIso_app]
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro f g hfg
    change LocallyConstant U.unop ℝ at f g
    apply LocallyConstant.ext
    intro u
    let x := Classical.choice (inferInstance : Nonempty X)
    have hxu : q x = u.val := Subsingleton.elim _ _
    have hxU : q x ∈ U.unop := hxu.symm ▸ u.property
    have h := congrArg (fun t : LocallyConstant ((Opens.map q).obj U.unop) ℝ => t ⟨x, hxU⟩) hfg
    change f ⟨q x, hxU⟩ = g ⟨q x, hxU⟩ at h
    simpa only [show (⟨q x, hxU⟩ : U.unop) = u from Subtype.ext hxu] using h
  · intro t
    change LocallyConstant ((Opens.map q).obj U.unop) ℝ at t
    by_cases hU : (U.unop : Set P).Nonempty
    · have hX : ((Opens.map q).obj U.unop : Set X) = Set.univ :=
        pointOpenPreimage_eq_univ q U.unop hU
      haveI : PreconnectedSpace ((Opens.map q).obj U.unop) :=
        isPreconnected_iff_preconnectedSpace.mp (by rw [hX]; exact isPreconnected_univ)
      let x := Classical.choice (inferInstance : Nonempty X)
      have hxU : q x ∈ U.unop := by
        change x ∈ (q ⁻¹' (U.unop : Set P))
        rw [pointOpenPreimage_eq_univ q U.unop hU]
        trivial
      refine ⟨LocallyConstant.const _ (t ⟨x, hxU⟩), ?_⟩
      apply LocallyConstant.ext
      intro y
      exact t.apply_eq_of_preconnectedSpace ⟨x, hxU⟩ y
    · refine ⟨0, ?_⟩
      apply LocallyConstant.ext
      intro y
      exact False.elim (hU ⟨q y.val, y.property⟩)

/-- Restriction preserves the fixed coefficient map. -/
theorem locallyConstantDirectUnit_restrict {X P : TopCat.{0}} (q : X ⟶ P) (A : Set X) :
    locallyConstantDirectUnit q ≫ (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map
        (ambientCoefficientRestriction A) =
      locallyConstantDirectUnit
        (TopCat.ofHom ⟨fun x : A => q (x : X), q.hom.continuous.comp continuous_subtype_val⟩) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext f x
  rfl

/-- On a connected source, the relative degree-one quotient is the reduced
coefficient quotient of the boundary itself. -/
def pointRestrictionCokernelIso {X P : TopCat.{0}} [Subsingleton P]
    [PreconnectedSpace X] [Nonempty X] (q : X ⟶ P) (A : Set X) :
    cokernel ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map
      (ambientCoefficientRestriction A)) ≅
    cokernel (locallyConstantDirectUnit
      (TopCat.ofHom ⟨fun x : A => q (x : X), q.hom.continuous.comp continuous_subtype_val⟩)) := by
  letI := locallyConstantDirectUnit_isIso q
  exact (cokernelEpiComp (locallyConstantDirectUnit q)
    ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map (ambientCoefficientRestriction A))).symm ≪≫
    cokernelIsoOfEq (locallyConstantDirectUnit_restrict q A)

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
