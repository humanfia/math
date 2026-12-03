import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CoefficientSheaf.DerivedExact
import LeanPool.GrothendieckVanishing.ClosedImmersion

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance closedSheavesDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance push_additive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- Pullback of a constant sheaf is the constant sheaf, by the global-sections
adjunction and the fact that inverse image of the whole space is the whole space. -/
def constantPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj (realConstant Y) ≅ realConstant X := by
  let adj := (constantSheafAdj (Opens.grothendieckTopology Y)
    (ModuleCat.{0} ℝ) (isTerminalTop (α := Opens Y))).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) f)
  let adj' := constantSheafAdj (Opens.grothendieckTopology X)
    (ModuleCat.{0} ℝ) (isTerminalTop (α := Opens X))
  let e : TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f ⋙
      (sheafSections (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj (op ⊤) ≅
      (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤) :=
    NatIso.ofComponents (fun F => F.obj.mapIso (eqToIso (by simp)).op) (by
      intro F G a
      exact (a.hom.naturality _).symm)
  exact ((adj.ofNatIsoRight e).leftAdjointUniq adj').app (ModuleCat.of ℝ ℝ)

-- The next stalk argument and the two exactness arguments adapt the
-- AddCommGrpCat proofs in LeanPool.GrothendieckVanishing,
-- GrothendieckVanishing/ClosedImmersion.lean to ModuleCat ℝ.
/-- Closed direct image has zero stalk away from the closed subset. -/
theorem closedPush_stalk_zero {X : TopCat.{0}} {Z : Set X} (hZ : IsClosed Z)
    (F : RealSheaf (TopCat.of Z)) (x : X) (hx : x ∉ Z) :
    IsZero (sheafStalk X ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
      (TopCat.closedIncl hZ)).obj F) x) := by
  have hz : ∀ a : sheafStalk X ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
      (TopCat.closedIncl hZ)).obj F) x, a = 0 := by
    intro a
    let G : TopCat.Presheaf (ModuleCat.{0} ℝ) X := ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).obj F).obj
    obtain ⟨U, hxU, s, rfl⟩ := G.exists_germ_eq a
    let W : Opens X := U ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
    have hW : (Opens.map (TopCat.closedIncl hZ)).obj W = ⊥ :=
      TopCat.closedIncl_map_eq_bot_of_le_compl hZ inf_le_right
    haveI : Subsingleton (G.obj (op W)) := ModuleCat.subsingleton_of_isZero (by
      change IsZero (F.obj.obj (op ((Opens.map (TopCat.closedIncl hZ)).obj W)))
      rw [hW]
      exact F.isTerminalOfEmpty.isZero)
    rw [← G.germ_res_apply (homOfLE (show W ≤ U from inf_le_left)) x ⟨hxU, hx⟩ s]
    rw [Subsingleton.eq_zero (G.map (homOfLE (show W ≤ U from inf_le_left)).op s)]
    exact map_zero _
  letI := subsingleton_of_forall_eq 0 hz
  exact ModuleCat.isZero_of_subsingleton _

theorem stalkPushforward_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {F G : RealSheaf X} (a : F ⟶ G) (x : X) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (f x)).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).map a).hom ≫
      TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℝ) f G.obj x =
    TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℝ) f F.obj x ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map a.hom := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  erw [← Category.assoc]
  rw [TopCat.Presheaf.stalkFunctor_map_germ]
  erw [Category.assoc]
  erw [TopCat.Presheaf.stalkPushforward_germ]
  erw [TopCat.Presheaf.stalkPushforward_germ_assoc]
  erw [TopCat.Presheaf.stalkFunctor_map_germ]
  rfl

theorem closedPush_preservesEpis {X : TopCat.{0}} {Z : Set X} (hZ : IsClosed Z) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).PreservesEpimorphisms where
  preserves {F G} a ha := by
    letI : Epi a := ha
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).map a)).mp
    rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro x
    by_cases hx : x ∈ Z
    · let z : TopCat.of Z := ⟨x, hx⟩
      haveI : Epi ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) z).map a.hom) :=
        Functor.map_epi (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of Z) ⋙
          TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) z) a
      haveI := TopCat.closedIncl_stalkPushforward_isIso
        (C := ModuleCat.{0} ℝ) (hs := hZ) (F := F.obj) (x := z)
      haveI := TopCat.closedIncl_stalkPushforward_isIso
        (C := ModuleCat.{0} ℝ) (hs := hZ) (F := G.obj) (x := z)
      have he : Epi ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).map a).hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ) G.obj z) := by
        erw [stalkPushforward_naturality (TopCat.closedIncl hZ) a z]
        exact epi_comp _ _
      exact (ModuleCat.epi_iff_surjective _).mp
        ((epi_comp_iff_of_isIso _ (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℝ)
          (TopCat.closedIncl hZ) G.obj z)).mp he)
    · haveI : Subsingleton ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).obj
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).obj G).obj) :=
        ModuleCat.subsingleton_of_isZero (closedPush_stalk_zero hZ G x hx)
      exact fun b => ⟨0, Subsingleton.elim _ _⟩

theorem closedPush_exact {X : TopCat.{0}} {Z : Set X} (hZ : IsClosed Z) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).PreservesHomology := by
  haveI := closedPush_preservesEpis hZ
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- The closed-restriction unit is surjective as a sheaf morphism. -/
theorem closedUnit_epi {X : TopCat.{0}} {Z : Set X} (hZ : IsClosed Z)
    (F : RealSheaf X) :
    Epi ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ)
      (TopCat.closedIncl hZ)).unit.app F) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ)
      (TopCat.closedIncl hZ)).unit.app F)).mp
  rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
  intro x
  by_cases hx : x ∈ Z
  · haveI : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ)
          (TopCat.closedIncl hZ)).unit.app F).hom) :=
      TopCat.closedIncl_unit_stalk_isIso (C := ModuleCat.{0} ℝ) hZ F ⟨x, hx⟩
    exact (ConcreteCategory.bijective_of_isIso _).2
  · haveI : Subsingleton ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ) ⋙
          TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).obj F).obj) :=
      ModuleCat.subsingleton_of_isZero (closedPush_stalk_zero hZ
        ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).obj F) x hx)
    exact fun b => ⟨0, Subsingleton.elim _ _⟩

/-- Closed direct image on a degree-zero sheaf agrees with its actual total derived image. -/
def closedSinglePushIso {X : TopCat.{0}} {Z : Set X} (hZ : IsClosed Z)
    (F : RealSheaf (TopCat.of Z)) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).obj F) ≅
    (derivedPush (TopCat.closedIncl hZ)).obj
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of Z)) 0).obj F) := by
  haveI := closedPush_exact hZ
  haveI := Submission.Lib.HS304CoefficientSheaf.rightDerivedFunctorPlusUnit_isIso_of_exact
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ))
    (singlePlusObject _ F)
  haveI : IsIso (singlePushUnit (TopCat.closedIncl hZ) F) := by
    dsimp only [singlePushUnit]
    infer_instance
  exact asIso (singlePushUnit (TopCat.closedIncl hZ) F)

end

end Submission.Obl.hs304_verdier_core_stability
