-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/FlabbyDerived.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.FlabbyComplex

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]

local instance compactDualFlabbyDerivedRawAdditive :
    (rawCompactDualFunctor (K := K) (X := X)).Additive := rawCompactDualFunctor_additive

/-- The actual contravariant derived unit is invertible on every bounded below
complex of flabby sheaves. -/
theorem rawCompactDualDerivedUnit_flabby_isIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) :
    IsIso ((totalContravariantDerivedUnit (rawCompactDualFunctor (K := K) (X := X))).app
      ((HomotopyCategory.Plus.quotient _).obj L)) := by
  let C := X.Sheaf (ModuleCat.{0} K)
  let F := rawCompactDualFunctor (K := K) (X := X)
  obtain ⟨b, hb⟩ := L.property
  letI : L.obj.IsStrictlyGE b := hb
  obtain ⟨I, hI, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective L b
  letI : QuasiIso i.hom := hi
  let J := (HomotopyCategory.Plus.quotient C).map i
  have hJ : HomotopyCategory.Plus.quasiIso C J := by
    rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom,
      HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact hi
  letI : IsIso (DerivedCategory.Plus.Qh.map J) :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso C) _ hJ
  letI : I.obj.IsStrictlyGE b := hI
  letI : (((InjectiveObject.ι C).mapCochainComplexPlus).obj I).obj.IsStrictlyGE b := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι C).mapHomologicalComplex _).obj I.obj) b
    infer_instance
  have hFi : QuasiIso ((contravariantComplexFunctor F).map i.hom.op) :=
    rawCompactDualComplex_map_quasiIso_flabby i.hom b hL (fun n => by
      change TopCat.Sheaf.IsFlasque ((InjectiveObject.ι C).obj (I.obj.X n))
      letI : Injective ((InjectiveObject.ι C).obj (I.obj.X n)) := inferInstance
      exact injectiveSheaf_isFlasque ((InjectiveObject.ι C).obj (I.obj.X n)))
  have he : HomotopyCategory.quasiIso C (.up ℤ)
      ((HomotopyCategory.quotient C (.up ℤ)).map
        ((contravariantComplexFunctor F).map i.hom.op)) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr hFi
  letI : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map
      ((contravariantComplexFunctor F).map i.hom.op))) :=
    Localization.inverts _ (HomotopyCategory.quasiIso C (.up ℤ)) _ he
  have hmap : IsIso ((contravariantHomotopyToDerived F).map J) := by
    change IsIso ((DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map
      ((contravariantComplexFunctor F).map i.hom.op))).op)
    infer_instance
  have hunit : IsIso ((totalContravariantDerivedUnit F).app
      ((HomotopyCategory.Plus.quotient C).obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))) := by
    exact totalContravariantDerivedUnit_injective_isIso F
      ((HomotopyCategory.Plus.quotient _).obj I)
  have : IsIso ((DerivedCategory.Plus.Qh ⋙ (contravariantHomotopyToDerived F).totalRightDerived
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).map J) := by
    dsimp
    infer_instance
  apply (isIso_comp_right_iff ((totalContravariantDerivedUnit F).app
    ((HomotopyCategory.Plus.quotient C).obj L))
      ((DerivedCategory.Plus.Qh ⋙ (contravariantHomotopyToDerived F).totalRightDerived
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).map J)).mp
  rw [← (totalContravariantDerivedUnit F).naturality J]
  infer_instance

/-- The same actual derived compact dual, computed by the compact-section dual
complex of any supplied bounded below flabby representative. -/
def rawDerivedCompactDualOnFlabbyIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) :
    rawDerivedCompactDual.obj (op (DerivedCategory.Plus.Q.obj L)) ≅
      DerivedCategory.Q.obj
        ((contravariantComplexFunctor rawCompactDualFunctor).obj (op L.obj)) := by
  have := rawCompactDualDerivedUnit_flabby_isIso L hL
  exact (totalContravariantDerivedFunctor rawCompactDualFunctor).mapIso
      (((DerivedCategory.Plus.quotientCompQhIso _).app L).op) ≪≫
    Iso.unop (asIso ((totalContravariantDerivedUnit rawCompactDualFunctor).app
      ((HomotopyCategory.Plus.quotient _).obj L))) ≪≫
    (DerivedCategory.quotientCompQhIso _).app _

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
