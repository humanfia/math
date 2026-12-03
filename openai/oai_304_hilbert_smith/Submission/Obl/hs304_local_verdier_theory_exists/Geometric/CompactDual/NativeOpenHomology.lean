-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/NativeOpenHomology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.OpenRestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.FlabbyDerived
import Submission.Lib.HS304TestTopology.OpenExtension

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304TestTopology

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (i : X ⟶ Y) (hi : IsOpenEmbedding i)

attribute [local instance] rawOpenDualAdditive rawOpenRestrictionAdditive

/-- The same actual raw open comparison on a supplied flabby cochain model,
without an auxiliary choice of a complex in the flabby subcategory. -/
def rawCompactDualOpenRestrictionModelIso
    (L : CochainComplex (Y.Sheaf (ModuleCat.{0} K)) ℤ)
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.X n)) :
    (contravariantComplexFunctor (rawCompactDualFunctor (K := K) (X := X))).obj
        (op (((hi.sheafPullback (ModuleCat.{0} K)).mapHomologicalComplex (.up ℤ)).obj L)) ≅
      ((hi.sheafPullback (ModuleCat.{0} K)).mapHomologicalComplex (.up ℤ)).obj
        ((contravariantComplexFunctor (rawCompactDualFunctor (K := K) (X := Y))).obj (op L)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => by
    have := hL (-n)
    exact rawCompactDualOpenRestrictionIso i hi (L.X (-n))) (by
      intro p q hpq
      let A : FlasqueSheaf K Y := ⟨L.X (-p), hL (-p)⟩
      let B : FlasqueSheaf K Y := ⟨L.X (-q), hL (-q)⟩
      let f : B ⟶ A := ObjectProperty.homMk (L.d (-q) (-p))
      exact ((rawCompactDualOpenRestrictionNatIso (K := K) i hi).hom.naturality f.op).symm)

variable [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} K))]

/-- On flabby representatives, actual native compact-dual cohomology
commutes with ordinary open restriction, via the SAME raw comparison. -/
def rawDerivedCompactDualOpenHomologyOnFlabbyIso
    (L : CochainComplex.Plus (Y.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (r : ℤ) :
    (hi.sheafPullback (ModuleCat.{0} K)).obj
        ((DerivedCategory.homologyFunctor (Y.Sheaf (ModuleCat.{0} K)) r).obj
          (rawDerivedCompactDual.obj (op (DerivedCategory.Plus.Q.obj L)))) ≅
      (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        (rawDerivedCompactDual.obj (op (DerivedCategory.Plus.Q.obj
          ((hi.sheafPullback (ModuleCat.{0} K)).mapCochainComplexPlus.obj L)))) := by
  let R := hi.sheafPullback (ModuleCat.{0} K)
  let M := R.mapCochainComplexPlus.obj L
  have hM (n : ℤ) : TopCat.Sheaf.IsFlasque (M.obj.X n) := by
    have := hL n
    exact openRestriction_isFlasque i hi (L.obj.X n)
  let TY := (contravariantComplexFunctor (rawCompactDualFunctor (K := K) (X := Y))).obj (op L.obj)
  let TX := (contravariantComplexFunctor (rawCompactDualFunctor (K := K) (X := X))).obj (op M.obj)
  let eY := (DerivedCategory.homologyFunctor (Y.Sheaf (ModuleCat.{0} K)) r).mapIso
      (rawDerivedCompactDualOnFlabbyIso L hL) ≪≫
    (DerivedCategory.homologyFunctorFactors (Y.Sheaf (ModuleCat.{0} K)) r).app TY
  let eX := (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).mapIso
      (rawDerivedCompactDualOnFlabbyIso M hM) ≪≫
    (DerivedCategory.homologyFunctorFactors (X.Sheaf (ModuleCat.{0} K)) r).app TX
  letI := openRestriction_exact K i hi
  exact R.mapIso eY ≪≫ ((TY.sc r).mapHomologyIso R).symm ≪≫
    (HomologicalComplex.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) (.up ℤ) r).mapIso
      (rawCompactDualOpenRestrictionModelIso i hi L.obj hL).symm ≪≫ eX.symm

/-- Before any reflexivity or strong LocalTheory premise, the ACTUAL native
compact dual of any bounded-below derived object has the expected ordinary
cohomology sheaves after ACTUAL native derived open restriction. -/
def rawDerivedCompactDualOpenHomologyIso
    (A : DerivedCategory.Plus (Y.Sheaf (ModuleCat.{0} K))) (r : ℤ) :
    (hi.sheafPullback (ModuleCat.{0} K)).obj
        ((DerivedCategory.homologyFunctor (Y.Sheaf (ModuleCat.{0} K)) r).obj
          (rawDerivedCompactDual.obj (op A))) ≅
      (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        (rawDerivedCompactDual.obj
          (op ((hi.sheafPullback (ModuleCat.{0} K)).rightDerivedFunctorPlus.obj A))) := by
  apply Classical.choice
  obtain ⟨b, hb⟩ := A.property
  have : A.IsGE b := (A.isGE_ι_obj_iff b).mp hb
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A b
  let L := (InjectiveObject.ι (Y.Sheaf (ModuleCat.{0} K))).mapCochainComplexPlus.obj I
  let R := hi.sheafPullback (ModuleCat.{0} K)
  have hL (n : ℤ) : TopCat.Sheaf.IsFlasque (L.obj.X n) := by
    have : Injective (L.obj.X n) :=
      inferInstanceAs (Injective ((InjectiveObject.ι _).obj (I.obj.X n)))
    exact injectiveSheaf_isFlasque (L.obj.X n)
  have : IsIso (R.rightDerivedFunctorPlusUnit.app L) := by
    dsimp [L]
    infer_instance
  let eR := asIso (R.rightDerivedFunctorPlusUnit.app L) ≪≫ R.rightDerivedFunctorPlus.mapIso e
  exact ⟨R.mapIso ((DerivedCategory.homologyFunctor (Y.Sheaf (ModuleCat.{0} K)) r).mapIso
      (rawDerivedCompactDual.mapIso e.op)) ≪≫
    rawDerivedCompactDualOpenHomologyOnFlabbyIso i hi L hL r ≪≫
    (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).mapIso
      (rawDerivedCompactDual.mapIso eR.op).symm⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
