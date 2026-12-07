import Submission.MateFactorProbe

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.RightMateLinkProbe

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ ProjectiveSpace.scheme R N)
variable (j : Fin (N + 1))

private abbrev U := ProjectiveSpace.standardOpen R N j
private abbrev P := i ⁻¹ᵁ U R N j
private abbrev f :
    (P R N i j : Scheme) ⟶ (U R N j : Scheme) :=
  ProjectiveProjectionFormulaLocal.chartMap R N i j

noncomputable def rightIso :
    Scheme.Modules.pushforward (P R N i j).ι ⋙
        Scheme.Modules.pushforward i ≅
      Scheme.Modules.pushforward (f R N i j) ⋙
        Scheme.Modules.pushforward (U R N j).ι :=
  Scheme.Modules.pushforwardComp (P R N i j).ι i ≪≫
    Scheme.Modules.pushforwardCongr
      (ProjectiveProjectionFormulaLocal.chartMap_ι R N i j).symm ≪≫
    (Scheme.Modules.pushforwardComp (f R N i j) (U R N j).ι).symm

noncomputable def rightSquare :
    TwoSquare
      (Scheme.Modules.pushforward i)
      (Scheme.Modules.restrictFunctor (P R N i j).ι)
      (Scheme.Modules.restrictFunctor (U R N j).ι)
      (Scheme.Modules.pushforward (f R N i j)) :=
  TwoSquare.mk _ _ _ _ <|
    (ModuleBeckChevalley.pushforwardRestrictIso i (U R N j)).hom

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma openMate_eq :
    (mateEquiv
      (Scheme.Modules.restrictAdjunction (P R N i j).ι)
      (Scheme.Modules.restrictAdjunction (U R N j).ι)
      (rightSquare R N i j)).natTrans =
        (rightIso R N i j).hom := by
  ext M V x
  dsimp [rightSquare, rightIso, mateEquiv]
  let W := (U R N j).ι ⁻¹ᵁ V
  have hBC :=
    (ModuleBeckChevalley.pushforwardRestrictIso_hom_app
      i (U R N j)
      ((Scheme.Modules.pushforward (P R N i j).ι).obj M) W)
  have hApp :
      Scheme.Modules.Hom.app
          ((TwoSquare.mk
            (Scheme.Modules.pushforward i)
            (Scheme.Modules.restrictFunctor (P R N i j).ι)
            (Scheme.Modules.restrictFunctor (U R N j).ι)
            (Scheme.Modules.pushforward (f R N i j))
            (ModuleBeckChevalley.pushforwardRestrictIso
              i (U R N j)).hom).natTrans.app
                ((Scheme.Modules.pushforward (P R N i j).ι).obj M))
            ((U R N j).ι ⁻¹ᵁ V) =
        (forget₂ (ModuleCat Γ((U R N j : Scheme), W)) Ab).map
          (((ModuleBeckChevalley.pushforwardRestrictIso
            i (U R N j)).hom.app
              ((Scheme.Modules.pushforward (P R N i j).ι).obj M)).val.app
                (.op W)) := rfl
  rw [hApp]
  rw [hBC]
  dsimp [ModuleBeckChevalley.componentAddIso,
    Scheme.Modules.restrictAppIso]
  change
    M.presheaf.map _
        (M.presheaf.map _ (M.presheaf.map _ x)) =
      M.presheaf.map _ x
  rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
  congr 1

end

end Submission.RightMateLinkProbe
