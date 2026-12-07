import Submission.ProjectiveProjectionFormulaLocal
import Submission.ModuleBeckChevalley
import Mathlib.CategoryTheory.Adjunction.Mates

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.CanonicalMateProbe

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (d : ℤ) (j : Fin (N + 1))

private abbrev U := Submission.ProjectiveSpace.standardOpen R N j
private abbrev P := i ⁻¹ᵁ U R N j
private abbrev f :
    (P R N i j : Scheme) ⟶ (U R N j : Scheme) :=
  Submission.ProjectiveProjectionFormulaLocal.chartMap R N i j
private abbrev O :=
  Submission.ProjectiveSpace.twist R N d

noncomputable def adjA :
    (Scheme.Modules.restrictFunctor (U R N j).ι ⋙
      Scheme.Modules.pullback (f R N i j)) ⊣
    (Scheme.Modules.pushforward (f R N i j) ⋙
      Scheme.Modules.pushforward (U R N j).ι) :=
  (Scheme.Modules.restrictAdjunction (U R N j).ι).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j))

noncomputable def adjB :
    (Scheme.Modules.pullback i ⋙
      Scheme.Modules.restrictFunctor (P R N i j).ι) ⊣
    (Scheme.Modules.pushforward (P R N i j).ι ⋙
      Scheme.Modules.pushforward i) :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).comp
    (Scheme.Modules.restrictAdjunction (P R N i j).ι)

noncomputable def rightIso :
    Scheme.Modules.pushforward (P R N i j).ι ⋙
        Scheme.Modules.pushforward i ≅
      Scheme.Modules.pushforward (f R N i j) ⋙
        Scheme.Modules.pushforward (U R N j).ι :=
  Scheme.Modules.pushforwardComp (P R N i j).ι i ≪≫
    Scheme.Modules.pushforwardCongr
      (Submission.ProjectiveProjectionFormulaLocal.chartMap_ι R N i j).symm ≪≫
    (Scheme.Modules.pushforwardComp (f R N i j) (U R N j).ι).symm

noncomputable def leftIso :
    Scheme.Modules.restrictFunctor (U R N j).ι ⋙
        Scheme.Modules.pullback (f R N i j) ≅
      Scheme.Modules.pullback i ⋙
        Scheme.Modules.restrictFunctor (P R N i j).ι :=
  (conjugateIsoEquiv
    (adjB R N i j) (adjA R N i j)).symm (rightIso R N i j)

lemma unit_leftIso (M : (Submission.ProjectiveSpace.scheme R N).Modules) :
    (adjB R N i j).unit.app M ≫
        (rightIso R N i j).hom.app
          ((Scheme.Modules.pullback i ⋙
            Scheme.Modules.restrictFunctor (P R N i j).ι).obj M) =
      (adjA R N i j).unit.app M ≫
        (Scheme.Modules.pushforward (f R N i j) ⋙
          Scheme.Modules.pushforward (U R N j).ι).map
            ((leftIso R N i j).hom.app M) := by
  exact unit_conjugateEquiv_symm
    (adjB R N i j) (adjA R N i j)
    (rightIso R N i j).hom M

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma chart_unit :
    (Scheme.Modules.restrictFunctor (U R N j).ι).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (O R N d)) ≫
        (Submission.ModuleBeckChevalley.pushforwardRestrictIso
          i (U R N j)).hom.app
            ((Scheme.Modules.pullback i).obj (O R N d)) ≫
        (Scheme.Modules.pushforward (f R N i j)).map
          ((leftIso R N i j).inv.app (O R N d)) =
      (Scheme.Modules.pullbackPushforwardAdjunction
        (f R N i j)).unit.app
          ((Scheme.Modules.restrictFunctor (U R N j).ι).obj (O R N d)) := by
  have h := unit_leftIso R N i j (O R N d)
  simp only [adjA, adjB, Adjunction.comp_unit_app] at h
  trace_state

end

end Submission.CanonicalMateProbe
