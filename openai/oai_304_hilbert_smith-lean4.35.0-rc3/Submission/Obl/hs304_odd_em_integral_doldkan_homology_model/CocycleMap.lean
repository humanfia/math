module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

@[expose] public section

/-!
# The simplicial map represented by an integral cocycle

We use free integral simplicial modules, forget their scalar structure, and
apply the Dold–Kan adjunction in abelian groups. This makes the target the
specified abelian-group model without a separate change-of-category theorem
for the inverse Dold–Kan functor.
-/

open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model

noncomputable section

abbrev freeIntegralSimplicial (X : SSet.{0}) : SimplicialObject (ModuleCat.{0} ℤ) :=
  X ⋙ sigmaConst.obj (ModuleCat.of ℤ ℤ)

abbrev freeAbelianSimplicial (X : SSet.{0}) : SimplicialObject AddCommGrpCat.{0} :=
  freeIntegralSimplicial X ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat

/-- The generator map into the underlying free integral simplicial abelian group. -/
def integralSimplicialUnit (X : SSet.{0}) :
    X ⟶ freeAbelianSimplicial X ⋙ forget AddCommGrpCat where
  app d := ↾fun x => (Sigma.ι (fun _ : X.obj d => ModuleCat.of ℤ ℤ) x) 1
  naturality d e f := by
    ext x
    symm
    change ((sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (X.map f))
      ((Sigma.ι (fun _ : X.obj d => ModuleCat.of ℤ ℤ) x) 1) =
      (Sigma.ι (fun _ : X.obj e => ModuleCat.of ℤ ℤ) (X.map f x)) 1
    change ((Sigma.ι (fun _ : X.obj d => ModuleCat.of ℤ ℤ) x) ≫
      (sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (X.map f)) 1 = _
    simp [sigmaConst]

/-- Forget the scalar structure of an integral cocycle. -/
def abelianCocycle {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    (alternatingFaceMapComplex AddCommGrpCat).obj (freeAbelianSimplicial X) ⟶
      (HomologicalComplex.single AddCommGrpCat (.down ℕ) n).obj (AddCommGrpCat.of ℤ) :=
  ((alternatingFaceMapComplexCompMapHomologicalComplexIso
      (forget₂ (ModuleCat ℤ) AddCommGrpCat)).app (freeIntegralSimplicial X)).inv ≫
    ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.down ℕ)).map c ≫
    (HomologicalComplex.singleMapHomologicalComplex
      (forget₂ (ModuleCat ℤ) AddCommGrpCat) (.down ℕ) n).hom.app (ModuleCat.of ℤ ℤ)

/-- Restrict an integral chain cocycle to the normalized Moore complex. -/
def normalizedCocycle {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    (normalizedMooreComplex AddCommGrpCat).obj (freeAbelianSimplicial X) ⟶
      (HomologicalComplex.single AddCommGrpCat (.down ℕ) n).obj (AddCommGrpCat.of ℤ) :=
  inclusionOfMooreComplexMap (freeAbelianSimplicial X) ≫ abelianCocycle n c

/-- The Dold–Kan map adjoint to an integral cocycle. -/
def simplicialAbelianCocycleMap {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    freeAbelianSimplicial X ⟶
      Abelian.DoldKan.Γ.obj
        ((HomologicalComplex.single AddCommGrpCat (.down ℕ) n).obj (AddCommGrpCat.of ℤ)) :=
  (Abelian.DoldKan.equivalence (A := AddCommGrpCat)).toAdjunction.homEquiv _ _
    (normalizedCocycle n c)

/-- The counit recovers the normalized chain cocycle from its simplicial adjoint. -/
theorem simplicialAbelianCocycleMap_normalized {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    (normalizedMooreComplex AddCommGrpCat).map (simplicialAbelianCocycleMap n c) ≫
      (Abelian.DoldKan.equivalence (A := AddCommGrpCat)).counitIso.hom.app
        ((HomologicalComplex.single AddCommGrpCat (.down ℕ) n).obj (AddCommGrpCat.of ℤ)) =
      normalizedCocycle n c := by
  change ((Abelian.DoldKan.equivalence (A := AddCommGrpCat)).toAdjunction.homEquiv _ _).symm
    (((Abelian.DoldKan.equivalence (A := AddCommGrpCat)).toAdjunction.homEquiv _ _)
      (normalizedCocycle n c)) = normalizedCocycle n c
  exact Equiv.symm_apply_apply _ _

/-- The map of simplicial sets represented by an integral cocycle. -/
def cocycleMap {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    X ⟶ (Abelian.DoldKan.Γ.obj
      ((HomologicalComplex.single AddCommGrpCat (.down ℕ) n).obj
        (AddCommGrpCat.of ℤ))) ⋙ forget AddCommGrpCat :=
  integralSimplicialUnit X ≫
    Functor.whiskerRight (simplicialAbelianCocycleMap n c) (forget AddCommGrpCat)

end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
