import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Category.Grp.Abelian

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology.DoldKan
open scoped Simplicial

noncomputable section

namespace Submission.Obl.hs304_odd_rational_doldkan_high_homology

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [HasFiniteCoproducts C] [HasFiniteCoproducts D]

omit [HasFiniteCoproducts C] [HasFiniteCoproducts D] in
/-- The termwise operators in the inverse Dold--Kan construction commute with
an additive functor. -/
lemma map_gamma_mapMono (F : C ⥤ D) [F.Additive] (K : ChainComplex C ℕ)
    {a b : SimplexCategory} (i : a ⟶ b) [Mono i] :
    F.map (Γ₀.Obj.Termwise.mapMono K i) =
      Γ₀.Obj.Termwise.mapMono ((F.mapHomologicalComplex _).obj K) i := by
  classical
  unfold Γ₀.Obj.Termwise.mapMono
  split_ifs with h h'
  · subst h
    simp
  · rfl
  · exact F.map_zero _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse Dold--Kan commutes with additive functors. The comparison is the
finite-coproduct comparison in each simplicial degree. -/
def gammaComparison (F : C ⥤ D) [F.Additive] (K : ChainComplex C ℕ) :
    Γ₀.obj ((F.mapHomologicalComplex _).obj K) ≅ Γ₀.obj K ⋙ F := by
  refine NatIso.ofComponents (fun a => ?_) ?_
  · exact (PreservesCoproduct.iso F (Γ₀.Obj.summand K a)).symm
  · intro a b f
    dsimp
    apply Sigma.hom_ext
    intro A
    change Sigma.ι (Γ₀.Obj.summand ((F.mapHomologicalComplex _).obj K) a) A ≫
      Γ₀.Obj.map ((F.mapHomologicalComplex _).obj K) f ≫ _ = _
    rw [Γ₀.Obj.map_on_summand₀'_assoc ((F.mapHomologicalComplex _).obj K) A f]
    change _ = Sigma.ι (fun A => F.obj (Γ₀.Obj.summand K a A)) A ≫
      sigmaComparison F (Γ₀.Obj.summand K a) ≫ F.map (Γ₀.Obj.map K f)
    simp only [ι_comp_sigmaComparison_assoc,
      ← F.map_comp, Γ₀.Obj.map_on_summand₀', F.map_comp, map_gamma_mapMono]
    change _ ≫ Sigma.ι
      (fun B : SimplicialObject.Splitting.IndexSet b => F.obj (K.X B.1.unop.len))
      (A.pull f) ≫ sigmaComparison F _ = _
    rw [ι_comp_sigmaComparison]
    rfl

end Submission.Obl.hs304_odd_rational_doldkan_high_homology

namespace Submission.Obl.hs304_odd_rational_doldkan_high_homology

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [HasFiniteCoproducts C] [HasFiniteCoproducts D]

variable [HasZeroObject C] [HasZeroObject D]

/-- The comparison for a complex concentrated in one degree. -/
def gammaSingleComparison (F : C ⥤ D) [F.Additive] (n : ℕ) (X : C) :
    Γ₀.obj ((HomologicalComplex.single D (ComplexShape.down ℕ) n).obj (F.obj X)) ≅
      Γ₀.obj ((HomologicalComplex.single C (ComplexShape.down ℕ) n).obj X) ⋙ F :=
  (Γ₀ : ChainComplex D ℕ ⥤ _).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) n).app X).symm ≪≫
      gammaComparison F _

/-- The rational Eilenberg--Mac Lane simplicial set, using rational vector spaces. -/
def rationalModel (n : ℕ) : SSet.{0} :=
  (CategoryTheory.Abelian.DoldKan.Γ.obj
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).obj
      (ModuleCat.of ℚ ℚ))) ⋙ forget (ModuleCat.{0} ℚ)

/-- The frozen additive-group model has exactly the same underlying simplicial
set as its rational-vector-space version, up to a canonical isomorphism. -/
def rationalModelIso (n : ℕ) :
    (CategoryTheory.Abelian.DoldKan.Γ.obj
      ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj
        (AddCommGrpCat.of ℚ))) ⋙ forget AddCommGrpCat.{0} ≅ rationalModel n :=
  Functor.isoWhiskerRight
    (gammaSingleComparison (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}) n
      (ModuleCat.of ℚ ℚ)) (forget AddCommGrpCat.{0}) ≪≫
    Functor.associator _ _ _

end Submission.Obl.hs304_odd_rational_doldkan_high_homology
