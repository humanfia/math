-- Adapted from LOT obligation o099, session x0488, commit 064be74:
-- Submission/Obl/hs304_mapping_path_dress_bicomplex/Sums.lean
import Submission.Obl.hs304_doldkan_homology_sequential_colimits.ExactColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.Topology.ContinuousMap.Sigma
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Singular chains of a topological sum

Each singular simplex in a disjoint topological sum lies in one component.
This identifies singular chains, and then homology, with the corresponding coproduct.
-/

namespace Submission.Obl.hs304_dress_column_homology_chains.Sums

open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- A singular simplex is the underlying continuous map out of the topological simplex. -/
def singularSimplexMapEquiv (X : TopCat.{0}) (n : SimplexCategory) :
    (TopCat.toSSet.obj X).obj (op n) ≃ C(SimplexCategory.toTop.obj n, X) where
  toFun σ := σ.down.hom
  invFun σ := ULift.up (TopCat.ofHom σ)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Singular simplices of a topological sum are simplices of one component. -/
def sigmaSingularSimplexEquiv {ι : Type} (X : ι → TopCat.{0}) (n : SimplexCategory) :
    (Σ i, (TopCat.toSSet.obj (X i)).obj (op n)) ≃
      (TopCat.toSSet.obj (TopCat.of (Σ i, X i))).obj (op n) :=
  (Equiv.sigmaCongrRight fun i => singularSimplexMapEquiv (X i) n) |>.trans
    (ContinuousMap.sigmaCodHomeomorph (SimplexCategory.toTop.obj n) (fun i => X i)).symm.toEquiv |>.trans
      (singularSimplexMapEquiv (TopCat.of (Σ i, X i)) n).symm

@[simp]
lemma sigmaSingularSimplexEquiv_mk {ι : Type} (X : ι → TopCat.{0}) (n : SimplexCategory)
    (i : ι) (σ : (TopCat.toSSet.obj (X i)).obj (op n)) :
    sigmaSingularSimplexEquiv X n ⟨i, σ⟩ =
      (TopCat.toSSet.map (TopCat.sigmaι X i)).app (op n) σ := rfl

/-- A continuous map of topological sums, allowing reindexing of components. -/
def topologicalSigmaMap {ι κ : Type} (X : ι → TopCat.{0}) (Y : κ → TopCat.{0})
    (h : ι → κ) (f : ∀ i, X i ⟶ Y (h i)) :
    TopCat.of (Σ i, X i) ⟶ TopCat.of (Σ j, Y j) :=
  TopCat.ofHom ⟨fun z => ⟨h z.1, f z.1 z.2⟩,
    continuous_sigma_iff.2 fun i =>
      (ContinuousMap.sigmaMk (X := fun j => Y j) (h i)).continuous.comp (f i).hom.continuous⟩

@[reassoc (attr := simp)]
lemma topologicalSigmaMap_ι {ι κ : Type} (X : ι → TopCat.{0}) (Y : κ → TopCat.{0})
    (h : ι → κ) (f : ∀ i, X i ⟶ Y (h i)) (i : ι) :
    TopCat.sigmaι X i ≫ topologicalSigmaMap X Y h f = f i ≫ TopCat.sigmaι Y (h i) := rfl

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{0} C]

/-- The coproduct decomposition of each singular-chain object. -/
def sigmaSingularChainsDegreeIso {ι : Type} (X : ι → TopCat.{0}) (A : C) (n : ℕ) :
    (∐ fun i => ((((singularChainComplexFunctor C).obj A).obj (X i)).X n)) ≅
      ((((singularChainComplexFunctor C).obj A).obj (TopCat.of (Σ i, X i))).X n) :=
  sigmaSigmaIso (fun i => (TopCat.toSSet.obj (X i)).obj (op ⦋n⦌)) (fun _ _ => A) ≪≫
    Sigma.whiskerEquiv
      (f := fun _ : Σ i, (TopCat.toSSet.obj (X i)).obj (op ⦋n⦌) => A)
      (g := fun _ : (TopCat.toSSet.obj (TopCat.of (Σ i, X i))).obj (op ⦋n⦌) => A)
      (sigmaSingularSimplexEquiv X ⦋n⦌) (fun _ => Iso.refl A)

@[reassoc (attr := simp)]
lemma sigmaSingularChainsDegreeIso_ι {ι : Type} (X : ι → TopCat.{0}) (A : C) (n : ℕ)
    (i : ι) (σ : (TopCat.toSSet.obj (X i)).obj (op ⦋n⦌)) :
    (TopCat.toSSet.obj (X i)).ιChainComplex (R := A) σ ≫
      Sigma.ι (fun i => ((((singularChainComplexFunctor C).obj A).obj (X i)).X n)) i ≫
        (sigmaSingularChainsDegreeIso X A n).hom =
    (TopCat.toSSet.obj (TopCat.of (Σ i, X i))).ιChainComplex
      ((TopCat.toSSet.map (TopCat.sigmaι X i)).app (op ⦋n⦌) σ) := by
  change Sigma.ι (fun _ : (TopCat.toSSet.obj (X i)).obj (op ⦋n⦌) => A) σ ≫
    Sigma.ι (fun i => ∐ fun _ : (TopCat.toSSet.obj (X i)).obj (op ⦋n⦌) => A) i ≫
      (sigmaSigmaIso (fun i => (TopCat.toSSet.obj (X i)).obj (op ⦋n⦌)) (fun _ _ => A) ≪≫
        Sigma.whiskerEquiv (sigmaSingularSimplexEquiv X ⦋n⦌) (fun _ => Iso.refl A)).hom =
    Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of (Σ i, X i))).obj (op ⦋n⦌) => A)
      (sigmaSingularSimplexEquiv X ⦋n⦌ ⟨i, σ⟩)
  simp [Iso.trans_hom, sigmaSigmaIso_hom, Sigma.whiskerEquiv_hom]

/-- The chain map from the coproduct of component chains into the chains of a topological sum. -/
def sigmaSingularChainsMap {ι : Type} (X : ι → TopCat.{0}) (A : C) :
    (∐ fun i => ((singularChainComplexFunctor C).obj A).obj (X i)) ⟶
      ((singularChainComplexFunctor C).obj A).obj (TopCat.of (Σ i, X i)) :=
  Sigma.desc fun i => ((singularChainComplexFunctor C).obj A).map (TopCat.sigmaι X i)

@[reassoc (attr := simp)]
lemma sigmaSingularChainsMap_ι {ι : Type} (X : ι → TopCat.{0}) (A : C) (i : ι) :
    Sigma.ι (fun i => ((singularChainComplexFunctor C).obj A).obj (X i)) i ≫
      sigmaSingularChainsMap X A =
    ((singularChainComplexFunctor C).obj A).map (TopCat.sigmaι X i) := by
  simp [sigmaSingularChainsMap]

lemma sigmaSingularChainsMap_f {ι : Type} (X : ι → TopCat.{0}) (A : C) (n : ℕ) :
    (sigmaSingularChainsMap X A).f n =
      (PreservesCoproduct.iso (HomologicalComplex.eval C (ComplexShape.down ℕ) n)
        (fun i => ((singularChainComplexFunctor C).obj A).obj (X i))).hom ≫
          (sigmaSingularChainsDegreeIso X A n).hom := by
  let e := PreservesCoproduct.iso (HomologicalComplex.eval C (ComplexShape.down ℕ) n)
    (fun i => ((singularChainComplexFunctor C).obj A).obj (X i))
  apply (cancel_epi e.inv).mp
  change e.inv ≫ (sigmaSingularChainsMap X A).f n =
    e.inv ≫ e.hom ≫ (sigmaSingularChainsDegreeIso X A n).hom
  rw [Iso.inv_hom_id_assoc]
  apply Sigma.hom_ext
  intro i
  dsimp [e]
  have hι := ι_comp_sigmaComparison (HomologicalComplex.eval C (ComplexShape.down ℕ) n)
    (fun i => ((singularChainComplexFunctor C).obj A).obj (X i)) i
  dsimp only [HomologicalComplex.eval_obj, HomologicalComplex.eval_map] at hι
  rw [reassoc_of% hι]
  change (Sigma.ι (fun i => ((singularChainComplexFunctor C).obj A).obj (X i)) i).f n ≫
    (sigmaSingularChainsMap X A).f n = _
  rw [← HomologicalComplex.comp_f, sigmaSingularChainsMap_ι]
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [sigmaSingularChainsDegreeIso_ι]
  exact SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj (X i))
    (Y := TopCat.toSSet.obj (TopCat.of (Σ i, X i)))
    (f := TopCat.toSSet.map (TopCat.sigmaι X i)) (R := A) σ

/-- Singular chains take a topological sum to the coproduct of component chain complexes. -/
def sigmaSingularChainsIso {ι : Type} (X : ι → TopCat.{0}) (A : C) :
    (∐ fun i => ((singularChainComplexFunctor C).obj A).obj (X i)) ≅
      ((singularChainComplexFunctor C).obj A).obj (TopCat.of (Σ i, X i)) := by
  have h (n : ℕ) : IsIso ((sigmaSingularChainsMap X A).f n) := by
    rw [sigmaSingularChainsMap_f]
    infer_instance
  haveI : IsIso (sigmaSingularChainsMap X A) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (sigmaSingularChainsMap X A)

@[reassoc (attr := simp)]
lemma sigmaSingularChainsIso_ι {ι : Type} (X : ι → TopCat.{0}) (A : C) (i : ι) :
    Sigma.ι (fun i => ((singularChainComplexFunctor C).obj A).obj (X i)) i ≫
      (sigmaSingularChainsIso X A).hom =
    ((singularChainComplexFunctor C).obj A).map (TopCat.sigmaι X i) :=
  sigmaSingularChainsMap_ι X A i

/-- The chain decomposition commutes with component maps and reindexing. -/
@[reassoc]
lemma sigmaSingularChainsIso_naturality {ι κ : Type}
    (X : ι → TopCat.{0}) (Y : κ → TopCat.{0}) (h : ι → κ)
    (f : ∀ i, X i ⟶ Y (h i)) (A : C) :
    Sigma.map' h (fun i => ((singularChainComplexFunctor C).obj A).map (f i)) ≫
      (sigmaSingularChainsIso Y A).hom =
    (sigmaSingularChainsIso X A).hom ≫
      ((singularChainComplexFunctor C).obj A).map (topologicalSigmaMap X Y h f) := by
  apply Sigma.hom_ext
  intro i
  simp only [Sigma.ι_comp_map'_assoc, sigmaSingularChainsIso_ι,
    sigmaSingularChainsIso_ι_assoc]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    topologicalSigmaMap_ι]

end


noncomputable section

variable {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C]

/-- Homology of a topological sum is the coproduct of the homology of its components. -/
def sigmaSingularHomologyIso {ι : Type} (X : ι → TopCat.{0})
    [HasExactColimitsOfShape (Discrete ι) C] (A : C) (n : ℕ) :
    (∐ fun i => ((singularHomologyFunctor C n).obj A).obj (X i)) ≅
      ((singularHomologyFunctor C n).obj A).obj (TopCat.of (Σ i, X i)) := by
  haveI := Submission.Obl.hs304_doldkan_homology_sequential_colimits.complexHomologyPreservesColimits
    (J := Discrete ι) (C := C) (ComplexShape.down ℕ) n
  exact (PreservesCoproduct.iso
      (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n)
      (fun i => ((singularChainComplexFunctor C).obj A).obj (X i))).symm ≪≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).mapIso
      (sigmaSingularChainsIso X A)

@[reassoc (attr := simp)]
lemma sigmaSingularHomologyIso_ι {ι : Type} (X : ι → TopCat.{0})
    [HasExactColimitsOfShape (Discrete ι) C] (A : C) (n : ℕ) (i : ι) :
    Sigma.ι (fun i => ((singularHomologyFunctor C n).obj A).obj (X i)) i ≫
      (sigmaSingularHomologyIso X A n).hom =
    ((singularHomologyFunctor C n).obj A).map (TopCat.sigmaι X i) := by
  dsimp only [sigmaSingularHomologyIso, Iso.trans_hom, Iso.symm_hom,
    PreservesCoproduct.inv_hom, Functor.mapIso_hom]
  change Sigma.ι (fun i => ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).obj
      (((singularChainComplexFunctor C).obj A).obj (X i)))) i ≫
    sigmaComparison (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n)
      (fun i => ((singularChainComplexFunctor C).obj A).obj (X i)) ≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).map
      (sigmaSingularChainsMap X A) = _
  rw [ι_comp_sigmaComparison_assoc, ← CategoryTheory.Functor.map_comp,
    sigmaSingularChainsMap_ι]
  rfl

/-- The homology decomposition commutes with component maps and reindexing. -/
@[reassoc]
lemma sigmaSingularHomologyIso_naturality {ι κ : Type}
    (X : ι → TopCat.{0}) (Y : κ → TopCat.{0})
    [HasExactColimitsOfShape (Discrete ι) C] [HasExactColimitsOfShape (Discrete κ) C]
    (h : ι → κ) (f : ∀ i, X i ⟶ Y (h i)) (A : C) (n : ℕ) :
    Sigma.map' h (fun i => ((singularHomologyFunctor C n).obj A).map (f i)) ≫
      (sigmaSingularHomologyIso Y A n).hom =
    (sigmaSingularHomologyIso X A n).hom ≫
      ((singularHomologyFunctor C n).obj A).map (topologicalSigmaMap X Y h f) := by
  apply Sigma.hom_ext
  intro i
  simp only [Sigma.ι_comp_map'_assoc, sigmaSingularHomologyIso_ι,
    sigmaSingularHomologyIso_ι_assoc]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    topologicalSigmaMap_ι]

end

end Submission.Obl.hs304_dress_column_homology_chains.Sums
