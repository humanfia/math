import Submission.SingularExcision.SigmaChains
import Submission.SingularExcision.CoproductCokernel

namespace Submission
namespace SingularExcision
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
open scoped Simplicial

variable {ι : Type} (P : ι → TopPair)

noncomputable def sigmaPairMap : C(Σ i, P i |>.snd, Σ i, P i |>.fst) where
  toFun := Sigma.map id fun i => (P i).map
  continuous_toFun := continuous_sigma_map.2 fun i => (P i).map.hom.continuous

@[simp]
lemma sigmaPairMap_apply (z : Σ i, P i |>.snd) :
    sigmaPairMap P z = ⟨z.1, (P z.1).map z.2⟩ := rfl

noncomputable def sigmaTopPair : TopPair :=
  TopPair.of (TopCat.ofHom (sigmaPairMap P))
    (by
      change Topology.IsEmbedding
        (Sigma.map (fun i : ι => i)
          (fun i (x : P i |>.snd) => (P i).map.hom x) :
            (Σ i, P i |>.snd) → Σ i, P i |>.fst)
      exact (Topology.isEmbedding_sigmaMap (f₁ := fun i : ι => i)
        (f₂ := fun i (x : P i |>.snd) => (P i).map.hom x)
          Function.injective_id).2
          fun i => TopPair.isEmbedding_map (P i))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma singularChainSigmaIso_hom (X : ι → Type) [∀ i, TopologicalSpace (X i)] [Fintype ι] :
    (singularChainSigmaIso X).hom = singularChainSigmaMap X := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (singularChainSigmaDegreeIso X n).symm.hom =
    (singularChainSigmaMap X).f n
  rw [Iso.symm_hom, singularChainSigmaDegreeIso_inv]
  exact HomologicalComplex.eval_map _ _ n (singularChainSigmaMap X)

lemma singularChainSigmaMap_naturality [Fintype ι] :
    coproductMap
        (fun i => (singularChainComplex ℝ).obj (P i).snd)
        (fun i => (singularChainComplex ℝ).obj (P i).fst)
        (fun i => (singularChainComplex ℝ).map (P i).map) ≫
      singularChainSigmaMap (fun i => P i |>.fst) =
    singularChainSigmaMap (fun i => P i |>.snd) ≫
      (singularChainComplex ℝ).map
        (TopCat.ofHom (sigmaPairMap P)) := by
  apply Limits.Sigma.hom_ext
  intro i
  have hfst : Limits.Sigma.ι
        (fun i => (singularChainComplex ℝ).obj (P i).fst) i ≫
      singularChainSigmaMap (fun i => P i |>.fst) =
        (singularChainComplex ℝ).map
          (TopCat.ofHom (ContinuousMap.sigmaMk (X := fun i => (P i).fst) i)) := by
    apply Limits.Sigma.ι_desc
  have hsnd : Limits.Sigma.ι
        (fun i => (singularChainComplex ℝ).obj (P i).snd) i ≫
      singularChainSigmaMap (fun i => P i |>.snd) =
        (singularChainComplex ℝ).map
          (TopCat.ofHom (ContinuousMap.sigmaMk (X := fun i => (P i).snd) i)) := by
    apply Limits.Sigma.ι_desc
  conv_lhs =>
    rw [← Category.assoc, ι_coproductMap, Category.assoc, hfst]
  conv_rhs =>
    rw [← Category.assoc, hsnd]
  rw [← (singularChainComplex ℝ).map_comp, ← (singularChainComplex ℝ).map_comp]
  congr 1

lemma singularChainSigmaIso_naturality [Fintype ι] :
    coproductMap
        (fun i => (singularChainComplex ℝ).obj (P i).snd)
        (fun i => (singularChainComplex ℝ).obj (P i).fst)
        (fun i => (singularChainComplex ℝ).map (P i).map) ≫
      (singularChainSigmaIso (fun i => P i |>.fst)).hom =
    (singularChainSigmaIso (fun i => P i |>.snd)).hom ≫
      (singularChainComplex ℝ).map (sigmaTopPair P).map := by
  rw [singularChainSigmaIso_hom, singularChainSigmaIso_hom]
  exact singularChainSigmaMap_naturality P

noncomputable def singularChainSigmaArrowIso [Fintype ι] :
    Arrow.mk
      (coproductMap
        (fun i => (singularChainComplex ℝ).obj (P i).snd)
        (fun i => (singularChainComplex ℝ).obj (P i).fst)
        (fun i => (singularChainComplex ℝ).map (P i).map)) ≅
    Arrow.mk ((singularChainComplex ℝ).map (sigmaTopPair P).map) :=
  Arrow.isoMk
    (singularChainSigmaIso (fun i => P i |>.snd))
    (singularChainSigmaIso (fun i => P i |>.fst))
    (singularChainSigmaIso_naturality P).symm

noncomputable def concreteRelativeSigmaChainIso [Fintype ι] :
    (singularChainComplexOfPair ℝ).obj
        (Arrow.mk (sigmaTopPair P).map) ≅
      ∐ fun i => (singularChainComplexOfPair ℝ).obj
        (Arrow.mk (P i).map) :=
  ((CategoryTheory.Limits.coker (ChainComplex (ModuleCat.{0} ℝ) ℕ)).mapIso
      (singularChainSigmaArrowIso P)).symm ≪≫
    cokernelCoproductIso
      (fun i => (singularChainComplex ℝ).obj (P i).snd)
      (fun i => (singularChainComplex ℝ).obj (P i).fst)
      (fun i => (singularChainComplex ℝ).map (P i).map)

noncomputable def concreteRelativeSigmaHomologyIso [Fintype ι] (n : ℕ) :
    ((singularChainComplexOfPair ℝ).obj
        (Arrow.mk (sigmaTopPair P).map)).homology n ≅
      ∐ fun i => ((singularChainComplexOfPair ℝ).obj
        (Arrow.mk (P i).map)).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
      (ComplexShape.down ℕ) n).mapIso
        (concreteRelativeSigmaChainIso P) ≪≫
    PreservesCoproduct.iso
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
        (ComplexShape.down ℕ) n)
      (fun i => (singularChainComplexOfPair ℝ).obj
        (Arrow.mk (P i).map))

noncomputable def relativeSigmaHomologyIso [Fintype ι] (n : ℕ) :
    RelativeSingular.RelativeSingularHomology (sigmaTopPair P) n ≅
      ∐ fun i => RelativeSingular.RelativeSingularHomology (P i) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
      (ComplexShape.down ℕ) n).mapIso
        (relativeSingularChainComplexIso (sigmaTopPair P)) ≪≫
    concreteRelativeSigmaHomologyIso P n ≪≫
    Limits.Sigma.mapIso (fun i =>
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
        (ComplexShape.down ℕ) n).mapIso
          (relativeSingularChainComplexIso (P i))).symm)

theorem relativeSigmaHomology_finrank [Fintype ι] (n : ℕ)
    [∀ i, Module.Finite ℝ
      (RelativeSingular.RelativeSingularHomology (P i) n)] :
    Module.finrank ℝ
        (RelativeSingular.RelativeSingularHomology (sigmaTopPair P) n) =
      ∑ i, Module.finrank ℝ
        (RelativeSingular.RelativeSingularHomology (P i) n) := by
  classical
  calc
    _ = Module.finrank ℝ
          ((∐ fun i => RelativeSingular.RelativeSingularHomology (P i) n) :
            ModuleCat.{0} ℝ) :=
      (relativeSigmaHomologyIso P n).toLinearEquiv.finrank_eq
    _ = Module.finrank ℝ
          (DirectSum ι fun i =>
            ↥(RelativeSingular.RelativeSingularHomology (P i) n)) :=
      (ModuleCat.coprodIsoDirectSum
        (fun i => RelativeSingular.RelativeSingularHomology (P i) n)).toLinearEquiv.finrank_eq
    _ = _ := Module.finrank_directSum ℝ
      (fun i => RelativeSingular.RelativeSingularHomology (P i) n)

noncomputable instance standardCellRelativeHomology_finite (n k : ℕ) :
    Module.Finite ℝ
      (RelativeSingular.RelativeSingularHomology
        (CellHomology.standardCellPair n) k) := by
  by_cases hkn : k = n
  · subst k
    exact FiniteDimensional.of_surjective
      (CellHomology.standardCellRelativeHomologyTopIso n).symm.toLinearEquiv.toLinearMap
      (CellHomology.standardCellRelativeHomologyTopIso n).symm.toLinearEquiv.surjective
  · letI : Subsingleton (RelativeSingular.RelativeSingularHomology
        (CellHomology.standardCellPair n) k) :=
      ModuleCat.subsingleton_of_isZero
        (CellHomology.standardCellRelativeHomology_isZero_of_ne n k hkn)
    exact FiniteDimensional.of_surjective
      (0 : ℝ →ₗ[ℝ] RelativeSingular.RelativeSingularHomology
        (CellHomology.standardCellPair n) k)
      (fun y => ⟨0, Subsingleton.elim _ _⟩)

theorem standardCellFamilyRelativeHomology_finrank [Fintype ι]
    (d : ι → ℕ) (k : ℕ) :
    Module.finrank ℝ
        (RelativeSingular.RelativeSingularHomology
          (sigmaTopPair fun i => CellHomology.standardCellPair (d i)) k) =
      ∑ i, if k = d i then 1 else 0 := by
  rw [relativeSigmaHomology_finrank]
  apply Finset.sum_congr rfl
  intro i hi
  exact CellHomology.standardCellRelativeHomology_finrank (d i) k

theorem standardCellFamilyRelativeHomology_finrank_eq_card [Fintype ι]
    (d : ι → ℕ) (k : ℕ) :
    Module.finrank ℝ
        (RelativeSingular.RelativeSingularHomology
          (sigmaTopPair fun i => CellHomology.standardCellPair (d i)) k) =
      Fintype.card {i // d i = k} := by
  rw [standardCellFamilyRelativeHomology_finrank]
  classical
  rw [Fintype.card_subtype]
  simp [eq_comm]

end
end SingularExcision
end Submission
