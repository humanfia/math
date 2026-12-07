import Submission.SingularExcision.CellHomology.DiskBoundary
import Mathlib.Topology.ContinuousMap.Sigma
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Algebra.Category.ModuleCat.Products

namespace Submission
namespace SingularExcision
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
open scoped Simplicial
variable {ι : Type} (X : ι → Type) [∀ i, TopologicalSpace (X i)]

noncomputable def singularSimplexSigmaEquiv (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (Σ i, X i))).obj (Opposite.op ⦋n⦌) ≃
      Σ i, (TopCat.toSSet.obj (TopCat.of (X i))).obj (Opposite.op ⦋n⦌) :=
  (Submission.legacyObjEquiv (TopCat.of (Σ i, X i)) (Opposite.op ⦋n⦌)).trans
    ((ContinuousMap.sigmaCodHomeomorph
      (stdSimplex ℝ (Fin (n + 1))) X).toEquiv.trans
        (Equiv.sigmaCongrRight fun i =>
          (Submission.legacyObjEquiv (TopCat.of (X i)) (Opposite.op ⦋n⦌)).symm))

lemma singularSimplexSigmaEquiv_symm_mk (n : ℕ) (i : ι)
    (σ : (TopCat.toSSet.obj (TopCat.of (X i))).obj (Opposite.op ⦋n⦌)) :
    (singularSimplexSigmaEquiv X n).symm ⟨i, σ⟩ =
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.sigmaMk i))).app
        (Opposite.op ⦋n⦌) σ := by
  apply (Submission.legacyObjEquiv (TopCat.of (Σ i, X i)) (Opposite.op ⦋n⦌)).injective
  change (ContinuousMap.sigmaMk i).comp
      ((Submission.legacyObjEquiv (TopCat.of (X i)) (Opposite.op ⦋n⦌)) σ) = _
  rfl

noncomputable def singularChainSigmaMap [Fintype ι] :
    (∐ fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))) ⟶
      (singularChainComplex ℝ).obj (TopCat.of (Σ i, X i)) :=
  Limits.Sigma.desc fun i =>
    (singularChainComplex ℝ).map (TopCat.ofHom (ContinuousMap.sigmaMk i))

noncomputable def singularChainSigmaDegreeIso [Fintype ι] (n : ℕ) :
    ((singularChainComplex ℝ).obj (TopCat.of (Σ i, X i))).X n ≅
      (HomologicalComplex.eval (ModuleCat ℝ) (ComplexShape.down ℕ) n).obj
        (∐ fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))) := by
  letI : (ModuleCat.free ℝ).IsLeftAdjoint := (ModuleCat.adj ℝ).isLeftAdjoint
  let T := fun i =>
    (TopCat.toSSet.obj (TopCat.of (X i))).obj (Opposite.op ⦋n⦌)
  let K := fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))
  exact (ModuleCat.free ℝ).mapIso (singularSimplexSigmaEquiv X n).toIso ≪≫
    (ModuleCat.free ℝ).mapIso (Types.coproductIso T).symm ≪≫
    PreservesCoproduct.iso (ModuleCat.free ℝ) T ≪≫
    (PreservesCoproduct.iso
      (HomologicalComplex.eval (ModuleCat ℝ) (ComplexShape.down ℕ) n) K).symm

noncomputable def singularChainSigmaDegreeEquiv [Fintype ι] (n : ℕ) :
    ((singularChainComplex ℝ).obj (TopCat.of (Σ i, X i))).X n ≃ₗ[ℝ]
      (∐ fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))).X n :=
  (singularChainSigmaDegreeIso X n).toLinearEquiv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma singularChainSigmaMap_ι_simplex [Fintype ι] (n : ℕ) (i : ι)
    (σ : (TopCat.toSSet.obj (TopCat.of (X i))).obj (Opposite.op ⦋n⦌)) :
    (singularChainSigmaMap X).f n
        ((Limits.Sigma.ι (fun i =>
          (singularChainComplex ℝ).obj (TopCat.of (X i))) i).f n
            (simplexToChain σ ℝ)) =
      simplexToChain ((singularSimplexSigmaEquiv X n).symm ⟨i, σ⟩) ℝ := by
  let K := fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))
  have hι : Limits.Sigma.ι K i ≫ singularChainSigmaMap X =
      (singularChainComplex ℝ).map
        (TopCat.ofHom (ContinuousMap.sigmaMk i)) :=
    Limits.Sigma.ι_desc _ _
  have hιn := congrArg (fun q => q.f n) hι
  rw [HomologicalComplex.comp_f] at hιn
  have happ := ConcreteCategory.congr_hom hιn (simplexToChain σ ℝ)
  have happ' :
      (singularChainSigmaMap X).f n
          ((Limits.Sigma.ι K i).f n (simplexToChain σ ℝ)) =
        ((singularChainComplex ℝ).map
          (TopCat.ofHom (ContinuousMap.sigmaMk i))).f n (simplexToChain σ ℝ) := by
    exact happ
  rw [happ', singularChainComplex_map]
  congr 1
  exact (singularSimplexSigmaEquiv_symm_mk X n i σ).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma singularChainSigmaDegreeEquiv_simplex [Fintype ι] (n : ℕ) (i : ι)
    (σ : (TopCat.toSSet.obj (TopCat.of (X i))).obj (Opposite.op ⦋n⦌)) :
    singularChainSigmaDegreeEquiv X n
        (simplexToChain ((singularSimplexSigmaEquiv X n).symm ⟨i, σ⟩) ℝ) =
      (Limits.Sigma.ι (fun i =>
        (singularChainComplex ℝ).obj (TopCat.of (X i))) i).f n
          (simplexToChain σ ℝ) := by
  letI : (ModuleCat.free ℝ).IsLeftAdjoint := (ModuleCat.adj ℝ).isLeftAdjoint
  let T := fun i =>
    (TopCat.toSSet.obj (TopCat.of (X i))).obj (Opposite.op ⦋n⦌)
  let K := fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))
  let H := HomologicalComplex.eval (ModuleCat ℝ) (ComplexShape.down ℕ) n
  let freeIso := PreservesCoproduct.iso (ModuleCat.free ℝ) T
  let evalIso := PreservesCoproduct.iso H K
  have he :
      (ModuleCat.free ℝ).map (singularSimplexSigmaEquiv X n).toIso.hom
          (simplexToChain ((singularSimplexSigmaEquiv X n).symm ⟨i, σ⟩) ℝ) =
        ModuleCat.freeMk (⟨i, σ⟩ : Σ i, T i) := by
    change (ModuleCat.free ℝ).map (singularSimplexSigmaEquiv X n).toIso.hom
        (ModuleCat.freeMk ((singularSimplexSigmaEquiv X n).symm ⟨i, σ⟩)) = _
    rw [ModuleCat.free_map_apply]
    exact congrArg ModuleCat.freeMk
      ((singularSimplexSigmaEquiv X n).apply_symm_apply ⟨i, σ⟩)
  have htypes :
      (ModuleCat.free ℝ).map (Types.coproductIso T).inv
          (ModuleCat.freeMk (⟨i, σ⟩ : Σ i, T i)) =
        (ModuleCat.free ℝ).map (Limits.Sigma.ι T i) (ModuleCat.freeMk σ) := by
    rw [ModuleCat.free_map_apply, ModuleCat.free_map_apply]
    congr 1
  have hfree :
      freeIso.hom
          ((ModuleCat.free ℝ).map (Limits.Sigma.ι T i) (ModuleCat.freeMk σ)) =
        Limits.Sigma.ι (fun i => (ModuleCat.free ℝ).obj (T i)) i
          (ModuleCat.freeMk σ) := by
    have h := ConcreteCategory.congr_hom
      (map_ι_comp_inv_sigmaComparison (ModuleCat.free ℝ) T i) (ModuleCat.freeMk σ)
    rw [CategoryTheory.comp_apply] at h
    have hfreeHom : freeIso.hom = inv (sigmaComparison (ModuleCat.free ℝ) T) := by
      apply IsIso.eq_inv_of_hom_inv_id
      change freeIso.inv ≫ freeIso.hom = 𝟙 _
      exact freeIso.inv_hom_id
    rw [hfreeHom]
    exact h
  have heval :
      evalIso.inv
          (Limits.Sigma.ι (fun i => H.obj (K i)) i (ModuleCat.freeMk σ)) =
        H.map (Limits.Sigma.ι K i) (ModuleCat.freeMk σ) := by
    have h := ConcreteCategory.congr_hom
      (ι_comp_sigmaComparison H K i) (ModuleCat.freeMk σ)
    exact h
  change evalIso.inv
      (freeIso.hom
        ((ModuleCat.free ℝ).map (Types.coproductIso T).inv
          ((ModuleCat.free ℝ).map (singularSimplexSigmaEquiv X n).toIso.hom
            (simplexToChain ((singularSimplexSigmaEquiv X n).symm ⟨i, σ⟩) ℝ)))) = _
  rw [he, htypes, hfree]
  change evalIso.inv
      (Limits.Sigma.ι (fun i => H.obj (K i)) i (ModuleCat.freeMk σ)) =
    H.map (Limits.Sigma.ι K i) (ModuleCat.freeMk σ)
  exact heval

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma singularChainSigmaMap_comp_degreeIso_hom [Fintype ι] (n : ℕ) :
    (HomologicalComplex.eval (ModuleCat ℝ) (ComplexShape.down ℕ) n).map
        (singularChainSigmaMap X) ≫
      (singularChainSigmaDegreeIso X n).hom = 𝟙 _ := by
  let K := fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))
  let H := HomologicalComplex.eval (ModuleCat ℝ) (ComplexShape.down ℕ) n
  let evalIso := PreservesCoproduct.iso H K
  apply (cancel_epi evalIso.inv).1
  apply Sigma.hom_ext
  intro i
  have hi : Limits.Sigma.ι (fun i => H.obj (K i)) i ≫ evalIso.inv =
      H.map (Limits.Sigma.ι K i) := ι_comp_sigmaComparison H K i
  dsimp only [H, K] at hi ⊢
  simp only [Category.comp_id]
  rw [← Category.assoc, hi]
  change (Limits.Sigma.ι K i).f n ≫
      (singularChainSigmaMap X).f n ≫
        (singularChainSigmaDegreeIso X n).hom =
    (Limits.Sigma.ι K i).f n
  apply ModuleCat.free_hom_ext
  intro σ
  change singularChainSigmaDegreeEquiv X n
      ((singularChainSigmaMap X).f n
        ((Limits.Sigma.ι (fun i =>
          (singularChainComplex ℝ).obj (TopCat.of (X i))) i).f n
            (simplexToChain σ ℝ))) = _
  rw [singularChainSigmaMap_ι_simplex,
    singularChainSigmaDegreeEquiv_simplex]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma singularChainSigmaDegreeIso_hom_comp_map [Fintype ι] (n : ℕ) :
    (singularChainSigmaDegreeIso X n).hom ≫
      (HomologicalComplex.eval (ModuleCat ℝ) (ComplexShape.down ℕ) n).map
        (singularChainSigmaMap X) = 𝟙 _ := by
  apply ModuleCat.free_hom_ext
  intro τ
  rcases hτσ : singularSimplexSigmaEquiv X n τ with ⟨i, σ⟩
  have hτ : τ = (singularSimplexSigmaEquiv X n).symm ⟨i, σ⟩ := by
    rw [← hτσ]
    exact ((singularSimplexSigmaEquiv X n).symm_apply_apply τ).symm
  change (singularChainSigmaMap X).f n
      (singularChainSigmaDegreeEquiv X n (simplexToChain τ ℝ)) =
    simplexToChain τ ℝ
  rw [hτ, singularChainSigmaDegreeEquiv_simplex,
    singularChainSigmaMap_ι_simplex]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma singularChainSigmaDegreeIso_inv [Fintype ι] (n : ℕ) :
    (singularChainSigmaDegreeIso X n).inv =
      (HomologicalComplex.eval (ModuleCat ℝ) (ComplexShape.down ℕ) n).map
        (singularChainSigmaMap X) := by
  calc
    (singularChainSigmaDegreeIso X n).inv =
        inv (singularChainSigmaDegreeIso X n).hom :=
      (IsIso.inv_eq_of_hom_inv_id
        (singularChainSigmaDegreeIso X n).hom_inv_id).symm
    _ = _ := IsIso.inv_eq_of_hom_inv_id
      (singularChainSigmaDegreeIso_hom_comp_map X n)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def singularChainSigmaIso [Fintype ι] :
    (∐ fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))) ≅
      (singularChainComplex ℝ).obj (TopCat.of (Σ i, X i)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (singularChainSigmaDegreeIso X n).symm) (by
      intro i j hij
      change (singularChainSigmaDegreeIso X i).inv ≫
          ((singularChainComplex ℝ).obj (TopCat.of (Σ i, X i))).d i j =
        (∐ fun i => (singularChainComplex ℝ).obj (TopCat.of (X i))).d i j ≫
          (singularChainSigmaDegreeIso X j).inv
      rw [singularChainSigmaDegreeIso_inv,
        singularChainSigmaDegreeIso_inv]
      exact (singularChainSigmaMap X).comm i j)


end
end SingularExcision
end Submission
