import Submission.SingularExcision.Relative
import Submission.RelativeSingular

/-!
# Comparison with Mathlib singular chains

This file identifies the concrete `Finsupp` singular complex used by the subdivision
construction with Mathlib’s coproduct-based singular complex.
-/

namespace Submission.SingularExcision
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def sigmaConstToFree (R : Type u) [CommRing R] (ι : Type u) :
    (∐ fun _ : ι => ModuleCat.of R R) ⟶ (ModuleCat.free R).obj ι :=
  Sigma.desc fun i => (ModuleCat.ofHom
    (LinearMap.toSpanSingleton R ((ModuleCat.free R).obj ι) (ModuleCat.freeMk i)) :
      ModuleCat.of R R ⟶ (ModuleCat.free R).obj ι)

@[reassoc]
lemma ι_sigmaConstToFree (R : Type u) [CommRing R] (ι : Type u) (i : ι) :
    Sigma.ι (fun _ : ι => ModuleCat.of R R) i ≫ sigmaConstToFree R ι =
      (ModuleCat.ofHom
        (LinearMap.toSpanSingleton R ((ModuleCat.free R).obj ι) (ModuleCat.freeMk i)) :
          ModuleCat.of R R ⟶ (ModuleCat.free R).obj ι) := by
  apply Sigma.ι_desc

noncomputable def freeToSigmaConst (R : Type u) [CommRing R] (ι : Type u) :
    (ModuleCat.free R).obj ι ⟶ (∐ fun _ : ι => ModuleCat.of R R) :=
  ModuleCat.freeDesc (↾fun i =>
    Sigma.ι (fun _ : ι => ModuleCat.of R R) i (1 : R))

@[simp]
lemma freeToSigmaConst_freeMk (R : Type u) [CommRing R] (ι : Type u) (i : ι) :
    freeToSigmaConst R ι (ModuleCat.freeMk i) =
      Sigma.ι (fun _ : ι => ModuleCat.of R R) i (1 : R) := by
  apply ModuleCat.freeDesc_apply

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def sigmaConstFreeIso (R : Type u) [CommRing R] (ι : Type u) :
    (∐ fun _ : ι => ModuleCat.of R R) ≅ (ModuleCat.free R).obj ι where
  hom := sigmaConstToFree R ι
  inv := freeToSigmaConst R ι
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, ι_sigmaConstToFree]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change freeToSigmaConst R ι (r • ModuleCat.freeMk i) = _
    rw [map_smul, freeToSigmaConst_freeMk]
    change r • Sigma.ι (fun _ : ι => ModuleCat.of R R) i (1 : R) = _
    rw [← map_smul]
    simp
  inv_hom_id := by
    apply ModuleCat.free_hom_ext
    intro i
    change sigmaConstToFree R ι (freeToSigmaConst R ι (ModuleCat.freeMk i)) =
      ModuleCat.freeMk i
    rw [freeToSigmaConst_freeMk]
    have h := ConcreteCategory.congr_hom (ι_sigmaConstToFree R ι i) (1 : R)
    simpa [ModuleCat.hom_comp, LinearMap.toSpanSingleton_apply] using h

open AlgebraicTopology Simplicial
open Submission.RelativeSingular

def singularSimplexToChain {X : TopCat} {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    ((singularChainComplex ℝ).obj X).X n :=
  ModuleCat.freeMk σ

lemma singularSimplexToChain_d {X : TopCat} {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n + 1⦌)) :
    (((singularChainComplex ℝ).obj X).d (n + 1) n).hom
        (singularSimplexToChain σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        singularSimplexToChain ((TopCat.toSSet.obj X).δ i σ) := by
  exact singularChainComplex_differential_desc ℝ σ

noncomputable def singularChainObjectIso (X : TopCat) (n : ℕ) :
    (RealSingularChainComplex X).X n ≅
      ((singularChainComplex ℝ).obj X).X n :=
  sigmaConstFreeIso ℝ
    ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma singularChainObjectIso_hom_ι_apply_one (X : TopCat) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    (singularChainObjectIso X n).hom.hom
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom (1 : ℝ)) =
      singularSimplexToChain σ := by
  change (sigmaConstToFree ℝ
      ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌))).hom
      ((Sigma.ι
        (fun _ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌) => ModuleCat.of ℝ ℝ)
        σ).hom 1) = ModuleCat.freeMk σ
  have h := ConcreteCategory.congr_hom
    (ι_sigmaConstToFree ℝ
      ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) σ) (1 : ℝ)
  simpa [ModuleCat.hom_comp, LinearMap.toSpanSingleton_apply] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def singularChainComplexIso (X : TopCat) :
    RealSingularChainComplex X ≅ (singularChainComplex ℝ).obj X :=
  HomologicalComplex.Hom.isoOfComponents (singularChainObjectIso X) (by
    intro i j hij
    rw [ComplexShape.down_Rel] at hij
    subst i
    apply Sigma.hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (((singularChainComplex ℝ).obj X).d (j + 1) j).hom
        ((singularChainObjectIso X (j + 1)).hom.hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1)) =
      (singularChainObjectIso X j).hom.hom
        (((RealSingularChainComplex X).d (j + 1) j).hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1))
    rw [singularChainObjectIso_hom_ι_apply_one, singularSimplexToChain_d]
    have hd := ConcreteCategory.congr_hom
      (SSet.ιChainComplex_d (TopCat.toSSet.obj X) (ModuleCat.of ℝ ℝ) σ) (1 : ℝ)
    change (((RealSingularChainComplex X).d (j + 1) j).hom
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1)) = _ at hd
    rw [hd]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
      LinearMap.smul_apply, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro k _
    rw [singularChainObjectIso_hom_ι_apply_one])

lemma singularChainComplex_map_singularSimplexToChain
    {X Y : TopCat} (f : X ⟶ Y) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    (((singularChainComplex ℝ).map f).f n).hom (singularSimplexToChain σ) =
      singularSimplexToChain
        (((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) σ) := by
  exact singularChainComplex_map ℝ n f σ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def singularChainFunctorIso :
    RealSingularChainFunctor ≅ singularChainComplex ℝ :=
  NatIso.ofComponents singularChainComplexIso (by
    intro X Y f
    apply HomologicalComplex.Hom.ext
    funext n
    apply Sigma.hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (singularChainObjectIso Y n).hom.hom
        (((RealSingularChainFunctor.map f).f n).hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1)) =
      (((singularChainComplex ℝ).map f).f n).hom
        ((singularChainObjectIso X n).hom.hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1))
    rw [singularChainObjectIso_hom_ι_apply_one,
      singularChainComplex_map_singularSimplexToChain]
    have hm := ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
        (TopCat.toSSet.map f) (ModuleCat.of ℝ ℝ) σ) (1 : ℝ)
    change (((RealSingularChainFunctor.map f).f n).hom
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1)) = _ at hm
    rw [hm, singularChainObjectIso_hom_ι_apply_one])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The arrow of Mathlib singular complexes associated to a topological pair agrees with the
arrow of concrete singular complexes. -/
noncomputable def pairChainArrowIso (P : TopPair) :
    Arrow.mk (pairChainMap P) ≅
      Arrow.mk ((singularChainComplex ℝ).map P.map) :=
  Arrow.isoMk (singularChainComplexIso P.snd)
    (singularChainComplexIso P.fst)
    (singularChainFunctorIso.hom.naturality P.map).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The relative singular complex used by the Morse development agrees with the concrete
relative singular complex used by subdivision. -/
noncomputable def relativeSingularChainComplexIso (P : TopPair) :
    relativeSingularChainComplex P ≅
      (singularChainComplexOfPair ℝ).obj (Arrow.mk P.map) :=
  (CategoryTheory.Limits.coker (ChainComplex (ModuleCat.{0} ℝ) ℕ)).mapIso
    (pairChainArrowIso P)

end

end Submission.SingularExcision
