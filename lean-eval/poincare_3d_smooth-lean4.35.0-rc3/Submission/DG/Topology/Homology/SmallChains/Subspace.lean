-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/SmallChains.lean, DifferentialGeometry/Topology/Homology/SmallChains/Subspace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SingularHomology.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/SmallChains.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology

universe u v w

namespace DifferentialGeometry.Homology

variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)


def smallSingularSimplices : (TopCat.toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i}
  map f σ h := by
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨Convexity.StdSimplex.map f.unop z, rfl⟩


theorem mem_smallSingularSimplices_iff {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (smallSingularSimplices X U).obj n ↔
      ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i := Iff.rfl

theorem smallSingularSimplices_eq_iSup_range :
    smallSingularSimplices X U =
      ⨆ i, SSet.Subcomplex.range
        (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
          C(U i, X)))) := by
  ext n σ
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
    Set.mem_range, mem_smallSingularSimplices_iff]
  constructor
  · rintro ⟨i, hi⟩
    let τ : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), U i) :=
      ⟨fun z ↦ ⟨X.toSSetObjEquiv n σ z, hi ⟨z, rfl⟩⟩,
        (X.toSSetObjEquiv n σ).continuous.subtype_mk _⟩
    refine ⟨i, ((TopCat.of (U i)).toSSetObjEquiv n).symm τ, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    ext z
    rfl
  · rintro ⟨i, τ, rfl⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (((TopCat.of (U i)).toSSetObjEquiv n) τ z).property


theorem smallSingularSimplices_le {κ : Type w} (V : κ → Set X)
    (hUV : ∀ i, ∃ j, U i ⊆ V j) :
    smallSingularSimplices X U ≤ smallSingularSimplices X V := by
  intro n σ hσ
  obtain ⟨i, hi⟩ := hσ
  obtain ⟨j, hj⟩ := hUV i
  exact ⟨j, hi.trans hj⟩


theorem smallSingularSimplices_eq_top (hU : ∃ i, U i = Set.univ) :
    smallSingularSimplices X U = ⊤ := by
  obtain ⟨i, hi⟩ := hU
  apply top_unique
  intro n σ _
  exact ⟨i, hi ▸ Set.subset_univ _⟩


theorem smallSingularSimplices_obj_zero (hU : ∀ x : X, ∃ i, x ∈ U i) :
    (smallSingularSimplices X U).obj (op ⦋0⦌) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro σ
  obtain ⟨i, hi⟩ := hU (X.toSSetObjEquiv _ σ default)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  simpa only [Subsingleton.elim z default] using hi

variable {X U} {Y : TopCat.{u}} {κ : Type w} {V : κ → Set Y}


def smallSingularSimplicesMap (f : X ⟶ Y)
    (hf : ∀ i, ∃ j, Set.MapsTo f (U i) (V j)) :
    (smallSingularSimplices X U : SSet) ⟶ smallSingularSimplices Y V where
  app n := ↾fun σ ↦ ⟨(TopCat.toSSet.map f).app n σ.val, by
    obtain ⟨i, hi⟩ := σ.property
    obtain ⟨j, hj⟩ := hf i
    refine ⟨j, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hj (hi ⟨z, rfl⟩)⟩
  naturality _ _ _ := by
    ext σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality _) σ.val


@[reassoc (attr := simp)]
theorem smallSingularSimplicesMap_ι (f : X ⟶ Y)
    (hf : ∀ i, ∃ j, Set.MapsTo f (U i) (V j)) :
    smallSingularSimplicesMap f hf ≫ (smallSingularSimplices Y V).ι =
      (smallSingularSimplices X U).ι ≫ TopCat.toSSet.map f := rfl

variable (X U) {k : Type u} [Ring k] (R : ModuleCat.{u} k)


def smallChainMap :
    (smallSingularSimplices X U : SSet).chainComplex R ⟶
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj X :=
  SSet.chainComplexMap (smallSingularSimplices X U).ι R


@[reassoc (attr := simp)]
theorem ι_smallChainMap_f {n : ℕ}
    (σ : (smallSingularSimplices X U : SSet) _⦋n⦌) :
    (smallSingularSimplices X U : SSet).ιChainComplex σ ≫ (smallChainMap X U R).f n =
      (TopCat.toSSet.obj X).ιChainComplex σ.val :=
  SSet.ι_chainComplexMap_f _ _ _ R σ

private def smallChainProjection (n : ℕ) :
    (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj X).X n ⟶
      ((smallSingularSimplices X U : SSet).chainComplex R).X n := by
  classical
  exact Sigma.desc (fun σ ↦ if hσ : σ ∈ (smallSingularSimplices X U).obj (op ⦋n⦌)
    then (smallSingularSimplices X U : SSet).ιChainComplex ⟨σ, hσ⟩ else 0)

private theorem smallChainMap_projection (n : ℕ) :
    (smallChainMap X U R).f n ≫ smallChainProjection X U R n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_smallChainMap_f]
  change Sigma.ι _ σ.val ≫ Sigma.desc _ = _
  rw [Sigma.ι_comp_desc]
  simp only [dite_eq_left σ.property, Category.comp_id]
  rfl


theorem mono_smallChainMap_f (n : ℕ) : Mono ((smallChainMap X U R).f n) := by
  have : IsSplitMono ((smallChainMap X U R).f n) :=
    IsSplitMono.mk' ⟨smallChainProjection X U R n, smallChainMap_projection X U R n⟩
  infer_instance


theorem mono_smallChainMap : Mono (smallChainMap X U R) :=
  HomologicalComplex.mono_of_mono_f _ (mono_smallChainMap_f X U R)


theorem isIso_smallChainMap_f_zero (hU : ∀ x : X, ∃ i, x ∈ U i) :
    IsIso ((smallChainMap X U R).f 0) := by
  refine ⟨⟨smallChainProjection X U R 0, smallChainMap_projection X U R 0, ?_⟩⟩
  apply SSet.chainComplex_hom_ext
  intro σ
  have hσ : σ ∈ (smallSingularSimplices X U).obj (op ⦋0⦌) := by
    rw [smallSingularSimplices_obj_zero X U hU]
    exact Set.mem_univ _
  change Sigma.ι _ σ ≫ (Sigma.desc _ ≫ _) = _
  rw [← Category.assoc, Sigma.ι_comp_desc]
  simp only [dite_eq_left hσ]
  exact (ι_smallChainMap_f X U R ⟨σ, hσ⟩).trans (Category.comp_id _).symm


theorem smallChainMap_naturality (f : X ⟶ Y)
    (hf : ∀ i, ∃ j, Set.MapsTo f (U i) (V j)) :
    SSet.chainComplexMap (smallSingularSimplicesMap f hf) R ≫ smallChainMap Y V R =
      smallChainMap X U R ≫
        ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map f := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, ← Functor.map_comp, smallSingularSimplicesMap_ι]


def smallChainRefinement {κ : Type w} (V : κ → Set X)
    (hUV : ∀ i, ∃ j, U i ⊆ V j) :
    (smallSingularSimplices X U : SSet).chainComplex R ⟶
      (smallSingularSimplices X V : SSet).chainComplex R :=
  SSet.chainComplexMap
    (SSet.Subcomplex.homOfLE (smallSingularSimplices_le X U V hUV)) R


@[reassoc (attr := simp)]
theorem smallChainRefinement_smallChainMap {κ : Type w} (V : κ → Set X)
    (hUV : ∀ i, ∃ j, U i ⊆ V j) :
    smallChainRefinement X U R V hUV ≫ smallChainMap X V R = smallChainMap X U R := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ = _
  rw [← Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
  rfl

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallChains.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SmallChains/Subspace.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u

namespace DifferentialGeometry.Homology

variable (X : TopCat.{u}) (s : Set X)

local notation "A" => smallSingularSimplices X (fun _ : Unit ↦ s)
local notation "j" => TopCat.toSSet.map (TopCat.ofHom
  (ContinuousMap.mk Subtype.val (continuous_subtype_val : Continuous (Subtype.val : s → X))))


def singularSubspaceEquiv (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of s)).obj n ≃ (A : SSet).obj n where
  toFun σ := ⟨(j).app n σ, by
    refine ⟨(), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (((TopCat.of s).toSSetObjEquiv n) σ z).property⟩
  invFun σ := ((TopCat.of s).toSSetObjEquiv n).symm
    ⟨fun z ↦ ⟨X.toSSetObjEquiv n σ.val z, σ.property.choose_spec ⟨z, rfl⟩⟩,
      (X.toSSetObjEquiv n σ.val).continuous.subtype_mk _⟩
  left_inv σ := by
    apply ((TopCat.of s).toSSetObjEquiv n).injective
    ext z
    rfl
  right_inv σ := by
    apply Subtype.ext
    apply (X.toSSetObjEquiv n).injective
    ext z
    rfl


def singularSubspaceIso : TopCat.toSSet.obj (TopCat.of s) ≅ (A : SSet) :=
  NatIso.ofComponents (fun n ↦ (singularSubspaceEquiv X s n).toIso) (by
    intro n m f
    ext σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((j).naturality f) σ)


@[reassoc (attr := simp)]
theorem singularSubspaceIso_hom_ι :
    (singularSubspaceIso X s).hom ≫ (A).ι = (j) := rfl


@[reassoc (attr := simp)]
theorem singularSubspaceIso_inv_inclusion :
    (singularSubspaceIso X s).inv ≫ (j) = (A).ι := by
  rw [← singularSubspaceIso_hom_ι X s, Iso.inv_hom_id_assoc]

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


def singularSubspaceChainIso :
    (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj (TopCat.of s)) ≅
      (A : SSet).chainComplex R :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).mapIso (singularSubspaceIso X s)


@[reassoc]
theorem ι_singularSubspaceChainIso_hom_f {n : ℕ}
    (σ : TopCat.toSSet.obj (TopCat.of s) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of s)).ιChainComplex σ ≫
        (singularSubspaceChainIso X s R).hom.f n =
      (A : SSet).ιChainComplex (singularSubspaceEquiv X s (op ⦋n⦌) σ) :=
  SSet.ι_chainComplexMap_f _ _ _ R σ


@[reassoc]
theorem ι_singularSubspaceChainIso_inv_f {n : ℕ} (σ : (A : SSet) _⦋n⦌) :
    (A : SSet).ιChainComplex σ ≫ (singularSubspaceChainIso X s R).inv.f n =
      (TopCat.toSSet.obj (TopCat.of s)).ιChainComplex
        ((singularSubspaceEquiv X s (op ⦋n⦌)).symm σ) :=
  SSet.ι_chainComplexMap_f _ _ _ R σ

@[reassoc (attr := simp)]
theorem singularSubspaceChainIso_hom_inclusion :
    (singularSubspaceChainIso X s R).hom ≫ smallChainMap X (fun _ : Unit ↦ s) R =
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X))) := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, singularSubspaceIso_hom_ι]


@[reassoc (attr := simp)]
theorem singularSubspaceChainIso_inv_inclusion :
    (singularSubspaceChainIso X s R).inv ≫
        ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X))) =
      smallChainMap X (fun _ : Unit ↦ s) R := by
  rw [← singularSubspaceChainIso_hom_inclusion X s R, Iso.inv_hom_id_assoc]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallChains/Subspace.lean ======
