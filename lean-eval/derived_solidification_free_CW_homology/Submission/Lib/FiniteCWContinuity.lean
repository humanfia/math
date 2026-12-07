-- Adapted from: here:o011
import Submission.Lib.CWSubcomplex
import Submission.Lib.ExactColimitHomology

set_option linter.unusedVariables false

noncomputable section

namespace Submission.Lib.FiniteCWContinuity

open Set Topology CategoryTheory Limits

universe u

variable {X : Type u} [TopologicalSpace X] [hX : T2Space X] {C : Set X} [Topology.CWComplex C]

/-- The set of cells in a subcomplex, with dimensions bundled. -/
def subcomplexSupport (E : Topology.CWComplex.Subcomplex C) :
    Set (Σ n, Topology.RelCWComplex.cell C n) := {a | a.2 ∈ E.I a.1}

/-- Finite subcomplexes of a fixed CW structure, forming a small ordered type. -/
def FiniteSubcomplex (C : Set X) [Topology.CWComplex C] :=
  {E : Topology.CWComplex.Subcomplex C // (subcomplexSupport E).Finite}

scoped instance : PartialOrder (FiniteSubcomplex C) :=
  inferInstanceAs (PartialOrder {E : Topology.CWComplex.Subcomplex C // _})

/-- The empty subcomplex. -/
def emptySubcomplex : Topology.CWComplex.Subcomplex C where
  carrier := ∅
  I _ := ∅
  closed' := isClosed_empty
  union' := by simp

/-- The union of two subcomplexes. -/
def unionSubcomplex (E F : Topology.CWComplex.Subcomplex C) :
    Topology.CWComplex.Subcomplex C where
  carrier := (E : Set X) ∪ F
  I n := E.I n ∪ F.I n
  closed' := E.closed.union F.closed
  union' := by
    change _ = E.carrier ∪ F.carrier
    rw [← E.union', ← F.union']
    ext x
    simp only [empty_union, mem_iUnion, Subtype.exists, mem_union, exists_prop]
    aesop

scoped instance : Nonempty (FiniteSubcomplex C) :=
  ⟨⟨emptySubcomplex, by
    change (∅ : Set (Σ n, Topology.RelCWComplex.cell C n)).Finite
    exact finite_empty⟩⟩

scoped instance : SemilatticeSup (FiniteSubcomplex C) where
  sup E F := ⟨unionSubcomplex E.1 F.1, E.2.union F.2⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset

/-- Finiteness in the ambient CW structure. -/
theorem FiniteSubcomplex.finite (E : FiniteSubcomplex C) :
    Topology.CWComplex.Finite (E.1 : Set X) := by
  apply Topology.CWComplex.finite_of_finite_cells
  have : Finite (subcomplexSupport E.1) := E.2.to_subtype
  apply Finite.of_injective
    (fun a : Σ n, Topology.RelCWComplex.cell (E.1 : Set X) n =>
      (⟨⟨a.1, a.2.1⟩, a.2.2⟩ : subcomplexSupport E.1))
  intro a b h
  exact (Function.injective_id.sigma_map (fun _ => Subtype.val_injective))
    (congrArg Subtype.val h)

/-- Regard any subcomplex finite in Mathlib's sense as an element of the indexing type. -/
def finiteSubcomplexOfFinite (E : Topology.CWComplex.Subcomplex C)
    (hE : Topology.CWComplex.Finite (E : Set X)) : FiniteSubcomplex C := by
  letI := hE
  have : Finite (Σ n, Topology.RelCWComplex.cell (E : Set X) n) :=
    Topology.CWComplex.finite_cells_of_finite (C := (E : Set X))
  refine ⟨E, ?_⟩
  have h : (range (fun a : Σ n, Topology.RelCWComplex.cell (E : Set X) n =>
      (⟨a.1, a.2.1⟩ : Σ n, Topology.RelCWComplex.cell C n))).Finite := finite_range _
  convert h using 1
  ext ⟨n, i⟩
  simp only [subcomplexSupport, mem_ofPred_eq, mem_range, Sigma.exists]
  constructor
  · intro hi
    exact ⟨n, ⟨i, hi⟩, rfl⟩
  · rintro ⟨m, j, h⟩
    cases h
    exact j.2

/-- The underlying topological diagram of finite subcomplexes. -/
def finiteSubcomplexDiagram (C : Set X) [Topology.CWComplex C] :
    FiniteSubcomplex C ⥤ TopCat.{u} where
  obj E := TopCat.of (E.1 : Set X)
  map {E F} f := TopCat.ofHom ⟨Set.inclusion (leOfHom f), continuous_inclusion _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion cocone into the ambient space. -/
def finiteSubcomplexCocone (C : Set X) [Topology.CWComplex C] :
    Cocone (finiteSubcomplexDiagram C) where
  pt := TopCat.of X
  ι :=
    { app E := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality _ _ _ := rfl }

/-- Finite subcomplexes as objects of the category of Hausdorff CW spaces. -/
def finiteSubcomplexCWDiagram (C : Set X) [Topology.CWComplex C] :
    FiniteSubcomplex C ⥤ LightCondensed.Solid.CWTopCat where
  obj E := ⟨TopCat.of (E.1 : Set X), inferInstance,
    ⟨Submission.Lib.CWSubcomplex.intrinsicCWComplex⟩⟩
  map f := ObjectProperty.homMk ((finiteSubcomplexDiagram C).map f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every object of the finite-subcomplex diagram admits a finite CW structure. -/
theorem finiteSubcomplexCWDiagram_finite (E : FiniteSubcomplex C) :
    ∃ c : Topology.CWComplex
        (univ : Set ((finiteSubcomplexCWDiagram C).obj E).obj),
      letI := c
      Topology.CWComplex.Finite (univ : Set ((finiteSubcomplexCWDiagram C).obj E).obj) := by
  let := E.finite
  exact ⟨Submission.Lib.CWSubcomplex.intrinsicCWComplex,
    Submission.Lib.CWSubcomplex.intrinsicCWComplex_finite⟩

/-- A compact map into the CW complex factors through a finite subcomplex. -/
theorem exists_factor_through_finiteSubcomplex {T : Type u} [TopologicalSpace T]
    [CompactSpace T] (f : C(T, X)) (hf : range f ⊆ C) :
    ∃ (E : FiniteSubcomplex C) (g : C(T, (E.1 : Set X))),
      (finiteSubcomplexCocone C).ι.app E ∘ g = f := by
  obtain ⟨E, hE, hfE⟩ :=
    Submission.Lib.CWCompactness.exists_finite_subcomplex_containing_compact
      (isCompact_range f.continuous) hf
  refine ⟨finiteSubcomplexOfFinite E hE,
    ⟨fun t => ⟨f t, hfE (mem_range_self t)⟩, f.continuous.subtype_mk _⟩, ?_⟩
  rfl

include hX in
/-- Maps from a compact space into a CW space are the filtered colimit of maps
into its finite subcomplexes. This uses the actual inclusion maps. -/
def finiteSubcomplexMapCoconeIsColimit [Topology.CWComplex (univ : Set X)]
    (T : TopCat.{u}) [CompactSpace T] :
    IsColimit ((coyoneda.obj (Opposite.op T)).mapCocone
      (finiteSubcomplexCocone (univ : Set X))) := by
  apply Types.FilteredColimit.isColimitOf'
  · intro f
    change (T ⟶ TopCat.of X) at f
    obtain ⟨E, g, hg⟩ := exists_factor_through_finiteSubcomplex (C := (univ : Set X))
      f.hom (subset_univ _)
    refine ⟨E, TopCat.ofHom g, ?_⟩
    change f = TopCat.ofHom g ≫ (finiteSubcomplexCocone (univ : Set X)).ι.app E
    ext t
    exact (congrFun hg t).symm
  · intro E f g h
    change (T ⟶ TopCat.of (E.1 : Set X)) at f g
    have hfg : f = g := by
      ext t
      exact congrArg (fun k : T ⟶ TopCat.of X => k t) h
    exact ⟨E, 𝟙 E, congrArg _ hfg⟩

include hX in
/-- The light condensed set of a CW space is the colimit of its finite subcomplexes. -/
def finiteSubcomplexLightCondSetCoconeIsColimit
    [Topology.CWComplex (univ : Set X)] :
    IsColimit (topCatToLightCondSet.mapCocone
      (finiteSubcomplexCocone (univ : Set X))) := by
  apply isColimitOfReflects (sheafToPresheaf _ _)
  apply evaluationJointlyReflectsColimits
  intro T
  apply Types.FilteredColimit.isColimitOf'
  · intro f
    change C(T.unop, X) at f
    obtain ⟨E, g, hg⟩ := exists_factor_through_finiteSubcomplex (C := (univ : Set X))
      f (subset_univ _)
    refine ⟨E, g, ?_⟩
    change f = _
    ext t
    exact (congrFun hg t).symm
  · intro E f g h
    change C(T.unop, (E.1 : Set X)) at f g
    have hfg : f = g := by
      ext t
      exact congrArg (fun k : C(T.unop, X) => k t) h
    exact ⟨E, 𝟙 E, congrArg _ hfg⟩

include hX in
/-- The singular simplicial set of a CW space is the colimit of those of finite subcomplexes. -/
def finiteSubcomplexSingularSetCoconeIsColimit
    [Topology.CWComplex (univ : Set X)] :
    IsColimit (TopCat.toSSet.mapCocone
      (finiteSubcomplexCocone (univ : Set X))) := by
  apply evaluationJointlyReflectsColimits
  intro n
  letI : CompactSpace (SimplexCategory.toTop.{u}.obj n.unop) := by
    change CompactSpace (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))))
    infer_instance
  change IsColimit (((coyoneda.obj (Opposite.op (SimplexCategory.toTop.{u}.obj n.unop))) ⋙
    uliftFunctor.{0}).mapCocone (finiteSubcomplexCocone (univ : Set X)))
  exact isColimitOfPreserves uliftFunctor
    (finiteSubcomplexMapCoconeIsColimit (SimplexCategory.toTop.{u}.obj n.unop))

/-- Free light condensed abelian groups on a CW space form the same filtered colimit. -/
def finiteSubcomplexFreeCoconeIsColimit {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] :
    IsColimit (LightCondensed.Solid.freeLightCondAbOfTopFunctor.mapCocone
      (finiteSubcomplexCocone (univ : Set X))) :=
  isColimitOfPreserves (LightCondensed.free ℤ) finiteSubcomplexLightCondSetCoconeIsColimit


open LightCondensed.Solid Submission.Lib.ExactColimitHomology

variable {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]

/-- The singular-chain cocone on finite subcomplexes is a colimit, degree by degree. -/
def finiteSubcomplexSingularComplexCoconeIsColimit :
    IsColimit (singularChainsLightCondAbComplexFunctor.mapCocone
      (finiteSubcomplexCocone (Set.univ : Set X))) := by
  letI : PreservesColimitsOfSize.{0,0}
      (LightCondensed.discrete (ModuleCat ℤ)) :=
    (LightCondensed.discreteUnderlyingAdj (ModuleCat ℤ)).leftAdjoint_preservesColimits
  change IsColimit ((ComplexShape.embeddingDownNat.extendFunctor LightCondAb).mapCocone
    (((LightCondensed.discrete (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).mapCocone
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ))).mapCocone (finiteSubcomplexCocone (Set.univ : Set X)))))
  apply isColimitExtendMapCocone ComplexShape.embeddingDownNat
  apply isColimitOfPreserves
    ((LightCondensed.discrete (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ))
  exact isColimitSimplicialChainsMapCocone finiteSubcomplexSingularSetCoconeIsColimit
    (ModuleCat.of ℤ ℤ)

/-- Singular homology has the canonical filtered-colimit cocone on finite subcomplexes. -/
def finiteSubcomplexSingularHomologyCoconeIsColimit (n : ℤ) :
    IsColimit ((singularChainsLightCondAbDerivedFunctor ⋙
      DerivedCategory.homologyFunctor LightCondAb n).mapCocone
        (finiteSubcomplexCocone (Set.univ : Set X))) := by
  let h := isColimitHomologyMapCocone (finiteSubcomplexSingularComplexCoconeIsColimit (X := X)) n
  exact IsColimit.mapCoconeEquiv
    (Functor.isoWhiskerLeft singularChainsLightCondAbComplexFunctor
      (DerivedCategory.homologyFunctorFactors LightCondAb n).symm) h

end Submission.Lib.FiniteCWContinuity
