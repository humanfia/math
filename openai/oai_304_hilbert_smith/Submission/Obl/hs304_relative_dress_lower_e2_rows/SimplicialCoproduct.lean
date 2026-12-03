/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/SimplicialCoproduct.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Submission.Obl.hs304_doldkan_homology_sequential_colimits.SimplicialColimits

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {J : Type} (X : J → SSet.{0})

/-- The degreewise disjoint union of a family of simplicial sets. -/
def sigmaSSet : SSet.{0} where
  obj n := Σ j, (X j).obj n
  map f := TypeCat.ofHom (fun x => ⟨x.1, (X x.1).map f x.2⟩)
  map_id n := by
    apply ConcreteCategory.hom_ext
    rintro ⟨j, x⟩
    change (⟨j, (X j).map (𝟙 n) x⟩ : Σ j, (X j).obj n) = ⟨j, x⟩
    rw [(X j).map_id]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨j, x⟩
    change (⟨j, (X j).map (f ≫ g) x⟩ : Σ j, (X j).obj _) =
      ⟨j, (X j).map g ((X j).map f x)⟩
    rw [(X j).map_comp]
    rfl

/-- Inclusion of one simplicial set into the degreewise disjoint union. -/
def sigmaSSetι (j : J) : X j ⟶ sigmaSSet X where
  app n := TypeCat.ofHom (fun (x : (X j).obj n) => (⟨j, x⟩ : (sigmaSSet X).obj n))
  naturality _ _ _ := by ext x; rfl

/-- The disjoint-union cofan of simplicial sets. -/
def sigmaSSetCofan : Cofan X := Cofan.mk (sigmaSSet X) (sigmaSSetι X)

/-- Degreewise disjoint union is the categorical coproduct of simplicial sets. -/
def isColimitSigmaSSetCofan : IsColimit (sigmaSSetCofan X) where
  desc s :=
    { app n := TypeCat.ofHom (fun x => (s.ι.app ⟨x.1⟩).app n x.2)
      naturality n m f := by
        ext ⟨j, x⟩
        exact ConcreteCategory.congr_hom ((s.ι.app ⟨j⟩).naturality f) x }
  fac s j := by
    rcases j with ⟨j⟩
    ext n x
    rfl
  uniq s m hm := by
    ext n ⟨j, x⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm ⟨j⟩) n) x

/-- Apply a family of simplicial maps in the summands of the disjoint union. -/
def sigmaSSetMap {Y : J → SSet.{0}} (f : ∀ j, X j ⟶ Y j) :
    sigmaSSet X ⟶ sigmaSSet Y where
  app n := TypeCat.ofHom (fun x => ⟨x.1, (f x.1).app n x.2⟩)
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨j, x⟩
    change (⟨j, (f j).app m ((X j).map g x)⟩ : Σ j, (Y j).obj m) =
      ⟨j, (Y j).map g ((f j).app n x)⟩
    congr 1
    exact ConcreteCategory.congr_hom ((f j).naturality g) x

theorem sigmaSSetι_comp_map {Y : J → SSet.{0}} (f : ∀ j, X j ⟶ Y j) (j : J) :
    sigmaSSetι X j ≫ sigmaSSetMap X f = f j ≫ sigmaSSetι Y j := by
  ext n x
  rfl

/-- A family of simplicial maps may also change the summand index. -/
def sigmaSSetReindexMap {J' : Type} (Y : J' → SSet.{0}) (a : J → J')
    (f : ∀ j, X j ⟶ Y (a j)) : sigmaSSet X ⟶ sigmaSSet Y :=
  (isColimitSigmaSSetCofan X).desc
    (Cofan.mk (sigmaSSet Y) (fun j => f j ≫ sigmaSSetι Y (a j)))

theorem sigmaSSetι_comp_reindex {J' : Type} (Y : J' → SSet.{0}) (a : J → J')
    (f : ∀ j, X j ⟶ Y (a j)) (j : J) :
    sigmaSSetι X j ≫ sigmaSSetReindexMap X Y a f = f j ≫ sigmaSSetι Y (a j) :=
  (isColimitSigmaSSetCofan X).fac _ ⟨j⟩

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
  (M : C)

/-- The inclusions into disjoint union induce a cofan of chain complexes. -/
def sigmaSSetChainCofan : Cofan (fun j => (X j).chainComplex M) :=
  Cofan.mk ((sigmaSSet X).chainComplex M)
    (fun j => SSet.chainComplexMap (sigmaSSetι X j) M)

/-- Free simplicial chains preserve the disjoint-union coproduct. -/
def isColimitSigmaSSetChainCofan : IsColimit (sigmaSSetChainCofan X M) := by
  letI := Submission.Obl.hs304_doldkan_homology_sequential_colimits.simplicialChainsPreservesColimits
    (J := Discrete J) M
  exact isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor C).obj M) X
    (sigmaSSetι X) (isColimitSigmaSSetCofan X)

/-- The chains of a disjoint union identify with the coproduct of the
individual simplicial chain complexes. -/
def sigmaSSetChainIso :
    (sigmaSSet X).chainComplex M ≅ ∐ (fun j => (X j).chainComplex M) :=
  (isColimitSigmaSSetChainCofan X M).coconePointUniqueUpToIso
    (coproductIsCoproduct _)

variable [AB4OfSize.{0} C]

/-- The canonical inclusions of homology of the summands. -/
def sigmaSSetHomologyCofan (t : ℕ) : Cofan (fun j => (X j).homology M t) :=
  Cofan.mk ((sigmaSSet X).homology M t)
    (fun j => SSet.homologyMap (sigmaSSetι X j) M t)

/-- Exact coproducts let simplicial homology preserve the disjoint-union cofan. -/
def isColimitSigmaSSetHomologyCofan (t : ℕ) :
    IsColimit (sigmaSSetHomologyCofan X M t) := by
  letI := Submission.Obl.hs304_doldkan_homology_sequential_colimits.simplicialHomologyPreservesColimits
    (J := Discrete J) M t
  exact isColimitCofanMkObjOfIsColimit (SSet.homologyFunctor M t) X
    (sigmaSSetι X) (isColimitSigmaSSetCofan X)

/-- Homology of the disjoint union is the coproduct of the individual homology objects. -/
def sigmaSSetHomologyIso (t : ℕ) :
    (sigmaSSet X).homology M t ≅ ∐ (fun j => (X j).homology M t) :=
  (isColimitSigmaSSetHomologyCofan X M t).coconePointUniqueUpToIso
    (coproductIsCoproduct _)

/-- The coproduct homology comparison respects each individual summand. -/
theorem sigmaSSetHomologyIso_ι (t : ℕ) (j : J) :
    SSet.homologyMap (sigmaSSetι X j) M t ≫ (sigmaSSetHomologyIso X M t).hom =
      Sigma.ι (fun j => (X j).homology M t) j :=
  (isColimitSigmaSSetHomologyCofan X M t).comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct _) ⟨j⟩

/-- The coproduct homology comparison is natural even when the map changes
the summand index, as horizontal faces do for section spaces. -/
theorem sigmaSSetHomologyIso_naturality {J' : Type} (Y : J' → SSet.{0})
    (a : J → J') (f : ∀ j, X j ⟶ Y (a j)) (t : ℕ) :
    SSet.homologyMap (sigmaSSetReindexMap X Y a f) M t ≫
        (sigmaSSetHomologyIso Y M t).hom =
      (sigmaSSetHomologyIso X M t).hom ≫
        Sigma.map' a (fun j => SSet.homologyMap (f j) M t) := by
  apply (isColimitSigmaSSetHomologyCofan X M t).hom_ext
  rintro ⟨j⟩
  change SSet.homologyMap (sigmaSSetι X j) M t ≫
      (SSet.homologyMap (sigmaSSetReindexMap X Y a f) M t ≫
        (sigmaSSetHomologyIso Y M t).hom) =
    SSet.homologyMap (sigmaSSetι X j) M t ≫
      ((sigmaSSetHomologyIso X M t).hom ≫
        Sigma.map' a (fun j => SSet.homologyMap (f j) M t))
  rw [← SSet.homologyMap_comp_assoc, sigmaSSetι_comp_reindex,
    SSet.homologyMap_comp_assoc, sigmaSSetHomologyIso_ι,
    ← Category.assoc, sigmaSSetHomologyIso_ι, Sigma.ι_comp_map']

private theorem isIso_of_cofan_square {A D : J → C} {P Q : C}
    (i : ∀ j, A j ⟶ P) (k : ∀ j, D j ⟶ Q)
    (hP : IsColimit (Cofan.mk P i)) (hQ : IsColimit (Cofan.mk Q k))
    (a : ∀ j, A j ⟶ D j) [∀ j, IsIso (a j)] (f : P ⟶ Q)
    (hf : ∀ j, i j ≫ f = a j ≫ k j) : IsIso f := by
  let g : Q ⟶ P := hQ.desc (Cofan.mk P (fun j => inv (a j) ≫ i j))
  have hg (j : J) : k j ≫ g = inv (a j) ≫ i j := hQ.fac _ ⟨j⟩
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply hP.hom_ext
    rintro ⟨j⟩
    change i j ≫ (f ≫ g) = i j ≫ 𝟙 P
    rw [← Category.assoc, hf, Category.assoc, hg]
    simp
  · apply hQ.hom_ext
    rintro ⟨j⟩
    change k j ≫ (g ≫ f) = k j ≫ 𝟙 Q
    rw [← Category.assoc, hg, Category.assoc, hf]
    simp

/-- A disjoint union of simplicial maps that are isomorphisms on homology
in one degree is again an isomorphism in that degree. -/
theorem sigmaSSetHomologyMap_isIso {Y : J → SSet.{0}} (t : ℕ)
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, IsIso (SSet.homologyMap (f j) M t)) :
    IsIso (SSet.homologyMap (sigmaSSetMap X f) M t) := by
  haveI (j : J) : IsIso (SSet.homologyMap (f j) M t) := hf j
  apply isIso_of_cofan_square
    (fun j => SSet.homologyMap (sigmaSSetι X j) M t)
    (fun j => SSet.homologyMap (sigmaSSetι Y j) M t)
    (isColimitSigmaSSetHomologyCofan X M t)
    (isColimitSigmaSSetHomologyCofan Y M t)
    (fun j => SSet.homologyMap (f j) M t)
  intro j
  simpa only [SSet.homologyMap_comp] using
    congrArg (fun φ => SSet.homologyMap φ M t) (sigmaSSetι_comp_map X f j)

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
