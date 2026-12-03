import Mathlib
import ChallengeDeps

/- Adapted from this LOT tree, obligation o099, session x0350, commit f9bc01a,
   Submission/Obl/hs304_mapping_path_dress_bicomplex/Dress.lean. The model comparison in Dress.lean
   also credits x0397, commit 366431d. These helpers were shared before
   gate acceptance and are checked as part of this obligation. -/

/-!
The Dress double complex of a continuous projection.  Its first direction is
ordinary singular degree, and its second is fiberwise simplex degree.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_dress_row_homology_chains

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]

/-- The compact-open space of maps from `K` into a single fiber of `π`. -/
abbrev FiberwiseMap (π : C(E, X)) (K : Type) [TopologicalSpace K] :=
  {z : X × C(K, E) // ∀ t, π (z.2 t) = z.1}

variable (π : C(E, X))

/-- Precomposition in the fiberwise mapping space. -/
def fiberwisePrecomp {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    (g : C(K, L)) : C(FiberwiseMap π L, FiberwiseMap π K) where
  toFun z := ⟨(z.1.1, z.1.2.comp g), fun t => z.2 (g t)⟩
  continuous_toFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((ContinuousMap.continuous_precomp g).comp
        (continuous_snd.comp continuous_subtype_val)) |>.subtype_mk _

@[simp] theorem fiberwisePrecomp_id (K : Type) [TopologicalSpace K] :
    fiberwisePrecomp π (ContinuousMap.id K) = ContinuousMap.id _ := by
  ext z : 1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext t
    rfl

/-- The simplicial space of simplices lying in individual fibers of `π`. -/
def fiberwiseSimplicial : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (FiberwiseMap π (SimplexCategory.toTop.obj n.unop))
  map g := TopCat.ofHom (fiberwisePrecomp π (SimplexCategory.toTop.map g.unop).hom)
  map_id n := by
    ext z : 1
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      change z.1.2 ((SimplexCategory.toTop.map (𝟙 n.unop)) t) = z.1.2 t
      rw [SimplexCategory.toTop.map_id]
      rfl
  map_comp g h := by
    ext z : 1
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      change z.1.2 ((SimplexCategory.toTop.map (h.unop ≫ g.unop)) t) =
        z.1.2 ((SimplexCategory.toTop.map g.unop)
          ((SimplexCategory.toTop.map h.unop) t))
      rw [SimplexCategory.toTop.map_comp]
      rfl

@[simp] theorem fiberwiseSimplicial_map_apply
    {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m)
    (z : FiberwiseMap π (SimplexCategory.toTop.obj n.unop)) :
    (fiberwiseSimplicial π).map g z =
      ⟨(z.1.1, z.1.2.comp (SimplexCategory.toTop.map g.unop).hom),
        fun t => z.2 ((SimplexCategory.toTop.map g.unop) t)⟩ := rfl

/-- The singular chain functor with integral coefficients. -/
abbrev integralChains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

/-- Fiberwise-simplex direction outside, singular direction inside. -/
def dressRows : HomologicalComplex₂ (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj
    (fiberwiseSimplicial π ⋙ integralChains)

/-- The Dress double complex, with singular degree first. -/
def dressComplex : HomologicalComplex₂ (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (dressRows π).flip

@[simp] theorem dressComplex_flip : (dressComplex π).flip = dressRows π := rfl

/-- Inclusion of constant maps in a fiberwise mapping space. -/
def fiberwiseConst (K : Type) [TopologicalSpace K] : C(E, FiberwiseMap π K) where
  toFun e := ⟨(π e, ContinuousMap.const K e), fun _ => rfl⟩
  continuous_toFun :=
    π.continuous.prodMk ContinuousMap.continuous_const' |>.subtype_mk _

/-- Evaluation at a point of the source. -/
def fiberwiseEval {K : Type} [TopologicalSpace K] (k : K) :
    C(FiberwiseMap π K, E) where
  toFun z := z.1.2 k
  continuous_toFun := (continuous_eval_const k).comp
    (continuous_snd.comp continuous_subtype_val)

@[simp] theorem fiberwiseEval_const {K : Type} [TopologicalSpace K] (k : K) :
    (fiberwiseEval π k).comp (fiberwiseConst π K) = ContinuousMap.id E := rfl

@[simp] theorem fiberwisePrecomp_const {K : Type} [TopologicalSpace K] (k : K) :
    fiberwisePrecomp π (ContinuousMap.const K k) =
      (fiberwiseConst π K).comp (fiberwiseEval π k) := by
  ext z : 1
  apply Subtype.ext
  apply Prod.ext
  · exact (z.2 k).symm
  · rfl

/-- Constant fiberwise simplices, natural in the simplex. -/
def fiberwiseConstNat : (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of E) ⟶
    fiberwiseSimplicial π where
  app n := TopCat.ofHom (fiberwiseConst π (SimplexCategory.toTop.obj n.unop))
  naturality n m g := by
    ext e
    rfl

-- Structural model comparison contributed by x0397, commit 366431d.
/-- The structural model data in the child statements give a natural
isomorphism to the concrete fiberwise simplex construction. -/
def fiberwiseModelIso (V : SimplicialObject TopCat.{0})
    (e : ∀ n : SimplexCategoryᵒᵖ,
      V.obj n ≃ₜ FiberwiseMap π (SimplexCategory.toTop.obj n.unop))
    (he : ∀ (n m : SimplexCategoryᵒᵖ) (g : n ⟶ m) (v : V.obj n),
      (e m ((V.map g) v)).val.1 = (e n v).val.1 ∧
      (e m ((V.map g) v)).val.2 =
        ((e n v).val.2).comp (SimplexCategory.toTop.map g.unop).hom) :
    V ≅ fiberwiseSimplicial π :=
  NatIso.ofComponents (fun n => TopCat.isoOfHomeo (e n)) (by
    intro n m g
    ext v : 1
    apply Subtype.ext
    exact Prod.ext (he n m g v).1 (he n m g v).2)

end Submission.Obl.hs304_dress_row_homology_chains
