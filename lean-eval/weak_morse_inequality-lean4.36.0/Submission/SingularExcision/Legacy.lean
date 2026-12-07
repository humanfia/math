import Mathlib

/-!
# Bridge between the set-based and structure-based topological simplices

Mathlib's singular simplicial set `TopCat.toSSet` is now built on the structure
`Convexity.StdSimplex ℝ (Fin (n + 1))`.  The singular-chain development in this submission works
with the subtype `stdSimplex ℝ (Fin (n + 1))`.  This file provides a homeomorphism between the two
models and the corresponding description of singular simplices as continuous maps out of the
subtype model, together with its face/degeneracy compatibility lemmas.
-/

namespace Submission

noncomputable section

open CategoryTheory Convexity Simplicial

set_option linter.deprecated false

universe u

/-- The subtype standard simplex is homeomorphic to the structure-based standard simplex. -/
def simplexHomeo (ι : Type*) [Fintype ι] : stdSimplex ℝ ι ≃ₜ StdSimplex ℝ ι where
  toFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.1
      nonneg := by
        rw [Finsupp.le_def]
        intro i
        simpa using x.2.1 i
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simpa using x.2.2 }
  invFun w := ⟨w.weights, fun i ↦ w.weights_nonneg i, by simp⟩
  left_inv x := by ext i; simp
  right_inv w := by ext i; simp
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    refine continuous_subtype_val.congr ?_
    intro x
    ext i
    simp
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

@[simp]
lemma simplexHomeo_weights_apply {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) (i : ι) :
    (simplexHomeo ι x).weights i = x i :=
  rfl

lemma simplexHomeo_map {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ)
    (x : stdSimplex ℝ ι) :
    simplexHomeo κ (stdSimplex.map f x) = StdSimplex.map f (simplexHomeo ι x) := by
  classical
  apply StdSimplex.ext
  ext k
  rw [simplexHomeo_weights_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finsupp.single_apply, simplexHomeo_weights_apply]

instance (ι : Type*) [Fintype ι] [Subsingleton ι] : Subsingleton (stdSimplex ℝ ι) :=
  (simplexHomeo ι).injective.subsingleton

instance : Subsingleton (stdSimplex ℝ (Fin (0 + 1))) :=
  inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))

/-- Singular `n`-simplices as continuous maps out of the subtype standard simplex. -/
def legacyObjEquiv (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj X).obj n ≃ C(stdSimplex ℝ (Fin (n.unop.len + 1)), X) :=
  (X.toSSetObjEquiv n).trans
    { toFun := fun f ↦ f.comp ⟨simplexHomeo _, (simplexHomeo _).continuous⟩
      invFun := fun g ↦ g.comp ⟨(simplexHomeo _).symm, (simplexHomeo _).symm.continuous⟩
      left_inv := fun f ↦ by ext z; simp
      right_inv := fun g ↦ by ext z; simp }

lemma legacyObjEquiv_apply (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj X).obj n) (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    legacyObjEquiv X n x z = X.toSSetObjEquiv n x (simplexHomeo _ z) :=
  rfl

lemma legacyObjEquiv_map_app {X Y : TopCat.{u}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj X).obj n) (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    legacyObjEquiv Y n ((TopCat.toSSet.map f).app n x) z = f (legacyObjEquiv X n x z) :=
  rfl

@[simp]
lemma legacyObjEquiv_naturality_apply {X : TopCat.{u}} {n m : SimplexCategory} (f : n ⟶ m)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op m)) (z : stdSimplex ℝ (Fin (n.len + 1))) :
    legacyObjEquiv X (Opposite.op n) ((TopCat.toSSet.obj X).map f.op x) z =
      legacyObjEquiv X (Opposite.op m) x (stdSimplex.map f z) := by
  rw [legacyObjEquiv_apply, legacyObjEquiv_apply, simplexHomeo_map]
  exact TopCat.toSSetObjEquiv_naturality_apply f x _

@[simp]
lemma legacyObjEquiv_δ_apply {X : TopCat.{u}} {n : ℕ}
    (x : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n + 1⦌)) (i : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) :
    legacyObjEquiv X (Opposite.op ⦋n⦌) ((TopCat.toSSet.obj X).δ i x) z =
      legacyObjEquiv X (Opposite.op ⦋n + 1⦌) x (stdSimplex.map i.succAbove z) := by
  rw [legacyObjEquiv_apply, legacyObjEquiv_apply, simplexHomeo_map]
  exact TopCat.toSSetObjEquiv_δ_apply x i _

@[simp]
lemma legacyObjEquiv_σ_apply {X : TopCat.{u}} {n : ℕ}
    (x : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) (i : Fin (n + 1))
    (z : stdSimplex ℝ (Fin (n + 2))) :
    legacyObjEquiv X (Opposite.op ⦋n + 1⦌) ((TopCat.toSSet.obj X).σ i x) z =
      legacyObjEquiv X (Opposite.op ⦋n⦌) x (stdSimplex.map i.predAbove z) := by
  rw [legacyObjEquiv_apply, legacyObjEquiv_apply, simplexHomeo_map]
  exact TopCat.toSSetObjEquiv_σ_apply x i _

lemma legacyObjEquiv_symm_naturality {X : TopCat.{u}} {n m : SimplexCategory} (f : n ⟶ m)
    (g : C(stdSimplex ℝ (Fin (m.len + 1)), X)) :
    (TopCat.toSSet.obj X).map f.op ((legacyObjEquiv X _).symm g) =
      (legacyObjEquiv X _).symm (g.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩) := by
  apply (legacyObjEquiv X _).injective
  ext z
  rw [legacyObjEquiv_naturality_apply]
  simp

end

end Submission
