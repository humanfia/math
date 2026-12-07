/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Lib.ModTwoSingularChains.Chains
import Submission.Lib.ModTwoCech

-- Adapted from: lean-pool:HopfProblem

/-!
The coordinate simplex model with finitely supported coefficients identifies with the
coproduct model used by Mathlib. The identification respects faces and postcomposition.
The coordinate conversion and indexing proofs are adapted from the private declarations in
LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
(LeanPool/HopfProblem/HomologyTheory/SingularMayerVietoris.lean, copyright 2026 Boris Alexeev,
Apache 2.0).
-/

noncomputable section

namespace Submission.Lib.ModTwoSingularChains

open CategoryTheory CategoryTheory.Limits
open scoped SimplexSet

universe u

abbrev coeff : ModuleCat.{u} F := ModuleCat.of F (ULift.{u} F)

abbrev singularComplex (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} F) ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex coeff.{u}

/-- The coordinates of one of Mathlib's bundled simplices, as a point of `Simplex n`. -/
def toSimplex (n : ℕ) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), Simplex n) where
  toFun w := ⟨fun i => w.weights i, fun i => w.weights_nonneg i, w.total_of_fintype⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun i => Convexity.StdSimplex.continuous_weights_apply ℝ i) _

/-- The bundled simplex with the coordinates of a point of `Simplex n`. -/
def ofSimplex (n : ℕ) :
    C(Simplex n, Convexity.StdSimplex ℝ (Fin (n + 1))) where
  toFun s :=
    { weights := Finsupp.equivFunOnFinite.symm s.val
      nonneg := fun i => by simpa using s.2.1 i
      total := by simpa [Finsupp.sum_fintype] using s.2.2 }
  continuous_toFun :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff.mpr
      (by simpa only [Function.comp_def, Finsupp.coe_equivFunOnFinite_symm] using
        continuous_subtype_val)

theorem toSimplex_ofSimplex (n : ℕ) (s : Simplex n) :
    toSimplex n (ofSimplex n s) = s :=
  Subtype.ext <| funext fun i => by simp [toSimplex, ofSimplex]

theorem ofSimplex_toSimplex (n : ℕ)
    (w : Convexity.StdSimplex ℝ (Fin (n + 1))) : ofSimplex n (toSimplex n w) = w :=
  Convexity.StdSimplex.ext <| Finsupp.ext fun i => by simp [toSimplex, ofSimplex]

theorem toSimplex_map {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    toSimplex m (Convexity.StdSimplex.map f w) = SimplexSet.map f (toSimplex n w) := by
  classical
  apply Subtype.ext
  funext j
  change (Convexity.StdSimplex.map f w).weights j =
    FunOnFinite.linearMap ℝ ℝ f (fun i => w.weights i) j
  rw [FunOnFinite.linearMap_apply_apply, Convexity.StdSimplex.weights_map,
    Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by simp [Finsupp.single_apply]

/-- Singular simplices, indexed as Mathlib's singular simplicial set indexes them. -/
def simplexIndexEquiv (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SingularSimplex X n ≃
      (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk n)) where
  toFun σ :=
    ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n))).symm (σ.comp (toSimplex n))
  invFun s := ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n)) s).comp (ofSimplex n)
  left_inv σ := by
    ext s
    simp [toSimplex_ofSimplex]
  right_inv s := by
    rw [Equiv.symm_apply_eq]
    ext w
    simp [ofSimplex_toSimplex]

def
    simplexIndex (X : Type u) [TopologicalSpace X] (n : ℕ) (σ : SingularSimplex X n) :
    (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk (n))) :=
  simplexIndexEquiv X n σ

theorem simplexIndex_face (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : SingularSimplex X (n + 1)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (simplexIndex X (n + 1) σ) =
      simplexIndex X n (σ.comp (simplexFace n i)) := by
  apply ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n))).injective
  change ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk (n + 1)))
      (((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk (n + 1)))).symm
        (σ.comp (toSimplex (n + 1))))).comp
      ⟨_, Convexity.StdSimplex.continuous_map ℝ (SimplexCategory.δ i)⟩ =
    (TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n))
      (((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n))).symm
        ((σ.comp (simplexFace n i)).comp (toSimplex n)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext w
  change σ (toSimplex (n + 1) (Convexity.StdSimplex.map _ w)) =
    σ (simplexFace n i (toSimplex n w))
  rw [toSimplex_map]
  rfl


variable (X : Type u) [TopologicalSpace X]

def catSimplex (n : ℕ) (σ : SingularSimplex X n) : (singularComplex X).X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := coeff.{u}) (simplexIndex X n σ)) 1

def toCatChain (n : ℕ) : Chains X n →ₗ[F] (singularComplex X).X n :=
  chainLift X n (catSimplex X n)

theorem toCatChain_single (n : ℕ) (σ : SingularSimplex X n) :
    toCatChain X n (simplexChain X n σ) = catSimplex X n σ := chainLift_simplex ..

abbrev summandRepr (n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)).obj (.op (.mk n))) :
    coeff.{u} ⟶ ModuleCat.of F (Chains X n) :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton F _ (simplexChain X n ((simplexIndexEquiv X n).symm s))).comp
    ULift.moduleEquiv.toLinearMap)

def fromCatChain (n : ℕ) : (singularComplex X).X n →ₗ[F] Chains X n :=
  (Sigma.desc (summandRepr X n)).hom

theorem fromCatChain_single (n : ℕ) (σ : SingularSimplex X n) :
    fromCatChain X n (catSimplex X n σ) = simplexChain X n σ := by
  have he := congrArg (fun g : coeff.{u} ⟶ ModuleCat.of F (Chains X n) => g.hom 1)
    (Sigma.ι_comp_desc (summandRepr X n) (simplexIndex X n σ))
  change fromCatChain X n (catSimplex X n σ) = (1 : F) • simplexChain X n
    ((simplexIndexEquiv X n).symm (simplexIndexEquiv X n σ)) at he
  simpa only [one_smul, Equiv.symm_apply_apply] using he

def chainEquiv (n : ℕ) : Chains X n ≃ₗ[F] (singularComplex X).X n where
  toLinearMap := toCatChain X n
  invFun := fromCatChain X n
  left_inv := by
    apply LinearMap.congr_fun (f := (fromCatChain X n).comp (toCatChain X n)) (g := LinearMap.id)
    apply chainMap_ext X n
    intro σ
    simp only [LinearMap.comp_apply, toCatChain_single, fromCatChain_single, LinearMap.id_apply]
  right_inv := by
    have h : ModuleCat.ofHom ((toCatChain X n).comp (fromCatChain X n)) =
        𝟙 ((singularComplex X).X n) := by
      apply SSet.chainComplex_hom_ext
      intro s
      obtain ⟨σ, rfl⟩ := (simplexIndexEquiv X n).surjective s
      apply ModuleCat.hom_ext
      ext x
      have hx : x = x.down • (1 : ULift.{u} F) := ULift.ext (mul_one _).symm
      rw [hx, map_smul, map_smul]
      congr 1
      change toCatChain X n (fromCatChain X n (catSimplex X n σ)) = catSimplex X n σ
      rw [fromCatChain_single, toCatChain_single]
    exact fun c => congrArg (fun g => g.hom c) h

theorem chainEquiv_single (n : ℕ) (σ : SingularSimplex X n) :
    chainEquiv X n (simplexChain X n σ) = catSimplex X n σ := toCatChain_single ..

theorem catBoundary_simplex (n : ℕ) (σ : SingularSimplex X (n+1)) :
    (singularComplex X).d (n+1) n (catSimplex X (n+1) σ) =
      ∑ i : Fin (n+2), (-1 : F)^i.val • catSimplex X n (σ.comp (simplexFace n i)) := by
  have h := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := coeff.{u})
    (simplexIndex X (n+1) σ)
  let ev : (coeff.{u} ⟶ (singularComplex X).X n) →+ (singularComplex X).X n :=
    { toFun := fun f => f.hom 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he := congrArg ev h
  rw [map_sum] at he
  simp only [map_zsmul, simplexIndex_face] at he
  simp only [← Int.cast_smul_eq_zsmul F, Int.cast_pow, Int.cast_neg, Int.cast_one] at he
  exact he

theorem chainEquiv_bd (n : ℕ) (c : Chains X (n+1)) :
    chainEquiv X n (bd X n c) = (singularComplex X).d (n+1) n (chainEquiv X (n+1) c) := by
  refine LinearMap.congr_fun (chainMap_ext X (n+1)
    (f := (chainEquiv X n).toLinearMap.comp (bd X n))
    (g := ((singularComplex X).d (n+1) n).hom.comp (chainEquiv X (n+1)).toLinearMap)
    (fun σ => ?_)) c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, boundary_simplex, map_sum, map_smul,
    chainEquiv_single, ModuleCat.Hom.hom, catBoundary_simplex]

theorem bd_bd (n : ℕ) (c : Chains X (n+2)) : bd X n (bd X (n+1) c) = 0 := by
  apply (chainEquiv X n).injective
  rw [chainEquiv_bd, chainEquiv_bd, map_zero]
  exact congrArg (fun g : (singularComplex X).X (n+2) ⟶ (singularComplex X).X n =>
    g.hom (chainEquiv X (n+2) c)) ((singularComplex X).d_comp_d (n+2) (n+1) n)

variable {X} {Y : Type u} [TopologicalSpace Y]

abbrev catMap (f : C(X,Y)) : singularComplex X ⟶ singularComplex Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) coeff.{u}

theorem chainEquiv_map (f : C(X,Y)) (n : ℕ) (c : Chains X n) :
    chainEquiv Y n (inducedChain f n c) = (catMap f).f n (chainEquiv X n c) := by
  refine LinearMap.congr_fun (chainMap_ext X n
    (f := (chainEquiv Y n).toLinearMap.comp (inducedChain f n))
    (g := ((catMap f).f n).hom.comp (chainEquiv X n).toLinearMap)
    (fun σ => ?_)) c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, inducedChain_simplex, chainEquiv_single]
  have h := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X)) (TopCat.toSSet.obj (TopCat.of Y))
    (TopCat.toSSet.map (TopCat.ofHom f)) coeff.{u} (simplexIndex X n σ)
  exact (congrArg (fun g : coeff.{u} ⟶ (singularComplex Y).X n => g.hom 1) h).symm

end Submission.Lib.ModTwoSingularChains
