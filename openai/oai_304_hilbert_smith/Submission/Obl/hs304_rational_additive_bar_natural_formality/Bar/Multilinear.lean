/-
Adapted from the shared own-tree o102 code of session x0358,
commit f3a8aa1b7332383147a07afa1b8d3d02b00a5783, file Submission/Lib/HS304RationalBar/Multilinear.lean.
The author's original attribution comments are retained below.
This adaptation uses the published source while the shared-library intake is full.
-/
/-
Adapted from: here:o102
Developed on the o102 desk by session x0358; the source is the corresponding
helper under Submission/Obl/hs304_odd_rational_doldkan_high_homology/.
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.LinearAlgebra.ExteriorPower.Basic

open CategoryTheory
open scoped BigOperators TensorProduct

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

/-- A multilinear form applied to a contracted adjacent sum is the sum of its
values on the two adjacent deleted tuples. -/
lemma multilinear_contractNth {n : ℕ} (F : MultilinearMap R (fun _ : Fin n => V) M)
    (g : Fin (n + 1) → V) (i : Fin n) :
    F (Fin.contractNth i.castSucc (· + ·) g) =
      F (g ∘ i.castSucc.succAbove) + F (g ∘ i.succ.succAbove) := by
  classical
  have hc : Fin.contractNth i.castSucc (· + ·) g =
      Function.update (g ∘ i.castSucc.succAbove) i (g i.castSucc + g i.succ) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [Fin.contractNth_apply_of_eq]
    · rw [Function.update_of_ne hk]
      exact Fin.contractNth_apply_of_ne _ _ _ _ (Fin.val_injective.ne (Ne.symm hk))
  have h₁ : Function.update (g ∘ i.castSucc.succAbove) i (g i.castSucc) =
      g ∘ i.succ.succAbove := by
    ext k
    by_cases hk : k = i
    · subst k
      simp
    · rw [Function.update_of_ne hk]
      rcases lt_or_gt_of_ne hk with hki | hik
      · simp [Fin.succAbove_castSucc_of_lt _ _ hki,
          Fin.succAbove_succ_of_le _ _ (le_of_lt hki)]
      · simp [Fin.succAbove_castSucc_of_le _ _ (le_of_lt hik),
          Fin.succAbove_succ_of_lt _ _ hik]
  have h₂ : Function.update (g ∘ i.castSucc.succAbove) i (g i.succ) =
      g ∘ i.castSucc.succAbove := by
    ext k
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]
  rw [hc, F.map_update_add, h₁, h₂, add_comm]

/-- An alternating telescoping sum, including its two endpoint terms. -/
lemma bar_alternating_telescope {n : ℕ} (a : Fin (n + 1) → M) :
    a 0 + (∑ i : Fin n, (-1 : R) ^ (i.val + 1) • (a i.castSucc + a i.succ)) +
      (-1 : R) ^ (n + 1) • a (Fin.last n) = 0 := by
  let b : Fin (n + 1) → M := fun i => (-1 : R) ^ i.val • a i
  have hterm (i : Fin n) :
      (-1 : R) ^ (i.val + 1) • (a i.castSucc + a i.succ) =
        b i.succ - b i.castSucc := by
    simp [b, smul_add, pow_succ, sub_eq_add_neg, add_comm]
  have hlast : (-1 : R) ^ (n + 1) • a (Fin.last n) = -b (Fin.last n) := by
    simp [b, pow_succ]
  have hsum : (∑ i : Fin n, b i.succ) - ∑ i : Fin n, b i.castSucc =
      b (Fin.last n) - b 0 := by
    have h := (Fin.sum_univ_succ b).symm.trans (Fin.sum_univ_castSucc b)
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using h
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, hsum, hlast]
  simp [b]

/-- Every multilinear form is a cocycle for the additive inhomogeneous bar
differential. No alternating hypothesis is needed for this identity. -/
lemma multilinear_bar_boundary {n : ℕ}
    (F : MultilinearMap R (fun _ : Fin n => V) M) (g : Fin (n + 1) → V) :
    F (g ∘ Fin.succ) + ∑ j : Fin (n + 1), (-1 : R) ^ (j.val + 1) •
      F (Fin.contractNth j (· + ·) g) = 0 := by
  classical
  have hlast : Fin.contractNth (Fin.last n) (· + ·) g = g ∘ Fin.castSucc := by
    ext k
    exact Fin.contractNth_apply_of_lt _ _ _ _ (by simpa only [Fin.val_last] using k.isLt)
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, multilinear_contractNth, hlast]
  simpa only [add_assoc, Fin.succAbove_zero, Fin.succAbove_last] using
    bar_alternating_telescope (R := R) (fun i => F (g ∘ i.succAbove))

section BarEvaluation

universe u
variable {R V M : Type u} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

/-- Evaluate an additive bar chain against a multilinear form. -/
def multilinearBarEval {n : ℕ} (F : MultilinearMap R (fun _ : Fin n => V) M) :
    ((Fin n → Multiplicative V) →₀ R) →ₗ[R] M :=
  Finsupp.linearCombination R (fun g => F (Multiplicative.toAdd ∘ g))

@[simp]
lemma multilinearBarEval_single {n : ℕ} (F : MultilinearMap R (fun _ : Fin n => V) M)
    (g : Fin n → Multiplicative V) (a : R) :
    multilinearBarEval F (Finsupp.single g a) = a • F (Multiplicative.toAdd ∘ g) := by
  simp [multilinearBarEval]

/-- Multilinear bar evaluation annihilates the group bar differential. -/
lemma multilinearBarEval_d {n : ℕ} (F : MultilinearMap R (fun _ : Fin n => V) M) :
    (multilinearBarEval F).comp
      (groupHomology.inhomogeneousChains.d (Rep.trivial R (Multiplicative V) R) n).hom = 0 := by
  apply Finsupp.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  change multilinearBarEval F
    (groupHomology.inhomogeneousChains.d (Rep.trivial R (Multiplicative V) R) n
      (Finsupp.single g 1)) = 0
  rw [groupHomology.inhomogeneousChains.d_single]
  simp only [map_add, map_sum, map_smul, multilinearBarEval_single,
    Representation.trivial_apply, one_smul]
  change F (Multiplicative.toAdd ∘ (fun i => g i.succ)) +
    ∑ j : Fin (n + 1), (-1 : R) ^ (j.val + 1) •
      F (Multiplicative.toAdd ∘ Fin.contractNth j (· * ·) g) = 0
  have hcontract (j : Fin (n + 1)) :
      Multiplicative.toAdd ∘ Fin.contractNth j (· * ·) g =
        Fin.contractNth j (· + ·) (Multiplicative.toAdd ∘ g) := by
    exact Fin.comp_contractNth (· * ·) (· + ·) (fun _ _ => rfl) j g
  simp_rw [hcontract]
  exact multilinear_bar_boundary F (Multiplicative.toAdd ∘ g)

/-- The natural chain map from group bar chains to a multilinear target in its
corresponding single degree. -/
def multilinearBarChainMap {n : ℕ} (F : MultilinearMap R (fun _ : Fin n => V) M) :
    groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R) ⟶
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.down ℕ) n).obj
        (ModuleCat.of R M) :=
  HomologicalComplex.mkHomToSingle (ModuleCat.ofHom (multilinearBarEval F)) (fun i hi => by
    obtain rfl : i = n + 1 := by simpa using hi.symm
    apply ModuleCat.hom_ext
    simpa [ChainComplex.of.d] using multilinearBarEval_d F)

/-- The bar projection onto an exterior power. -/
def exteriorBarChainMap (n : ℕ) :
    groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R) ⟶
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.down ℕ) n).obj
        (ModuleCat.of R (⋀[R]^n V)) :=
  multilinearBarChainMap (exteriorPower.ιMulti R n).toMultilinearMap

/-- The induced exterior projection on group homology. -/
def exteriorBarHomologyMap (n : ℕ) :
    groupHomology (Rep.trivial R (Multiplicative V) R) n →ₗ[R] (⋀[R]^n V) :=
  (HomologicalComplex.homologyMap (exteriorBarChainMap (R := R) (V := V) n) n ≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) n
      (ModuleCat.of R (⋀[R]^n V))).hom).hom

/-- Exterior bar evaluation is natural in the vector space. -/
lemma exteriorBarEval_natural {W : Type u} [AddCommGroup W] [Module R W]
    (n : ℕ) (l : V →ₗ[R] W) :
    (exteriorPower.map n l).comp
        (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap) =
      (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap).comp
        (Finsupp.lmapDomain R R
          (fun g : Fin n → Multiplicative V =>
            fun i => Multiplicative.ofAdd (l ((g i).toAdd)))) := by
  apply Finsupp.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  simp [exteriorPower.map_apply_ιMulti, Function.comp_def]

/-- Exterior powers of a module, placed in their corresponding degrees with
zero differentials. -/
def exteriorBarComplex : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (⋀[R]^n V)) (fun _ => 0) (by simp)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior projection in every bar degree at once. Over the rationals,
this is the standard map whose quasi-isomorphism is the bar/exterior comparison. -/
def exteriorBarProjection :
    groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R) ⟶
      exteriorBarComplex (R := R) (V := V) := by
  refine ChainComplex.ofHom
    (fun n => ModuleCat.ofHom
      (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap)) ?_
  intro n
  apply ModuleCat.hom_ext
  simpa [exteriorBarComplex, ChainComplex.of.d] using!
    (multilinearBarEval_d (exteriorPower.ιMulti R n).toMultilinearMap).symm

/-- A linear map induces the corresponding map of additive bar complexes. -/
def additiveBarMap {W : Type u} [AddCommGroup W] [Module R W] (l : V →ₗ[R] W) :
    groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R) ⟶
      groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative W) R) :=
  groupHomology.chainsMap l.toAddMonoidHom.toMultiplicative (𝟙 _)

/-- The map on exterior powers in every degree. -/
def exteriorBarComplexMap {W : Type u} [AddCommGroup W] [Module R W] (l : V →ₗ[R] W) :
    exteriorBarComplex (R := R) (V := V) ⟶ exteriorBarComplex (R := R) (V := W) :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (exteriorPower.map n l))
    (fun n => by simp [exteriorBarComplex, ChainComplex.of.d])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior projection is natural at the level of chain complexes. -/
lemma exteriorBarProjection_natural {W : Type u} [AddCommGroup W] [Module R W]
    (l : V →ₗ[R] W) :
    additiveBarMap l ≫ exteriorBarProjection (R := R) (V := W) =
      exteriorBarProjection (R := R) (V := V) ≫ exteriorBarComplexMap l := by
  ext n : 1
  apply ModuleCat.hom_ext
  simpa [additiveBarMap, groupHomology.chainsMap_f, exteriorBarProjection,
    exteriorBarComplexMap, AddMonoidHom.toMultiplicative, Function.comp_def] using!
      (exteriorBarEval_natural n l).symm

end BarEvaluation

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
