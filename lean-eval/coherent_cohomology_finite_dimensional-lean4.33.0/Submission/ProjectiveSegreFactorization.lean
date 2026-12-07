import Submission.ProjectiveSegreTransitionGeometry
import Submission.ChowProjective

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Submission.ProjectiveSegre

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open Submission.ProjectiveSpace
open Submission.ProjectiveBaseChange
open Submission.ProjectiveMorphisms

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R]

local instance factorizationChartRingAlgebra {N : ℕ}
    (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  coordinateAwayAlgebra R N {j}

private lemma localSegreChartMap_chartBaseMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (localSegreChartMap R i j).comp
        (chartBaseMap R (segreDim m n) (segrePivot i j)) =
      (Algebra.TensorProduct.includeLeftRingHom :
        chartRing R m i →+* chartRing R m i ⊗[R] chartRing R n j).comp
        (chartBaseMap R m i) := by
  ext r
  simp only [RingHom.comp_apply]
  change localSegreChartMap R i j
      ((algebraMap R
        (chartRing R (segreDim m n) (segrePivot i j))) r) =
    (Algebra.TensorProduct.includeLeftRingHom :
      chartRing R m i →+* chartRing R m i ⊗[R] chartRing R n j)
      ((algebraMap R (chartRing R m i)) r)
  rw [localSegreChartMap_algebraMap]
  change (algebraMap R (chartRing R m i ⊗[R] chartRing R n j)) r =
    (Algebra.TensorProduct.includeLeftRingHom :
      chartRing R m i →+* chartRing R m i ⊗[R] chartRing R n j)
      ((algebraMap R (chartRing R m i)) r)
  rfl

private lemma segreProductChartIso_hom_includeLeft {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductChartIso R i j).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom :
            chartRing R m i →+* chartRing R m i ⊗[R] chartRing R n j)) =
      pullback.fst
        (standardAffineMap R m i ≫ toSpec R m)
        (standardAffineMap R n j ≫ toSpec R n) := by
  apply (cancel_epi (segreProductChartIso R i j).inv).1
  simp only [Iso.inv_hom_id_assoc,
    segreProductChartIso_inv_fst]

lemma localSegreToProjective_toSpec {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    localSegreToProjective R i j ≫ toSpec R (segreDim m n) =
      pullback.fst
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) ≫
        standardAffineMap R m i ≫ toSpec R m := by
  have hbase :
      localSegreSpec R i j ≫
          Spec.map (CommRingCat.ofHom
            (chartBaseMap R (segreDim m n) (segrePivot i j))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom :
            chartRing R m i →+* chartRing R m i ⊗[R] chartRing R n j)) ≫
          Spec.map (CommRingCat.ofHom (chartBaseMap R m i)) := by
    unfold localSegreSpec
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map <| congrArg CommRingCat.ofHom <|
      localSegreChartMap_chartBaseMap R i j
  have hdef :
      localSegreToProjective R i j =
        (segreProductChartIso R i j).hom ≫
          localSegreSpec R i j ≫
          standardAffineMap R (segreDim m n) (segrePivot i j) :=
    localSegreToProjective_eq_chartMap R i j
  calc
    localSegreToProjective R i j ≫ toSpec R (segreDim m n) =
        ((segreProductChartIso R i j).hom ≫
          localSegreSpec R i j ≫
          standardAffineMap R (segreDim m n) (segrePivot i j)) ≫
          toSpec R (segreDim m n) :=
      congrArg
        (fun q => q ≫ toSpec R (segreDim m n)) hdef
    _ = (segreProductChartIso R i j).hom ≫
          localSegreSpec R i j ≫
          Spec.map (CommRingCat.ofHom
            (chartBaseMap R (segreDim m n) (segrePivot i j))) := by
      simpa only [Category.assoc] using congrArg
        (fun q => (segreProductChartIso R i j).hom ≫
          localSegreSpec R i j ≫ q)
        (standardAffineMap_toSpec R (segreDim m n) (segrePivot i j))
    _ = (segreProductChartIso R i j).hom ≫
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeftRingHom :
              chartRing R m i →+* chartRing R m i ⊗[R] chartRing R n j)) ≫
          Spec.map (CommRingCat.ofHom (chartBaseMap R m i)) := by
      simpa only [Category.assoc] using congrArg
        (fun q => (segreProductChartIso R i j).hom ≫ q) hbase
    _ = pullback.fst
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) ≫
        Spec.map (CommRingCat.ofHom (chartBaseMap R m i)) := by
      simpa only [Category.assoc] using congrArg
        (fun q => q ≫ Spec.map (CommRingCat.ofHom (chartBaseMap R m i)))
        (segreProductChartIso_hom_includeLeft R i j)
    _ = pullback.fst
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) ≫
        standardAffineMap R m i ≫ toSpec R m := by
      simpa only [Category.assoc] using congrArg
        (fun q => pullback.fst
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) ≫ q)
        (standardAffineMap_toSpec R m i).symm

lemma segreMap_toSpec (m n : ℕ) :
    segreMap R m n ≫ toSpec R (segreDim m n) =
      pullback.fst (toSpec R m) (toSpec R n) ≫ toSpec R m := by
  apply (segreProductCover R m n).hom_ext
  intro ij
  change Fin (m + 1) × Fin (n + 1) at ij
  rcases ij with ⟨i, j⟩
  rw [← Category.assoc, segreProductCover_f_segreMap]
  let q :
      (segreProductCover R m n).X (i, j) ⟶ Spec (CommRingCat.of R) :=
    pullback.fst
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) ≫
      standardAffineMap R m i ≫ toSpec R m
  have hlocal :
      localSegreToProjective R i j ≫
          toSpec R (segreDim m n) = q :=
    localSegreToProjective_toSpec R i j
  have hcover :
      (segreProductCover R m n).f (i, j) ≫
          pullback.fst (toSpec R m) (toSpec R n) ≫
            toSpec R m = q := by
    dsimp only [q]
    have hcover₀ :
        ((segreProductCover R m n).f (i, j) ≫
            pullback.fst (toSpec R m) (toSpec R n)) ≫ toSpec R m =
          (pullback.fst
              (standardAffineMap R m i ≫ toSpec R m)
              (standardAffineMap R n j ≫ toSpec R n) ≫
            standardAffineMap R m i) ≫ toSpec R m := by
      exact congrArg (fun k => k ≫ toSpec R m)
        (segreProductCover_fst R i j)
    calc
      _ = (pullback.fst
            (standardAffineMap R m i ≫ toSpec R m)
            (standardAffineMap R n j ≫ toSpec R n) ≫
          standardAffineMap R m i) ≫ toSpec R m := hcover₀
      _ = pullback.fst
            (standardAffineMap R m i ≫ toSpec R m)
            (standardAffineMap R n j ≫ toSpec R n) ≫
          standardAffineMap R m i ≫ toSpec R m :=
        Category.assoc _ _ _
  exact hlocal.trans hcover.symm

noncomputable def segreFactorizationQ (m n : ℕ) :
    Factorization
      (pullback.fst (toSpec ℚ m) (toSpec ℚ n) ≫ toSpec ℚ m) :=
  Submission.Chow.terminalFactorization
    (pullback.fst (toSpec ℚ m) (toSpec ℚ n) ≫ toSpec ℚ m)
    (segreDim m n)
    (segreMap ℚ m n)
    (segreMap_toSpec ℚ m n)

end

end Submission.ProjectiveSegre
