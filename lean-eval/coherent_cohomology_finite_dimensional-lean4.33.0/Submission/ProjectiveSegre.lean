import Submission.ProjectiveBaseChange
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Maps

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Submission.ProjectiveSegre

noncomputable section

open Submission.ProjectiveSpace
open Submission.ProjectiveBaseChange

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev ChartVariable (N : ℕ) (j : Fin (N + 1)) :=
  { i : Fin (N + 1) // i ≠ j }

def chartExponentEmbedding (N : ℕ) (j : Fin (N + 1)) :
    ChartVariable N j ↪ Fin (N + 1) :=
  Function.Embedding.subtype _

def chartExponentSum {N : ℕ} {j : Fin (N + 1)}
    (a : ChartVariable N j →₀ ℕ) : ℕ :=
  a.sum fun _ n => n

def chartLaurentExponent {N : ℕ} (j : Fin (N + 1))
    (a : ChartVariable N j →₀ ℕ) : LaurentExponent N :=
  fun i =>
    if h : i = j then
      -(chartExponentSum a : ℤ)
    else
      a ⟨i, h⟩

@[simp]
lemma chartLaurentExponent_pivot {N : ℕ} (j : Fin (N + 1))
    (a : ChartVariable N j →₀ ℕ) :
    chartLaurentExponent j a j = -(chartExponentSum a : ℤ) := by
  simp [chartLaurentExponent]

@[simp]
lemma chartLaurentExponent_nonpivot {N : ℕ} (j : Fin (N + 1))
    (a : ChartVariable N j →₀ ℕ) (i : ChartVariable N j) :
    chartLaurentExponent j a i = a i := by
  simp [chartLaurentExponent, i.2]

lemma chartExponentSum_eq_sum {N : ℕ} {j : Fin (N + 1)}
    (a : ChartVariable N j →₀ ℕ) :
    chartExponentSum a = ∑ i, a i := by
  classical
  rw [chartExponentSum, Finsupp.sum_fintype]
  intro i
  simp

lemma chartLaurentExponent_totalDegree {N : ℕ} (j : Fin (N + 1))
    (a : ChartVariable N j →₀ ℕ) :
    totalDegree N (chartLaurentExponent j a) = 0 := by
  classical
  rw [totalDegree]
  rw [← (Equiv.optionSubtypeNe j).sum_comp]
  rw [Fintype.sum_option]
  rw [Equiv.optionSubtypeNe_none]
  simp_rw [Equiv.optionSubtypeNe_some]
  rw [chartLaurentExponent_pivot]
  simp [chartLaurentExponent_nonpivot, chartExponentSum_eq_sum]

def chartAdmissibleExponent {N : ℕ} (j : Fin (N + 1))
    (a : ChartVariable N j →₀ ℕ) :
    admissibleDegreeIndex N 0 {j} :=
  ⟨⟨chartLaurentExponent j a, chartLaurentExponent_totalDegree j a⟩, by
    intro i hi
    by_cases h : i = j
    · simp [h]
    · have : 0 ≤ chartLaurentExponent j a i := by
        rw [chartLaurentExponent]
        simp only [h, ↓reduceDIte]
        exact Int.natCast_nonneg _
      have hi' : chartLaurentExponent j a i < 0 := by
        simpa [negativeSupport] using hi
      exact (not_lt_of_ge this hi').elim⟩

def admissibleChartExponent {N : ℕ} (j : Fin (N + 1))
    (e : admissibleDegreeIndex N 0 {j}) :
    ChartVariable N j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e.1.1 i).toNat

@[simp]
lemma admissibleChartExponent_apply {N : ℕ} (j : Fin (N + 1))
    (e : admissibleDegreeIndex N 0 {j}) (i : ChartVariable N j) :
    admissibleChartExponent j e i = (e.1.1 i).toNat := by
  exact congrFun
    (Finsupp.equivFunOnFinite.apply_symm_apply
      (fun i : ChartVariable N j => (e.1.1 i).toNat)) i

lemma admissible_nonnegative_nonpivot {N : ℕ} (j : Fin (N + 1))
    (e : admissibleDegreeIndex N 0 {j}) (i : ChartVariable N j) :
    0 ≤ e.1.1 i := by
  exact admissible_nonneg_outside N {j} e (by simpa using i.2)

lemma chartAdmissibleExponent_admissibleChartExponent
    {N : ℕ} (j : Fin (N + 1))
    (e : admissibleDegreeIndex N 0 {j}) :
    chartAdmissibleExponent j (admissibleChartExponent j e) = e := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases h : i = j
  · subst i
    have htotal : ∑ i, e.1.1 i = 0 := e.1.2
    have hsum :
        ∑ k : ChartVariable N j, e.1.1 k = -e.1.1 j := by
      rw [← (Equiv.optionSubtypeNe j).sum_comp] at htotal
      rw [Fintype.sum_option] at htotal
      rw [Equiv.optionSubtypeNe_none] at htotal
      simp_rw [Equiv.optionSubtypeNe_some] at htotal
      exact eq_neg_of_add_eq_zero_right htotal
    change chartLaurentExponent j (admissibleChartExponent j e) j = e.1.1 j
    rw [chartLaurentExponent_pivot, chartExponentSum_eq_sum]
    simp only [admissibleChartExponent_apply]
    rw [Nat.cast_sum]
    simp_rw [Int.toNat_of_nonneg
      (admissible_nonnegative_nonpivot j e _)]
    omega
  · change chartLaurentExponent j (admissibleChartExponent j e) i = e.1.1 i
    rw [chartLaurentExponent]
    simp only [h, ↓reduceDIte]
    rw [admissibleChartExponent_apply,
      Int.toNat_of_nonneg (admissible_nonnegative_nonpivot j e ⟨i, h⟩)]

lemma admissibleChartExponent_chartAdmissibleExponent
    {N : ℕ} (j : Fin (N + 1))
    (a : ChartVariable N j →₀ ℕ) :
    admissibleChartExponent j (chartAdmissibleExponent j a) = a := by
  ext i
  rw [admissibleChartExponent_apply]
  change (chartLaurentExponent j a i).toNat = a i
  rw [chartLaurentExponent_nonpivot]
  simp

def chartExponentEquiv {N : ℕ} (j : Fin (N + 1)) :
    (ChartVariable N j →₀ ℕ) ≃ admissibleDegreeIndex N 0 {j} where
  toFun := chartAdmissibleExponent j
  invFun := admissibleChartExponent j
  left_inv := admissibleChartExponent_chartAdmissibleExponent j
  right_inv := chartAdmissibleExponent_admissibleChartExponent j

variable (R : Type) [CommRing R]

local instance chartRingAlgebra {N : ℕ} (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  coordinateAwayAlgebra R N {j}

noncomputable def chartVariableSection {N : ℕ} (j : Fin (N + 1))
    (i : ChartVariable N j) : chartRing R N j :=
  admissibleMonomial R N {j}
    (chartAdmissibleExponent j (Finsupp.single i 1))

noncomputable def chartPolynomialMap {N : ℕ} (j : Fin (N + 1)) :
    MvPolynomial (ChartVariable N j) R →ₐ[R] chartRing R N j :=
  MvPolynomial.eval₂AlgHom R (chartVariableSection R j)

noncomputable def chartPolynomialLinearEquiv {N : ℕ}
    (j : Fin (N + 1)) :
    MvPolynomial (ChartVariable N j) R ≃ₗ[R] chartRing R N j :=
  (MvPolynomial.basisMonomials (ChartVariable N j) R).repr ≪≫ₗ
    Finsupp.domLCongr (chartExponentEquiv j) ≪≫ₗ
    (awayAdmissibleLinearEquiv R N {j}).symm

lemma chartPolynomialLinearEquiv_monomial {N : ℕ}
    (j : Fin (N + 1)) (a : ChartVariable N j →₀ ℕ) :
    chartPolynomialLinearEquiv R j (MvPolynomial.monomial a 1) =
      admissibleMonomial R N {j} (chartAdmissibleExponent j a) := by
  apply (awayAdmissibleLinearEquiv R N {j}).injective
  dsimp only [chartPolynomialLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.apply_symm_apply]
  change _ = awayToAdmissibleLinear R N {j}
    (admissibleMonomial R N {j} (chartAdmissibleExponent j a))
  rw [awayToAdmissibleLinear_admissibleMonomial]
  change
    Finsupp.domLCongr (R := R) (chartExponentEquiv j)
      ((MvPolynomial.basisMonomials (ChartVariable N j) R).repr
        (MvPolynomial.monomial a 1)) =
      Finsupp.single (chartAdmissibleExponent j a) 1
  rw [show (MvPolynomial.basisMonomials (ChartVariable N j) R).repr
      (MvPolynomial.monomial a 1) = Finsupp.single a 1 by
        simpa only [MvPolynomial.coe_basisMonomials] using
          (MvPolynomial.basisMonomials
            (ChartVariable N j) R).repr_self a]
  rw [Finsupp.domLCongr_single]
  rfl

lemma chartAdmissibleExponent_single {N : ℕ}
    (j : Fin (N + 1)) (i : ChartVariable N j) :
    chartAdmissibleExponent j (Finsupp.single i 1) =
      chartExponentEquiv j (Finsupp.single i 1) := rfl

lemma chartLaurentExponent_eq_sum {N : ℕ}
    (j : Fin (N + 1)) (a : ChartVariable N j →₀ ℕ) :
    chartLaurentExponent j a =
      a.sum fun i n => n • chartLaurentExponent j (Finsupp.single i 1) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [chartLaurentExponent, chartExponentSum, Finsupp.sum, Nat.cast_sum]
  · let ik : ChartVariable N j := ⟨k, hk⟩
    classical
    simp [chartLaurentExponent, Finsupp.sum, hk, Finsupp.single_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma chartPolynomialMap_monomial {N : ℕ}
    (j : Fin (N + 1)) (a : ChartVariable N j →₀ ℕ) :
    chartPolynomialMap R j (MvPolynomial.monomial a 1) =
      admissibleMonomial R N {j} (chartAdmissibleExponent j a) := by
  apply (awayToLaurent_injective R N {j})
  unfold chartPolynomialMap
  rw [MvPolynomial.eval₂AlgHom_apply, MvPolynomial.eval₂Hom_monomial,
    map_one, one_mul]
  simp only [Finsupp.prod, map_prod, map_pow]
  rw [awayToLaurent_admissibleMonomial]
  simp_rw [chartVariableSection, awayToLaurent_admissibleMonomial]
  change
    (∏ i ∈ a.support,
      AddMonoidAlgebra.single
        (chartLaurentExponent j (Finsupp.single i 1)) (1 : R) ^ a i) =
      AddMonoidAlgebra.single (chartLaurentExponent j a) 1
  calc
    (∏ i ∈ a.support,
        AddMonoidAlgebra.single
          (chartLaurentExponent j (Finsupp.single i 1)) (1 : R) ^ a i) =
        AddMonoidAlgebra.single
          (∑ i ∈ a.support,
            a i • chartLaurentExponent j (Finsupp.single i 1)) (1 : R) := by
      induction a.support using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.one_def]
      | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
            AddMonoidAlgebra.single_pow,
            AddMonoidAlgebra.single_mul_single]
          simp
    _ = AddMonoidAlgebra.single (chartLaurentExponent j a) 1 := by
      congr 1
      rw [chartLaurentExponent_eq_sum]
      rfl

lemma chartPolynomialLinearEquiv_eq_map {N : ℕ}
    (j : Fin (N + 1)) :
    (chartPolynomialLinearEquiv R j).toLinearMap =
      (chartPolynomialMap R j).toLinearMap := by
  apply (MvPolynomial.basisMonomials (ChartVariable N j) R).ext
  intro a
  rw [MvPolynomial.coe_basisMonomials]
  exact (chartPolynomialLinearEquiv_monomial R j a).trans
    (chartPolynomialMap_monomial R j a).symm

noncomputable def chartPolynomialRingEquiv {N : ℕ}
    (j : Fin (N + 1)) :
    MvPolynomial (ChartVariable N j) R ≃+* chartRing R N j where
  __ := chartPolynomialLinearEquiv R j
  map_mul' x y := by
    have h := LinearMap.congr_fun (chartPolynomialLinearEquiv_eq_map R j)
    calc
      chartPolynomialLinearEquiv R j (x * y) =
          chartPolynomialMap R j (x * y) := h (x * y)
      _ = chartPolynomialMap R j x * chartPolynomialMap R j y :=
        (chartPolynomialMap R j).map_mul x y
      _ = chartPolynomialLinearEquiv R j x *
          chartPolynomialLinearEquiv R j y :=
        congrArg₂ (· * ·) (h x).symm (h y).symm

lemma chartPolynomialRingEquiv_apply {N : ℕ}
    (j : Fin (N + 1)) (x : MvPolynomial (ChartVariable N j) R) :
    chartPolynomialRingEquiv R j x = chartPolynomialMap R j x :=
  LinearMap.congr_fun (chartPolynomialLinearEquiv_eq_map R j) x

@[simp]
lemma chartPolynomialRingEquiv_X {N : ℕ}
    (j : Fin (N + 1)) (i : ChartVariable N j) :
    chartPolynomialRingEquiv R j (MvPolynomial.X i) =
      chartVariableSection R j i := by
  rw [chartPolynomialRingEquiv_apply]
  unfold chartPolynomialMap
  rw [MvPolynomial.eval₂AlgHom_apply, MvPolynomial.eval₂Hom_X']

noncomputable def chartPolynomialAlgEquiv {N : ℕ}
    (j : Fin (N + 1)) :
    MvPolynomial (ChartVariable N j) R ≃ₐ[R] chartRing R N j where
  __ := chartPolynomialRingEquiv R j
  commutes' r := by
    change chartPolynomialRingEquiv R j (MvPolynomial.C r) =
      (algebraMap R (chartRing R N j)) r
    rw [chartPolynomialRingEquiv_apply]
    exact (chartPolynomialMap R j).commutes r

noncomputable def productChartPolynomialAlgEquiv {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    chartRing R m i ⊗[R] chartRing R n j ≃ₐ[R]
      MvPolynomial (ChartVariable m i ⊕ ChartVariable n j) R :=
  (Algebra.TensorProduct.congr
      (chartPolynomialAlgEquiv R i).symm
      (chartPolynomialAlgEquiv R j).symm).trans
    (MvPolynomial.tensorEquivSum R
      (ChartVariable m i) (ChartVariable n j) R)

def segreDim (m n : ℕ) : ℕ :=
  m * n + m + n

lemma segreDim_succ (m n : ℕ) :
    segreDim m n + 1 = (m + 1) * (n + 1) := by
  simp [segreDim, Nat.add_mul, Nat.mul_add]
  omega

def segreCoordinateEquiv (m n : ℕ) :
    Fin (segreDim m n + 1) ≃ Fin (m + 1) × Fin (n + 1) :=
  (finCongr (segreDim_succ m n)).trans finProdFinEquiv.symm

def segrePivot {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Fin (segreDim m n + 1) :=
  (segreCoordinateEquiv m n).symm (i, j)

@[simp]
lemma segreCoordinateEquiv_segrePivot {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    segreCoordinateEquiv m n (segrePivot i j) = (i, j) :=
  (segreCoordinateEquiv m n).apply_symm_apply (i, j)

noncomputable def chartCoordinate {N : ℕ} (j a : Fin (N + 1)) :
    chartRing R N j :=
  if h : a = j then 1 else chartVariableSection R j ⟨a, h⟩

@[simp]
lemma chartCoordinate_pivot {N : ℕ} (j : Fin (N + 1)) :
    chartCoordinate R j j = 1 := by
  simp [chartCoordinate]

@[simp]
lemma chartCoordinate_nonpivot {N : ℕ} (j : Fin (N + 1))
    (a : ChartVariable N j) :
    chartCoordinate R j a = chartVariableSection R j a := by
  simp [chartCoordinate, a.2]

noncomputable def segreVariableSection {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (v : ChartVariable (segreDim m n) (segrePivot i j)) :
    chartRing R m i ⊗[R] chartRing R n j :=
  let ab := segreCoordinateEquiv m n v
  chartCoordinate R i ab.1 ⊗ₜ[R] chartCoordinate R j ab.2

noncomputable def localSegrePolynomialMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    MvPolynomial
        (ChartVariable (segreDim m n) (segrePivot i j)) R →ₐ[R]
      chartRing R m i ⊗[R] chartRing R n j :=
  MvPolynomial.eval₂AlgHom R (segreVariableSection R i j)

noncomputable def localSegreChartMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    chartRing R (segreDim m n) (segrePivot i j) →+*
      chartRing R m i ⊗[R] chartRing R n j :=
  (localSegrePolynomialMap R i j).toRingHom.comp
    (chartPolynomialRingEquiv R (segrePivot i j)).symm.toRingHom

@[simp]
lemma localSegrePolynomialMap_X {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (v : ChartVariable (segreDim m n) (segrePivot i j)) :
    localSegrePolynomialMap R i j (MvPolynomial.X v) =
      chartCoordinate R i (segreCoordinateEquiv m n v).1 ⊗ₜ[R]
        chartCoordinate R j (segreCoordinateEquiv m n v).2 := by
  unfold localSegrePolynomialMap segreVariableSection
  rw [MvPolynomial.eval₂AlgHom_apply, MvPolynomial.eval₂Hom_X']

lemma localSegreChartMap_chartCoordinate {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (q : Fin (segreDim m n + 1)) :
    localSegreChartMap R i j
        (chartCoordinate R (segrePivot i j) q) =
      chartCoordinate R i (segreCoordinateEquiv m n q).1 ⊗ₜ[R]
        chartCoordinate R j (segreCoordinateEquiv m n q).2 := by
  by_cases hq : q = segrePivot i j
  · subst q
    rw [chartCoordinate_pivot, map_one, segreCoordinateEquiv_segrePivot,
      chartCoordinate_pivot, chartCoordinate_pivot]
    exact Algebra.TensorProduct.one_def.symm
  · let v : ChartVariable (segreDim m n) (segrePivot i j) := ⟨q, hq⟩
    have hcoord :
        chartCoordinate R (segrePivot i j) q =
          chartPolynomialRingEquiv R (segrePivot i j)
            (MvPolynomial.X v) := by
      rw [chartPolynomialRingEquiv_X]
      simp [chartCoordinate, v, hq]
    rw [hcoord]
    unfold localSegreChartMap
    rw [RingHom.comp_apply]
    change localSegrePolynomialMap R i j
      ((chartPolynomialRingEquiv R (segrePivot i j)).symm
        ((chartPolynomialRingEquiv R (segrePivot i j)) (MvPolynomial.X v))) = _
    rw [RingEquiv.symm_apply_apply]
    exact localSegrePolynomialMap_X R i j v

def segreLeftVariable {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (a : ChartVariable m i) :
    ChartVariable (segreDim m n) (segrePivot i j) :=
  ⟨(segreCoordinateEquiv m n).symm (a, j), by
    intro h
    have := congrArg (segreCoordinateEquiv m n) h
    exact a.2 (by simpa using congrArg Prod.fst this)⟩

def segreRightVariable {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (b : ChartVariable n j) :
    ChartVariable (segreDim m n) (segrePivot i j) :=
  ⟨(segreCoordinateEquiv m n).symm (i, b), by
    intro h
    have := congrArg (segreCoordinateEquiv m n) h
    exact b.2 (by simpa using congrArg Prod.snd this)⟩

@[simp]
lemma segreCoordinateEquiv_leftVariable {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (a : ChartVariable m i) :
    segreCoordinateEquiv m n (segreLeftVariable i j a) = (a.1, j) :=
  (segreCoordinateEquiv m n).apply_symm_apply (a.1, j)

@[simp]
lemma segreCoordinateEquiv_rightVariable {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (b : ChartVariable n j) :
    segreCoordinateEquiv m n (segreRightVariable i j b) = (i, b.1) :=
  (segreCoordinateEquiv m n).apply_symm_apply (i, b.1)

@[simp]
lemma localSegrePolynomialMap_X_left {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (a : ChartVariable m i) :
    localSegrePolynomialMap R i j
        (MvPolynomial.X (segreLeftVariable i j a)) =
      (Algebra.TensorProduct.includeLeft :
        chartRing R m i →ₐ[R] chartRing R m i ⊗[R] chartRing R n j)
        (chartVariableSection R i a) := by
  unfold localSegrePolynomialMap
  rw [MvPolynomial.eval₂AlgHom_apply, MvPolynomial.eval₂Hom_X']
  simp [segreVariableSection, chartCoordinate, a.2,
    Algebra.TensorProduct.includeLeft_apply]

@[simp]
lemma localSegrePolynomialMap_X_right {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (b : ChartVariable n j) :
    localSegrePolynomialMap R i j
        (MvPolynomial.X (segreRightVariable i j b)) =
      (Algebra.TensorProduct.includeRight :
        chartRing R n j →ₐ[R] chartRing R m i ⊗[R] chartRing R n j)
        (chartVariableSection R j b) := by
  unfold localSegrePolynomialMap
  rw [MvPolynomial.eval₂AlgHom_apply, MvPolynomial.eval₂Hom_X']
  simp [segreVariableSection, chartCoordinate, b.2,
    Algebra.TensorProduct.includeRight_apply]

lemma localSegrePolynomialMap_comp_rename_left {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (localSegrePolynomialMap R i j).comp
        (MvPolynomial.rename (segreLeftVariable i j)) =
      (Algebra.TensorProduct.includeLeft :
        chartRing R m i →ₐ[R] chartRing R m i ⊗[R] chartRing R n j).comp
        (chartPolynomialMap R i) := by
  ext a
  simp [chartPolynomialMap]

lemma localSegrePolynomialMap_comp_rename_right {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (localSegrePolynomialMap R i j).comp
        (MvPolynomial.rename (segreRightVariable i j)) =
      (Algebra.TensorProduct.includeRight :
        chartRing R n j →ₐ[R] chartRing R m i ⊗[R] chartRing R n j).comp
        (chartPolynomialMap R j) := by
  ext b
  simp [chartPolynomialMap]

noncomputable def localSegreLeftPreimage {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (x : chartRing R m i) :
    chartRing R (segreDim m n) (segrePivot i j) :=
  chartPolynomialRingEquiv R (segrePivot i j)
    (MvPolynomial.rename (segreLeftVariable i j)
      ((chartPolynomialRingEquiv R i).symm x))

noncomputable def localSegreRightPreimage {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (y : chartRing R n j) :
    chartRing R (segreDim m n) (segrePivot i j) :=
  chartPolynomialRingEquiv R (segrePivot i j)
    (MvPolynomial.rename (segreRightVariable i j)
      ((chartPolynomialRingEquiv R j).symm y))

lemma localSegreChartMap_leftPreimage {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (x : chartRing R m i) :
    localSegreChartMap R i j (localSegreLeftPreimage R i j x) =
      (Algebra.TensorProduct.includeLeft :
        chartRing R m i →ₐ[R] chartRing R m i ⊗[R] chartRing R n j) x := by
  unfold localSegreChartMap localSegreLeftPreimage
  change
    localSegrePolynomialMap R i j
        ((chartPolynomialRingEquiv R (segrePivot i j)).symm
          (chartPolynomialRingEquiv R (segrePivot i j)
            (MvPolynomial.rename (segreLeftVariable i j)
              ((chartPolynomialRingEquiv R i).symm x)))) = _
  rw [RingEquiv.symm_apply_apply]
  rw [← AlgHom.comp_apply, localSegrePolynomialMap_comp_rename_left]
  change
    (Algebra.TensorProduct.includeLeft :
      chartRing R m i →ₐ[R] chartRing R m i ⊗[R] chartRing R n j)
      (chartPolynomialMap R i ((chartPolynomialRingEquiv R i).symm x)) = _
  rw [← chartPolynomialRingEquiv_apply, RingEquiv.apply_symm_apply]

lemma localSegreChartMap_rightPreimage {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (y : chartRing R n j) :
    localSegreChartMap R i j (localSegreRightPreimage R i j y) =
      (Algebra.TensorProduct.includeRight :
        chartRing R n j →ₐ[R] chartRing R m i ⊗[R] chartRing R n j) y := by
  unfold localSegreChartMap localSegreRightPreimage
  change
    localSegrePolynomialMap R i j
        ((chartPolynomialRingEquiv R (segrePivot i j)).symm
          (chartPolynomialRingEquiv R (segrePivot i j)
            (MvPolynomial.rename (segreRightVariable i j)
              ((chartPolynomialRingEquiv R j).symm y)))) = _
  rw [RingEquiv.symm_apply_apply]
  rw [← AlgHom.comp_apply, localSegrePolynomialMap_comp_rename_right]
  change
    (Algebra.TensorProduct.includeRight :
      chartRing R n j →ₐ[R] chartRing R m i ⊗[R] chartRing R n j)
      (chartPolynomialMap R j ((chartPolynomialRingEquiv R j).symm y)) = _
  rw [← chartPolynomialRingEquiv_apply, RingEquiv.apply_symm_apply]

lemma localSegreChartMap_surjective {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Function.Surjective (localSegreChartMap R i j) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
      exact ⟨0, (localSegreChartMap R i j).map_zero⟩
  | tmul x y =>
      refine ⟨localSegreLeftPreimage R i j x *
        localSegreRightPreimage R i j y, ?_⟩
      rw [(localSegreChartMap R i j).map_mul,
        localSegreChartMap_leftPreimage,
        localSegreChartMap_rightPreimage]
      simp [Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (localSegreChartMap R i j).map_add a b⟩

noncomputable def targetTransition {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R (segreDim m n) (segrePivot i j) :=
  chartCoordinate R (segrePivot i j) (segrePivot i' j')

noncomputable def sourceTransition {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R m i ⊗[R] chartRing R n j :=
  chartCoordinate R i i' ⊗ₜ[R] chartCoordinate R j j'

lemma localSegreChartMap_transition {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    localSegreChartMap R i j (targetTransition R i j i' j') =
      sourceTransition R i j i' j' := by
  simpa [targetTransition, sourceTransition] using
    localSegreChartMap_chartCoordinate R i j (segrePivot i' j')

noncomputable def localSegreSpec {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Spec (CommRingCat.of
      (chartRing R m i ⊗[R] chartRing R n j)) ⟶
      Spec (CommRingCat.of
        (chartRing R (segreDim m n) (segrePivot i j))) :=
  Spec.map (CommRingCat.ofHom (localSegreChartMap R i j))

instance localSegreSpec_isClosedImmersion {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    IsClosedImmersion (localSegreSpec R i j) :=
  IsClosedImmersion.spec_of_surjective _
    (localSegreChartMap_surjective R i j)

end

end Submission.ProjectiveSegre
