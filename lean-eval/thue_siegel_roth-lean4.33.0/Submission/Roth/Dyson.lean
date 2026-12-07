import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Submission.Roth.Auxiliary

namespace Submission.Roth

open MvPolynomial
open scoped MonomialOrder

noncomputable def weightedIndex
    {σ R : Type*} [Fintype σ] [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (polynomial : MvPolynomial σ R) : ℝ := by
  classical
  by_cases hpolynomial : polynomial = 0
  · exact 0
  · let weights := (shift point polynomial).support.image (weightedOrder degree)
    have hweights : weights.Nonempty := by
      obtain ⟨index, hindex⟩ :=
        MvPolynomial.support_nonempty.mpr (shift_ne_zero point hpolynomial)
      exact ⟨weightedOrder degree index, Finset.mem_image.mpr ⟨index, hindex, rfl⟩⟩
    exact weights.min' hweights

theorem weightedIndex_eq_min'
    {σ R : Type*} [Fintype σ] [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (polynomial : MvPolynomial σ R)
    (hpolynomial : polynomial ≠ 0) :
    weightedIndex degree point polynomial =
      ((shift point polynomial).support.image (weightedOrder degree)).min'
        (by
          obtain ⟨index, hindex⟩ :=
            MvPolynomial.support_nonempty.mpr (shift_ne_zero point hpolynomial)
          exact ⟨weightedOrder degree index,
            Finset.mem_image.mpr ⟨index, hindex, rfl⟩⟩) := by
  classical
  simp only [weightedIndex, dif_neg hpolynomial]

theorem exists_weightedOrder_eq_weightedIndex
    {σ R : Type*} [Fintype σ] [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (polynomial : MvPolynomial σ R)
    (hpolynomial : polynomial ≠ 0) :
    ∃ index ∈ (shift point polynomial).support,
      weightedOrder degree index = weightedIndex degree point polynomial := by
  classical
  let weights := (shift point polynomial).support.image (weightedOrder degree)
  have hweights : weights.Nonempty := by
    obtain ⟨index, hindex⟩ :=
      MvPolynomial.support_nonempty.mpr (shift_ne_zero point hpolynomial)
    exact ⟨weightedOrder degree index, Finset.mem_image.mpr ⟨index, hindex, rfl⟩⟩
  have hminimum : weights.min' hweights ∈ weights := Finset.min'_mem _ _
  obtain ⟨index, hindex, hweight⟩ := Finset.mem_image.mp hminimum
  refine ⟨index, hindex, ?_⟩
  rw [weightedIndex_eq_min' degree point polynomial hpolynomial]
  exact hweight

theorem weightedIndex_le_weightedOrder
    {σ R : Type*} [Fintype σ] [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (polynomial : MvPolynomial σ R)
    (hpolynomial : polynomial ≠ 0) {index : MultiIndex σ}
    (hindex : index ∈ (shift point polynomial).support) :
    weightedIndex degree point polynomial ≤ weightedOrder degree index := by
  classical
  rw [weightedIndex_eq_min' degree point polynomial hpolynomial]
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨index, hindex, rfl⟩

theorem hasIndexAtLeast_iff_le_weightedIndex
    {σ R : Type*} [Fintype σ] [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (threshold : ℝ)
    (polynomial : MvPolynomial σ R) (hpolynomial : polynomial ≠ 0) :
    HasIndexAtLeast degree point threshold polynomial ↔
      threshold ≤ weightedIndex degree point polynomial := by
  constructor
  · intro hindex
    obtain ⟨minimum, hminimum, hweight⟩ :=
      exists_weightedOrder_eq_weightedIndex degree point polynomial hpolynomial
    rw [← hweight]
    apply le_of_not_gt
    intro hlt
    exact (MvPolynomial.mem_support_iff.mp hminimum) (hindex minimum hlt)
  · intro hthreshold index hweight
    unfold hasseValue
    by_contra hcoefficient
    have hsupport : index ∈ (shift point polynomial).support :=
      MvPolynomial.mem_support_iff.mpr hcoefficient
    have hminimum := weightedIndex_le_weightedOrder degree point polynomial
      hpolynomial hsupport
    linarith

theorem not_hasIndexAtLeast_iff_weightedIndex_lt
    {σ R : Type*} [Fintype σ] [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (threshold : ℝ)
    (polynomial : MvPolynomial σ R) (hpolynomial : polynomial ≠ 0) :
    ¬HasIndexAtLeast degree point threshold polynomial ↔
      weightedIndex degree point polynomial < threshold := by
  rw [hasIndexAtLeast_iff_le_weightedIndex degree point threshold polynomial hpolynomial]
  exact not_le

theorem hasIndexAtLeast_map_iff
    {σ R S : Type*} [CommRing R] [CommRing S]
    (degree : σ → ℕ) (point : σ → R) (threshold : ℝ)
    (polynomial : MvPolynomial σ R) (ringHom : R →+* S)
    (hinjective : Function.Injective ringHom) :
    HasIndexAtLeast degree (fun v ↦ ringHom (point v)) threshold
        (map ringHom polynomial) ↔
      HasIndexAtLeast degree point threshold polynomial := by
  constructor
  · intro hindex index hweight
    apply hinjective
    rw [map_zero, map_hasseValue]
    exact hindex index hweight
  · intro hindex
    exact hindex.map ringHom

theorem weightedIndex_map
    {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S]
    (degree : σ → ℕ) (point : σ → R) (polynomial : MvPolynomial σ R)
    (hpolynomial : polynomial ≠ 0) (ringHom : R →+* S)
    (hinjective : Function.Injective ringHom) :
    weightedIndex degree (fun v ↦ ringHom (point v)) (map ringHom polynomial) =
      weightedIndex degree point polynomial := by
  have hmapped : map ringHom polynomial ≠ 0 := by
    simpa using (MvPolynomial.map_injective ringHom hinjective).ne hpolynomial
  apply le_antisymm
  · rw [← hasIndexAtLeast_iff_le_weightedIndex degree point
      (weightedIndex degree (fun v ↦ ringHom (point v)) (map ringHom polynomial))
      polynomial hpolynomial,
      ← hasIndexAtLeast_map_iff degree point
        (weightedIndex degree (fun v ↦ ringHom (point v)) (map ringHom polynomial))
        polynomial ringHom hinjective]
    exact (hasIndexAtLeast_iff_le_weightedIndex degree
      (fun v ↦ ringHom (point v)) _ (map ringHom polynomial) hmapped).2 le_rfl
  · rw [← hasIndexAtLeast_iff_le_weightedIndex degree
      (fun v ↦ ringHom (point v)) (weightedIndex degree point polynomial)
      (map ringHom polynomial) hmapped,
      hasIndexAtLeast_map_iff degree point (weightedIndex degree point polynomial)
        polynomial ringHom hinjective]
    exact (hasIndexAtLeast_iff_le_weightedIndex degree point _ polynomial hpolynomial).2 le_rfl

structure DysonData (arity : ℕ) [NeZero arity] (height : ℝ) where
  eta : ℝ
  eta_pos : 0 < eta
  eta_lt_half : eta < 1 / 2
  sigma : ℝ
  sigma_eq : sigma = eta ^ (2 ^ (arity - 1))
  scale : ℝ
  scale_pos : 0 < scale
  degree : Fin arity → ℕ
  degree_pos : ∀ i, 0 < degree i
  point : Fin arity → ℚ
  numerator : Fin arity → ℤ
  denominator : Fin arity → ℕ
  denominator_pos : ∀ i, 0 < denominator i
  point_eq : ∀ i, point i = (numerator i : ℚ) / (denominator i : ℚ)
  numerator_eq : ∀ i, numerator i = (point i).num
  denominator_eq : ∀ i, denominator i = (point i).den
  denominator_separation : ∀ (i : Fin arity) (hi : i.val + 1 < arity),
    ((denominator i : ℕ) : ℝ) ^ (2 / sigma) <
      ((denominator ⟨i.val + 1, hi⟩ : ℕ) : ℝ)
  lower_power : ∀ i,
    Real.exp ((1 - eta) * scale) ≤
      ((denominator i : ℕ) : ℝ) ^ degree i
  upper_power : ∀ i,
    ((denominator i : ℕ) : ℝ) ^ degree i ≤ Real.exp scale
  degree_ratio : ∀ (i : Fin arity) (hi : i.val + 1 < arity),
    (degree ⟨i.val + 1, hi⟩ : ℝ) ≤ sigma * degree i
  height_lt :
    (2 : ℝ) ^ (4 * arity * degree 0) * height <
      Real.exp (sigma * (1 - eta) * scale)

namespace DysonData

theorem sigma_pos {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : DysonData arity height) : 0 < data.sigma := by
  rw [data.sigma_eq]
  exact pow_pos data.eta_pos _

theorem sigma_lt_one {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : DysonData arity height) : data.sigma < 1 := by
  rw [data.sigma_eq]
  exact pow_lt_one₀ data.eta_pos.le (data.eta_lt_half.trans (by norm_num))
    (pow_ne_zero _ (by norm_num))

theorem point_den {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : DysonData arity height) (i : Fin arity) :
    (data.point i).den = data.denominator i := by
  exact (data.denominator_eq i).symm

theorem point_num {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : DysonData arity height) (i : Fin arity) :
    (data.point i).num = data.numerator i := by
  exact (data.numerator_eq i).symm

def rothBudget {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : DysonData arity height) : ℝ :=
  (2 : ℝ) ^ (4 * arity * data.degree 0) * height

set_option maxHeartbeats 200000 in
theorem rothBudget_lt_denominator_rpow
    {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : DysonData arity height) (i : Fin arity) :
    data.rothBudget <
      (data.denominator i : ℝ) ^ (data.sigma * (data.degree i : ℝ)) := by
  have hdenominator : 0 < (data.denominator i : ℝ) := by
    exact_mod_cast data.denominator_pos i
  have hlower := data.lower_power i
  have hrpow := Real.rpow_le_rpow (Real.exp_pos _).le hlower data.sigma_pos.le
  calc
    data.rothBudget <
        Real.exp (data.sigma * (1 - data.eta) * data.scale) := data.height_lt
    _ = Real.exp ((1 - data.eta) * data.scale) ^ data.sigma := by
      rw [← Real.exp_mul]
      congr 1
      ring
    _ ≤ ((data.denominator i : ℝ) ^ data.degree i) ^ data.sigma := hrpow
    _ = (data.denominator i : ℝ) ^
        ((data.degree i : ℝ) * data.sigma) := by
      rw [Real.rpow_mul hdenominator.le, Real.rpow_natCast]
    _ = (data.denominator i : ℝ) ^
        (data.sigma * (data.degree i : ℝ)) := by
      congr 1
      ring

end DysonData

def rothBudget (arity initialDegree : ℕ) (height : ℝ) : ℝ :=
  (2 : ℝ) ^ (4 * arity * initialDegree) * height

structure StableDysonData (arity : ℕ) [NeZero arity] (height : ℝ) where
  eta : ℝ
  eta_pos : 0 < eta
  eta_lt_half : eta < 1 / 2
  sigma : ℝ
  sigma_eq : sigma = eta ^ (2 ^ (arity - 1))
  degree : Fin arity → ℕ
  degree_pos : ∀ i, 0 < degree i
  point : Fin arity → ℚ
  denominator_pos : ∀ i, 0 < (point i).den
  denominator_separation : ∀ (i : Fin arity) (hi : i.val + 1 < arity),
    (((point i).den : ℕ) : ℝ) ^ (2 / sigma) <
      (((point ⟨i.val + 1, hi⟩).den : ℕ) : ℝ)
  degree_ratio : ∀ (i : Fin arity) (hi : i.val + 1 < arity),
    (degree ⟨i.val + 1, hi⟩ : ℝ) ≤ sigma * degree i
  budget_lt : ∀ i,
    rothBudget arity (degree 0) height <
      ((point i).den : ℝ) ^ (sigma * (degree i : ℝ))

namespace StableDysonData

theorem sigma_pos {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : StableDysonData arity height) : 0 < data.sigma := by
  rw [data.sigma_eq]
  exact pow_pos data.eta_pos _

theorem sigma_lt_one {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : StableDysonData arity height) : data.sigma < 1 := by
  rw [data.sigma_eq]
  exact pow_lt_one₀ data.eta_pos.le (data.eta_lt_half.trans (by norm_num))
    (pow_ne_zero _ (by norm_num))

end StableDysonData

namespace DysonData

noncomputable def toStable
    {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : DysonData arity height) : StableDysonData arity height where
  eta := data.eta
  eta_pos := data.eta_pos
  eta_lt_half := data.eta_lt_half
  sigma := data.sigma
  sigma_eq := data.sigma_eq
  degree := data.degree
  degree_pos := data.degree_pos
  point := data.point
  denominator_pos := by
    intro i
    rw [data.point_den]
    exact data.denominator_pos i
  denominator_separation := by
    intro i hi
    simpa only [data.point_den] using data.denominator_separation i hi
  degree_ratio := data.degree_ratio
  budget_lt := by
    intro i
    simpa only [Submission.Roth.rothBudget, DysonData.rothBudget, data.point_den] using
      data.rothBudget_lt_denominator_rpow i

end DysonData

def CoefficientBound {σ : Type*}
    (height : ℝ) (polynomial : MvPolynomial σ ℤ) : Prop :=
  ∀ index, |((coeff index polynomial : ℤ) : ℝ)| ≤ height

structure DysonPolynomial {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : DysonData arity height) where
  polynomial : MvPolynomial (Fin arity) ℤ
  polynomial_ne : polynomial ≠ 0
  degree_le : ∀ i, degreeOf i polynomial ≤ data.degree i
  coefficient_le : CoefficientBound height polynomial

structure StableDysonPolynomial {arity : ℕ} [NeZero arity] {height : ℝ}
    (data : StableDysonData arity height) where
  polynomial : MvPolynomial (Fin arity) ℤ
  polynomial_ne : polynomial ≠ 0
  degree_le : ∀ i, degreeOf i polynomial ≤ data.degree i
  coefficient_le : CoefficientBound height polynomial

noncomputable def DysonPolynomial.toStable
    {arity : ℕ} [NeZero arity] {height : ℝ} {data : DysonData arity height}
    (polynomial : DysonPolynomial data) : StableDysonPolynomial data.toStable where
  polynomial := polynomial.polynomial
  polynomial_ne := polynomial.polynomial_ne
  degree_le := polynomial.degree_le
  coefficient_le := polynomial.coefficient_le

noncomputable def lastVariableEquiv (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  (renameEquiv K (finSuccEquiv' (Fin.last n))).trans
    (optionEquivLeft K (Fin n))

@[simp]
theorem lastVariableEquiv_C (K : Type*) [CommRing K] (n : ℕ) (value : K) :
    lastVariableEquiv K n (C value) = Polynomial.C (C value) := by
  simp [lastVariableEquiv]

@[simp]
theorem lastVariableEquiv_X_castSucc (K : Type*) [CommRing K] (n : ℕ)
    (i : Fin n) :
    lastVariableEquiv K n (X i.castSucc) = Polynomial.C (X i) := by
  simp [lastVariableEquiv, finSuccEquiv'_last_apply_castSucc]

@[simp]
theorem lastVariableEquiv_X_last (K : Type*) [CommRing K] (n : ℕ) :
    lastVariableEquiv K n (X (Fin.last n)) = Polynomial.X := by
  simp [lastVariableEquiv]

@[simp]
theorem lastVariableEquiv_symm_C_C (K : Type*) [CommRing K] (n : ℕ) (value : K) :
    (lastVariableEquiv K n).symm (Polynomial.C (C value)) = C value := by
  rw [← lastVariableEquiv_C]
  exact (lastVariableEquiv K n).symm_apply_apply _

@[simp]
theorem lastVariableEquiv_symm_C_X (K : Type*) [CommRing K] (n : ℕ)
    (i : Fin n) :
    (lastVariableEquiv K n).symm (Polynomial.C (X i)) = X i.castSucc := by
  rw [← lastVariableEquiv_X_castSucc]
  exact (lastVariableEquiv K n).symm_apply_apply _

@[simp]
theorem lastVariableEquiv_symm_X (K : Type*) [CommRing K] (n : ℕ) :
    (lastVariableEquiv K n).symm Polynomial.X = X (Fin.last n) := by
  rw [← lastVariableEquiv_X_last]
  exact (lastVariableEquiv K n).symm_apply_apply _

theorem degreeOf_coeff_optionEquivLeft_le
    (K σ : Type*) [CommRing K] (i : σ)
    (polynomial : MvPolynomial (Option σ) K) (degree : ℕ) :
    degreeOf i ((optionEquivLeft K σ polynomial).coeff degree) ≤
      degreeOf (some i) polynomial := by
  rw [degreeOf_eq_sup, Finset.sup_le_iff]
  intro index hindex
  have hsupport : index.optionElim degree ∈ polynomial.support :=
    (mem_support_coeff_optionEquivLeft K).mp hindex
  simpa using monomial_le_degreeOf (some i) hsupport

@[simp]
theorem natDegree_lastVariableEquiv
    (K : Type*) [CommRing K] (n : ℕ)
    (polynomial : MvPolynomial (Fin (n + 1)) K) :
    (lastVariableEquiv K n polynomial).natDegree =
      degreeOf (Fin.last n) polynomial := by
  rw [lastVariableEquiv, AlgEquiv.trans_apply, natDegree_optionEquivLeft]
  have hdegree := degreeOf_rename_of_injective
    (Equiv.injective (finSuccEquiv' (Fin.last n))) (Fin.last n) (p := polynomial)
  simpa using hdegree

theorem degreeOf_coeff_lastVariableEquiv_le
    (K : Type*) [CommRing K] (n : ℕ)
    (polynomial : MvPolynomial (Fin (n + 1)) K) (i : Fin n) (degree : ℕ) :
    degreeOf i ((lastVariableEquiv K n polynomial).coeff degree) ≤
      degreeOf i.castSucc polynomial := by
  rw [lastVariableEquiv, AlgEquiv.trans_apply]
  calc
    degreeOf i
        ((optionEquivLeft K (Fin n)
          (rename (finSuccEquiv' (Fin.last n)) polynomial)).coeff degree) ≤
      degreeOf (some i)
        (rename (finSuccEquiv' (Fin.last n)) polynomial) :=
      degreeOf_coeff_optionEquivLeft_le K (Fin n) i _ degree
    _ = degreeOf i.castSucc polynomial := by
      have hdegree := degreeOf_rename_of_injective
        (Equiv.injective (finSuccEquiv' (Fin.last n))) i.castSucc
        (p := polynomial)
      simpa [finSuccEquiv'_last_apply_castSucc] using hdegree

theorem optionEquivLeft_rename_some
    (K σ : Type*) [CommRing K] (polynomial : MvPolynomial σ K) :
    optionEquivLeft K σ (rename some polynomial) = Polynomial.C polynomial := by
  let ringHom : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
    (optionEquivLeft K σ).toRingEquiv.toRingHom.comp (rename some).toRingHom
  have hringHom : ringHom = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro coefficient
      simp [ringHom]
    · intro i
      simp [ringHom, optionEquivLeft_X_some]
  exact DFunLike.congr_fun hringHom polynomial

theorem lastVariableEquiv_rename_castSucc
    (K : Type*) [CommRing K] (n : ℕ) (polynomial : MvPolynomial (Fin n) K) :
    lastVariableEquiv K n (rename Fin.castSucc polynomial) =
      Polynomial.C polynomial := by
  rw [lastVariableEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_rename]
  have hcomp :
      (finSuccEquiv' (Fin.last n) : Fin (n + 1) → Option (Fin n)) ∘
        Fin.castSucc = some := by
    funext i
    exact finSuccEquiv'_last_apply_castSucc i
  rw [hcomp]
  exact optionEquivLeft_rename_some K (Fin n) polynomial

theorem lastVariableEquiv_rename_natAdd_uniqueAlgEquiv_symm
    (K : Type*) [CommRing K] (n : ℕ) (polynomial : Polynomial K) :
    lastVariableEquiv K n
        (rename (Fin.natAdd n)
          ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm polynomial)) =
      polynomial.map (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) := by
  let ringHom : Polynomial K →+* Polynomial (MvPolynomial (Fin n) K) :=
    (lastVariableEquiv K n).toRingEquiv.toRingHom.comp
      ((rename (Fin.natAdd n)).toRingHom.comp
        (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm.toRingEquiv.toRingHom)
  have hringHom : ringHom = Polynomial.mapRingHom MvPolynomial.C := by
    apply Polynomial.ringHom_ext
    · intro coefficient
      simp [ringHom]
    · have hlast : Fin.natAdd n (default : Fin 1) = Fin.last n := by
        apply Fin.ext
        simp
      calc
        ringHom Polynomial.X = lastVariableEquiv K n
            (rename (Fin.natAdd n)
              ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm.toRingEquiv.toRingHom
                Polynomial.X)) := rfl
        _ = lastVariableEquiv K n
            (rename (Fin.natAdd n) (X (default : Fin 1))) := by simp
        _ = Polynomial.X := by rw [rename_X, hlast, lastVariableEquiv_X_last]
        _ = Polynomial.mapRingHom MvPolynomial.C Polynomial.X := by simp
  exact DFunLike.congr_fun hringHom polynomial

section IntegralTensor

open Module

noncomputable def lastCoefficientFamily {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    Fin ((lastVariableEquiv ℤ n polynomial).natDegree + 1) →
      MvPolynomial (Fin n) ℤ :=
  fun i ↦ (lastVariableEquiv ℤ n polynomial).coeff i.val

noncomputable abbrev lastCoefficientSpan {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    Submodule ℤ (MvPolynomial (Fin n) ℤ) :=
  Submodule.span ℤ (Set.range (lastCoefficientFamily polynomial))

theorem lastCoefficient_mem_span {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) (degree : ℕ) :
    (lastVariableEquiv ℤ n polynomial).coeff degree ∈
      lastCoefficientSpan polynomial := by
  classical
  by_cases hdegree : degree < (lastVariableEquiv ℤ n polynomial).natDegree + 1
  · exact Submodule.subset_span ⟨⟨degree, hdegree⟩, rfl⟩
  · have hzero : (lastVariableEquiv ℤ n polynomial).coeff degree = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    exact Submodule.zero_mem _

noncomputable def lastCoefficientBasis {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    Σ rank : ℕ, Basis (Fin rank) ℤ (lastCoefficientSpan polynomial) := by
  letI : Module.Finite ℤ (lastCoefficientSpan polynomial) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range _)
  exact Module.basisOfFiniteTypeTorsionFree'

noncomputable def lastCoefficientRank {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) : ℕ :=
  (lastCoefficientBasis polynomial).1

noncomputable def lastCoefficientBasis' {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    Basis (Fin (lastCoefficientRank polynomial)) ℤ
      (lastCoefficientSpan polynomial) := by
  rw [lastCoefficientRank]
  exact (lastCoefficientBasis polynomial).2

noncomputable def tensorFront {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) :
    MvPolynomial (Fin n) ℤ :=
  (lastCoefficientBasis' polynomial j).1

noncomputable def lastCoefficientCoordinate {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) (degree : ℕ) :
    lastCoefficientSpan polynomial :=
  ⟨(lastVariableEquiv ℤ n polynomial).coeff degree,
    lastCoefficient_mem_span polynomial degree⟩

noncomputable def tensorLast {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) : Polynomial ℤ :=
  ∑ degree ∈ (lastVariableEquiv ℤ n polynomial).support,
    Polynomial.monomial degree
      ((lastCoefficientBasis' polynomial).repr
        (lastCoefficientCoordinate polynomial degree) j)

theorem coeff_tensorLast {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) (degree : ℕ) :
    (tensorLast polynomial j).coeff degree =
      (lastCoefficientBasis' polynomial).repr
        (lastCoefficientCoordinate polynomial degree) j := by
  classical
  by_cases hdegree : degree ∈ (lastVariableEquiv ℤ n polynomial).support
  · rw [tensorLast, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_monomial, hdegree]
  · have hcoefficient : (lastVariableEquiv ℤ n polynomial).coeff degree = 0 := by
      simpa [Polynomial.mem_support_iff] using hdegree
    have hcoordinate : lastCoefficientCoordinate polynomial degree = 0 := by
      apply Subtype.ext
      exact hcoefficient
    rw [tensorLast, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_monomial, hdegree, hcoordinate]

theorem lastVariableEquiv_eq_tensor_sum {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    lastVariableEquiv ℤ n polynomial =
      ∑ j, Polynomial.C (tensorFront polynomial j) *
        (tensorLast polynomial j).map
          (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) := by
  classical
  apply Polynomial.ext
  intro degree
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_tensorLast]
  have hrepr := (lastCoefficientBasis' polynomial).sum_repr
    (lastCoefficientCoordinate polynomial degree)
  have hvalue := congrArg
    (fun value : lastCoefficientSpan polynomial ↦
      (value : MvPolynomial (Fin n) ℤ)) hrepr
  rw [Submodule.coe_sum] at hvalue
  simp only [Submodule.coe_smul] at hvalue
  change (∑ j,
      ((lastCoefficientBasis' polynomial).repr
        (lastCoefficientCoordinate polynomial degree) j) •
          tensorFront polynomial j) =
    (lastVariableEquiv ℤ n polynomial).coeff degree at hvalue
  rw [← hvalue]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def]
  simp [mul_comm]

theorem tensorFront_linearIndependent {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    LinearIndependent ℤ (tensorFront polynomial) := by
  have hlinear := (lastCoefficientBasis' polynomial).linearIndependent.map'
    (lastCoefficientSpan polynomial).subtype (Submodule.ker_subtype _)
  change LinearIndependent ℤ (fun j ↦ ((lastCoefficientBasis' polynomial) j).1)
  exact hlinear

theorem tensorLast_linearIndependent {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    LinearIndependent ℤ (tensorLast polynomial) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro relation hrelation j
  have hcoefficient (degree : ℕ) :
      ∑ i, relation i *
        ((lastCoefficientBasis' polynomial).repr
          (lastCoefficientCoordinate polynomial degree) i) = 0 := by
    have h := congrArg (fun value : Polynomial ℤ ↦ value.coeff degree) hrelation
    simpa [Polynomial.finsetSum_coeff, coeff_tensorLast] using h
  have hvanish (value : MvPolynomial (Fin n) ℤ)
      (hvalue : value ∈ lastCoefficientSpan polynomial) :
      ∑ i, relation i *
        ((lastCoefficientBasis' polynomial).repr ⟨value, hvalue⟩ i) = 0 := by
    apply Submodule.span_induction (R := ℤ)
      (p := fun value hvalue ↦
        ∑ i, relation i *
          ((lastCoefficientBasis' polynomial).repr ⟨value, hvalue⟩ i) = 0)
      (s := Set.range (lastCoefficientFamily polynomial))
    · intro value hgenerator
      obtain ⟨degree, rfl⟩ := hgenerator
      exact hcoefficient degree.val
    · change ∑ i, relation i *
        ((lastCoefficientBasis' polynomial).repr
          (0 : lastCoefficientSpan polynomial) i) = 0
      simp
    · intro left right hleft hright hleftZero hrightZero
      change ∑ i, relation i *
        ((lastCoefficientBasis' polynomial).repr
          (⟨left, hleft⟩ + ⟨right, hright⟩) i) = 0
      rw [map_add]
      simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib,
        hleftZero, hrightZero, add_zero]
    · intro scalar value hvalue hzero
      change ∑ i, relation i *
        ((lastCoefficientBasis' polynomial).repr
          (scalar • (⟨value, hvalue⟩ : lastCoefficientSpan polynomial)) i) = 0
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      calc
        _ = scalar * ∑ i, relation i *
            ((lastCoefficientBasis' polynomial).repr ⟨value, hvalue⟩ i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by rw [hzero, mul_zero]
  have hbasis := hvanish ((lastCoefficientBasis' polynomial j).1)
    ((lastCoefficientBasis' polynomial j).2)
  rw [(lastCoefficientBasis' polynomial).repr_self] at hbasis
  simpa [Finsupp.single_apply, eq_comm] using hbasis

noncomputable def mvPolynomialIntCastLinearMap (n : ℕ) :
    MvPolynomial (Fin n) ℤ →ₗ[ℤ] MvPolynomial (Fin n) ℚ :=
  (MvPolynomial.map (Int.castRingHom ℚ)).toAddMonoidHom.toIntLinearMap

theorem mvPolynomialIntCastLinearMap_ker (n : ℕ) :
    LinearMap.ker (mvPolynomialIntCastLinearMap n) = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective

noncomputable def polynomialIntCastLinearMap :
    Polynomial ℤ →ₗ[ℤ] Polynomial ℚ :=
  (Polynomial.mapRingHom (Int.castRingHom ℚ)).toAddMonoidHom.toIntLinearMap

theorem polynomialIntCastLinearMap_ker :
    LinearMap.ker polynomialIntCastLinearMap = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective

theorem tensorFront_map_linearIndependent {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    LinearIndependent ℚ (fun j ↦
      MvPolynomial.map (Int.castRingHom ℚ) (tensorFront polynomial j)) := by
  have hinteger := (tensorFront_linearIndependent polynomial).map'
    (mvPolynomialIntCastLinearMap n) (mvPolynomialIntCastLinearMap_ker n)
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  simpa [mvPolynomialIntCastLinearMap, Function.comp_def] using hinteger

theorem tensorLast_map_linearIndependent {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    LinearIndependent ℚ (fun j ↦
      (tensorLast polynomial j).map (Int.castRingHom ℚ)) := by
  have hinteger := (tensorLast_linearIndependent polynomial).map'
    polynomialIntCastLinearMap polynomialIntCastLinearMap_ker
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  simpa [polynomialIntCastLinearMap, Function.comp_def] using hinteger

noncomputable def oneVariableMvPolynomial (polynomial : Polynomial ℤ) :
    MvPolynomial (Fin 1) ℤ :=
  (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).symm polynomial

theorem oneVariableMvPolynomial_degreeOf_le (polynomial : Polynomial ℤ) :
    degreeOf (0 : Fin 1) (oneVariableMvPolynomial polynomial) ≤ polynomial.natDegree := by
  classical
  change degreeOf (0 : Fin 1)
      (Polynomial.eval₂ C (X default) polynomial) ≤ polynomial.natDegree
  rw [Polynomial.eval₂_eq_sum]
  apply (degreeOf_sum_le (0 : Fin 1) polynomial.support fun exponent ↦
    C (polynomial.coeff exponent) * X default ^ exponent).trans
  apply Finset.sup_le
  intro exponent hexponent
  apply (degreeOf_mul_le (0 : Fin 1) _ _).trans
  rw [degreeOf_C, zero_add]
  apply (degreeOf_pow_le (0 : Fin 1) (X default) exponent).trans
  calc
    exponent * degreeOf (0 : Fin 1) (X default) = exponent := by
      rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _]
      simp
    _ ≤ polynomial.natDegree :=
      Polynomial.le_natDegree_of_mem_supp exponent hexponent

noncomputable def tensorFrontEmbedding {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) : MvPolynomial (Fin (n + 1)) ℤ :=
  rename Fin.castSucc (tensorFront polynomial j)

noncomputable def tensorLastEmbedding {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) : MvPolynomial (Fin (n + 1)) ℤ :=
  rename (Fin.natAdd n) (oneVariableMvPolynomial (tensorLast polynomial j))

theorem oneVariableMvPolynomial_linearIndependent {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    LinearIndependent ℤ
      (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial j)) := by
  have hinteger := (tensorLast_linearIndependent polynomial).map'
    (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).symm.toLinearEquiv.toLinearMap (by simp)
  simpa [oneVariableMvPolynomial, Function.comp_def] using hinteger

theorem oneVariableMvPolynomial_map_linearIndependent {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    LinearIndependent ℚ (fun j ↦
      map (Int.castRingHom ℚ)
        (oneVariableMvPolynomial (tensorLast polynomial j))) := by
  have hinteger := (oneVariableMvPolynomial_linearIndependent polynomial).map'
    (mvPolynomialIntCastLinearMap 1) (mvPolynomialIntCastLinearMap_ker 1)
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  change LinearIndependent ℤ
    ((mvPolynomialIntCastLinearMap 1) ∘
      fun j ↦ oneVariableMvPolynomial (tensorLast polynomial j))
  exact hinteger

theorem polynomial_eq_tensorEmbedding_sum {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomial = ∑ j,
      tensorFrontEmbedding polynomial j * tensorLastEmbedding polynomial j := by
  apply (lastVariableEquiv ℤ n).injective
  rw [map_sum]
  rw [lastVariableEquiv_eq_tensor_sum polynomial]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, tensorFrontEmbedding, tensorLastEmbedding,
    lastVariableEquiv_rename_castSucc, oneVariableMvPolynomial,
    lastVariableEquiv_rename_natAdd_uniqueAlgEquiv_symm]

theorem lastCoefficientRank_pos {n : ℕ}
    {polynomial : MvPolynomial (Fin (n + 1)) ℤ} (hpolynomial : polynomial ≠ 0) :
    0 < lastCoefficientRank polynomial := by
  by_contra hpositive
  have hrank : lastCoefficientRank polynomial = 0 := by omega
  have hreconstruction := lastVariableEquiv_eq_tensor_sum polynomial
  have hsum :
      (∑ j, Polynomial.C (tensorFront polynomial j) *
        (tensorLast polynomial j).map
          (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj := j.isLt
    omega
  rw [hsum] at hreconstruction
  apply hpolynomial
  exact (lastVariableEquiv ℤ n).injective (by simpa using hreconstruction)

theorem tensorFront_degreeOf_le {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) (i : Fin n) :
    degreeOf i (tensorFront polynomial j) ≤
      degreeOf i.castSucc polynomial := by
  have hmem : tensorFront polynomial j ∈ lastCoefficientSpan polynomial :=
    (lastCoefficientBasis' polynomial j).property
  refine Submodule.span_induction (p := fun value _ ↦
      degreeOf i value ≤ degreeOf i.castSucc polynomial) ?_ ?_ ?_ ?_ hmem
  · intro value hvalue
    obtain ⟨degree, rfl⟩ := hvalue
    exact degreeOf_coeff_lastVariableEquiv_le ℤ n polynomial i degree.val
  · simp
  · intro left right _ _ hleft hright
    exact (degreeOf_add_le i left right).trans (max_le hleft hright)
  · intro scalar value _ hvalue
    rw [Algebra.smul_def]
    exact (degreeOf_C_mul_le value i scalar).trans hvalue

theorem StableDysonPolynomial.tensorFront_degree_le
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data)
    (j : Fin (lastCoefficientRank polynomial.polynomial)) (i : Fin n) :
    degreeOf i (tensorFront polynomial.polynomial j) ≤ data.degree i.castSucc :=
  (tensorFront_degreeOf_le polynomial.polynomial j i).trans
    (polynomial.degree_le i.castSucc)

theorem DysonPolynomial.tensorFront_degree_le
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data)
    (j : Fin (lastCoefficientRank polynomial.polynomial)) (i : Fin n) :
    degreeOf i (tensorFront polynomial.polynomial j) ≤ data.degree i.castSucc := by
  simpa [DysonPolynomial.toStable, DysonData.toStable] using
    polynomial.toStable.tensorFront_degree_le j i

theorem tensorLast_natDegree_le {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) :
    (tensorLast polynomial j).natDegree ≤
      (lastVariableEquiv ℤ n polynomial).natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro degree hdegree
  rw [coeff_tensorLast]
  have hcoefficient : (lastVariableEquiv ℤ n polynomial).coeff degree = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hdegree
  have hcoordinate : lastCoefficientCoordinate polynomial degree = 0 := by
    apply Subtype.ext
    exact hcoefficient
  rw [hcoordinate]
  simp

theorem tensorLast_natDegree_le_degreeOf_last {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) :
    (tensorLast polynomial j).natDegree ≤
      degreeOf (Fin.last n) polynomial := by
  simpa using tensorLast_natDegree_le polynomial j

theorem StableDysonPolynomial.tensorLast_natDegree_le
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data)
    (j : Fin (lastCoefficientRank polynomial.polynomial)) :
    (tensorLast polynomial.polynomial j).natDegree ≤
      data.degree (Fin.last n) :=
  (tensorLast_natDegree_le_degreeOf_last polynomial.polynomial j).trans
    (polynomial.degree_le (Fin.last n))

theorem DysonPolynomial.tensorLast_natDegree_le
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data)
    (j : Fin (lastCoefficientRank polynomial.polynomial)) :
    (tensorLast polynomial.polynomial j).natDegree ≤
      data.degree (Fin.last n) := by
  simpa [DysonPolynomial.toStable, DysonData.toStable] using
    polynomial.toStable.tensorLast_natDegree_le j

noncomputable def tensorLastDegreeLT {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) :
    Polynomial.degreeLT ℚ ((lastVariableEquiv ℤ n polynomial).natDegree + 1) :=
  ⟨(tensorLast polynomial j).map (Int.castRingHom ℚ), by
    apply Polynomial.mem_degreeLT.2
    have hmap :
        ((tensorLast polynomial j).map (Int.castRingHom ℚ)).natDegree ≤
          (tensorLast polynomial j).natDegree := Polynomial.natDegree_map_le
    apply (Polynomial.degree_le_of_natDegree_le
      (hmap.trans (tensorLast_natDegree_le polynomial j))).trans_lt
    exact_mod_cast Nat.lt_succ_self (lastVariableEquiv ℤ n polynomial).natDegree⟩

theorem tensorLastDegreeLT_linearIndependent {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    LinearIndependent ℚ (tensorLastDegreeLT polynomial) := by
  apply LinearIndependent.of_comp
    (Polynomial.degreeLT ℚ ((lastVariableEquiv ℤ n polynomial).natDegree + 1)).subtype
  simpa [Function.comp_def, tensorLastDegreeLT] using
    tensorLast_map_linearIndependent polynomial

theorem lastCoefficientRank_le {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    lastCoefficientRank polynomial ≤
      (lastVariableEquiv ℤ n polynomial).natDegree + 1 := by
  have hbound :=
    (tensorLastDegreeLT_linearIndependent polynomial).fintype_card_le_finrank
  rw [Fintype.card_fin,
    Module.finrank_eq_card_basis
      (Polynomial.degreeLT.basis ℚ ((lastVariableEquiv ℤ n polynomial).natDegree + 1)),
    Fintype.card_fin] at hbound
  exact hbound

end IntegralTensor

theorem HasIndexAtLeast.finset_prod {σ R ι : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    {degree : σ → ℕ} {point : σ → R}
    (threshold : ι → ℝ) (polynomial : ι → MvPolynomial σ R)
    (set : Finset ι)
    (hindex : ∀ i ∈ set,
      HasIndexAtLeast degree point (threshold i) (polynomial i)) :
    HasIndexAtLeast degree point (∑ i ∈ set, threshold i)
      (∏ i ∈ set, polynomial i) := by
  classical
  induction set using Finset.induction with
  | empty =>
      intro index hweight
      exact False.elim ((not_lt_of_ge (weightedOrder_nonneg degree index)) (by
        simpa using hweight))
  | @insert i set hi inductionHypothesis =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (hindex i (Finset.mem_insert_self i set)).mul
        (inductionHypothesis fun j hj ↦ hindex j (Finset.mem_insert_of_mem hj))

theorem hasIndexAtLeast_zero {σ R : Type*} [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (polynomial : MvPolynomial σ R) :
    HasIndexAtLeast degree point 0 polynomial := by
  intro index hweight
  exact False.elim ((not_lt_of_ge (weightedOrder_nonneg degree index)) hweight)

theorem hasIndexAtLeast_C_zero {σ R : Type*} [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (value : R) :
    HasIndexAtLeast degree point 0 (C value) :=
  hasIndexAtLeast_zero degree point (C value)

noncomputable def derivativeWeight {σ : Type*} (degree : σ → ℕ) : List σ → ℝ
  | [] => 0
  | v :: rest => 1 / degree v + derivativeWeight degree rest

noncomputable def listPDeriv {σ R : Type*} [CommRing R] :
    List σ → MvPolynomial σ R → MvPolynomial σ R
  | [], polynomial => polynomial
  | v :: rest, polynomial =>
      listPDeriv rest (pderiv v polynomial)

theorem HasIndexAtLeast.listPDeriv {σ R : Type*} [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast degree point threshold polynomial)
    (hdegree : ∀ v, 0 < degree v) (derivatives : List σ) :
    HasIndexAtLeast degree point
      (threshold - derivativeWeight degree derivatives)
      (listPDeriv derivatives polynomial) := by
  induction derivatives generalizing threshold polynomial with
  | nil =>
      simpa [derivativeWeight, Submission.Roth.listPDeriv] using hindex
  | cons v rest inductionHypothesis =>
      have hfirst := hindex.pderiv v (hdegree v)
      have hrest := inductionHypothesis hfirst
      convert hrest using 1
      · simp only [derivativeWeight]
        ring
      · rfl

noncomputable def differentialWronskian
    {σ R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (orders : ι → List σ) (family : ι → MvPolynomial σ R) :
    MvPolynomial σ R :=
  Matrix.det (Matrix.of fun row column ↦ listPDeriv (orders row) (family column))

theorem differentialWronskian_hasIndexAtLeast
    {σ R ι : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [Fintype ι] [DecidableEq ι]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    (hdegree : ∀ v, 0 < degree v)
    (orders : ι → List σ) (family : ι → MvPolynomial σ R)
    (hindex : ∀ i, HasIndexAtLeast degree point threshold (family i)) :
    HasIndexAtLeast degree point
      (Fintype.card ι * threshold - ∑ i, derivativeWeight degree (orders i))
      (differentialWronskian orders family) := by
  classical
  rw [differentialWronskian, Matrix.det_apply']
  apply HasIndexAtLeast.finset_sum
  intro permutation _
  have hproduct : HasIndexAtLeast degree point
      (∑ i, (threshold - derivativeWeight degree (orders (permutation i))))
      (∏ i, listPDeriv (orders (permutation i)) (family i)) := by
    apply HasIndexAtLeast.finset_prod
    intro i _
    exact (hindex i).listPDeriv hdegree (orders (permutation i))
  have hterm := (hasIndexAtLeast_C_zero degree point
    ((Equiv.Perm.sign permutation : ℤ) : R)).mul hproduct
  convert hterm using 1
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hsum : (∑ i, derivativeWeight degree (orders (permutation i))) =
        ∑ i, derivativeWeight degree (orders i) :=
      Equiv.sum_comp permutation (fun i ↦ derivativeWeight degree (orders i))
    rw [hsum]
    ring
  · simp

noncomputable def eulerStep {σ R : Type*} [CommRing R]
    (entry : σ × ℕ) (polynomial : MvPolynomial σ R) :
    MvPolynomial σ R :=
  X entry.1 * pderiv entry.1 polynomial - C (entry.2 : R) * polynomial

noncomputable def eulerOperator {σ R : Type*} [CommRing R] :
    List (σ × ℕ) → MvPolynomial σ R → MvPolynomial σ R
  | [], polynomial => polynomial
  | entry :: rest, polynomial => eulerOperator rest (eulerStep entry polynomial)

noncomputable def eulerWeight {σ : Type*} (degree : σ → ℕ) :
    List (σ × ℕ) → ℝ
  | [] => 0
  | entry :: rest => 1 / degree entry.1 + eulerWeight degree rest

theorem HasIndexAtLeast.eulerStep {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast degree point threshold polynomial)
    (hdegree : ∀ v, 0 < degree v) (entry : σ × ℕ) :
    HasIndexAtLeast degree point (threshold - 1 / degree entry.1)
      (eulerStep entry polynomial) := by
  have hderivative := hindex.pderiv entry.1 (hdegree entry.1)
  have hvariable := hasIndexAtLeast_zero degree point (X entry.1 : MvPolynomial σ R)
  have hfirst : HasIndexAtLeast degree point (threshold - 1 / degree entry.1)
      (X entry.1 * MvPolynomial.pderiv entry.1 polynomial) := by
    simpa using hvariable.mul hderivative
  have hconstant : HasIndexAtLeast degree point threshold
      (C (entry.2 : R) * polynomial) := by
    simpa using (hasIndexAtLeast_C_zero degree point (entry.2 : R)).mul hindex
  have hloss : threshold - 1 / degree entry.1 ≤ threshold := by
    exact sub_le_self _ (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hsecond := hconstant.mono hloss
  simpa [Submission.Roth.eulerStep, sub_eq_add_neg] using hfirst.add hsecond.neg

theorem HasIndexAtLeast.eulerOperator {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast degree point threshold polynomial)
    (hdegree : ∀ v, 0 < degree v) (entries : List (σ × ℕ)) :
    HasIndexAtLeast degree point (threshold - eulerWeight degree entries)
      (eulerOperator entries polynomial) := by
  induction entries generalizing threshold polynomial with
  | nil =>
      simpa [eulerWeight, Submission.Roth.eulerOperator] using hindex
  | cons entry rest inductionHypothesis =>
      have hfirst := hindex.eulerStep hdegree entry
      have hrest := inductionHypothesis hfirst
      convert hrest using 1
      · simp only [eulerWeight]
        ring
      · rfl

theorem eulerStep_monomial {σ R : Type*} [DecidableEq σ] [CommRing R]
    (entry : σ × ℕ) (exponent : MultiIndex σ) (coefficient : R) :
    eulerStep entry (monomial exponent coefficient) =
      monomial exponent
        (((exponent entry.1 : R) - entry.2) * coefficient) := by
  rw [eulerStep, X_mul_pderiv_monomial, smul_monomial, C_mul_monomial]
  ext index
  by_cases hindex : exponent = index
  · subst index
    simp
    ring
  · simp [hindex]

theorem eulerStep_eq_sum {σ R : Type*} [DecidableEq σ] [CommRing R]
    (entry : σ × ℕ) (polynomial : MvPolynomial σ R) :
    eulerStep entry polynomial =
      ∑ exponent ∈ polynomial.support,
        monomial exponent
          (((exponent entry.1 : R) - entry.2) * coeff exponent polynomial) := by
  conv_lhs => rw [polynomial.as_sum]
  simp only [eulerStep, map_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro exponent _
  exact eulerStep_monomial entry exponent _

theorem coeff_eulerStep {σ R : Type*} [DecidableEq σ] [CommRing R]
    (entry : σ × ℕ) (exponent : MultiIndex σ)
    (polynomial : MvPolynomial σ R) :
    coeff exponent (eulerStep entry polynomial) =
      ((exponent entry.1 : R) - entry.2) * coeff exponent polynomial := by
  rw [eulerStep_eq_sum]
  by_cases hcoefficient : coeff exponent polynomial = 0 <;>
    simp [coeff_sum, hcoefficient, mem_support_iff]

private theorem eliminatedTail_linearIndependent
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {k : ℕ} (family : Fin (k + 1) → M)
    (hfamily : LinearIndependent K family) (ratio : Fin k → K) :
    LinearIndependent K
      (fun i : Fin k ↦ family i.succ - ratio i • family 0) := by
  rw [Fintype.linearIndependent_iff]
  intro coefficient hsum i
  let extended : Fin (k + 1) → K :=
    Fin.cons (-(∑ j, coefficient j * ratio j)) coefficient
  have hextended : ∑ j, extended j • family j = 0 := by
    rw [Fin.sum_univ_succ]
    dsimp [extended]
    simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [smul_sub, smul_smul] at hsum
    rw [Finset.sum_sub_distrib] at hsum
    calc
      (-∑ j, coefficient j * ratio j) • family 0 +
          ∑ j, coefficient j • family j.succ =
        (∑ j, coefficient j • family j.succ) -
          (∑ j, coefficient j * ratio j) • family 0 := by
            simp
            abel
      _ = (∑ j, coefficient j • family j.succ) -
          ∑ j, (coefficient j * ratio j) • family 0 := by
            rw [Finset.sum_smul]
      _ = 0 := hsum
  have hzero := (Fintype.linearIndependent_iff.mp hfamily extended hextended)
  exact hzero i.succ

private theorem exists_echelon_family
    {σ K : Type*} [Field K] (order : MonomialOrder σ) :
    ∀ {k : ℕ} (family : Fin k → MvPolynomial σ K),
      LinearIndependent K family →
      ∃ echelon : Fin k → MvPolynomial σ K,
        LinearIndependent K echelon ∧
        (∀ i, echelon i ∈ Submodule.span K (Set.range family)) ∧
        Function.Injective (fun i ↦ order.degree (echelon i)) := by
  intro k
  induction k with
  | zero =>
      intro family hfamily
      exact ⟨family, hfamily, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k inductionHypothesis =>
      intro family hfamily
      have hpivot : family 0 ≠ 0 := hfamily.ne_zero 0
      let pivot := order.degree (family 0)
      have hpivotCoeff : coeff pivot (family 0) ≠ 0 := by
        simpa [pivot] using order.coeff_degree_ne_zero_iff.mpr hpivot
      let ratio : Fin k → K :=
        fun i ↦ coeff pivot (family i.succ) / coeff pivot (family 0)
      let tail : Fin k → MvPolynomial σ K :=
        fun i ↦ family i.succ - ratio i • family 0
      have htail : LinearIndependent K tail :=
        eliminatedTail_linearIndependent family hfamily ratio
      obtain ⟨echelonTail, htailIndependent, htailSpan, htailDegree⟩ :=
        inductionHypothesis tail htail
      have htailCoeff (i : Fin k) : coeff pivot (tail i) = 0 := by
        simp only [tail, ratio, coeff_sub, coeff_smul, smul_eq_mul]
        field_simp [hpivotCoeff]
        ring
      have hspanTailKer : Submodule.span K (Set.range tail) ≤
          LinearMap.ker (lcoeff K pivot) := by
        rw [Submodule.span_le]
        rintro polynomial ⟨i, rfl⟩
        exact htailCoeff i
      have hechelonTailCoeff (i : Fin k) : coeff pivot (echelonTail i) = 0 :=
        hspanTailKer (htailSpan i)
      have hpivotNotSpan : family 0 ∉
          Submodule.span K (Set.range echelonTail) := by
        intro hpivotSpan
        have hspanEchelonKer : Submodule.span K (Set.range echelonTail) ≤
            LinearMap.ker (lcoeff K pivot) := by
          rw [Submodule.span_le]
          rintro polynomial ⟨i, rfl⟩
          exact hechelonTailCoeff i
        exact hpivotCoeff (hspanEchelonKer hpivotSpan)
      let echelon : Fin (k + 1) → MvPolynomial σ K :=
        Fin.cons (family 0) echelonTail
      refine ⟨echelon, ?_, ?_, ?_⟩
      · exact htailIndependent.finCons hpivotNotSpan
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact Submodule.subset_span (Set.mem_range_self 0)
        · have htailInFamilySpan : Submodule.span K (Set.range tail) ≤
              Submodule.span K (Set.range family) := by
            rw [Submodule.span_le]
            rintro polynomial ⟨u, rfl⟩
            exact Submodule.sub_mem _
              (Submodule.subset_span (Set.mem_range_self u.succ))
              (Submodule.smul_mem _ _
                (Submodule.subset_span (Set.mem_range_self 0)))
          exact htailInFamilySpan (htailSpan j)
      · intro i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · rfl
          · have hjne : echelonTail j' ≠ 0 := htailIndependent.ne_zero j'
            have hleading : coeff (order.degree (echelonTail j'))
                (echelonTail j') ≠ 0 :=
              order.coeff_degree_ne_zero_iff.mpr hjne
            exfalso
            apply hleading
            have hpivotDegree : pivot = order.degree (echelonTail j') := by
              simpa [echelon, pivot] using hij
            rw [← hpivotDegree]
            exact hechelonTailCoeff j'
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · have hine : echelonTail i' ≠ 0 := htailIndependent.ne_zero i'
            have hleading : coeff (order.degree (echelonTail i'))
                (echelonTail i') ≠ 0 :=
              order.coeff_degree_ne_zero_iff.mpr hine
            exfalso
            apply hleading
            have hpivotDegree : order.degree (echelonTail i') = pivot := by
              simpa [echelon, pivot] using hij
            rw [hpivotDegree]
            exact hechelonTailCoeff i'
          · exact congrArg Fin.succ (htailDegree (by
              simpa [echelon] using hij))

noncomputable def eulerEigenvalue {σ K : Type*} [Field K]
    (entries : List (σ × ℕ)) (exponent : MultiIndex σ) : K :=
  (entries.map fun entry ↦ (exponent entry.1 : K) - entry.2).prod

theorem coeff_eulerOperator {σ K : Type*} [DecidableEq σ] [Field K]
    (entries : List (σ × ℕ)) (exponent : MultiIndex σ)
    (polynomial : MvPolynomial σ K) :
    coeff exponent (eulerOperator entries polynomial) =
      eulerEigenvalue entries exponent * coeff exponent polynomial := by
  induction entries generalizing polynomial with
  | nil => simp [eulerOperator, eulerEigenvalue]
  | cons entry rest inductionHypothesis =>
      rw [eulerOperator, inductionHypothesis, coeff_eulerStep]
      simp only [eulerEigenvalue, List.map_cons, List.prod_cons]
      ring

noncomputable def separatingVariable {σ : Type*}
    (left right : MultiIndex σ) (hne : left ≠ right) : σ :=
  Classical.choose (by
    by_contra hexists
    apply hne
    ext v
    by_contra hv
    exact hexists ⟨v, hv⟩)

theorem separatingVariable_ne {σ : Type*}
    (left right : MultiIndex σ) (hne : left ≠ right) :
    left (separatingVariable left right hne) ≠
      right (separatingVariable left right hne) :=
  Classical.choose_spec (by
    by_contra hexists
    apply hne
    ext v
    by_contra hv
    exact hexists ⟨v, hv⟩)

noncomputable def echelonEntries {σ : Type*} {k : ℕ}
    (pivot : Fin k → MultiIndex σ) (hpivot : Function.Injective pivot)
    (i : Fin k) : List (σ × ℕ) :=
  List.ofFn fun j : Fin i.val ↦
    let earlier : Fin k := ⟨j.val, j.isLt.trans i.isLt⟩
    let hne : pivot i ≠ pivot earlier := hpivot.ne (by
      intro h
      have := congrArg Fin.val h
      simp [earlier] at this
      omega)
    let v := separatingVariable (pivot i) (pivot earlier) hne
    (v, pivot earlier v)

theorem eulerEigenvalue_echelonEntries_self_ne
    {σ K : Type*} [Field K] [CharZero K] {k : ℕ}
    (pivot : Fin k → MultiIndex σ) (hpivot : Function.Injective pivot)
    (i : Fin k) :
    eulerEigenvalue (K := K) (echelonEntries pivot hpivot i) (pivot i) ≠ 0 := by
  apply List.prod_ne_zero
  intro hzero
  rw [List.mem_map] at hzero
  obtain ⟨entry, hentry, hfactor⟩ := hzero
  simp only [echelonEntries] at hentry
  rw [List.mem_ofFn] at hentry
  obtain ⟨j, rfl⟩ := hentry
  let earlier : Fin k := ⟨j.val, j.isLt.trans i.isLt⟩
  let hne : pivot i ≠ pivot earlier := hpivot.ne (by
    intro h
    have := congrArg Fin.val h
    simp [earlier] at this
    omega)
  let v := separatingVariable (pivot i) (pivot earlier) hne
  have hv := separatingVariable_ne (pivot i) (pivot earlier) hne
  dsimp only [earlier, hne, v] at hv hfactor
  have hcast := sub_eq_zero.mp hfactor
  exact hv (Nat.cast_injective hcast)

theorem eulerEigenvalue_echelonEntries_of_lt
    {σ K : Type*} [Field K] {k : ℕ}
    (pivot : Fin k → MultiIndex σ) (hpivot : Function.Injective pivot)
    {i j : Fin k} (hji : j < i) :
    eulerEigenvalue (K := K) (echelonEntries pivot hpivot i) (pivot j) = 0 := by
  apply List.prod_eq_zero
  rw [List.mem_map]
  let position : Fin i.val := ⟨j.val, hji⟩
  let earlier : Fin k := ⟨position.val, position.isLt.trans i.isLt⟩
  let hne : pivot i ≠ pivot earlier := hpivot.ne (by
    intro h
    have := congrArg Fin.val h
    simp [earlier, position] at this
    omega)
  let v := separatingVariable (pivot i) (pivot earlier) hne
  refine ⟨(v, pivot earlier v), ?_, ?_⟩
  · simp only [echelonEntries]
    rw [List.mem_ofFn]
    exact ⟨position, by simp [earlier, v, position]⟩
  · simp only
    have hearlier : earlier = j := by ext; simp [earlier, position]
    rw [hearlier]
    simp

theorem degree_eulerOperator_le {σ K : Type*} [DecidableEq σ] [Field K]
    (order : MonomialOrder σ) (entries : List (σ × ℕ))
    (polynomial : MvPolynomial σ K) :
    order.degree (eulerOperator entries polynomial) ≼[order]
      order.degree polynomial := by
  rw [order.degree_le_iff]
  intro exponent hexponent
  apply order.le_degree
  rw [mem_support_iff] at hexponent ⊢
  intro hzero
  apply hexponent
  rw [coeff_eulerOperator, hzero, mul_zero]

theorem coeff_finset_prod_of_degree_le
    {σ K ι : Type*} [DecidableEq σ] [Field K]
    (order : MonomialOrder σ) (polynomial : ι → MvPolynomial σ K)
    (bound : ι → MultiIndex σ) (set : Finset ι)
    (hdegree : ∀ i ∈ set, order.degree (polynomial i) ≼[order] bound i) :
    coeff (∑ i ∈ set, bound i) (∏ i ∈ set, polynomial i) =
      ∏ i ∈ set, coeff (bound i) (polynomial i) := by
  classical
  by_cases hall : ∀ i ∈ set, order.degree (polynomial i) = bound i
  · have hsum : (∑ i ∈ set, bound i) =
        ∑ i ∈ set, order.degree (polynomial i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hall i hi).symm
    rw [hsum, order.coeff_prod_sum_degree]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [MonomialOrder.leadingCoeff, hall i hi]
  · simp only [not_forall] at hall
    obtain ⟨index, hindex, hne⟩ := hall
    have hstrict : order.degree (polynomial index) ≺[order] bound index :=
      lt_of_le_of_ne (hdegree index hindex) (order.toSyn.injective.ne hne)
    have hcoefficient : coeff (bound index) (polynomial index) = 0 :=
      order.coeff_eq_zero_of_lt hstrict
    have hrhs : (∏ i ∈ set, coeff (bound i) (polynomial i)) = 0 :=
      Finset.prod_eq_zero hindex hcoefficient
    rw [hrhs]
    by_cases hzero : ∃ i ∈ set, polynomial i = 0
    · obtain ⟨i, hi, hpi⟩ := hzero
      rw [Finset.prod_eq_zero hi hpi, coeff_zero]
    · simp only [not_exists, not_and] at hzero
      have hproductDegree := order.degree_prod
        (P := polynomial) (s := set) hzero
      apply order.coeff_eq_zero_of_lt
      rw [hproductDegree]
      simp only [map_sum]
      apply Finset.sum_lt_sum
      · intro i hi
        exact hdegree i hi
      · exact ⟨index, hindex, hstrict⟩

theorem coeff_det_of_column_degree_le
    {σ K ι : Type*} [DecidableEq σ] [Field K]
    [Fintype ι] [DecidableEq ι]
    (order : MonomialOrder σ) (matrix : Matrix ι ι (MvPolynomial σ K))
    (bound : ι → MultiIndex σ)
    (hdegree : ∀ i j, order.degree (matrix i j) ≼[order] bound j) :
    coeff (∑ j, bound j) matrix.det =
      Matrix.det (Matrix.of fun i j ↦ coeff (bound j) (matrix i j)) := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply']
  simp only [coeff_sum]
  apply Finset.sum_congr rfl
  intro permutation _
  change coeff (∑ j, bound j)
      (C (((Equiv.Perm.sign permutation : ℤ) : K)) *
        ∏ i, matrix (permutation i) i) = _
  rw [coeff_C_mul, coeff_finset_prod_of_degree_le order]
  · simp only [Matrix.of_apply]
  · intro j _
    exact hdegree (permutation j) j

noncomputable def echelonEulerWronskian
    {σ K : Type*} [DecidableEq σ] [Field K] {k : ℕ}
    (order : MonomialOrder σ) (echelon : Fin k → MvPolynomial σ K)
    (hpivot : Function.Injective fun i ↦ order.degree (echelon i)) :
    MvPolynomial σ K :=
  Matrix.det (Matrix.of fun i j ↦ eulerOperator
    (echelonEntries (fun j ↦ order.degree (echelon j)) hpivot i) (echelon j))

theorem echelonEulerWronskian_ne_zero
    {σ K : Type*} [DecidableEq σ] [Field K] [CharZero K] {k : ℕ}
    (order : MonomialOrder σ) (echelon : Fin k → MvPolynomial σ K)
    (hechelon : LinearIndependent K echelon)
    (hpivot : Function.Injective fun i ↦ order.degree (echelon i)) :
    echelonEulerWronskian order echelon hpivot ≠ 0 := by
  let pivot : Fin k → MultiIndex σ := fun i ↦ order.degree (echelon i)
  let entries : Fin k → List (σ × ℕ) := echelonEntries pivot hpivot
  let matrix : Matrix (Fin k) (Fin k) (MvPolynomial σ K) :=
    Matrix.of fun i j ↦ eulerOperator (entries i) (echelon j)
  let leadingMatrix : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j ↦ coeff (pivot j) (matrix i j)
  have hdegree (i j : Fin k) :
      order.degree (matrix i j) ≼[order] pivot j :=
    degree_eulerOperator_le order _ _
  have hcoefficient : coeff (∑ j, pivot j) matrix.det = leadingMatrix.det :=
    coeff_det_of_column_degree_le order matrix pivot hdegree
  have htriangular : leadingMatrix.BlockTriangular id := by
    intro i j hji
    simp only [leadingMatrix, matrix, Matrix.of_apply]
    rw [coeff_eulerOperator]
    have heigen := eulerEigenvalue_echelonEntries_of_lt
      (K := K) pivot hpivot (by simpa using hji)
    rw [show entries i = echelonEntries pivot hpivot i by rfl, heigen, zero_mul]
  have hdiagonal (i : Fin k) : leadingMatrix i i ≠ 0 := by
    simp only [leadingMatrix, matrix, Matrix.of_apply]
    rw [coeff_eulerOperator]
    exact mul_ne_zero
      (eulerEigenvalue_echelonEntries_self_ne pivot hpivot i)
      (order.coeff_degree_ne_zero_iff.mpr (hechelon.ne_zero i))
  intro hzero
  have hmatrixZero : matrix.det = 0 := by
    simpa [matrix, entries, pivot, echelonEulerWronskian] using hzero
  have hleadingZero : leadingMatrix.det = 0 := by
    rw [← hcoefficient, hmatrixZero, coeff_zero]
  rw [Matrix.det_of_isUpperTriangular htriangular] at hleadingZero
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiagonal i) hleadingZero

theorem eulerStep_finset_sum
    {σ K ι : Type*} [CommRing K] [Fintype ι]
    (entry : σ × ℕ) (coefficient : ι → K)
    (polynomial : ι → MvPolynomial σ K) :
    eulerStep entry (∑ i, coefficient i • polynomial i) =
      ∑ i, coefficient i • eulerStep entry (polynomial i) := by
  simp [eulerStep, Finset.mul_sum, Finset.sum_sub_distrib, smul_sub]

theorem eulerOperator_finset_sum
    {σ K ι : Type*} [CommRing K] [Fintype ι]
    (entries : List (σ × ℕ)) (coefficient : ι → K)
    (polynomial : ι → MvPolynomial σ K) :
    eulerOperator entries (∑ i, coefficient i • polynomial i) =
      ∑ i, coefficient i • eulerOperator entries (polynomial i) := by
  induction entries generalizing polynomial with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      rw [eulerOperator, eulerStep_finset_sum,
        inductionHypothesis (polynomial := fun i ↦ eulerStep entry (polynomial i))]
      simp [eulerOperator]

theorem eulerWronskian_ne_zero_of_echelon
    {σ K : Type*} [DecidableEq σ] [Field K] {k : ℕ}
    (family echelon : Fin k → MvPolynomial σ K)
    (entries : Fin k → List (σ × ℕ))
    (hechelonSpan : ∀ j, echelon j ∈ Submodule.span K (Set.range family))
    (hechelonWronskian :
      Matrix.det (Matrix.of fun i j ↦ eulerOperator (entries i) (echelon j)) ≠ 0) :
    Matrix.det (Matrix.of fun i j ↦ eulerOperator (entries i) (family j)) ≠ 0 := by
  choose coordinate hcoordinate using fun j ↦
    (Submodule.mem_span_range_iff_exists_fun K).mp (hechelonSpan j)
  let coefficientMatrix : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j ↦ coordinate j i
  let familyMatrix : Matrix (Fin k) (Fin k) (MvPolynomial σ K) :=
    Matrix.of fun i j ↦ eulerOperator (entries i) (family j)
  let echelonMatrix : Matrix (Fin k) (Fin k) (MvPolynomial σ K) :=
    Matrix.of fun i j ↦ eulerOperator (entries i) (echelon j)
  have hmatrix : echelonMatrix = familyMatrix * coefficientMatrix.map C := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    change eulerOperator (entries i) (echelon j) =
      ∑ l, eulerOperator (entries i) (family l) * C (coordinate j l)
    rw [← hcoordinate j, eulerOperator_finset_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [MvPolynomial.smul_eq_C_mul, mul_comm]
  intro hzero
  apply hechelonWronskian
  have hfamilyMatrix : familyMatrix.det = 0 := by
    simpa [familyMatrix] using hzero
  rw [show Matrix.det (Matrix.of fun i j ↦ eulerOperator (entries i) (echelon j)) =
      echelonMatrix.det by rfl, hmatrix, Matrix.det_mul, hfamilyMatrix, zero_mul]

theorem exists_eulerWronskian_ne_zero
    {n k : ℕ} (family : Fin k → MvPolynomial (Fin n) ℚ)
    (hfamily : LinearIndependent ℚ family) :
    ∃ entries : Fin k → List (Fin n × ℕ),
      (∀ i, (entries i).length = i.val) ∧
      Matrix.det (Matrix.of fun i j ↦ eulerOperator (entries i) (family j)) ≠ 0 := by
  let order : MonomialOrder (Fin n) := MonomialOrder.lex
  obtain ⟨echelon, hechelon, hechelonSpan, hpivot⟩ :=
    exists_echelon_family order family hfamily
  let entries : Fin k → List (Fin n × ℕ) :=
    echelonEntries (fun j ↦ order.degree (echelon j)) hpivot
  refine ⟨entries, ?_, ?_⟩
  · intro i
    simp [entries, echelonEntries]
  · apply eulerWronskian_ne_zero_of_echelon family echelon entries hechelonSpan
    simpa [entries, echelonEulerWronskian] using
      echelonEulerWronskian_ne_zero order echelon hechelon hpivot

noncomputable def derivativeRow {σ K : Type*} [CommRing K] {k : ℕ}
    (family : Fin k → MvPolynomial σ K) (word : List σ) :
    Fin k → MvPolynomial σ K :=
  fun j ↦ listPDeriv word (family j)

noncomputable def boundedDerivativeRows {σ K : Type*} [CommRing K] {k : ℕ}
    (family : Fin k → MvPolynomial σ K) (bound : ℕ) :
    Set (Fin k → MvPolynomial σ K) :=
  {row | ∃ word : List σ, word.length ≤ bound ∧ row = derivativeRow family word}

noncomputable def derivativeRowSpan {σ K : Type*} [CommRing K] {k : ℕ}
    (family : Fin k → MvPolynomial σ K) (bound : ℕ) :
    Submodule (MvPolynomial σ K) (Fin k → MvPolynomial σ K) :=
  Submodule.span (MvPolynomial σ K) (boundedDerivativeRows family bound)

theorem listPDeriv_append_single {σ K : Type*} [CommRing K]
    (word : List σ) (v : σ) (polynomial : MvPolynomial σ K) :
    listPDeriv (word ++ [v]) polynomial =
      pderiv v (listPDeriv word polynomial) := by
  induction word generalizing polynomial with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      rw [List.cons_append, listPDeriv, listPDeriv, inductionHypothesis]

theorem derivativeRowSpan_mono {σ K : Type*} [CommRing K] {k : ℕ}
    (family : Fin k → MvPolynomial σ K) {left right : ℕ} (hle : left ≤ right) :
    derivativeRowSpan family left ≤ derivativeRowSpan family right := by
  apply Submodule.span_mono
  rintro row ⟨word, hword, rfl⟩
  exact ⟨word, hword.trans hle, rfl⟩

noncomputable def rowPDeriv {σ K : Type*} [CommRing K] {k : ℕ}
    (v : σ) (row : Fin k → MvPolynomial σ K) :
    Fin k → MvPolynomial σ K :=
  fun j ↦ pderiv v (row j)

theorem rowPDeriv_smul {σ K : Type*} [CommRing K] {k : ℕ}
    (v : σ) (scalar : MvPolynomial σ K)
    (row : Fin k → MvPolynomial σ K) :
    rowPDeriv v (scalar • row) =
      pderiv v scalar • row + scalar • rowPDeriv v row := by
  funext j
  simp only [rowPDeriv, Pi.smul_apply, Pi.add_apply]
  change pderiv v (scalar * row j) =
    pderiv v scalar * row j + scalar * pderiv v (row j)
  rw [pderiv_mul]

theorem rowPDeriv_mem_derivativeRowSpan
    {σ K : Type*} [CommRing K] {k : ℕ}
    (family : Fin k → MvPolynomial σ K) (bound : ℕ) (v : σ)
    {row : Fin k → MvPolynomial σ K}
    (hrow : row ∈ derivativeRowSpan family bound) :
    rowPDeriv v row ∈ derivativeRowSpan family (bound + 1) := by
  apply Submodule.span_induction (R := MvPolynomial σ K)
    (p := fun row _ ↦ rowPDeriv v row ∈ derivativeRowSpan family (bound + 1))
    (s := boundedDerivativeRows family bound)
  · rintro generator ⟨word, hword, rfl⟩
    apply Submodule.subset_span
    refine ⟨word ++ [v], by simp; omega, ?_⟩
    funext j
    exact (listPDeriv_append_single word v (family j)).symm
  · have heq : rowPDeriv v (0 : Fin k → MvPolynomial σ K) = 0 := by
      funext j
      simp [rowPDeriv]
    rw [heq]
    exact (derivativeRowSpan family (bound + 1)).zero_mem
  · intro left right _ _ hleft hright
    have heq : rowPDeriv v (left + right) =
        rowPDeriv v left + rowPDeriv v right := by
      funext j
      simp [rowPDeriv]
    rw [heq]
    exact (derivativeRowSpan family (bound + 1)).add_mem hleft hright
  · intro scalar current hcurrent hderivative
    rw [rowPDeriv_smul]
    apply (derivativeRowSpan family (bound + 1)).add_mem
    · apply (derivativeRowSpan family (bound + 1)).smul_mem
      exact derivativeRowSpan_mono family (Nat.le_succ bound) hcurrent
    · exact (derivativeRowSpan family (bound + 1)).smul_mem scalar hderivative
  · exact hrow

noncomputable def rowEulerStep {σ K : Type*} [CommRing K] {k : ℕ}
    (entry : σ × ℕ) (row : Fin k → MvPolynomial σ K) :
    Fin k → MvPolynomial σ K :=
  fun j ↦ eulerStep entry (row j)

theorem rowEulerStep_mem_derivativeRowSpan
    {σ K : Type*} [CommRing K] {k : ℕ}
    (family : Fin k → MvPolynomial σ K) (bound : ℕ) (entry : σ × ℕ)
    {row : Fin k → MvPolynomial σ K}
    (hrow : row ∈ derivativeRowSpan family bound) :
    rowEulerStep entry row ∈ derivativeRowSpan family (bound + 1) := by
  have hderivative := rowPDeriv_mem_derivativeRowSpan family bound entry.1 hrow
  have hrow' := derivativeRowSpan_mono family (Nat.le_succ bound) hrow
  change (fun j ↦ X entry.1 * pderiv entry.1 (row j) -
    C (entry.2 : K) * row j) ∈ derivativeRowSpan family (bound + 1)
  have hfirst := (derivativeRowSpan family (bound + 1)).smul_mem
    (X entry.1) hderivative
  have hsecond := (derivativeRowSpan family (bound + 1)).smul_mem
    (C (entry.2 : K)) hrow'
  exact (derivativeRowSpan family (bound + 1)).sub_mem hfirst hsecond

noncomputable def rightEulerOperator {σ K : Type*} [CommRing K] :
    List (σ × ℕ) → MvPolynomial σ K → MvPolynomial σ K
  | [], polynomial => polynomial
  | entry :: rest, polynomial => eulerStep entry (rightEulerOperator rest polynomial)

theorem coeff_rightEulerOperator {σ K : Type*} [DecidableEq σ] [Field K]
    (entries : List (σ × ℕ)) (exponent : MultiIndex σ)
    (polynomial : MvPolynomial σ K) :
    coeff exponent (rightEulerOperator entries polynomial) =
      eulerEigenvalue entries exponent * coeff exponent polynomial := by
  induction entries with
  | nil => simp [rightEulerOperator, eulerEigenvalue]
  | cons entry rest inductionHypothesis =>
      rw [rightEulerOperator, coeff_eulerStep, inductionHypothesis]
      simp only [eulerEigenvalue, List.map_cons, List.prod_cons]
      ring

theorem eulerOperator_eq_rightEulerOperator
    {σ K : Type*} [DecidableEq σ] [Field K]
    (entries : List (σ × ℕ)) (polynomial : MvPolynomial σ K) :
    eulerOperator entries polynomial = rightEulerOperator entries polynomial := by
  ext exponent
  rw [coeff_eulerOperator, coeff_rightEulerOperator]

theorem rightEulerRow_mem_derivativeRowSpan
    {σ K : Type*} [DecidableEq σ] [Field K] {k : ℕ}
    (family : Fin k → MvPolynomial σ K) (entries : List (σ × ℕ)) :
    (fun j ↦ rightEulerOperator entries (family j)) ∈
      derivativeRowSpan family entries.length := by
  induction entries with
  | nil =>
      apply Submodule.subset_span
      exact ⟨[], le_rfl, rfl⟩
  | cons entry rest inductionHypothesis =>
      change rowEulerStep entry
        (fun j ↦ rightEulerOperator rest (family j)) ∈ _
      simpa using rowEulerStep_mem_derivativeRowSpan
        family rest.length entry inductionHypothesis

theorem eulerRow_mem_derivativeRowSpan
    {σ K : Type*} [DecidableEq σ] [Field K] {k : ℕ}
    (family : Fin k → MvPolynomial σ K) (entries : List (σ × ℕ)) :
    (fun j ↦ eulerOperator entries (family j)) ∈
      derivativeRowSpan family entries.length := by
  simpa only [eulerOperator_eq_rightEulerOperator] using
    rightEulerRow_mem_derivativeRowSpan family entries

private theorem exists_det_ne_zero_of_rows_mem_span
    {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (generators : ι → Set (ι → R)) (rows : Matrix ι ι R)
    (hrows : ∀ i, rows i ∈ Submodule.span R (generators i))
    (hdet : Matrix.det rows ≠ 0) :
    ∃ selected : Matrix ι ι R,
      (∀ i, selected i ∈ generators i) ∧ Matrix.det selected ≠ 0 := by
  classical
  by_contra hexists
  simp only [not_exists, not_and, not_not] at hexists
  have hlift : ∀ processed : Finset ι, ∀ candidate : Matrix ι ι R,
      (∀ i ∈ processed, candidate i ∈ Submodule.span R (generators i)) →
      (∀ i ∉ processed, candidate i ∈ generators i) →
      Matrix.det candidate = 0 := by
    intro processed
    induction processed using Finset.induction with
    | empty =>
        intro candidate _ hgenerator
        exact hexists candidate (fun i ↦ hgenerator i (by simp))
    | @insert i processed hi inductionHypothesis =>
        intro candidate hspan hgenerator
        have hiSpan : candidate i ∈ Submodule.span R (generators i) :=
          hspan i (Finset.mem_insert_self i processed)
        let predicate := fun row : ι → R ↦
          Matrix.det (Matrix.updateRow candidate i row) = 0
        have hpivot : predicate (candidate i) := by
          apply Submodule.span_induction (R := R)
            (p := fun row _ ↦ predicate row) (s := generators i)
          · intro row hrow
            apply inductionHypothesis (Matrix.updateRow candidate i row)
            · intro j hj
              have hji : j ≠ i := by
                intro h
                subst j
                exact hi hj
              rw [Matrix.updateRow_ne hji]
              exact hspan j (Finset.mem_insert_of_mem hj)
            · intro j hj
              by_cases hji : j = i
              · subst j
                simpa using hrow
              · rw [Matrix.updateRow_ne hji]
                exact hgenerator j (by
                  intro hjinsert
                  exact hj (Finset.mem_of_mem_insert_of_ne hjinsert hji))
          · apply Matrix.det_eq_zero_of_row_eq_zero i
            intro j
            simp
          · intro left right _ _ hleft hright
            simpa [predicate, Matrix.det_updateRow_add] using
              congrArg₂ (· + ·) hleft hright
          · intro scalar row _ hrow
            simp [predicate, Matrix.det_updateRow_smul, hrow]
          · exact hiSpan
        simpa [predicate] using hpivot
  exact hdet (hlift Finset.univ rows (fun i _ ↦ hrows i) (by simp))

theorem exists_differentialWronskian_ne_zero
    {n k : ℕ} (family : Fin k → MvPolynomial (Fin n) ℚ)
    (hfamily : LinearIndependent ℚ family) :
    ∃ orders : Fin k → List (Fin n),
      (∀ i, (orders i).length ≤ i.val) ∧
      differentialWronskian orders family ≠ 0 := by
  obtain ⟨entries, hlength, heuler⟩ :=
    exists_eulerWronskian_ne_zero family hfamily
  let generators : Fin k → Set (Fin k → MvPolynomial (Fin n) ℚ) :=
    fun i ↦ boundedDerivativeRows family i.val
  let rows : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℚ) :=
    Matrix.of fun i j ↦ eulerOperator (entries i) (family j)
  have hrows (i : Fin k) : rows i ∈
      Submodule.span (MvPolynomial (Fin n) ℚ) (generators i) := by
    change (fun j ↦ eulerOperator (entries i) (family j)) ∈
      derivativeRowSpan family i.val
    rw [← hlength i]
    exact eulerRow_mem_derivativeRowSpan family (entries i)
  have hrowsDet : Matrix.det rows ≠ 0 := by
    simpa [rows] using heuler
  obtain ⟨selected, hselected, hselectedDet⟩ :=
    exists_det_ne_zero_of_rows_mem_span generators rows hrows hrowsDet
  choose orders hordersLength horders using fun i ↦ hselected i
  refine ⟨orders, hordersLength, ?_⟩
  change Matrix.det (Matrix.of fun i j ↦ listPDeriv (orders i) (family j)) ≠ 0
  have hselectedEq : selected =
      Matrix.of fun i j ↦ listPDeriv (orders i) (family j) := by
    funext i j
    exact congrFun (horders i) j
  rw [← hselectedEq]
  exact hselectedDet

theorem coeff_hasseDerivative
    {R : Type*} [CommRing R] {n : ℕ}
    (index exponent : Fin n →₀ ℕ) (polynomial : MvPolynomial (Fin n) R) :
    coeff exponent (hasseDerivative index polynomial) =
      coeff (exponent + index) polynomial *
        (diagonalChooseProduct (exponent + index) index : R) := by
  classical
  rw [hasseDerivative_eq_sum_monomials, coeff_sum]
  by_cases hcoefficient : coeff (exponent + index) polynomial = 0
  · rw [hcoefficient, zero_mul]
    apply Finset.sum_eq_zero
    intro original horiginal
    split_ifs with hle
    · rw [coeff_monomial]
      split_ifs with heq
      · have horiginalEq : original = exponent + index := by
          rw [← heq]
          exact (tsub_add_cancel_of_le hle).symm
        subst original
        exact False.elim (MvPolynomial.mem_support_iff.mp horiginal hcoefficient)
      · simp
    · simp
  · rw [Finset.sum_eq_single (exponent + index)]
    · have hle : ∀ v, index v ≤ (exponent + index) v := by
        intro v
        simp only [Finsupp.add_apply]
        omega
      rw [if_pos hle, coeff_monomial,
        if_pos (add_tsub_cancel_right exponent index)]
    · intro original horiginal hne
      split_ifs with hle
      · rw [coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hne
          rw [← heq]
          exact (tsub_add_cancel_of_le hle).symm
        · simp
      · simp
    · exact fun hnotmem =>
        False.elim (hnotmem (MvPolynomial.mem_support_iff.mpr hcoefficient))

theorem succ_mul_diagonalChooseProduct {n : ℕ}
    (exponent index : Fin n →₀ ℕ) (v : Fin n) :
    (exponent v + 1) * diagonalChooseProduct exponent index =
      (index v + 1) * diagonalChooseProduct
        (exponent + Finsupp.single v 1) (index + Finsupp.single v 1) := by
  classical
  let unit : Fin n →₀ ℕ := Finsupp.single v 1
  change (exponent v + 1) * diagonalChooseProduct exponent index =
    (index v + 1) * diagonalChooseProduct (exponent + unit) (index + unit)
  unfold diagonalChooseProduct
  have htail :
      (∏ u ∈ Finset.univ.erase v,
          Nat.choose ((exponent + unit) u) ((index + unit) u)) =
        ∏ u ∈ Finset.univ.erase v, Nat.choose (exponent u) (index u) := by
    apply Finset.prod_congr rfl
    intro u hu
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    simp [unit, huv]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun u ↦ Nat.choose (exponent u) (index u)) (Finset.mem_univ v)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun u ↦ Nat.choose ((exponent + unit) u) ((index + unit) u))
      (Finset.mem_univ v)]
  rw [htail]
  simp only [Finsupp.add_apply, unit, Finsupp.single_eq_same]
  rw [← mul_assoc, Nat.add_one_mul_choose_eq]
  ac_rfl

theorem hasseDerivative_pderiv
    {R : Type*} [CommRing R] {n : ℕ}
    (index : Fin n →₀ ℕ) (v : Fin n)
    (polynomial : MvPolynomial (Fin n) R) :
    hasseDerivative index (pderiv v polynomial) =
      C ((index v + 1 : ℕ) : R) *
        hasseDerivative (index + Finsupp.single v 1) polynomial := by
  classical
  ext exponent
  rw [coeff_hasseDerivative, coeff_pderiv, coeff_C_mul, coeff_hasseDerivative]
  have hchoose := succ_mul_diagonalChooseProduct (exponent + index) index v
  have hchooseR := congrArg (fun value : ℕ ↦ (value : R)) hchoose
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hchooseR
  have hexponent : exponent + index + Finsupp.single v 1 =
      exponent + (index + Finsupp.single v 1) := by ac_rfl
  rw [hexponent] at hchooseR ⊢
  rw [mul_assoc, hchooseR]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem hasseDerivative_zero
    {R : Type*} [CommRing R] {n : ℕ}
    (polynomial : MvPolynomial (Fin n) R) :
    hasseDerivative 0 polynomial = polynomial := by
  ext exponent
  rw [coeff_hasseDerivative]
  simp [diagonalChooseProduct]

noncomputable def derivativeMultiplicity {σ : Type*} [DecidableEq σ] :
    List σ → MultiIndex σ
  | [] => 0
  | v :: rest => derivativeMultiplicity rest + Finsupp.single v 1

noncomputable def derivativeFactorial {σ : Type*} [DecidableEq σ] : List σ → ℕ
  | [] => 1
  | v :: rest =>
      (derivativeMultiplicity rest v + 1) * derivativeFactorial rest

theorem listPDeriv_eq_factorial_mul_hasseDerivative
    {R : Type*} [CommRing R] {n : ℕ}
    (orders : List (Fin n)) (polynomial : MvPolynomial (Fin n) R) :
    listPDeriv orders polynomial =
      C ((derivativeFactorial orders : ℕ) : R) *
        hasseDerivative (derivativeMultiplicity orders) polynomial := by
  induction orders generalizing polynomial with
  | nil =>
      simp [listPDeriv, derivativeFactorial, derivativeMultiplicity,
        hasseDerivative_zero]
  | cons v rest inductionHypothesis =>
      rw [listPDeriv, inductionHypothesis, hasseDerivative_pderiv]
      simp only [derivativeFactorial, derivativeMultiplicity, Nat.cast_mul, map_mul]
      ring

theorem derivativeMultiplicity_sum {n : ℕ} (orders : List (Fin n)) :
    ∑ v, derivativeMultiplicity orders v = orders.length := by
  induction orders with
  | nil => simp [derivativeMultiplicity]
  | cons v rest inductionHypothesis =>
      simp [derivativeMultiplicity, Finset.sum_add_distrib, inductionHypothesis]

noncomputable def hasseWronskian {n k : ℕ}
    (orders : Fin k → MultiIndex (Fin n))
    (family : Fin k → MvPolynomial (Fin n) ℚ) :
    MvPolynomial (Fin n) ℚ :=
  Matrix.det (Matrix.of fun row column ↦ hasseDerivative (orders row) (family column))

theorem exists_hasseWronskian_ne_zero
    {n k : ℕ} (family : Fin k → MvPolynomial (Fin n) ℚ)
    (hfamily : LinearIndependent ℚ family) :
    ∃ orders : Fin k → MultiIndex (Fin n),
      (∀ i, ∑ v, orders i v ≤ i.val) ∧
      hasseWronskian orders family ≠ 0 := by
  obtain ⟨words, hlength, hdet⟩ :=
    exists_differentialWronskian_ne_zero family hfamily
  let orders : Fin k → MultiIndex (Fin n) :=
    fun i ↦ derivativeMultiplicity (words i)
  refine ⟨orders, ?_, ?_⟩
  · intro i
    simpa [orders, derivativeMultiplicity_sum] using hlength i
  · change Matrix.det (Matrix.of fun i j ↦ hasseDerivative (orders i) (family j)) ≠ 0
    change Matrix.det (Matrix.of fun i j ↦ listPDeriv (words i) (family j)) ≠ 0 at hdet
    simp_rw [listPDeriv_eq_factorial_mul_hasseDerivative] at hdet
    change Matrix.det (Matrix.of fun i j ↦
      C ((derivativeFactorial (words i) : ℕ) : ℚ) *
        hasseDerivative (derivativeMultiplicity (words i)) (family j)) ≠ 0 at hdet
    have hdetEq :
        Matrix.det (Matrix.of fun i j ↦
          C ((derivativeFactorial (words i) : ℕ) : ℚ) *
            hasseDerivative (derivativeMultiplicity (words i)) (family j)) =
          (∏ i, C ((derivativeFactorial (words i) : ℕ) : ℚ)) *
            Matrix.det (Matrix.of fun i j ↦
              hasseDerivative (derivativeMultiplicity (words i)) (family j)) := by
      simpa using Matrix.det_mul_column
        (fun i : Fin k ↦ C ((derivativeFactorial (words i) : ℕ) : ℚ))
        (Matrix.of fun i j : Fin k ↦
          hasseDerivative (derivativeMultiplicity (words i)) (family j))
    rw [hdetEq] at hdet
    intro hzero
    apply hdet
    simp [orders, hzero]

noncomputable def integralHasseWronskian {n k : ℕ}
    (orders : Fin k → MultiIndex (Fin n))
    (family : Fin k → MvPolynomial (Fin n) ℤ) :
    MvPolynomial (Fin n) ℤ :=
  Matrix.det (Matrix.of fun row column ↦ hasseDerivative (orders row) (family column))

theorem degreeOf_det_le {σ : Type*} [DecidableEq σ] {rank bound : ℕ} (v : σ)
    (matrix : Matrix (Fin rank) (Fin rank) (MvPolynomial σ ℤ))
    (hentry : ∀ row column, degreeOf v (matrix row column) ≤ bound) :
    degreeOf v matrix.det ≤ rank * bound := by
  classical
  rw [Matrix.det_apply']
  apply (degreeOf_sum_le v Finset.univ fun permutation ↦
    (↑(Equiv.Perm.sign permutation) : MvPolynomial σ ℤ) *
      ∏ i, matrix (permutation i) i).trans
  apply Finset.sup_le
  intro permutation _
  apply (degreeOf_mul_le v _ _).trans
  change degreeOf v (C (↑(Equiv.Perm.sign permutation) : ℤ)) +
      degreeOf v (∏ i, matrix (permutation i) i) ≤ rank * bound
  rw [degreeOf_C, zero_add]
  apply (degreeOf_prod_le v Finset.univ fun i ↦ matrix (permutation i) i).trans
  calc
    ∑ i : Fin rank, degreeOf v (matrix (permutation i) i) ≤
        ∑ _i : Fin rank, bound := Finset.sum_le_sum fun i _ ↦ hentry _ _
    _ = rank * bound := by simp

theorem StableDysonPolynomial.integralHasseWronskian_tensorFront_degree_le
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data)
    (orders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (i : Fin n) :
    degreeOf i
        (integralHasseWronskian orders (tensorFront polynomial.polynomial)) ≤
      lastCoefficientRank polynomial.polynomial * data.degree i.castSucc := by
  unfold integralHasseWronskian
  apply degreeOf_det_le
  intro row column
  exact (degreeOf_hasseDerivative_le i (orders row) _).trans
    (polynomial.tensorFront_degree_le column i)

theorem DysonPolynomial.integralHasseWronskian_tensorFront_degree_le
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data)
    (orders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (i : Fin n) :
    degreeOf i
        (integralHasseWronskian orders (tensorFront polynomial.polynomial)) ≤
      lastCoefficientRank polynomial.polynomial * data.degree i.castSucc := by
  simpa [DysonPolynomial.toStable, DysonData.toStable] using
    polynomial.toStable.integralHasseWronskian_tensorFront_degree_le orders i

theorem StableDysonPolynomial.integralHasseWronskian_tensorLast_degree_le
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data)
    (orders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1)) :
    degreeOf (0 : Fin 1)
        (integralHasseWronskian orders
          (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))) ≤
      lastCoefficientRank polynomial.polynomial * data.degree (Fin.last n) := by
  unfold integralHasseWronskian
  apply degreeOf_det_le
  intro row column
  exact (degreeOf_hasseDerivative_le (0 : Fin 1) (orders row) _).trans
    ((oneVariableMvPolynomial_degreeOf_le _).trans
      (polynomial.tensorLast_natDegree_le column))

theorem DysonPolynomial.integralHasseWronskian_tensorLast_degree_le
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data)
    (orders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1)) :
    degreeOf (0 : Fin 1)
        (integralHasseWronskian orders
          (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))) ≤
      lastCoefficientRank polynomial.polynomial * data.degree (Fin.last n) := by
  simpa [DysonPolynomial.toStable, DysonData.toStable] using
    polynomial.toStable.integralHasseWronskian_tensorLast_degree_le orders

theorem map_integralHasseWronskian {n k : ℕ}
    (orders : Fin k → MultiIndex (Fin n))
    (family : Fin k → MvPolynomial (Fin n) ℤ) :
    map (Int.castRingHom ℚ) (integralHasseWronskian orders family) =
      hasseWronskian orders (fun j ↦ map (Int.castRingHom ℚ) (family j)) := by
  rw [integralHasseWronskian, hasseWronskian, RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro row column
  change map (Int.castRingHom ℚ) (hasseDerivative (orders row) (family column)) =
    hasseDerivative (orders row) (map (Int.castRingHom ℚ) (family column))
  rw [map_hasseDerivative]

theorem exists_integralHasseWronskian_ne_zero
    {n k : ℕ} (family : Fin k → MvPolynomial (Fin n) ℤ)
    (hfamily : LinearIndependent ℚ
      (fun j ↦ map (Int.castRingHom ℚ) (family j))) :
    ∃ orders : Fin k → MultiIndex (Fin n),
      (∀ i, ∑ v, orders i v ≤ i.val) ∧
      integralHasseWronskian orders family ≠ 0 := by
  obtain ⟨orders, horders, hnonzero⟩ :=
    exists_hasseWronskian_ne_zero
      (fun j ↦ map (Int.castRingHom ℚ) (family j)) hfamily
  refine ⟨orders, horders, ?_⟩
  intro hzero
  apply hnonzero
  rw [← map_integralHasseWronskian, hzero, map_zero]

theorem exists_tensorFront_integralHasseWronskian_ne_zero
    {n : ℕ} (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    ∃ orders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n),
      (∀ i, ∑ v, orders i v ≤ i.val) ∧
      integralHasseWronskian orders (tensorFront polynomial) ≠ 0 :=
  exists_integralHasseWronskian_ne_zero
    (tensorFront polynomial) (tensorFront_map_linearIndependent polynomial)

theorem universalShift_rename
    {R σ τ : Type*} [CommRing R]
    (f : σ → τ) (polynomial : MvPolynomial σ R) :
    universalShift (rename f polynomial) =
      rename f (map (rename f).toRingHom (universalShift polynomial)) := by
  induction polynomial using MvPolynomial.induction_on with
  | C coefficient => simp [universalShift]
  | add left right leftHypothesis rightHypothesis =>
      calc
        universalShift (rename f (left + right)) =
            universalShift (rename f left) + universalShift (rename f right) := by
          simp [universalShift]
        _ = rename f (map (rename f).toRingHom (universalShift left)) +
            rename f (map (rename f).toRingHom (universalShift right)) := by
          rw [leftHypothesis, rightHypothesis]
        _ = rename f (map (rename f).toRingHom (universalShift (left + right))) := by
          simp [universalShift]
  | mul_X polynomial i inductionHypothesis =>
      calc
        universalShift (rename f (polynomial * X i)) =
            universalShift (rename f polynomial) * universalShift (rename f (X i)) := by
          simp [universalShift]
        _ = rename f (map (rename f).toRingHom (universalShift polynomial)) *
            universalShift (rename f (X i)) := by rw [inductionHypothesis]
        _ = rename f (map (rename f).toRingHom
            (universalShift (polynomial * X i))) := by
          simp [universalShift]

theorem hasseDerivative_rename
    {R σ τ : Type*} [CommRing R]
    (f : σ → τ) (hf : Function.Injective f)
    (index : MultiIndex σ) (polynomial : MvPolynomial σ R) :
    hasseDerivative (Finsupp.mapDomain f index) (rename f polynomial) =
      rename f (hasseDerivative index polynomial) := by
  rw [hasseDerivative, universalShift_rename]
  rw [coeff_rename_mapDomain f hf]
  rw [coeff_map]
  rfl

theorem hasseDerivative_finset_sum
    {R σ ι : Type*} [CommRing R]
    (index : MultiIndex σ) (values : Finset ι)
    (polynomial : ι → MvPolynomial σ R) :
    hasseDerivative index (∑ value ∈ values, polynomial value) =
      ∑ value ∈ values, hasseDerivative index (polynomial value) := by
  simp [hasseDerivative, universalShift]
  rw [coeff_sum]

noncomputable def combinedHasseOrder {σ τ : Type*}
    (front : MultiIndex σ) (last : MultiIndex τ) : MultiIndex (σ ⊕ τ) :=
  Finsupp.sumElim front last

noncomputable def frontHasseOrder {σ τ : Type*}
    (front : MultiIndex σ) : MultiIndex (σ ⊕ τ) :=
  Finsupp.embDomain Function.Embedding.inl front

noncomputable def lastHasseOrder {σ τ : Type*}
    (last : MultiIndex τ) : MultiIndex (σ ⊕ τ) :=
  Finsupp.embDomain Function.Embedding.inr last

@[simp]
theorem combinedHasseOrder_apply_inl {σ τ : Type*}
    (front : MultiIndex σ) (last : MultiIndex τ) (i : σ) :
    combinedHasseOrder front last (Sum.inl i) = front i := rfl

@[simp]
theorem combinedHasseOrder_apply_inr {σ τ : Type*}
    (front : MultiIndex σ) (last : MultiIndex τ) (i : τ) :
    combinedHasseOrder front last (Sum.inr i) = last i := rfl

@[simp]
theorem frontHasseOrder_apply_inl {σ τ : Type*}
    (front : MultiIndex σ) (i : σ) :
    frontHasseOrder (τ := τ) front (Sum.inl i) = front i := by
  exact Finsupp.embDomain_apply_self Function.Embedding.inl front i

@[simp]
theorem frontHasseOrder_apply_inr {σ τ : Type*}
    (front : MultiIndex σ) (i : τ) :
    frontHasseOrder (τ := τ) front (Sum.inr i) = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  simp

@[simp]
theorem lastHasseOrder_apply_inl {σ τ : Type*}
    (last : MultiIndex τ) (i : σ) :
    lastHasseOrder (σ := σ) last (Sum.inl i) = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  simp

@[simp]
theorem lastHasseOrder_apply_inr {σ τ : Type*}
    (last : MultiIndex τ) (i : τ) :
    lastHasseOrder (σ := σ) last (Sum.inr i) = last i := by
  exact Finsupp.embDomain_apply_self Function.Embedding.inr last i

theorem frontHasseOrder_add_lastHasseOrder {σ τ : Type*}
    (front : MultiIndex σ) (last : MultiIndex τ) :
    frontHasseOrder front + lastHasseOrder last =
      combinedHasseOrder front last := by
  ext (i | i) <;> simp

theorem hasseDerivative_disjoint_mul
    {R σ τ : Type*} [CommRing R]
    (frontOrder : MultiIndex σ) (lastOrder : MultiIndex τ)
    (front : MvPolynomial σ R) (last : MvPolynomial τ R) :
    hasseDerivative (combinedHasseOrder frontOrder lastOrder)
        (rename Sum.inl front * rename Sum.inr last) =
      rename Sum.inl (hasseDerivative frontOrder front) *
        rename Sum.inr (hasseDerivative lastOrder last) := by
  classical
  rw [hasseDerivative]
  have hshift : universalShift (rename Sum.inl front * rename Sum.inr last) =
      universalShift (rename Sum.inl front) * universalShift (rename Sum.inr last) := by
    simp [universalShift]
  rw [hshift, coeff_mul]
  let designated : MultiIndex (σ ⊕ τ) × MultiIndex (σ ⊕ τ) :=
    (frontHasseOrder frontOrder, lastHasseOrder lastOrder)
  have hdesignated : designated ∈
      Finset.HasAntidiagonal.antidiagonal (combinedHasseOrder frontOrder lastOrder) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact frontHasseOrder_add_lastHasseOrder frontOrder lastOrder
  rw [Finset.sum_eq_single designated]
  · change
      coeff (frontHasseOrder frontOrder) (universalShift (rename Sum.inl front)) *
          coeff (lastHasseOrder lastOrder) (universalShift (rename Sum.inr last)) = _
    rw [show frontHasseOrder frontOrder =
      Finsupp.mapDomain Sum.inl frontOrder by
        exact Finsupp.embDomain_eq_mapDomain Function.Embedding.inl frontOrder]
    rw [show lastHasseOrder lastOrder =
      Finsupp.mapDomain Sum.inr lastOrder by
        exact Finsupp.embDomain_eq_mapDomain Function.Embedding.inr lastOrder]
    change hasseDerivative (Finsupp.mapDomain Sum.inl frontOrder) (rename Sum.inl front) *
      hasseDerivative (Finsupp.mapDomain Sum.inr lastOrder) (rename Sum.inr last) = _
    rw [hasseDerivative_rename Sum.inl Sum.inl_injective,
      hasseDerivative_rename Sum.inr Sum.inr_injective]
  · intro pair hpair hpairNe
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpair
    by_cases hleft :
        coeff pair.1 (universalShift (rename Sum.inl front)) = 0
    · rw [hleft, zero_mul]
    · by_cases hright :
          coeff pair.2 (universalShift (rename Sum.inr last)) = 0
      · rw [hright, mul_zero]
      · exfalso
        rw [universalShift_rename] at hleft hright
        obtain ⟨leftOrder, hleftOrder, _⟩ :=
          coeff_rename_ne_zero Sum.inl
            (map (rename Sum.inl).toRingHom (universalShift front)) pair.1 hleft
        obtain ⟨rightOrder, hrightOrder, _⟩ :=
          coeff_rename_ne_zero Sum.inr
            (map (rename Sum.inr).toRingHom (universalShift last)) pair.2 hright
        rw [← hleftOrder, ← hrightOrder] at hpair
        apply hpairNe
        apply Prod.ext
        · rw [← hleftOrder]
          apply Finsupp.ext
          intro coordinate
          cases coordinate with
          | inl i =>
              have hcomponent := DFunLike.congr_fun hpair (Sum.inl i)
              have hrightZero :
                  Finsupp.mapDomain Sum.inr rightOrder (Sum.inl i) = 0 := by
                apply Finsupp.mapDomain_of_notMem_range
                simp
              rw [Finsupp.add_apply, hrightZero, add_zero] at hcomponent
              simp only [designated, frontHasseOrder_apply_inl,
                Finsupp.mapDomain_apply Sum.inl_injective]
              simpa [combinedHasseOrder,
                Finsupp.mapDomain_apply Sum.inl_injective] using hcomponent
          | inr i =>
              rw [Finsupp.mapDomain_of_notMem_range]
              · exact (frontHasseOrder_apply_inr frontOrder i).symm
              · simp
        · rw [← hrightOrder]
          apply Finsupp.ext
          intro coordinate
          cases coordinate with
          | inl i =>
              rw [Finsupp.mapDomain_of_notMem_range]
              · exact (lastHasseOrder_apply_inl lastOrder i).symm
              · simp
          | inr i =>
              have hcomponent := DFunLike.congr_fun hpair (Sum.inr i)
              have hleftZero :
                  Finsupp.mapDomain Sum.inl leftOrder (Sum.inr i) = 0 := by
                apply Finsupp.mapDomain_of_notMem_range
                simp
              rw [Finsupp.add_apply, hleftZero, zero_add] at hcomponent
              simp only [designated, lastHasseOrder_apply_inr,
                Finsupp.mapDomain_apply Sum.inr_injective]
              simpa [combinedHasseOrder,
                Finsupp.mapDomain_apply Sum.inr_injective] using hcomponent
  · simp [hdesignated]

noncomputable def tensorBlockPolynomial {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial (Fin n ⊕ Fin 1) ℤ :=
  rename finSumFinEquiv.symm polynomial

noncomputable def tensorFrontBlockEmbedding {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) :
    MvPolynomial (Fin n ⊕ Fin 1) ℤ :=
  rename Sum.inl (tensorFront polynomial j)

noncomputable def tensorLastBlockEmbedding {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (j : Fin (lastCoefficientRank polynomial)) :
    MvPolynomial (Fin n ⊕ Fin 1) ℤ :=
  rename Sum.inr (oneVariableMvPolynomial (tensorLast polynomial j))

theorem tensorBlockPolynomial_eq_sum {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    tensorBlockPolynomial polynomial = ∑ j,
      tensorFrontBlockEmbedding polynomial j *
        tensorLastBlockEmbedding polynomial j := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  apply rename_injective e e.injective
  rw [tensorBlockPolynomial, rename_rename]
  have hcomp : e ∘ e.symm = id := by
    funext i
    simp
  rw [hcomp, rename_id, map_sum]
  conv_lhs => rw [polynomial_eq_tensorEmbedding_sum polynomial]
  simp only [AlgHom.id_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  congr 1
  · rw [tensorFrontBlockEmbedding, tensorFrontEmbedding, rename_rename]
    apply congrArg (fun f : Fin n → Fin (n + 1) => rename f (tensorFront polynomial j))
    funext i
    exact finSumFinEquiv_apply_left i
  · rw [tensorLastBlockEmbedding, tensorLastEmbedding, rename_rename]
    apply congrArg (fun f : Fin 1 → Fin (n + 1) =>
      rename f (oneVariableMvPolynomial (tensorLast polynomial j)))
    funext i
    exact finSumFinEquiv_apply_right i

theorem exists_tensorLast_integralHasseWronskian_ne_zero
    {n : ℕ} (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    ∃ orders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1),
      (∀ i, ∑ v, orders i v ≤ i.val) ∧
      integralHasseWronskian orders
        (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial j)) ≠ 0 :=
  exists_integralHasseWronskian_ne_zero
    (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial j))
    (oneVariableMvPolynomial_map_linearIndependent polynomial)

noncomputable def integralFrontHasseMatrix {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (orders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n)) :
    Matrix (Fin (lastCoefficientRank polynomial))
      (Fin (lastCoefficientRank polynomial))
      (MvPolynomial (Fin n ⊕ Fin 1) ℤ) :=
  fun row column ↦ rename Sum.inl
    (hasseDerivative (orders row) (tensorFront polynomial column))

noncomputable def integralLastHasseMatrix {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (orders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    Matrix (Fin (lastCoefficientRank polynomial))
      (Fin (lastCoefficientRank polynomial))
      (MvPolynomial (Fin n ⊕ Fin 1) ℤ) :=
  fun row column ↦ rename Sum.inr
    (hasseDerivative (orders row)
      (oneVariableMvPolynomial (tensorLast polynomial column)))

noncomputable def integralMixedHasseMatrix {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    Matrix (Fin (lastCoefficientRank polynomial))
      (Fin (lastCoefficientRank polynomial))
      (MvPolynomial (Fin n ⊕ Fin 1) ℤ) :=
  fun row column ↦ hasseDerivative
    (combinedHasseOrder (frontOrders row) (lastOrders column))
    (tensorBlockPolynomial polynomial)

theorem integralMixedHasseMatrix_eq_mul {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    integralMixedHasseMatrix polynomial frontOrders lastOrders =
      integralFrontHasseMatrix polynomial frontOrders *
        (integralLastHasseMatrix polynomial lastOrders).transpose := by
  classical
  apply Matrix.ext
  intro row column
  rw [integralMixedHasseMatrix, tensorBlockPolynomial_eq_sum]
  change hasseDerivative
      (combinedHasseOrder (frontOrders row) (lastOrders column))
      (∑ j, tensorFrontBlockEmbedding polynomial j *
        tensorLastBlockEmbedding polynomial j) =
    ∑ j, rename Sum.inl
        (hasseDerivative (frontOrders row) (tensorFront polynomial j)) *
      rename Sum.inr
        (hasseDerivative (lastOrders column)
          (oneVariableMvPolynomial (tensorLast polynomial j)))
  rw [show hasseDerivative
      (combinedHasseOrder (frontOrders row) (lastOrders column))
      (∑ j, tensorFrontBlockEmbedding polynomial j *
        tensorLastBlockEmbedding polynomial j) =
    ∑ j, hasseDerivative
      (combinedHasseOrder (frontOrders row) (lastOrders column))
      (tensorFrontBlockEmbedding polynomial j *
        tensorLastBlockEmbedding polynomial j) by
      simpa using
        (hasseDerivative_finset_sum
          (combinedHasseOrder (frontOrders row) (lastOrders column))
          Finset.univ
          (fun j ↦ tensorFrontBlockEmbedding polynomial j *
            tensorLastBlockEmbedding polynomial j))]
  apply Finset.sum_congr rfl
  intro j _
  exact hasseDerivative_disjoint_mul
    (frontOrders row) (lastOrders column)
    (tensorFront polynomial j)
    (oneVariableMvPolynomial (tensorLast polynomial j))

noncomputable def integralMixedHasseDeterminant {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    MvPolynomial (Fin n ⊕ Fin 1) ℤ :=
  Matrix.det (integralMixedHasseMatrix polynomial frontOrders lastOrders)

theorem det_integralFrontHasseMatrix {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (orders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n)) :
    Matrix.det (integralFrontHasseMatrix polynomial orders) =
      rename Sum.inl (integralHasseWronskian orders (tensorFront polynomial)) := by
  change Matrix.det (Matrix.of fun row column ↦ rename Sum.inl
    (hasseDerivative (orders row) (tensorFront polynomial column))) = _
  rw [integralHasseWronskian]
  let matrix : Matrix (Fin (lastCoefficientRank polynomial))
      (Fin (lastCoefficientRank polynomial)) (MvPolynomial (Fin n) ℤ) :=
    fun row column ↦
      hasseDerivative (orders row) (tensorFront polynomial column)
  calc
    Matrix.det (Matrix.of fun row column ↦ rename Sum.inl (matrix row column)) =
        Matrix.det ((rename Sum.inl).toRingHom.mapMatrix matrix) := by
      congr 1
    _ = rename Sum.inl (Matrix.det matrix) :=
      (RingHom.map_det (rename Sum.inl).toRingHom matrix).symm

theorem det_integralLastHasseMatrix {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (orders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    Matrix.det (integralLastHasseMatrix polynomial orders) =
      rename Sum.inr (integralHasseWronskian orders
        (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial j))) := by
  change Matrix.det (Matrix.of fun row column ↦ rename Sum.inr
    (hasseDerivative (orders row)
      (oneVariableMvPolynomial (tensorLast polynomial column)))) = _
  rw [integralHasseWronskian]
  let matrix : Matrix (Fin (lastCoefficientRank polynomial))
      (Fin (lastCoefficientRank polynomial)) (MvPolynomial (Fin 1) ℤ) :=
    fun row column ↦ hasseDerivative (orders row)
      (oneVariableMvPolynomial (tensorLast polynomial column))
  calc
    Matrix.det (Matrix.of fun row column ↦ rename Sum.inr (matrix row column)) =
        Matrix.det ((rename Sum.inr).toRingHom.mapMatrix matrix) := by
      congr 1
    _ = rename Sum.inr (Matrix.det matrix) :=
      (RingHom.map_det (rename Sum.inr).toRingHom matrix).symm

theorem integralMixedHasseDeterminant_eq_mul {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    integralMixedHasseDeterminant polynomial frontOrders lastOrders =
      rename Sum.inl
          (integralHasseWronskian frontOrders (tensorFront polynomial)) *
        rename Sum.inr
          (integralHasseWronskian lastOrders
            (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial j))) := by
  rw [integralMixedHasseDeterminant,
    integralMixedHasseMatrix_eq_mul, Matrix.det_mul,
    Matrix.det_transpose, det_integralFrontHasseMatrix,
    det_integralLastHasseMatrix]

theorem exists_integralMixedHasseDeterminant_ne_zero {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ) :
    ∃ frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n),
      ∃ lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1),
        (∀ i, ∑ v, frontOrders i v ≤ i.val) ∧
        (∀ i, ∑ v, lastOrders i v ≤ i.val) ∧
        integralHasseWronskian frontOrders (tensorFront polynomial) ≠ 0 ∧
        integralHasseWronskian lastOrders
          (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial j)) ≠ 0 ∧
        integralMixedHasseDeterminant polynomial frontOrders lastOrders =
          rename Sum.inl
              (integralHasseWronskian frontOrders (tensorFront polynomial)) *
            rename Sum.inr
              (integralHasseWronskian lastOrders
                (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial j))) ∧
        integralMixedHasseDeterminant polynomial frontOrders lastOrders ≠ 0 := by
  obtain ⟨frontOrders, hfrontOrders, hfrontNonzero⟩ :=
    exists_tensorFront_integralHasseWronskian_ne_zero polynomial
  obtain ⟨lastOrders, hlastOrders, hlastNonzero⟩ :=
    exists_tensorLast_integralHasseWronskian_ne_zero polynomial
  refine ⟨frontOrders, lastOrders, hfrontOrders, hlastOrders,
    hfrontNonzero, hlastNonzero,
    integralMixedHasseDeterminant_eq_mul polynomial frontOrders lastOrders, ?_⟩
  rw [integralMixedHasseDeterminant_eq_mul]
  apply mul_ne_zero
  · exact (rename_injective Sum.inl Sum.inl_injective).ne hfrontNonzero
  · exact (rename_injective Sum.inr Sum.inr_injective).ne hlastNonzero

noncomputable def intCoeffL1 {σ : Type*} (polynomial : MvPolynomial σ ℤ) : ℕ :=
  ∑ index ∈ polynomial.support, (coeff index polynomial).natAbs

theorem intCoeffL1_eq_sum_of_support_subset
    {σ : Type*} (polynomial : MvPolynomial σ ℤ) (indices : Finset (MultiIndex σ))
    (hindices : polynomial.support ⊆ indices) :
    intCoeffL1 polynomial =
      ∑ index ∈ indices, (coeff index polynomial).natAbs := by
  classical
  apply Finset.sum_subset hindices
  intro index _ hindex
  rw [notMem_support_iff.mp hindex]
  simp

@[simp]
theorem intCoeffL1_zero {σ : Type*} :
    intCoeffL1 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [intCoeffL1]

@[simp]
theorem intCoeffL1_monomial {σ : Type*}
    (index : MultiIndex σ) (coefficient : ℤ) :
    intCoeffL1 (monomial index coefficient) = coefficient.natAbs := by
  classical
  by_cases hcoefficient : coefficient = 0
  · subst coefficient
    simp
  · simp [intCoeffL1, support_monomial, hcoefficient]

theorem intCoeffL1_add_le {σ : Type*}
    (left right : MvPolynomial σ ℤ) :
    intCoeffL1 (left + right) ≤
      intCoeffL1 left + intCoeffL1 right := by
  classical
  rw [intCoeffL1_eq_sum_of_support_subset (left + right)
    (left.support ∪ right.support) support_add]
  calc
    (∑ index ∈ left.support ∪ right.support,
        (coeff index (left + right)).natAbs) ≤
        ∑ index ∈ left.support ∪ right.support,
          ((coeff index left).natAbs + (coeff index right).natAbs) := by
      apply Finset.sum_le_sum
      intro index _
      rw [coeff_add]
      exact Int.natAbs_add_le _ _
    _ = (∑ index ∈ left.support ∪ right.support,
          (coeff index left).natAbs) +
        ∑ index ∈ left.support ∪ right.support,
          (coeff index right).natAbs := by
      rw [Finset.sum_add_distrib]
    _ = intCoeffL1 left + intCoeffL1 right := by
      rw [← intCoeffL1_eq_sum_of_support_subset left
          (left.support ∪ right.support) Finset.subset_union_left,
        ← intCoeffL1_eq_sum_of_support_subset right
          (left.support ∪ right.support) Finset.subset_union_right]

theorem intCoeffL1_finset_sum_le
    {σ ι : Type*} (values : Finset ι) (polynomial : ι → MvPolynomial σ ℤ) :
    intCoeffL1 (∑ value ∈ values, polynomial value) ≤
      ∑ value ∈ values, intCoeffL1 (polynomial value) := by
  classical
  induction values using Finset.induction_on with
  | empty => simp
  | @insert value values hvalue inductionHypothesis =>
      simp only [Finset.sum_insert hvalue]
      exact (intCoeffL1_add_le _ _).trans
        (Nat.add_le_add_left inductionHypothesis _)

theorem intCoeffL1_mul_le {σ : Type*}
    (left right : MvPolynomial σ ℤ) :
    intCoeffL1 (left * right) ≤
      intCoeffL1 left * intCoeffL1 right := by
  classical
  conv_lhs =>
    rw [left.as_sum, Finset.sum_mul]
  apply (intCoeffL1_finset_sum_le left.support
    (fun leftIndex ↦ monomial leftIndex (coeff leftIndex left) * right)).trans
  calc
    (∑ leftIndex ∈ left.support,
        intCoeffL1 (monomial leftIndex (coeff leftIndex left) * right)) ≤
      ∑ leftIndex ∈ left.support,
        (coeff leftIndex left).natAbs * intCoeffL1 right := by
      apply Finset.sum_le_sum
      intro leftIndex _
      conv_lhs =>
        rw [right.as_sum, Finset.mul_sum]
      apply (intCoeffL1_finset_sum_le right.support
        (fun rightIndex ↦ monomial leftIndex (coeff leftIndex left) *
          monomial rightIndex (coeff rightIndex right))).trans
      calc
        (∑ rightIndex ∈ right.support,
            intCoeffL1
              (monomial leftIndex (coeff leftIndex left) *
                monomial rightIndex (coeff rightIndex right))) =
          ∑ rightIndex ∈ right.support,
            (coeff leftIndex left).natAbs *
              (coeff rightIndex right).natAbs := by
          apply Finset.sum_congr rfl
          intro rightIndex _
          rw [monomial_mul, intCoeffL1_monomial, Int.natAbs_mul]
        _ = (coeff leftIndex left).natAbs * intCoeffL1 right := by
          rw [intCoeffL1, Finset.mul_sum]
      exact le_rfl
    _ = intCoeffL1 left * intCoeffL1 right := by
      simp [intCoeffL1, Finset.sum_mul]


theorem intCoeffL1_rename
    {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (polynomial : MvPolynomial σ ℤ) :
    intCoeffL1 (rename f polynomial) = intCoeffL1 polynomial := by
  classical
  rw [intCoeffL1, support_rename_of_injective hf]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro index _
    rw [coeff_rename_mapDomain f hf]
  · exact (Finsupp.mapDomain_injective hf).injOn


theorem diagonalChooseProduct_le_two_pow_totalDegree
    {n : ℕ} (degree : Fin n → ℕ) (exponent index : MultiIndex (Fin n))
    (hexponent : ∀ v, exponent v ≤ degree v) :
    diagonalChooseProduct exponent index ≤ 2 ^ totalDegree degree := by
  unfold diagonalChooseProduct totalDegree
  calc
    ∏ v, Nat.choose (exponent v) (index v) ≤ ∏ v, 2 ^ exponent v := by
      apply Finset.prod_le_prod
      · exact fun _ _ ↦ Nat.zero_le _
      · intro v _
        exact Nat.choose_le_two_pow (exponent v) (index v)
    _ = 2 ^ ∑ v, exponent v := by
      simpa using Finset.prod_pow_eq_pow_sum Finset.univ exponent 2
    _ ≤ 2 ^ ∑ v, degree v := by
      apply pow_le_pow_right₀ (by omega : 1 ≤ (2 : ℕ))
      exact Finset.sum_le_sum fun v _ ↦ hexponent v

theorem intCoeffL1_hasseDerivative_le
    {n : ℕ} (degree : Fin n → ℕ) (index : MultiIndex (Fin n))
    (polynomial : MvPolynomial (Fin n) ℤ)
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v) :
    intCoeffL1 (hasseDerivative index polynomial) ≤
      2 ^ totalDegree degree * intCoeffL1 polynomial := by
  classical
  conv_lhs => rw [polynomial.as_sum]
  rw [hasseDerivative_finset_sum]
  apply (intCoeffL1_finset_sum_le polynomial.support
    (fun exponent ↦ hasseDerivative index
      (monomial exponent (coeff exponent polynomial)))).trans
  calc
    (∑ exponent ∈ polynomial.support,
        intCoeffL1
          (hasseDerivative index (monomial exponent (coeff exponent polynomial)))) ≤
      ∑ exponent ∈ polynomial.support,
        2 ^ totalDegree degree * (coeff exponent polynomial).natAbs := by
      apply Finset.sum_le_sum
      intro exponent hexponent
      rw [hasseDerivative_monomial_formula]
      split_ifs with hle
      · rw [intCoeffL1_monomial, Int.natAbs_mul]
        simp only [Int.natAbs_natCast]
        rw [mul_comm (coeff exponent polynomial).natAbs]
        apply Nat.mul_le_mul_right
        apply diagonalChooseProduct_le_two_pow_totalDegree degree exponent index
        intro v
        exact (monomial_le_degreeOf v hexponent).trans (hdegree v)
      · simp
    _ = 2 ^ totalDegree degree * intCoeffL1 polynomial := by
      rw [intCoeffL1, Finset.mul_sum]


@[simp]
theorem intCoeffL1_C {σ : Type*} (coefficient : ℤ) :
    intCoeffL1 (C coefficient : MvPolynomial σ ℤ) = coefficient.natAbs := by
  rw [C_apply, intCoeffL1_monomial]

@[simp]
theorem intCoeffL1_one {σ : Type*} :
    intCoeffL1 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [one_def, intCoeffL1_monomial]
  simp

theorem intCoeffL1_finset_prod_le
    {σ ι : Type*} (values : Finset ι) (polynomial : ι → MvPolynomial σ ℤ) :
    intCoeffL1 (∏ value ∈ values, polynomial value) ≤
      ∏ value ∈ values, intCoeffL1 (polynomial value) := by
  classical
  induction values using Finset.induction_on with
  | empty => simp
  | @insert value values hvalue inductionHypothesis =>
      simp only [Finset.prod_insert hvalue]
      exact (intCoeffL1_mul_le _ _).trans
        (Nat.mul_le_mul_left _ inductionHypothesis)

theorem intCoeffL1_det_le
    {σ : Type*} {rank bound : ℕ}
    (matrix : Matrix (Fin rank) (Fin rank) (MvPolynomial σ ℤ))
    (hentry : ∀ row column, intCoeffL1 (matrix row column) ≤ bound) :
    intCoeffL1 matrix.det ≤ rank.factorial * bound ^ rank := by
  classical
  rw [Matrix.det_apply']
  apply (intCoeffL1_finset_sum_le Finset.univ
    (fun permutation ↦ (↑↑(Equiv.Perm.sign permutation) : MvPolynomial σ ℤ) *
      ∏ i, matrix (permutation i) i)).trans
  calc
    (∑ permutation,
        intCoeffL1
          ((↑↑(Equiv.Perm.sign permutation) : MvPolynomial σ ℤ) *
            ∏ i, matrix (permutation i) i)) ≤
      ∑ _permutation : Equiv.Perm (Fin rank), bound ^ rank := by
      apply Finset.sum_le_sum
      intro permutation _
      apply (intCoeffL1_mul_le _ _).trans
      have hsign : intCoeffL1
          (↑↑(Equiv.Perm.sign permutation) : MvPolynomial σ ℤ) = 1 := by
        change intCoeffL1
          (C (↑(Equiv.Perm.sign permutation) : ℤ) : MvPolynomial σ ℤ) = 1
        rw [intCoeffL1_C]
        simp
      rw [hsign, one_mul]
      apply (intCoeffL1_finset_prod_le Finset.univ
        (fun i ↦ matrix (permutation i) i)).trans
      calc
        (∏ i, intCoeffL1 (matrix (permutation i) i)) ≤ ∏ _i : Fin rank, bound := by
          apply Finset.prod_le_prod
          · exact fun _ _ ↦ Nat.zero_le _
          · intro i _
            exact hentry (permutation i) i
        _ = bound ^ rank := by simp
    _ = rank.factorial * bound ^ rank := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
      simp


theorem intCoeffL1_cast_le_card_mul
    {σ : Type*} (height : ℝ) (polynomial : MvPolynomial σ ℤ)
    (hcoefficient : CoefficientBound height polynomial) :
    (intCoeffL1 polynomial : ℝ) ≤ polynomial.support.card * height := by
  classical
  rw [intCoeffL1]
  push_cast
  calc
    (∑ index ∈ polynomial.support, ((coeff index polynomial).natAbs : ℝ)) =
        ∑ index ∈ polynomial.support, |((coeff index polynomial : ℤ) : ℝ)| := by
      apply Finset.sum_congr rfl
      intro index _
      simp
    _ ≤ ∑ _index ∈ polynomial.support, height := by
      apply Finset.sum_le_sum
      intro index _
      exact hcoefficient index
    _ = polynomial.support.card * height := by
      rw [Finset.sum_const, nsmul_eq_mul]

theorem intCoeffL1_cast_le_two_pow_totalDegree_mul
    {n : ℕ} (height : ℝ) (degree : Fin n → ℕ)
    (polynomial : MvPolynomial (Fin n) ℤ)
    (hheight : 0 ≤ height) (hdegreePos : ∀ v, 0 < degree v)
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v)
    (hcoefficient : CoefficientBound height polynomial) :
    (intCoeffL1 polynomial : ℝ) ≤
      (2 : ℝ) ^ totalDegree degree * height := by
  have hsupport : polynomial.support.card ≤ 2 ^ totalDegree degree :=
    (support_card_le_monomialBox_of_degreeOf_le degree polynomial hdegree).trans
      (card_monomialBox_le_two_pow_totalDegree degree hdegreePos)
  calc
    (intCoeffL1 polynomial : ℝ) ≤
        polynomial.support.card * height :=
      intCoeffL1_cast_le_card_mul height polynomial hcoefficient
    _ ≤ (2 ^ totalDegree degree : ℕ) * height := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsupport) hheight
    _ = (2 : ℝ) ^ totalDegree degree * height := by norm_num


theorem coeff_finset_sum_monomial_of_injective
    {σ ι : Type*} [DecidableEq σ]
    (values : Finset ι) (exponent : ι → MultiIndex σ)
    (coefficient : ι → ℤ) (hinjective : Set.InjOn exponent values)
    {value : ι} (hvalue : value ∈ values) :
    coeff (exponent value)
      (∑ i ∈ values, monomial (exponent i) (coefficient i)) = coefficient value := by
  classical
  rw [coeff_sum]
  calc
    (∑ i ∈ values, coeff (exponent value)
        (monomial (exponent i) (coefficient i))) =
        coeff (exponent value)
          (monomial (exponent value) (coefficient value)) := by
      apply Finset.sum_eq_single value
      · intro other hother hne
        rw [coeff_monomial, if_neg]
        intro hequal
        exact hne (hinjective hother hvalue hequal)
      · exact fun hnotmem ↦ False.elim (hnotmem hvalue)
    _ = coefficient value := by simp

theorem support_finset_sum_monomial_of_injective
    {σ ι : Type*} [DecidableEq σ]
    (values : Finset ι) (exponent : ι → MultiIndex σ)
    (coefficient : ι → ℤ) (hinjective : Set.InjOn exponent values)
    (hcoefficient : ∀ i ∈ values, coefficient i ≠ 0) :
    (∑ i ∈ values, monomial (exponent i) (coefficient i)).support =
      values.image exponent := by
  classical
  apply Finset.Subset.antisymm
  · apply support_sum.trans
    intro index hindex
    rw [Finset.mem_biUnion] at hindex
    obtain ⟨i, hi, hindex⟩ := hindex
    rw [support_monomial, if_neg (hcoefficient i hi)] at hindex
    exact Finset.mem_image.mpr ⟨i, hi, (Finset.mem_singleton.mp hindex).symm⟩
  · intro index hindex
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hindex
    rw [mem_support_iff,
      coeff_finset_sum_monomial_of_injective values exponent coefficient hinjective hi]
    exact hcoefficient i hi

theorem intCoeffL1_finset_sum_monomial_of_injective
    {σ ι : Type*} [DecidableEq σ]
    (values : Finset ι) (exponent : ι → MultiIndex σ)
    (coefficient : ι → ℤ) (hinjective : Set.InjOn exponent values)
    (hcoefficient : ∀ i ∈ values, coefficient i ≠ 0) :
    intCoeffL1 (∑ i ∈ values, monomial (exponent i) (coefficient i)) =
      ∑ i ∈ values, (coefficient i).natAbs := by
  classical
  rw [intCoeffL1,
    support_finset_sum_monomial_of_injective values exponent coefficient
      hinjective hcoefficient,
    Finset.sum_image hinjective]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_finset_sum_monomial_of_injective values exponent coefficient hinjective hi]

noncomputable def disjointExponent {σ τ : Type*}
    (pair : MultiIndex σ × MultiIndex τ) : MultiIndex (σ ⊕ τ) :=
  Finsupp.sumElim pair.1 pair.2

theorem disjointExponent_injective {σ τ : Type*} :
    Function.Injective (disjointExponent :
      MultiIndex σ × MultiIndex τ → MultiIndex (σ ⊕ τ)) := by
  intro left right hequal
  apply Prod.ext
  · apply Finsupp.ext
    intro i
    have h := DFunLike.congr_fun hequal (Sum.inl i)
    exact h
  · apply Finsupp.ext
    intro i
    have h := DFunLike.congr_fun hequal (Sum.inr i)
    exact h

theorem disjoint_product_eq_sum_monomial
    {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (front : MvPolynomial σ ℤ) (last : MvPolynomial τ ℤ) :
    rename Sum.inl front * rename Sum.inr last =
      ∑ pair ∈ front.support ×ˢ last.support,
        monomial (disjointExponent pair)
          (coeff pair.1 front * coeff pair.2 last) := by
  classical
  calc
    rename Sum.inl front * rename Sum.inr last =
        rename Sum.inl (∑ index ∈ front.support,
          monomial index (coeff index front)) *
          rename Sum.inr (∑ index ∈ last.support,
            monomial index (coeff index last)) := by
      rw [← front.as_sum, ← last.as_sum]
    _ = (∑ index ∈ front.support,
          rename Sum.inl (monomial index (coeff index front))) *
        ∑ index ∈ last.support,
          rename Sum.inr (monomial index (coeff index last)) := by
      rw [map_sum, map_sum]
    _ = ∑ pair ∈ front.support ×ˢ last.support,
        monomial (disjointExponent pair)
          (coeff pair.1 front * coeff pair.2 last) := by
      rw [Finset.sum_mul, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro frontIndex _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro lastIndex _
      rw [rename_monomial, rename_monomial, monomial_mul]
      congr 2
      ext (i | i)
      · have hlast :
            Finsupp.mapDomain Sum.inr lastIndex (Sum.inl i) = 0 := by
          apply Finsupp.mapDomain_of_notMem_range
          simp
        rw [Finsupp.add_apply,
          Finsupp.mapDomain_apply Sum.inl_injective, hlast, add_zero]
        rfl
      · have hfront :
            Finsupp.mapDomain Sum.inl frontIndex (Sum.inr i) = 0 := by
          apply Finsupp.mapDomain_of_notMem_range
          simp
        rw [Finsupp.add_apply, hfront, zero_add,
          Finsupp.mapDomain_apply Sum.inr_injective]
        rfl

theorem intCoeffL1_disjoint_mul
    {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (front : MvPolynomial σ ℤ) (last : MvPolynomial τ ℤ) :
    intCoeffL1 (rename Sum.inl front * rename Sum.inr last) =
      intCoeffL1 front * intCoeffL1 last := by
  classical
  rw [disjoint_product_eq_sum_monomial]
  rw [intCoeffL1_finset_sum_monomial_of_injective]
  · rw [Finset.sum_product, intCoeffL1, intCoeffL1]
    simp_rw [Int.natAbs_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro frontIndex _
    rw [Finset.mul_sum]
  · exact disjointExponent_injective.injOn
  · intro pair hpair
    rw [Finset.mem_product] at hpair
    exact mul_ne_zero (mem_support_iff.mp hpair.1) (mem_support_iff.mp hpair.2)


theorem one_le_intCoeffL1_of_ne_zero
    {σ : Type*} {polynomial : MvPolynomial σ ℤ} (hpolynomial : polynomial ≠ 0) :
    1 ≤ intCoeffL1 polynomial := by
  classical
  obtain ⟨index, hindex⟩ := support_nonempty.mpr hpolynomial
  have hcoefficient : coeff index polynomial ≠ 0 := mem_support_iff.mp hindex
  have hpositive : 0 < (coeff index polynomial).natAbs := Int.natAbs_pos.mpr hcoefficient
  apply hpositive.trans_le
  change (coeff index polynomial).natAbs ≤
    ∑ index ∈ polynomial.support, (coeff index polynomial).natAbs
  exact Finset.single_le_sum
    (f := fun index ↦ (coeff index polynomial).natAbs)
    (fun _ _ ↦ Nat.zero_le _) hindex

theorem coeff_abs_le_intCoeffL1
    {σ : Type*} (polynomial : MvPolynomial σ ℤ) (index : MultiIndex σ) :
    |((coeff index polynomial : ℤ) : ℝ)| ≤ (intCoeffL1 polynomial : ℝ) := by
  classical
  by_cases hcoefficient : coeff index polynomial = 0
  · rw [hcoefficient]
    simp
  · have hindex : index ∈ polynomial.support := mem_support_iff.mpr hcoefficient
    have hnat : (coeff index polynomial).natAbs ≤ intCoeffL1 polynomial := by
      change (coeff index polynomial).natAbs ≤
        ∑ exponent ∈ polynomial.support, (coeff exponent polynomial).natAbs
      exact Finset.single_le_sum
        (f := fun exponent ↦ (coeff exponent polynomial).natAbs)
        (fun _ _ ↦ Nat.zero_le _) hindex
    calc
      |((coeff index polynomial : ℤ) : ℝ)| =
          ((coeff index polynomial).natAbs : ℝ) := by simp
      _ ≤ (intCoeffL1 polynomial : ℝ) := by exact_mod_cast hnat

theorem coefficientBound_intCoeffL1
    {σ : Type*} (polynomial : MvPolynomial σ ℤ) :
    CoefficientBound (intCoeffL1 polynomial : ℝ) polynomial := by
  intro index
  exact coeff_abs_le_intCoeffL1 polynomial index

noncomputable def originalCombinedHasseOrder {n : ℕ}
    (front : MultiIndex (Fin n)) (last : MultiIndex (Fin 1)) :
    MultiIndex (Fin (n + 1)) :=
  Finsupp.mapDomain finSumFinEquiv (combinedHasseOrder front last)

theorem mapDomain_originalCombinedHasseOrder {n : ℕ}
    (front : MultiIndex (Fin n)) (last : MultiIndex (Fin 1)) :
    Finsupp.mapDomain finSumFinEquiv.symm
      (originalCombinedHasseOrder front last) =
        combinedHasseOrder front last := by
  rw [originalCombinedHasseOrder, ← Finsupp.mapDomain_comp]
  have hcomp : (finSumFinEquiv.symm : Fin (n + 1) → Fin n ⊕ Fin 1) ∘
      (finSumFinEquiv : Fin n ⊕ Fin 1 → Fin (n + 1)) = id := by
    funext i
    simp
  rw [hcomp, Finsupp.mapDomain_id]

noncomputable def integralOriginalMixedHasseMatrix {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    Matrix (Fin (lastCoefficientRank polynomial))
      (Fin (lastCoefficientRank polynomial))
      (MvPolynomial (Fin (n + 1)) ℤ) :=
  fun row column ↦ hasseDerivative
    (originalCombinedHasseOrder (frontOrders row) (lastOrders column)) polynomial

theorem integralMixedHasseMatrix_eq_map_original {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    integralMixedHasseMatrix polynomial frontOrders lastOrders =
      (rename finSumFinEquiv.symm).toRingHom.mapMatrix
        (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders) := by
  classical
  apply Matrix.ext
  intro row column
  change hasseDerivative
      (combinedHasseOrder (frontOrders row) (lastOrders column))
      (rename finSumFinEquiv.symm polynomial) =
    rename finSumFinEquiv.symm
      (hasseDerivative
        (originalCombinedHasseOrder (frontOrders row) (lastOrders column))
        polynomial)
  rw [← hasseDerivative_rename finSumFinEquiv.symm finSumFinEquiv.symm.injective]
  rw [mapDomain_originalCombinedHasseOrder]

theorem integralMixedHasseDeterminant_eq_rename_original {n : ℕ}
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1)) :
    integralMixedHasseDeterminant polynomial frontOrders lastOrders =
      rename finSumFinEquiv.symm
        (Matrix.det
          (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders)) := by
  rw [integralMixedHasseDeterminant, integralMixedHasseMatrix_eq_map_original,
    ← RingHom.map_det]
  rfl


theorem intCoeffL1_originalMixedHasseDeterminant_le
    {n : ℕ} (degree : Fin (n + 1) → ℕ)
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1))
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v) :
    intCoeffL1
        (Matrix.det
          (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders)) ≤
      (lastCoefficientRank polynomial).factorial *
        (2 ^ totalDegree degree * intCoeffL1 polynomial) ^
          lastCoefficientRank polynomial := by
  apply intCoeffL1_det_le
  intro row column
  exact intCoeffL1_hasseDerivative_le degree _ polynomial hdegree

theorem intCoeffL1_mixedHasseDeterminant_le
    {n : ℕ} (degree : Fin (n + 1) → ℕ)
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1))
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v) :
    intCoeffL1
        (integralMixedHasseDeterminant polynomial frontOrders lastOrders) ≤
      (lastCoefficientRank polynomial).factorial *
        (2 ^ totalDegree degree * intCoeffL1 polynomial) ^
          lastCoefficientRank polynomial := by
  rw [integralMixedHasseDeterminant_eq_rename_original,
    intCoeffL1_rename finSumFinEquiv.symm finSumFinEquiv.symm.injective]
  exact intCoeffL1_originalMixedHasseDeterminant_le
    degree polynomial frontOrders lastOrders hdegree

theorem StableDysonData.degree_le_initial
    {n : ℕ} {height : ℝ} (data : StableDysonData (n + 1) height)
    (i : Fin (n + 1)) : data.degree i ≤ data.degree 0 := by
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ i inductionHypothesis =>
      have hi : i.val + 1 < n + 1 := by omega
      have hratio := data.degree_ratio i.castSucc hi
      have hnext : (⟨i.castSucc.val + 1, hi⟩ : Fin (n + 1)) = i.succ := by
        apply Fin.ext
        rfl
      rw [hnext] at hratio
      have hdegreePos : 0 < (data.degree i.castSucc : ℝ) := by
        exact_mod_cast data.degree_pos i.castSucc
      have hstrict : (data.degree i.succ : ℝ) < data.degree i.castSucc := by
        calc
          (data.degree i.succ : ℝ) ≤ data.sigma * data.degree i.castSucc := by
            simpa using hratio
          _ < 1 * data.degree i.castSucc := by
            exact mul_lt_mul_of_pos_right data.sigma_lt_one hdegreePos
          _ = data.degree i.castSucc := one_mul _
      have hstrictNat : data.degree i.succ < data.degree i.castSucc := by
        exact_mod_cast hstrict
      exact hstrictNat.le.trans inductionHypothesis

theorem StableDysonData.totalDegree_le
    {n : ℕ} {height : ℝ} (data : StableDysonData (n + 1) height) :
    totalDegree data.degree ≤ (n + 1) * data.degree 0 := by
  unfold totalDegree
  calc
    ∑ i, data.degree i ≤ ∑ _i : Fin (n + 1), data.degree 0 := by
      exact Finset.sum_le_sum fun i _ ↦ data.degree_le_initial i
    _ = (n + 1) * data.degree 0 := by simp

theorem StableDysonData.sigma_lt_quarter
    {n : ℕ} {height : ℝ} (data : StableDysonData (n + 1) height) (hn : 0 < n) :
    data.sigma < 1 / 4 := by
  rw [data.sigma_eq]
  have heta_le_one : data.eta ≤ 1 :=
    data.eta_lt_half.le.trans (by norm_num)
  have htwo : 2 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
  have hpow : data.eta ^ (2 ^ n) ≤ data.eta ^ 2 :=
    pow_le_pow_of_le_one data.eta_pos.le heta_le_one htwo
  have hsquare : data.eta ^ 2 < (1 / 2 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ data.eta_lt_half data.eta_pos.le (by norm_num)
  calc
    data.eta ^ (2 ^ (n + 1 - 1)) = data.eta ^ (2 ^ n) := by simp
    _ ≤ data.eta ^ 2 := hpow
    _ < (1 / 2 : ℝ) ^ 2 := hsquare
    _ = 1 / 4 := by norm_num

theorem StableDysonData.four_mul_next_degree_le
    {n : ℕ} {height : ℝ} (data : StableDysonData (n + 1) height) (hn : 0 < n)
    (i : Fin (n + 1)) (hi : i.val + 1 < n + 1) :
    4 * data.degree ⟨i.val + 1, hi⟩ ≤ data.degree i := by
  have hratio := data.degree_ratio i hi
  have hparentPos : 0 < (data.degree i : ℝ) := by
    exact_mod_cast data.degree_pos i
  have hsigma := data.sigma_lt_quarter hn
  have hdecayReal :
      (4 : ℝ) * data.degree ⟨i.val + 1, hi⟩ < data.degree i := by
    nlinarith
  have hdecayNat : 4 * data.degree ⟨i.val + 1, hi⟩ < data.degree i := by
    exact_mod_cast hdecayReal
  exact hdecayNat.le

theorem StableDysonData.three_mul_next_degree_le
    {n : ℕ} {height : ℝ} (data : StableDysonData (n + 1) height) (hn : 0 < n)
    (i : Fin (n + 1)) (hi : i.val + 1 < n + 1) :
    3 * data.degree ⟨i.val + 1, hi⟩ ≤ data.degree i := by
  exact (by omega : 3 * data.degree ⟨i.val + 1, hi⟩ ≤
    4 * data.degree ⟨i.val + 1, hi⟩).trans
      (data.four_mul_next_degree_le hn i hi)

theorem DysonData.degree_le_initial
    {n : ℕ} {height : ℝ} (data : DysonData (n + 1) height)
    (i : Fin (n + 1)) : data.degree i ≤ data.degree 0 := by
  simpa [DysonData.toStable] using data.toStable.degree_le_initial i

theorem DysonData.totalDegree_le
    {n : ℕ} {height : ℝ} (data : DysonData (n + 1) height) :
    totalDegree data.degree ≤ (n + 1) * data.degree 0 := by
  simpa [DysonData.toStable] using data.toStable.totalDegree_le

theorem DysonData.sigma_lt_quarter
    {n : ℕ} {height : ℝ} (data : DysonData (n + 1) height) (hn : 0 < n) :
    data.sigma < 1 / 4 := by
  simpa [DysonData.toStable] using data.toStable.sigma_lt_quarter hn

theorem DysonData.four_mul_next_degree_le
    {n : ℕ} {height : ℝ} (data : DysonData (n + 1) height) (hn : 0 < n)
    (i : Fin (n + 1)) (hi : i.val + 1 < n + 1) :
    4 * data.degree ⟨i.val + 1, hi⟩ ≤ data.degree i := by
  simpa [DysonData.toStable] using data.toStable.four_mul_next_degree_le hn i hi

theorem DysonData.three_mul_next_degree_le
    {n : ℕ} {height : ℝ} (data : DysonData (n + 1) height) (hn : 0 < n)
    (i : Fin (n + 1)) (hi : i.val + 1 < n + 1) :
    3 * data.degree ⟨i.val + 1, hi⟩ ≤ data.degree i := by
  simpa [DysonData.toStable] using data.toStable.three_mul_next_degree_le hn i hi

theorem two_mul_totalDegree_le_three_mul_initial_of_geometric :
    ∀ (n : ℕ) (degree : Fin (n + 1) → ℕ),
      (∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
        3 * degree ⟨i.val + 1, hi⟩ ≤ degree i) →
      2 * totalDegree degree ≤ 3 * degree 0 := by
  intro n
  induction n with
  | zero =>
      intro degree _
      simp [totalDegree]
      omega
  | succ n inductionHypothesis =>
      intro degree hdecay
      let tail : Fin (n + 1) → ℕ := fun i ↦ degree i.succ
      have htailDecay : ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
          3 * tail ⟨i.val + 1, hi⟩ ≤ tail i := by
        intro i hi
        have horiginal : i.succ.val + 1 < n + 2 := by
          change i.val + 1 + 1 < n + 2
          omega
        have hbound := hdecay i.succ horiginal
        simpa [tail] using hbound
      have htail := inductionHypothesis tail htailDecay
      have hhead := hdecay (0 : Fin (n + 2)) (by simp)
      have hhead' : 3 * degree (Fin.succ 0) ≤ degree 0 := by
        simpa using hhead
      have htail' : 2 * (∑ i : Fin (n + 1), degree i.succ) ≤
          3 * degree (Fin.succ 0) := by
        simpa [totalDegree, tail] using htail
      unfold totalDegree
      rw [Fin.sum_univ_succ]
      omega

theorem StableDysonData.two_mul_totalDegree_le_three_mul_initial
    {n : ℕ} {height : ℝ} (data : StableDysonData (n + 1) height) (hn : 0 < n) :
    2 * totalDegree data.degree ≤ 3 * data.degree 0 := by
  exact two_mul_totalDegree_le_three_mul_initial_of_geometric n data.degree
    (data.three_mul_next_degree_le hn)

theorem StableDysonData.initial_add_two_mul_totalDegree_le_four_mul_initial
    {n : ℕ} {height : ℝ} (data : StableDysonData (n + 1) height) (hn : 0 < n) :
    data.degree 0 + 2 * totalDegree data.degree ≤ 4 * data.degree 0 := by
  have htotal := data.two_mul_totalDegree_le_three_mul_initial hn
  omega

theorem DysonData.two_mul_totalDegree_le_three_mul_initial
    {n : ℕ} {height : ℝ} (data : DysonData (n + 1) height) (hn : 0 < n) :
    2 * totalDegree data.degree ≤ 3 * data.degree 0 := by
  simpa [DysonData.toStable] using
    data.toStable.two_mul_totalDegree_le_three_mul_initial hn

theorem DysonData.initial_add_two_mul_totalDegree_le_four_mul_initial
    {n : ℕ} {height : ℝ} (data : DysonData (n + 1) height) (hn : 0 < n) :
    data.degree 0 + 2 * totalDegree data.degree ≤ 4 * data.degree 0 := by
  simpa [DysonData.toStable] using
    data.toStable.initial_add_two_mul_totalDegree_le_four_mul_initial hn


theorem succ_le_two_pow (value : ℕ) (hvalue : 0 < value) :
    value + 1 ≤ 2 ^ value := by
  induction value with
  | zero => omega
  | succ value inductionHypothesis =>
      by_cases hzero : value = 0
      · subst value
        norm_num
      · calc
          value + 1 + 1 ≤ 2 * (value + 1) := by omega
          _ ≤ 2 * 2 ^ value := Nat.mul_le_mul_left 2
            (inductionHypothesis (Nat.pos_of_ne_zero hzero))
          _ = 2 ^ (value + 1) := by rw [pow_succ]; ring

theorem StableDysonPolynomial.height_pos
    {arity : ℕ} [NeZero arity] {height : ℝ} {data : StableDysonData arity height}
    (polynomial : StableDysonPolynomial data) : 0 < height := by
  obtain ⟨index, hindex⟩ := support_nonempty.mpr polynomial.polynomial_ne
  have hcoefficient : coeff index polynomial.polynomial ≠ 0 := mem_support_iff.mp hindex
  have habs : 0 < |((coeff index polynomial.polynomial : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hcoefficient
  exact habs.trans_le (polynomial.coefficient_le index)

theorem DysonPolynomial.height_pos
    {arity : ℕ} [NeZero arity] {height : ℝ} {data : DysonData arity height}
    (polynomial : DysonPolynomial data) : 0 < height := by
  simpa [DysonPolynomial.toStable] using polynomial.toStable.height_pos

theorem StableDysonPolynomial.rank_le_two_pow_initial
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) :
    lastCoefficientRank polynomial.polynomial ≤ 2 ^ data.degree 0 := by
  calc
    lastCoefficientRank polynomial.polynomial ≤
        degreeOf (Fin.last n) polynomial.polynomial + 1 := by
      simpa using lastCoefficientRank_le polynomial.polynomial
    _ ≤ data.degree (Fin.last n) + 1 := Nat.add_le_add_right
      (polynomial.degree_le (Fin.last n)) 1
    _ ≤ data.degree 0 + 1 := Nat.add_le_add_right
      (data.degree_le_initial (Fin.last n)) 1
    _ ≤ 2 ^ data.degree 0 := succ_le_two_pow _ (data.degree_pos 0)

theorem DysonPolynomial.rank_le_two_pow_initial
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data) :
    lastCoefficientRank polynomial.polynomial ≤ 2 ^ data.degree 0 := by
  simpa [DysonPolynomial.toStable, DysonData.toStable] using
    polynomial.toStable.rank_le_two_pow_initial

theorem DysonPolynomial.mixedHasseDeterminant_l1_le_rothBudget_pow
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data)
    (frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1)) :
    (intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) : ℝ) ≤
      (rothBudget (n + 1) (data.degree 0) height) ^
        lastCoefficientRank polynomial.polynomial := by
  let rank := lastCoefficientRank polynomial.polynomial
  let total := totalDegree data.degree
  let initial := data.degree 0
  let dimensionBudget := (n + 1) * initial
  have hheight : 0 < height := polynomial.height_pos
  have htotal : total ≤ dimensionBudget := data.totalDegree_le
  have hrank : rank ≤ 2 ^ initial := polynomial.rank_le_two_pow_initial
  have hl1Nat := intCoeffL1_mixedHasseDeterminant_le
    data.degree polynomial.polynomial frontOrders lastOrders polynomial.degree_le
  have hl1 : (intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) : ℝ) ≤
      (rank.factorial : ℝ) *
        (((2 : ℝ) ^ total) * (intCoeffL1 polynomial.polynomial : ℝ)) ^ rank := by
    exact_mod_cast hl1Nat
  have hpolynomial := intCoeffL1_cast_le_two_pow_totalDegree_mul
    height data.degree polynomial.polynomial hheight.le data.degree_pos
      polynomial.degree_le polynomial.coefficient_le
  have hfactorialNat : rank.factorial ≤ (2 ^ initial) ^ rank :=
    (Nat.factorial_le_pow rank).trans (Nat.pow_le_pow_left hrank rank)
  have hfactorial : (rank.factorial : ℝ) ≤ ((2 : ℝ) ^ initial) ^ rank := by
    exact_mod_cast hfactorialNat
  have htwo : (2 : ℝ) ^ total ≤ (2 : ℝ) ^ dimensionBudget := by
    exact pow_le_pow_right₀ (by norm_num) htotal
  have hpolynomialDimension :
      (intCoeffL1 polynomial.polynomial : ℝ) ≤
        (2 : ℝ) ^ dimensionBudget * height :=
    hpolynomial.trans (mul_le_mul_of_nonneg_right htwo hheight.le)
  have hinitialDimension : initial ≤ dimensionBudget := by
    exact Nat.le_mul_of_pos_left initial (by omega)
  have hexponent : initial + dimensionBudget + dimensionBudget ≤ 4 * dimensionBudget := by
    omega
  have hbase :
      (2 : ℝ) ^ initial *
          ((2 : ℝ) ^ dimensionBudget *
            ((2 : ℝ) ^ dimensionBudget * height)) ≤
        (2 : ℝ) ^ (4 * dimensionBudget) * height := by
    have hpow : (2 : ℝ) ^ (initial + dimensionBudget + dimensionBudget) ≤
        (2 : ℝ) ^ (4 * dimensionBudget) :=
      pow_le_pow_right₀ (by norm_num) hexponent
    calc
      (2 : ℝ) ^ initial *
          ((2 : ℝ) ^ dimensionBudget *
            ((2 : ℝ) ^ dimensionBudget * height)) =
          (2 : ℝ) ^ (initial + dimensionBudget + dimensionBudget) * height := by
        rw [pow_add, pow_add]
        ring
      _ ≤ (2 : ℝ) ^ (4 * dimensionBudget) * height :=
        mul_le_mul_of_nonneg_right hpow hheight.le
  calc
    (intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) : ℝ) ≤
        (rank.factorial : ℝ) *
          (((2 : ℝ) ^ total) * (intCoeffL1 polynomial.polynomial : ℝ)) ^ rank := hl1
    _ ≤ ((2 : ℝ) ^ initial) ^ rank *
          (((2 : ℝ) ^ dimensionBudget) *
            ((2 : ℝ) ^ dimensionBudget * height)) ^ rank := by
      apply mul_le_mul hfactorial
      · apply pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ total *
          (intCoeffL1 polynomial.polynomial : ℝ))
        exact mul_le_mul htwo hpolynomialDimension (by positivity) (by positivity)
      · positivity
      · positivity
    _ = (((2 : ℝ) ^ initial) *
          ((2 : ℝ) ^ dimensionBudget *
            ((2 : ℝ) ^ dimensionBudget * height))) ^ rank := by
      exact (mul_pow _ _ rank).symm
    _ ≤ ((2 : ℝ) ^ (4 * dimensionBudget) * height) ^ rank :=
      pow_le_pow_left₀ (by positivity) hbase rank
    _ = (rothBudget (n + 1) (data.degree 0) height) ^ rank := by
      simp [dimensionBudget, initial, rothBudget]
      ring

theorem StableDysonPolynomial.mixedHasseDeterminant_l1_le_sharp_pow
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n)
    (frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1)) :
    (intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) : ℝ) ≤
      (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
        lastCoefficientRank polynomial.polynomial := by
  let rank := lastCoefficientRank polynomial.polynomial
  let total := totalDegree data.degree
  let initial := data.degree 0
  have hheight : 0 < height := polynomial.height_pos
  have hexponent : initial + 2 * total ≤ 4 * initial := by
    exact data.initial_add_two_mul_totalDegree_le_four_mul_initial hn
  have hrank : rank ≤ 2 ^ initial := polynomial.rank_le_two_pow_initial
  have hl1Nat := intCoeffL1_mixedHasseDeterminant_le
    data.degree polynomial.polynomial frontOrders lastOrders polynomial.degree_le
  have hl1 : (intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) : ℝ) ≤
      (rank.factorial : ℝ) *
        (((2 : ℝ) ^ total) * (intCoeffL1 polynomial.polynomial : ℝ)) ^ rank := by
    exact_mod_cast hl1Nat
  have hpolynomial := intCoeffL1_cast_le_two_pow_totalDegree_mul
    height data.degree polynomial.polynomial hheight.le data.degree_pos
      polynomial.degree_le polynomial.coefficient_le
  have hfactorialNat : rank.factorial ≤ (2 ^ initial) ^ rank :=
    (Nat.factorial_le_pow rank).trans (Nat.pow_le_pow_left hrank rank)
  have hfactorial : (rank.factorial : ℝ) ≤ ((2 : ℝ) ^ initial) ^ rank := by
    exact_mod_cast hfactorialNat
  have hbase :
      (2 : ℝ) ^ initial *
          ((2 : ℝ) ^ total * ((2 : ℝ) ^ total * height)) ≤
        (2 : ℝ) ^ (4 * initial) * height := by
    have hpow : (2 : ℝ) ^ (initial + 2 * total) ≤
        (2 : ℝ) ^ (4 * initial) :=
      pow_le_pow_right₀ (by norm_num) hexponent
    calc
      (2 : ℝ) ^ initial *
          ((2 : ℝ) ^ total * ((2 : ℝ) ^ total * height)) =
          (2 : ℝ) ^ (initial + 2 * total) * height := by
        rw [show initial + 2 * total = initial + total + total by omega,
          pow_add, pow_add]
        ring
      _ ≤ (2 : ℝ) ^ (4 * initial) * height :=
        mul_le_mul_of_nonneg_right hpow hheight.le
  calc
    (intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) : ℝ) ≤
        (rank.factorial : ℝ) *
          (((2 : ℝ) ^ total) * (intCoeffL1 polynomial.polynomial : ℝ)) ^ rank := hl1
    _ ≤ ((2 : ℝ) ^ initial) ^ rank *
          (((2 : ℝ) ^ total) * ((2 : ℝ) ^ total * height)) ^ rank := by
      apply mul_le_mul hfactorial
      · apply pow_le_pow_left₀ (by positivity :
            0 ≤ (2 : ℝ) ^ total * (intCoeffL1 polynomial.polynomial : ℝ))
        exact mul_le_mul_of_nonneg_left hpolynomial (by positivity)
      · positivity
      · positivity
    _ = (((2 : ℝ) ^ initial) *
          ((2 : ℝ) ^ total * ((2 : ℝ) ^ total * height))) ^ rank := by
      exact (mul_pow _ _ rank).symm
    _ ≤ ((2 : ℝ) ^ (4 * initial) * height) ^ rank :=
      pow_le_pow_left₀ (by positivity) hbase rank
    _ = (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
        lastCoefficientRank polynomial.polynomial := by rfl

theorem DysonPolynomial.mixedHasseDeterminant_l1_le_sharp_pow
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data) (hn : 0 < n)
    (frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1)) :
    (intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) : ℝ) ≤
      (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
        lastCoefficientRank polynomial.polynomial := by
  simpa [DysonPolynomial.toStable, DysonData.toStable] using
    polynomial.toStable.mixedHasseDeterminant_l1_le_sharp_pow hn
      frontOrders lastOrders


theorem DysonPolynomial.factor_l1_le_rothBudget_pow
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data)
    (frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1))
    (hfront : integralHasseWronskian frontOrders
      (tensorFront polynomial.polynomial) ≠ 0)
    (hlast : integralHasseWronskian lastOrders
      (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j)) ≠ 0) :
    (intCoeffL1
        (integralHasseWronskian frontOrders
          (tensorFront polynomial.polynomial)) : ℝ) ≤
        (rothBudget (n + 1) (data.degree 0) height) ^
          lastCoefficientRank polynomial.polynomial ∧
      (intCoeffL1
        (integralHasseWronskian lastOrders
          (fun j ↦ oneVariableMvPolynomial
            (tensorLast polynomial.polynomial j))) : ℝ) ≤
        (rothBudget (n + 1) (data.degree 0) height) ^
          lastCoefficientRank polynomial.polynomial := by
  let frontDet := integralHasseWronskian frontOrders
    (tensorFront polynomial.polynomial)
  let lastDet := integralHasseWronskian lastOrders
    (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))
  have hmixed := polynomial.mixedHasseDeterminant_l1_le_rothBudget_pow
    frontOrders lastOrders
  have hproduct : intCoeffL1
      (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) =
      intCoeffL1 frontDet * intCoeffL1 lastDet := by
    rw [integralMixedHasseDeterminant_eq_mul]
    exact intCoeffL1_disjoint_mul frontDet lastDet
  have hfrontOne : 1 ≤ intCoeffL1 frontDet :=
    one_le_intCoeffL1_of_ne_zero hfront
  have hlastOne : 1 ≤ intCoeffL1 lastDet :=
    one_le_intCoeffL1_of_ne_zero hlast
  have hfrontMixed : intCoeffL1 frontDet ≤ intCoeffL1
      (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) := by
    rw [hproduct]
    exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hlastOne)
  have hlastMixed : intCoeffL1 lastDet ≤ intCoeffL1
      (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) := by
    rw [hproduct]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hfrontOne)
  constructor
  · have hfrontCast : (intCoeffL1 frontDet : ℝ) ≤
        intCoeffL1
          (integralMixedHasseDeterminant polynomial.polynomial
            frontOrders lastOrders) := by
      exact_mod_cast hfrontMixed
    exact hfrontCast.trans hmixed
  · have hlastCast : (intCoeffL1 lastDet : ℝ) ≤
        intCoeffL1
          (integralMixedHasseDeterminant polynomial.polynomial
            frontOrders lastOrders) := by
      exact_mod_cast hlastMixed
    exact hlastCast.trans hmixed

theorem StableDysonPolynomial.factor_l1_le_sharp_pow
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n)
    (frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1))
    (hfront : integralHasseWronskian frontOrders
      (tensorFront polynomial.polynomial) ≠ 0)
    (hlast : integralHasseWronskian lastOrders
      (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j)) ≠ 0) :
    (intCoeffL1
        (integralHasseWronskian frontOrders
          (tensorFront polynomial.polynomial)) : ℝ) ≤
        (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
          lastCoefficientRank polynomial.polynomial ∧
      (intCoeffL1
        (integralHasseWronskian lastOrders
          (fun j ↦ oneVariableMvPolynomial
            (tensorLast polynomial.polynomial j))) : ℝ) ≤
        (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
          lastCoefficientRank polynomial.polynomial := by
  let frontDet := integralHasseWronskian frontOrders
    (tensorFront polynomial.polynomial)
  let lastDet := integralHasseWronskian lastOrders
    (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))
  have hmixed := polynomial.mixedHasseDeterminant_l1_le_sharp_pow hn
    frontOrders lastOrders
  have hproduct : intCoeffL1
      (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) =
      intCoeffL1 frontDet * intCoeffL1 lastDet := by
    rw [integralMixedHasseDeterminant_eq_mul]
    exact intCoeffL1_disjoint_mul frontDet lastDet
  have hfrontOne : 1 ≤ intCoeffL1 frontDet :=
    one_le_intCoeffL1_of_ne_zero hfront
  have hlastOne : 1 ≤ intCoeffL1 lastDet :=
    one_le_intCoeffL1_of_ne_zero hlast
  have hfrontMixed : intCoeffL1 frontDet ≤ intCoeffL1
      (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) := by
    rw [hproduct]
    exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hlastOne)
  have hlastMixed : intCoeffL1 lastDet ≤ intCoeffL1
      (integralMixedHasseDeterminant polynomial.polynomial frontOrders lastOrders) := by
    rw [hproduct]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hfrontOne)
  constructor
  · exact (by exact_mod_cast hfrontMixed : (intCoeffL1 frontDet : ℝ) ≤
      intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial
          frontOrders lastOrders)).trans hmixed
  · exact (by exact_mod_cast hlastMixed : (intCoeffL1 lastDet : ℝ) ≤
      intCoeffL1
        (integralMixedHasseDeterminant polynomial.polynomial
          frontOrders lastOrders)).trans hmixed

theorem DysonPolynomial.factor_l1_le_sharp_pow
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data) (hn : 0 < n)
    (frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1))
    (hfront : integralHasseWronskian frontOrders
      (tensorFront polynomial.polynomial) ≠ 0)
    (hlast : integralHasseWronskian lastOrders
      (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j)) ≠ 0) :
    (intCoeffL1
        (integralHasseWronskian frontOrders
          (tensorFront polynomial.polynomial)) : ℝ) ≤
        (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
          lastCoefficientRank polynomial.polynomial ∧
      (intCoeffL1
        (integralHasseWronskian lastOrders
          (fun j ↦ oneVariableMvPolynomial
            (tensorLast polynomial.polynomial j))) : ℝ) ≤
        (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
          lastCoefficientRank polynomial.polynomial := by
  simpa [DysonPolynomial.toStable, DysonData.toStable] using
    polynomial.toStable.factor_l1_le_sharp_pow hn
      frontOrders lastOrders hfront hlast

theorem DysonPolynomial.exists_integralHasseFactors
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data) :
    ∃ frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n),
      ∃ lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1),
        (∀ i, ∑ v, frontOrders i v ≤ i.val) ∧
        (∀ i, ∑ v, lastOrders i v ≤ i.val) ∧
        integralHasseWronskian frontOrders
          (tensorFront polynomial.polynomial) ≠ 0 ∧
        integralHasseWronskian lastOrders
          (fun j ↦ oneVariableMvPolynomial
            (tensorLast polynomial.polynomial j)) ≠ 0 ∧
        CoefficientBound
          (intCoeffL1
            (integralHasseWronskian frontOrders
              (tensorFront polynomial.polynomial)) : ℝ)
          (integralHasseWronskian frontOrders
            (tensorFront polynomial.polynomial)) ∧
        CoefficientBound
          (intCoeffL1
            (integralHasseWronskian lastOrders
              (fun j ↦ oneVariableMvPolynomial
                (tensorLast polynomial.polynomial j))) : ℝ)
          (integralHasseWronskian lastOrders
            (fun j ↦ oneVariableMvPolynomial
              (tensorLast polynomial.polynomial j))) ∧
        (intCoeffL1
          (integralHasseWronskian frontOrders
            (tensorFront polynomial.polynomial)) : ℝ) ≤
          (rothBudget (n + 1) (data.degree 0) height) ^
            lastCoefficientRank polynomial.polynomial ∧
        (intCoeffL1
          (integralHasseWronskian lastOrders
            (fun j ↦ oneVariableMvPolynomial
              (tensorLast polynomial.polynomial j))) : ℝ) ≤
          (rothBudget (n + 1) (data.degree 0) height) ^
            lastCoefficientRank polynomial.polynomial := by
  obtain ⟨frontOrders, lastOrders, hfrontOrders, hlastOrders,
    hfront, hlast, _, _⟩ :=
    exists_integralMixedHasseDeterminant_ne_zero polynomial.polynomial
  obtain ⟨hfrontBound, hlastBound⟩ :=
    polynomial.factor_l1_le_rothBudget_pow
      frontOrders lastOrders hfront hlast
  exact ⟨frontOrders, lastOrders, hfrontOrders, hlastOrders,
    hfront, hlast,
    coefficientBound_intCoeffL1 _, coefficientBound_intCoeffL1 _,
    hfrontBound, hlastBound⟩

theorem StableDysonPolynomial.exists_integralHasseFactors_sharp
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n) :
    ∃ frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n),
      ∃ lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1),
        (∀ i, ∑ v, frontOrders i v ≤ i.val) ∧
        (∀ i, ∑ v, lastOrders i v ≤ i.val) ∧
        integralHasseWronskian frontOrders
          (tensorFront polynomial.polynomial) ≠ 0 ∧
        integralHasseWronskian lastOrders
          (fun j ↦ oneVariableMvPolynomial
            (tensorLast polynomial.polynomial j)) ≠ 0 ∧
        CoefficientBound
          (intCoeffL1
            (integralHasseWronskian frontOrders
              (tensorFront polynomial.polynomial)) : ℝ)
          (integralHasseWronskian frontOrders
            (tensorFront polynomial.polynomial)) ∧
        CoefficientBound
          (intCoeffL1
            (integralHasseWronskian lastOrders
              (fun j ↦ oneVariableMvPolynomial
                (tensorLast polynomial.polynomial j))) : ℝ)
          (integralHasseWronskian lastOrders
            (fun j ↦ oneVariableMvPolynomial
              (tensorLast polynomial.polynomial j))) ∧
        (intCoeffL1
          (integralHasseWronskian frontOrders
            (tensorFront polynomial.polynomial)) : ℝ) ≤
          (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
            lastCoefficientRank polynomial.polynomial ∧
        (intCoeffL1
          (integralHasseWronskian lastOrders
            (fun j ↦ oneVariableMvPolynomial
              (tensorLast polynomial.polynomial j))) : ℝ) ≤
          (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
            lastCoefficientRank polynomial.polynomial := by
  obtain ⟨frontOrders, lastOrders, hfrontOrders, hlastOrders,
    hfront, hlast, _, _⟩ :=
    exists_integralMixedHasseDeterminant_ne_zero polynomial.polynomial
  obtain ⟨hfrontBound, hlastBound⟩ :=
    polynomial.factor_l1_le_sharp_pow hn frontOrders lastOrders hfront hlast
  exact ⟨frontOrders, lastOrders, hfrontOrders, hlastOrders,
    hfront, hlast, coefficientBound_intCoeffL1 _, coefficientBound_intCoeffL1 _,
    hfrontBound, hlastBound⟩

theorem DysonPolynomial.exists_integralHasseFactors_sharp
    {n : ℕ} {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data) (hn : 0 < n) :
    ∃ frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n),
      ∃ lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1),
        (∀ i, ∑ v, frontOrders i v ≤ i.val) ∧
        (∀ i, ∑ v, lastOrders i v ≤ i.val) ∧
        integralHasseWronskian frontOrders
          (tensorFront polynomial.polynomial) ≠ 0 ∧
        integralHasseWronskian lastOrders
          (fun j ↦ oneVariableMvPolynomial
            (tensorLast polynomial.polynomial j)) ≠ 0 ∧
        CoefficientBound
          (intCoeffL1
            (integralHasseWronskian frontOrders
              (tensorFront polynomial.polynomial)) : ℝ)
          (integralHasseWronskian frontOrders
            (tensorFront polynomial.polynomial)) ∧
        CoefficientBound
          (intCoeffL1
            (integralHasseWronskian lastOrders
              (fun j ↦ oneVariableMvPolynomial
                (tensorLast polynomial.polynomial j))) : ℝ)
          (integralHasseWronskian lastOrders
            (fun j ↦ oneVariableMvPolynomial
              (tensorLast polynomial.polynomial j))) ∧
        (intCoeffL1
          (integralHasseWronskian frontOrders
            (tensorFront polynomial.polynomial)) : ℝ) ≤
          (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
            lastCoefficientRank polynomial.polynomial ∧
        (intCoeffL1
          (integralHasseWronskian lastOrders
            (fun j ↦ oneVariableMvPolynomial
              (tensorLast polynomial.polynomial j))) : ℝ) ≤
          (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
            lastCoefficientRank polynomial.polynomial := by
  simpa [DysonPolynomial.toStable, DysonData.toStable] using
    polynomial.toStable.exists_integralHasseFactors_sharp hn

theorem frontChildBudget_eq_parentBudget_pow
    (n rank degree : ℕ) (height : ℝ) :
    rothBudget n (rank * degree)
        ((((2 : ℝ) ^ (4 * degree)) * height) ^ rank) =
      (rothBudget (n + 1) degree height) ^ rank := by
  have hexponent : 4 * n * (rank * degree) + (4 * degree) * rank =
      (4 * (n + 1) * degree) * rank := by ring
  unfold rothBudget
  calc
    (2 : ℝ) ^ (4 * n * (rank * degree)) *
        (((2 : ℝ) ^ (4 * degree) * height) ^ rank) =
      (2 : ℝ) ^ (4 * n * (rank * degree)) *
        ((2 : ℝ) ^ ((4 * degree) * rank) * height ^ rank) := by
          rw [mul_pow, ← pow_mul]
    _ = (2 : ℝ) ^ (4 * n * (rank * degree) + (4 * degree) * rank) *
        height ^ rank := by rw [pow_add]; ring
    _ = (2 : ℝ) ^ ((4 * (n + 1) * degree) * rank) * height ^ rank := by
      rw [hexponent]
    _ = ((2 : ℝ) ^ (4 * (n + 1) * degree) * height) ^ rank := by
      rw [mul_pow, ← pow_mul]

theorem lastChildBudget_le_parentBudget_pow
    (n rank initial last : ℕ) (height : ℝ) (hn : 0 < n)
    (hlast : last ≤ initial) (hheight : 0 ≤ height) :
    rothBudget 1 (rank * last)
        ((((2 : ℝ) ^ (4 * initial)) * height) ^ rank) ≤
      (rothBudget (n + 1) initial height) ^ rank := by
  have htwo : 2 ≤ n + 1 := by omega
  have hsum : last + initial ≤ (n + 1) * initial := by
    calc
      last + initial ≤ initial + initial := Nat.add_le_add_right hlast initial
      _ = 2 * initial := by ring
      _ ≤ (n + 1) * initial := Nat.mul_le_mul_right initial htwo
  have hexponent : 4 * 1 * (rank * last) + (4 * initial) * rank ≤
      (4 * (n + 1) * initial) * rank := by
    calc
      4 * 1 * (rank * last) + (4 * initial) * rank =
          (4 * rank) * (last + initial) := by ring
      _ ≤ (4 * rank) * ((n + 1) * initial) :=
        Nat.mul_le_mul_left _ hsum
      _ = (4 * (n + 1) * initial) * rank := by ring
  have hpow : (2 : ℝ) ^ (4 * 1 * (rank * last) + (4 * initial) * rank) ≤
      (2 : ℝ) ^ ((4 * (n + 1) * initial) * rank) :=
    pow_le_pow_right₀ (by norm_num) hexponent
  unfold rothBudget
  calc
    (2 : ℝ) ^ (4 * 1 * (rank * last)) *
        (((2 : ℝ) ^ (4 * initial) * height) ^ rank) =
      (2 : ℝ) ^ (4 * 1 * (rank * last) + (4 * initial) * rank) *
        height ^ rank := by rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (2 : ℝ) ^ ((4 * (n + 1) * initial) * rank) * height ^ rank :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg hheight rank)
    _ = ((2 : ℝ) ^ (4 * (n + 1) * initial) * height) ^ rank := by
      rw [mul_pow, ← pow_mul]

noncomputable def StableDysonPolynomial.frontStableDysonDataOfBound
    {n : ℕ} [NeZero n] {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n)
    (frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (hfrontBound :
      (intCoeffL1 (integralHasseWronskian frontOrders
        (tensorFront polynomial.polynomial)) : ℝ) ≤
        (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
          lastCoefficientRank polynomial.polynomial) :
    StableDysonData n
      (intCoeffL1 (integralHasseWronskian frontOrders
        (tensorFront polynomial.polynomial)) : ℝ) where
  eta := data.eta ^ 2
  eta_pos := pow_pos data.eta_pos _
  eta_lt_half := by
    calc
      data.eta ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ data.eta_lt_half data.eta_pos.le (by norm_num)
      _ < 1 / 2 := by norm_num
  sigma := data.sigma
  sigma_eq := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k =>
        rw [data.sigma_eq]
        simp only [Nat.succ_sub_one]
        rw [pow_succ, pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        ring
  degree := fun i ↦
    lastCoefficientRank polynomial.polynomial * data.degree i.castSucc
  degree_pos := by
    intro i
    exact Nat.mul_pos (lastCoefficientRank_pos polynomial.polynomial_ne)
      (data.degree_pos i.castSucc)
  point := fun i ↦ data.point i.castSucc
  denominator_pos := fun i ↦ data.denominator_pos i.castSucc
  denominator_separation := by
    intro i hi
    have hparent : i.castSucc.val + 1 < n + 1 := by
      change i.val + 1 < n + 1
      omega
    have hnext : (⟨i.castSucc.val + 1, hparent⟩ : Fin (n + 1)) =
        (⟨i.val + 1, hi⟩ : Fin n).castSucc := by
      apply Fin.ext
      rfl
    have hseparation := data.denominator_separation i.castSucc hparent
    rw [hnext] at hseparation
    exact hseparation
  degree_ratio := by
    intro i hi
    have hparent : i.castSucc.val + 1 < n + 1 := by
      change i.val + 1 < n + 1
      omega
    have hnext : (⟨i.castSucc.val + 1, hparent⟩ : Fin (n + 1)) =
        (⟨i.val + 1, hi⟩ : Fin n).castSucc := by
      apply Fin.ext
      rfl
    have hratio := data.degree_ratio i.castSucc hparent
    rw [hnext] at hratio
    have hrankNonneg :
        0 ≤ (lastCoefficientRank polynomial.polynomial : ℝ) := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hratio hrankNonneg
    push_cast
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hscaled
  budget_lt := by
    intro i
    let rank := lastCoefficientRank polynomial.polynomial
    let frontHeight := (intCoeffL1 (integralHasseWronskian frontOrders
      (tensorFront polynomial.polynomial)) : ℝ)
    have hchild : rothBudget n (rank * data.degree 0) frontHeight ≤
        rothBudget n (rank * data.degree 0)
          ((((2 : ℝ) ^ (4 * data.degree 0)) * height) ^ rank) := by
      unfold rothBudget
      exact mul_le_mul_of_nonneg_left hfrontBound (by positivity)
    have hidentity := frontChildBudget_eq_parentBudget_pow
      n rank (data.degree 0) height
    have hparent := data.budget_lt i.castSucc
    have hparentNonneg :
        0 ≤ rothBudget (n + 1) (data.degree 0) height := by
      exact (mul_pos (pow_pos (by norm_num) _) polynomial.height_pos).le
    have hrankNe : rank ≠ 0 :=
      Nat.ne_of_gt (lastCoefficientRank_pos polynomial.polynomial_ne)
    have hparentPow : (rothBudget (n + 1) (data.degree 0) height) ^ rank <
        (((data.point i.castSucc).den : ℝ) ^
          (data.sigma * (data.degree i.castSucc : ℝ))) ^ rank :=
      pow_lt_pow_left₀ hparent hparentNonneg hrankNe
    calc
      rothBudget n (rank * data.degree 0) frontHeight ≤
          rothBudget n (rank * data.degree 0)
            ((((2 : ℝ) ^ (4 * data.degree 0)) * height) ^ rank) := hchild
      _ = (rothBudget (n + 1) (data.degree 0) height) ^ rank := hidentity
      _ < (((data.point i.castSucc).den : ℝ) ^
          (data.sigma * (data.degree i.castSucc : ℝ))) ^ rank := hparentPow
      _ = ((data.point i.castSucc).den : ℝ) ^
          (data.sigma * ((rank * data.degree i.castSucc : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        congr 1
        push_cast
        ring

noncomputable def StableDysonPolynomial.lastStableDysonDataOfBound
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n)
    (lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1))
    (hlastBound :
      (intCoeffL1 (integralHasseWronskian lastOrders
        (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))) : ℝ) ≤
        (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
          lastCoefficientRank polynomial.polynomial) :
    StableDysonData 1
      (intCoeffL1 (integralHasseWronskian lastOrders
        (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))) : ℝ) where
  eta := data.sigma
  eta_pos := data.sigma_pos
  eta_lt_half := (data.sigma_lt_quarter hn).trans (by norm_num)
  sigma := data.sigma
  sigma_eq := by simp
  degree := fun _ ↦
    lastCoefficientRank polynomial.polynomial * data.degree (Fin.last n)
  degree_pos := by
    intro _
    exact Nat.mul_pos (lastCoefficientRank_pos polynomial.polynomial_ne)
      (data.degree_pos (Fin.last n))
  point := fun _ ↦ data.point (Fin.last n)
  denominator_pos := fun _ ↦ data.denominator_pos (Fin.last n)
  denominator_separation := by
    intro i hi
    have hiZero : i = 0 := Subsingleton.elim _ _
    subst i
    simp at hi
  degree_ratio := by
    intro i hi
    have hiZero : i = 0 := Subsingleton.elim _ _
    subst i
    simp at hi
  budget_lt := by
    intro i
    have hiZero : i = 0 := Subsingleton.elim _ _
    subst i
    let rank := lastCoefficientRank polynomial.polynomial
    let lastHeight := (intCoeffL1 (integralHasseWronskian lastOrders
      (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))) : ℝ)
    have hchild : rothBudget 1 (rank * data.degree (Fin.last n)) lastHeight ≤
        rothBudget 1 (rank * data.degree (Fin.last n))
          ((((2 : ℝ) ^ (4 * data.degree 0)) * height) ^ rank) := by
      unfold rothBudget
      exact mul_le_mul_of_nonneg_left hlastBound (by positivity)
    have hbudget := lastChildBudget_le_parentBudget_pow n rank (data.degree 0)
      (data.degree (Fin.last n)) height hn (data.degree_le_initial (Fin.last n))
      polynomial.height_pos.le
    have hparent := data.budget_lt (Fin.last n)
    have hparentNonneg :
        0 ≤ rothBudget (n + 1) (data.degree 0) height := by
      exact (mul_pos (pow_pos (by norm_num) _) polynomial.height_pos).le
    have hrankNe : rank ≠ 0 :=
      Nat.ne_of_gt (lastCoefficientRank_pos polynomial.polynomial_ne)
    have hparentPow : (rothBudget (n + 1) (data.degree 0) height) ^ rank <
        (((data.point (Fin.last n)).den : ℝ) ^
          (data.sigma * (data.degree (Fin.last n) : ℝ))) ^ rank :=
      pow_lt_pow_left₀ hparent hparentNonneg hrankNe
    calc
      rothBudget 1 (rank * data.degree (Fin.last n)) lastHeight ≤
          rothBudget 1 (rank * data.degree (Fin.last n))
            ((((2 : ℝ) ^ (4 * data.degree 0)) * height) ^ rank) := hchild
      _ ≤ (rothBudget (n + 1) (data.degree 0) height) ^ rank := hbudget
      _ < (((data.point (Fin.last n)).den : ℝ) ^
          (data.sigma * (data.degree (Fin.last n) : ℝ))) ^ rank := hparentPow
      _ = ((data.point (Fin.last n)).den : ℝ) ^
          (data.sigma * ((rank * data.degree (Fin.last n) : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        congr 1
        push_cast
        ring

noncomputable def StableDysonPolynomial.frontStableDysonPolynomialOfBound
    {n : ℕ} [NeZero n] {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n)
    (frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n))
    (hfront : integralHasseWronskian frontOrders
      (tensorFront polynomial.polynomial) ≠ 0)
    (hfrontBound :
      (intCoeffL1 (integralHasseWronskian frontOrders
        (tensorFront polynomial.polynomial)) : ℝ) ≤
        (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
          lastCoefficientRank polynomial.polynomial) :
    StableDysonPolynomial
      (polynomial.frontStableDysonDataOfBound hn frontOrders hfrontBound) where
  polynomial := integralHasseWronskian frontOrders
    (tensorFront polynomial.polynomial)
  polynomial_ne := hfront
  degree_le := polynomial.integralHasseWronskian_tensorFront_degree_le frontOrders
  coefficient_le := coefficientBound_intCoeffL1 _

noncomputable def StableDysonPolynomial.lastStableDysonPolynomialOfBound
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n)
    (lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1))
    (hlast : integralHasseWronskian lastOrders
      (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j)) ≠ 0)
    (hlastBound :
      (intCoeffL1 (integralHasseWronskian lastOrders
        (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))) : ℝ) ≤
        (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
          lastCoefficientRank polynomial.polynomial) :
    StableDysonPolynomial
      (polynomial.lastStableDysonDataOfBound hn lastOrders hlastBound) where
  polynomial := integralHasseWronskian lastOrders
    (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))
  polynomial_ne := hlast
  degree_le := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact polynomial.integralHasseWronskian_tensorLast_degree_le lastOrders
  coefficient_le := coefficientBound_intCoeffL1 _

structure StableHasseChildren {n : ℕ} [NeZero n]
    {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n) where
  frontOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin n)
  lastOrders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1)
  frontOrders_le : ∀ i, ∑ v, frontOrders i v ≤ i.val
  lastOrders_le : ∀ i, ∑ v, lastOrders i v ≤ i.val
  front_ne : integralHasseWronskian frontOrders
    (tensorFront polynomial.polynomial) ≠ 0
  last_ne : integralHasseWronskian lastOrders
    (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j)) ≠ 0
  frontBound :
    (intCoeffL1 (integralHasseWronskian frontOrders
      (tensorFront polynomial.polynomial)) : ℝ) ≤
      (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
        lastCoefficientRank polynomial.polynomial
  lastBound :
    (intCoeffL1 (integralHasseWronskian lastOrders
      (fun j ↦ oneVariableMvPolynomial (tensorLast polynomial.polynomial j))) : ℝ) ≤
      (((2 : ℝ) ^ (4 * data.degree 0)) * height) ^
        lastCoefficientRank polynomial.polynomial
  frontChild : StableDysonPolynomial
    (polynomial.frontStableDysonDataOfBound hn frontOrders frontBound)
  lastChild : StableDysonPolynomial
    (polynomial.lastStableDysonDataOfBound hn lastOrders lastBound)

theorem StableDysonPolynomial.exists_stableHasseChildren
    {n : ℕ} [NeZero n] {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n) :
    Nonempty (StableHasseChildren polynomial hn) := by
  classical
  obtain ⟨frontOrders, lastOrders, hfrontOrders, hlastOrders,
    hfront, hlast, _, _, hfrontBound, hlastBound⟩ :=
    polynomial.exists_integralHasseFactors_sharp hn
  exact ⟨{
    frontOrders := frontOrders
    lastOrders := lastOrders
    frontOrders_le := hfrontOrders
    lastOrders_le := hlastOrders
    front_ne := hfront
    last_ne := hlast
    frontBound := hfrontBound
    lastBound := hlastBound
    frontChild := polynomial.frontStableDysonPolynomialOfBound
      hn frontOrders hfront hfrontBound
    lastChild := polynomial.lastStableDysonPolynomialOfBound
      hn lastOrders hlast hlastBound
  }⟩

noncomputable def StableDysonPolynomial.stableHasseChildren
    {n : ℕ} [NeZero n] {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) (hn : 0 < n) :
    StableHasseChildren polynomial hn :=
  Classical.choice (polynomial.exists_stableHasseChildren hn)

theorem DysonPolynomial.exists_stableHasseChildren
    {n : ℕ} [NeZero n] {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data) (hn : 0 < n) :
    Nonempty (StableHasseChildren polynomial.toStable hn) :=
  polynomial.toStable.exists_stableHasseChildren hn

noncomputable def DysonPolynomial.stableHasseChildren
    {n : ℕ} [NeZero n] {height : ℝ} {data : DysonData (n + 1) height}
    (polynomial : DysonPolynomial data) (hn : 0 < n) :
    StableHasseChildren polynomial.toStable hn :=
  polynomial.toStable.stableHasseChildren hn

theorem StableHasseChildren.frontChild_recurses
    {n : ℕ} [NeZero n] {height : ℝ}
    {data : StableDysonData ((n + 1) + 1) height}
    {polynomial : StableDysonPolynomial data}
    (children : StableHasseChildren polynomial (Nat.succ_pos n)) (hn : 0 < n) :
    Nonempty (StableHasseChildren children.frontChild hn) :=
  children.frontChild.exists_stableHasseChildren hn

theorem uniqueAlgEquiv_shift_fin_one {R : Type*} [CommRing R]
    (point : Fin 1 → R) (polynomial : MvPolynomial (Fin 1) R) :
    MvPolynomial.uniqueAlgEquiv R (Fin 1) (shift point polynomial) =
      (MvPolynomial.uniqueAlgEquiv R (Fin 1) polynomial).comp
        (Polynomial.X + Polynomial.C (point 0)) := by
  induction polynomial using MvPolynomial.induction_on with
  | C coefficient => simp [shift]
  | add left right hleft hright =>
      rw [show shift point (left + right) = shift point left + shift point right by
        simp [shift], map_add, map_add, Polynomial.add_comp, hleft, hright]
  | mul_X polynomial i hpolynomial =>
      rw [show i = 0 by exact Subsingleton.elim _ _]
      rw [show shift point (polynomial * MvPolynomial.X 0) =
          shift point polynomial * shift point (MvPolynomial.X 0) by simp [shift],
        map_mul, map_mul, Polynomial.mul_comp, hpolynomial]
      simp [shift]

theorem weightedOrder_fin_one (degree : Fin 1 → ℕ)
    (index : MultiIndex (Fin 1)) :
    weightedOrder degree index = (index 0 : ℝ) / degree 0 := by
  calc
    weightedOrder degree index = ∑ v, (index v : ℝ) / degree v := by
      classical
      unfold weightedOrder
      rw [Finset.sum_subset (Finset.subset_univ index.support)]
      intro v _ hv
      rw [Finsupp.notMem_support_iff.mp hv]
      simp
    _ = (index 0 : ℝ) / degree 0 := by simp

noncomputable def ratRootFactor (r : ℚ) : Polynomial ℤ :=
  Polynomial.C (r.den : ℤ) * Polynomial.X - Polynomial.C r.num

theorem ratRootFactor_leadingCoeff (r : ℚ) :
    (ratRootFactor r).leadingCoeff = (r.den : ℤ) := by
  rw [ratRootFactor, Polynomial.leadingCoeff_sub_of_degree_lt]
  · exact Polynomial.leadingCoeff_C_mul_X _
  · rw [Polynomial.degree_C_mul_X (by exact_mod_cast r.den_nz)]
    exact Polynomial.degree_C_lt

theorem ratRootFactor_isPrimitive (r : ℚ) :
    (ratRootFactor r).IsPrimitive := by
  intro divisor hdivisor
  obtain ⟨quotient, hquotient⟩ := hdivisor
  have hdenEq := congrArg (fun p : Polynomial ℤ => p.coeff 1) hquotient
  have hnumEq := congrArg (fun p : Polynomial ℤ => p.coeff 0) hquotient
  simp only [ratRootFactor, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C] at hdenEq hnumEq
  norm_num at hdenEq hnumEq
  have hdivDenInt : divisor ∣ (r.den : ℤ) := by
    refine ⟨quotient.coeff 1, ?_⟩
    simpa using hdenEq
  have hdivDen : divisor.natAbs ∣ r.den := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    exact hdivDenInt
  have hdivNegNum : divisor ∣ -r.num := ⟨quotient.coeff 0, hnumEq⟩
  have hdivNumInt : divisor ∣ r.num := dvd_neg.mp hdivNegNum
  have hdivNum : divisor.natAbs ∣ r.num.natAbs := by
    rw [Int.natAbs_dvd_natAbs]
    exact hdivNumInt
  rw [Int.isUnit_iff_natAbs_eq]
  exact Nat.eq_one_of_dvd_coprimes r.reduced hdivNum hdivDen

theorem ratRootFactor_map_associated (r : ℚ) :
    Associated ((ratRootFactor r).map (Int.castRingHom ℚ))
      (Polynomial.X - Polynomial.C r) := by
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hunit : IsUnit (Polynomial.C (r.den : ℚ) : Polynomial ℚ) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hden)
  have hassoc := associated_mul_unit_left (Polynomial.X - Polynomial.C r)
    (Polynomial.C (r.den : ℚ)) hunit
  rw [mul_comm] at hassoc
  have hrden : r * (r.den : ℚ) = r.num :=
    (eq_div_iff hden).mp (Rat.num_div_den r).symm
  have hdenNum : (r.den : ℚ) * r = r.num := by
    rw [mul_comm]
    exact hrden
  convert hassoc using 1
  simp only [ratRootFactor, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X]
  change Polynomial.C (r.den : ℚ) * Polynomial.X -
      Polynomial.C (r.num : ℚ) = _
  rw [mul_sub, ← Polynomial.C_mul, hdenNum]

private theorem primitive_pow {p : Polynomial ℤ} (hp : p.IsPrimitive) :
    ∀ n : ℕ, (p ^ n).IsPrimitive
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ]
      exact (primitive_pow hp n).mul hp

theorem ratRootFactor_pow_rootMultiplicity_dvd
    (r : ℚ) (polynomial : Polynomial ℤ) :
    ratRootFactor r ^
        (polynomial.map (Int.castRingHom ℚ)).rootMultiplicity r ∣ polynomial := by
  let multiplicity :=
    (polynomial.map (Int.castRingHom ℚ)).rootMultiplicity r
  have hmapDvd :
      (ratRootFactor r).map (Int.castRingHom ℚ) ^ multiplicity ∣
        polynomial.map (Int.castRingHom ℚ) := by
    exact ((ratRootFactor_map_associated r).pow_pow.dvd_iff_dvd_left).2
      (Polynomial.pow_rootMultiplicity_dvd _ r)
  have hprimitive := primitive_pow (ratRootFactor_isPrimitive r) multiplicity
  apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
    _ _ hprimitive).2
  simpa only [Polynomial.map_pow] using hmapDvd

theorem uniqueAlgEquiv_map_intCast (polynomial : MvPolynomial (Fin 1) ℤ) :
    (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) polynomial).map
        (Int.castRingHom ℚ) =
      MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
        (MvPolynomial.map (Int.castRingHom ℚ) polynomial) := by
  ext n
  rw [Polynomial.coeff_map, MvPolynomial.coeff_uniqueAlgEquiv,
    MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.coeff_map]

theorem rootMultiplicity_denominator_pow_le_height
    {height : ℝ} {data : StableDysonData 1 height}
    (polynomial : StableDysonPolynomial data) :
    (((data.point 0).den : ℕ) : ℝ) ^
        ((MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) polynomial.polynomial).map
          (Int.castRingHom ℚ)).rootMultiplicity (data.point 0) ≤ height := by
  let integralPolynomial :=
    MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) polynomial.polynomial
  let multiplicity :=
    (integralPolynomial.map (Int.castRingHom ℚ)).rootMultiplicity (data.point 0)
  have hintegral : integralPolynomial ≠ 0 := by
    exact (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).injective.ne polynomial.polynomial_ne
  obtain ⟨quotient, hquotient⟩ :=
    ratRootFactor_pow_rootMultiplicity_dvd (data.point 0) integralPolynomial
  have hleading : integralPolynomial.leadingCoeff =
      ((data.point 0).den : ℤ) ^ multiplicity * quotient.leadingCoeff := by
    rw [hquotient, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
      ratRootFactor_leadingCoeff]
  have hdvd : ((data.point 0).den : ℤ) ^ multiplicity ∣
      integralPolynomial.leadingCoeff := ⟨quotient.leadingCoeff, hleading⟩
  have hnat := Int.natAbs_le_of_dvd_ne_zero hdvd
    (Polynomial.leadingCoeff_ne_zero.mpr hintegral)
  simp only [Int.natAbs_pow, Int.natAbs_natCast] at hnat
  have hcoefficient := polynomial.coefficient_le
    (Finsupp.single 0 integralPolynomial.natDegree)
  have hcoeffEq :
      MvPolynomial.coeff (Finsupp.single 0 integralPolynomial.natDegree)
          polynomial.polynomial = integralPolynomial.leadingCoeff := by
    rw [← Polynomial.coeff_natDegree]
    simpa [integralPolynomial] using
      (MvPolynomial.coeff_uniqueAlgEquiv ℤ polynomial.polynomial
        integralPolynomial.natDegree).symm
  rw [hcoeffEq] at hcoefficient
  have hcast : (((data.point 0).den : ℕ) : ℝ) ^ multiplicity ≤
      |(integralPolynomial.leadingCoeff : ℝ)| := by
    have hnatCast : (((data.point 0).den ^ multiplicity : ℕ) : ℝ) ≤
        (integralPolynomial.leadingCoeff.natAbs : ℝ) := by
      exact_mod_cast hnat
    simpa using hnatCast
  exact hcast.trans hcoefficient

theorem weightedIndex_le_rootMultiplicity_div
    {height : ℝ} {data : StableDysonData 1 height}
    (polynomial : StableDysonPolynomial data) :
    weightedIndex data.degree data.point
        (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial) ≤
      (((MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) polynomial.polynomial).map
        (Int.castRingHom ℚ)).rootMultiplicity (data.point 0) : ℝ) /
        data.degree 0 := by
  let integralPolynomial :=
    MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) polynomial.polynomial
  let rationalPolynomial := integralPolynomial.map (Int.castRingHom ℚ)
  let multiplicity := rationalPolynomial.rootMultiplicity (data.point 0)
  have hintegral : integralPolynomial ≠ 0 :=
    (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).injective.ne polynomial.polynomial_ne
  have hrational : rationalPolynomial ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective :
      Function.Injective (Int.castRingHom ℚ))).2 hintegral
  have hcomp : rationalPolynomial.comp
      (Polynomial.X + Polynomial.C (data.point 0)) ≠ 0 :=
    Polynomial.comp_X_add_C_ne_zero_iff.mpr hrational
  have hmultiplicity : multiplicity =
      (rationalPolynomial.comp
        (Polynomial.X + Polynomial.C (data.point 0))).natTrailingDegree := by
    exact Polynomial.rootMultiplicity_eq_natTrailingDegree
  have hcoefficient :
      (rationalPolynomial.comp
        (Polynomial.X + Polynomial.C (data.point 0))).coeff multiplicity ≠ 0 := by
    rw [hmultiplicity]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hcomp
  have hshift := uniqueAlgEquiv_shift_fin_one data.point
    (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial)
  rw [← uniqueAlgEquiv_map_intCast] at hshift
  have hmvCoefficient :
      MvPolynomial.coeff (Finsupp.single 0 multiplicity)
        (shift data.point
          (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial)) ≠ 0 := by
    have hcoeffUnique :
        (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
          (shift data.point
            (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial))).coeff
              multiplicity =
          MvPolynomial.coeff (Finsupp.single 0 multiplicity)
            (shift data.point
              (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial)) := by
      simpa using MvPolynomial.coeff_uniqueAlgEquiv ℚ
        (shift data.point
          (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial)) multiplicity
    rw [← hcoeffUnique]
    rw [hshift]
    exact hcoefficient
  have hmapped :
      MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial ≠ 0 :=
    (MvPolynomial.map_injective _ (Int.cast_injective :
      Function.Injective (Int.castRingHom ℚ))).ne
      polynomial.polynomial_ne
  calc
    weightedIndex data.degree data.point
        (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial) ≤
      weightedOrder data.degree (Finsupp.single 0 multiplicity) :=
        weightedIndex_le_weightedOrder data.degree data.point _ hmapped
          (MvPolynomial.mem_support_iff.mpr hmvCoefficient)
    _ = (multiplicity : ℝ) / data.degree 0 := by
      rw [weightedOrder_fin_one]
      simp

theorem StableDysonPolynomial.weightedIndex_lt_eta_of_arity_one
    {height : ℝ} {data : StableDysonData 1 height}
    (polynomial : StableDysonPolynomial data) :
    weightedIndex data.degree data.point
        (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial) < data.eta := by
  let multiplicity :=
    ((MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) polynomial.polynomial).map
      (Int.castRingHom ℚ)).rootMultiplicity (data.point 0)
  have hindex := weightedIndex_le_rootMultiplicity_div polynomial
  by_contra hnot
  have hetaIndex : data.eta ≤ weightedIndex data.degree data.point
      (MvPolynomial.map (Int.castRingHom ℚ) polynomial.polynomial) := not_lt.mp hnot
  have hdegree : 0 < (data.degree 0 : ℝ) := by
    exact_mod_cast data.degree_pos 0
  have hetaMultiplicity : data.eta * (data.degree 0 : ℝ) ≤ multiplicity := by
    rw [← le_div_iff₀ hdegree]
    exact hetaIndex.trans hindex
  have hsigma : data.sigma = data.eta := by
    rw [data.sigma_eq]
    norm_num
  have hdenominator : 1 ≤ (((data.point 0).den : ℕ) : ℝ) := by
    exact_mod_cast data.denominator_pos 0
  have hrpow :
      (((data.point 0).den : ℕ) : ℝ) ^
          (data.eta * (data.degree 0 : ℝ)) ≤
        (((data.point 0).den : ℕ) : ℝ) ^ (multiplicity : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hdenominator hetaMultiplicity
  have hheightBudget : height ≤ rothBudget 1 (data.degree 0) height := by
    unfold rothBudget
    exact le_mul_of_one_le_left polynomial.height_pos.le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hbudget : height <
      (((data.point 0).den : ℕ) : ℝ) ^
        (data.eta * (data.degree 0 : ℝ)) := by
    exact hheightBudget.trans_lt (by simpa [hsigma] using data.budget_lt 0)
  have hheightMultiplicity :
      (((data.point 0).den : ℕ) : ℝ) ^ multiplicity ≤ height := by
    exact rootMultiplicity_denominator_pow_le_height polynomial
  rw [← Real.rpow_natCast] at hheightMultiplicity
  exact (not_lt_of_ge hheightMultiplicity) (hbudget.trans_le hrpow)

theorem map_shift_universalShift {σ R : Type*} [CommRing R]
    (point : σ → R) (polynomial : MvPolynomial σ R) :
    map (bind₁ (fun v => X v + C (point v))).toRingHom
        (universalShift polynomial) =
      universalShift (shift point polynomial) := by
  induction polynomial using MvPolynomial.induction_on with
  | C coefficient => simp [universalShift, shift]
  | add left right hleft hright =>
      rw [show universalShift (left + right) =
          universalShift left + universalShift right by simp [universalShift],
        map_add, show shift point (left + right) =
          shift point left + shift point right by simp [shift],
        show universalShift (shift point left + shift point right) =
          universalShift (shift point left) + universalShift (shift point right) by
            simp [universalShift], hleft, hright]
  | mul_X polynomial i hpolynomial =>
      rw [show universalShift (polynomial * X i) =
          universalShift polynomial * universalShift (X i) by simp [universalShift],
        map_mul, show shift point (polynomial * X i) =
          shift point polynomial * shift point (X i) by simp [shift],
        show universalShift (shift point polynomial * shift point (X i)) =
          universalShift (shift point polynomial) * universalShift (shift point (X i)) by
            simp [universalShift], hpolynomial]
      simp [universalShift, shift]
      ring

theorem shift_hasseDerivative {σ R : Type*} [CommRing R]
    (point : σ → R) (index : MultiIndex σ)
    (polynomial : MvPolynomial σ R) :
    shift point (hasseDerivative index polynomial) =
      hasseDerivative index (shift point polynomial) := by
  let translation : MvPolynomial σ R →+* MvPolynomial σ R :=
    (bind₁ (fun v => X v + C (point v))).toRingHom
  change translation (coeff index (universalShift polynomial)) = _
  rw [← coeff_map, map_shift_universalShift]
  rfl

theorem hasseValue_hasseDerivative
    {R : Type*} [CommRing R] (n : ℕ) (point : Fin n → R)
    (first second : MultiIndex (Fin n))
    (polynomial : MvPolynomial (Fin n) R) :
    hasseValue point second (hasseDerivative first polynomial) =
      (diagonalChooseProduct (first + second) first : R) *
        hasseValue point (first + second) polynomial := by
  unfold hasseValue
  rw [shift_hasseDerivative]
  simpa only [hasseValue, shift_zero] using
    hasseValue_hasseDerivative_diagonal n (0 : R) first second
      (shift point polynomial)

theorem HasIndexAtLeast.hasseDerivative_truncated
    {R : Type*} [CommRing R] {n : ℕ}
    {degree : Fin n → ℕ} {point : Fin n → R} {threshold : ℝ}
    {polynomial : MvPolynomial (Fin n) R}
    (hindex : HasIndexAtLeast degree point threshold polynomial)
    (first : MultiIndex (Fin n)) :
    HasIndexAtLeast degree point
      (max 0 (threshold - weightedOrder degree first))
      (hasseDerivative first polynomial) := by
  intro second hsecond
  rw [hasseValue_hasseDerivative]
  rw [hindex (first + second)]
  · exact mul_zero _
  · rw [weightedOrder_add]
    by_cases hgap : 0 ≤ threshold - weightedOrder degree first
    · rw [max_eq_right hgap] at hsecond
      linarith
    · have hmax : max 0 (threshold - weightedOrder degree first) = 0 :=
        max_eq_left (le_of_not_ge hgap)
      rw [hmax] at hsecond
      exact False.elim
        ((not_lt_of_ge (weightedOrder_nonneg degree second)) hsecond)

theorem weightedOrder_combinedHasseOrder
    {σ τ : Type*} (frontDegree : σ → ℕ) (lastDegree : τ → ℕ)
    (front : MultiIndex σ) (last : MultiIndex τ) :
    weightedOrder (Sum.elim frontDegree lastDegree)
        (combinedHasseOrder front last) =
      weightedOrder frontDegree front + weightedOrder lastDegree last := by
  classical
  change (Finsupp.sumElim front last).sum
      (fun v exponent => (exponent : ℝ) / Sum.elim frontDegree lastDegree v) =
    front.sum (fun v exponent => (exponent : ℝ) / frontDegree v) +
      last.sum (fun v exponent => (exponent : ℝ) / lastDegree v)
  rw [Finsupp.sum_sumElim]
  rfl

theorem weightedOrder_mapDomain
    {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (sourceDegree : σ → ℕ) (targetDegree : τ → ℕ)
    (hdegree : ∀ v, targetDegree (f v) = sourceDegree v)
    (index : MultiIndex σ) :
    weightedOrder targetDegree (Finsupp.mapDomain f index) =
      weightedOrder sourceDegree index := by
  classical
  change (Finsupp.mapDomain f index).sum
      (fun v exponent => (exponent : ℝ) / targetDegree v) =
    index.sum (fun v exponent => (exponent : ℝ) / sourceDegree v)
  rw [Finsupp.sum_mapDomain_index_inj hf]
  apply Finsupp.sum_congr
  intro v _
  rw [hdegree]

theorem weightedOrder_mul_degree
    {σ : Type*} [Fintype σ] (rank : ℕ) (degree : σ → ℕ)
    (hrank : 0 < rank) (hdegree : ∀ v, 0 < degree v)
    (index : MultiIndex σ) :
    (rank : ℝ) * weightedOrder (fun v => rank * degree v) index =
      weightedOrder degree index := by
  classical
  unfold weightedOrder
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  push_cast
  field_simp [Nat.ne_of_gt hrank, Nat.ne_of_gt (hdegree v)]

theorem weightedOrder_originalCombinedHasseOrder
    {n : ℕ} (degree : Fin (n + 1) → ℕ)
    (front : MultiIndex (Fin n)) (last : MultiIndex (Fin 1)) :
    weightedOrder degree (originalCombinedHasseOrder front last) =
      weightedOrder (fun i => degree i.castSucc) front +
        weightedOrder (fun _ => degree (Fin.last n)) last := by
  rw [originalCombinedHasseOrder,
    weightedOrder_mapDomain finSumFinEquiv finSumFinEquiv.injective
      (Sum.elim (fun i => degree i.castSucc)
        (fun _ => degree (Fin.last n))) degree]
  · exact weightedOrder_combinedHasseOrder _ _ front last
  · intro i
    rcases i with i | i
    · rfl
    · rw [show i = 0 by exact Subsingleton.elim _ _]
      rfl

theorem shift_rename {R σ τ : Type*} [CommRing R]
    (f : σ → τ) (point : τ → R) (polynomial : MvPolynomial σ R) :
    shift point (rename f polynomial) =
      rename f (shift (fun v => point (f v)) polynomial) := by
  induction polynomial using MvPolynomial.induction_on with
  | C coefficient => simp [shift]
  | add left right hleft hright =>
      rw [map_add]
      rw [show shift point (rename f left + rename f right) =
          shift point (rename f left) + shift point (rename f right) by simp [shift],
        show shift (fun v => point (f v)) (left + right) =
          shift (fun v => point (f v)) left +
            shift (fun v => point (f v)) right by simp [shift],
        map_add, hleft, hright]
  | mul_X polynomial i hpolynomial =>
      rw [map_mul]
      rw [show shift point (rename f polynomial * rename f (X i)) =
          shift point (rename f polynomial) * shift point (rename f (X i)) by
            simp [shift],
        show shift (fun v => point (f v)) (polynomial * X i) =
          shift (fun v => point (f v)) polynomial *
            shift (fun v => point (f v)) (X i) by simp [shift],
        map_mul, hpolynomial]
      simp [shift]

theorem HasIndexAtLeast.renameEquiv
    {R σ τ : Type*} [CommRing R]
    (equiv : σ ≃ τ) (degree : τ → ℕ) (point : τ → R)
    {threshold : ℝ} {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast (fun v => degree (equiv v))
      (fun v => point (equiv v)) threshold polynomial) :
    HasIndexAtLeast degree point threshold (rename equiv polynomial) := by
  intro targetIndex hweight
  let sourceIndex := Finsupp.mapDomain equiv.symm targetIndex
  have hback : Finsupp.mapDomain equiv sourceIndex = targetIndex := by
    dsimp only [sourceIndex]
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (equiv : σ → τ) ∘ (equiv.symm : τ → σ) = id := by
      funext i
      simp
    rw [hcomp, Finsupp.mapDomain_id]
  have hsourceWeight :
      weightedOrder (fun v => degree (equiv v)) sourceIndex =
        weightedOrder degree targetIndex := by
    rw [weightedOrder_mapDomain equiv.symm equiv.symm.injective degree
      (fun v => degree (equiv v))]
    intro v
    simp
  unfold hasseValue
  rw [shift_rename]
  rw [← hback, coeff_rename_mapDomain equiv equiv.injective]
  apply hindex sourceIndex
  rwa [hsourceWeight]

set_option maxHeartbeats 3000000 in
theorem originalMixedHasseDeterminant_hasIndexAtLeast
    {n : ℕ} (degree : Fin (n + 1) → ℕ)
    (point : Fin (n + 1) → ℚ) (threshold : ℝ)
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1))
    (hindex : HasIndexAtLeast degree point threshold
      (map (Int.castRingHom ℚ) polynomial)) :
    HasIndexAtLeast degree point
      (lastCoefficientRank polynomial * threshold -
        ∑ i, weightedOrder (fun v => degree v.castSucc) (frontOrders i) -
        ∑ i, weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i))
      (map (Int.castRingHom ℚ)
        (Matrix.det
          (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders))) := by
  classical
  rw [RingHom.map_det (map (Int.castRingHom ℚ))
    (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders)]
  change HasIndexAtLeast degree point _
    (Matrix.det (Matrix.of fun row column => map (Int.castRingHom ℚ)
      (hasseDerivative
        (originalCombinedHasseOrder (frontOrders row) (lastOrders column))
        polynomial)))
  simp_rw [map_hasseDerivative]
  rw [Matrix.det_apply']
  apply HasIndexAtLeast.finset_sum
  intro permutation _
  have hproduct : HasIndexAtLeast degree point
      (∑ i, (threshold -
        weightedOrder degree
          (originalCombinedHasseOrder
            (frontOrders (permutation i)) (lastOrders i))))
      (∏ i, hasseDerivative
        (originalCombinedHasseOrder
          (frontOrders (permutation i)) (lastOrders i))
        (map (Int.castRingHom ℚ) polynomial)) := by
    apply HasIndexAtLeast.finset_prod
    intro i _
    exact (hindex.hasseDerivative_truncated
      (originalCombinedHasseOrder
        (frontOrders (permutation i)) (lastOrders i))).mono
          (le_max_right _ _)
  have hterm := (hasIndexAtLeast_C_zero degree point
    ((Equiv.Perm.sign permutation : ℤ) : ℚ)).mul hproduct
  convert hterm using 1
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp_rw [weightedOrder_originalCombinedHasseOrder]
    rw [Finset.sum_add_distrib]
    have hsum :
        (∑ i, weightedOrder (fun v => degree v.castSucc)
          (frontOrders (permutation i))) =
        ∑ i, weightedOrder (fun v => degree v.castSucc) (frontOrders i) :=
      Equiv.sum_comp permutation
        (fun i => weightedOrder (fun v => degree v.castSucc) (frontOrders i))
    rw [hsum, Fintype.card_fin]
    ring
  · simp

theorem mixedHasseDeterminant_hasIndexAtLeast
    {n : ℕ} (degree : Fin (n + 1) → ℕ)
    (point : Fin (n + 1) → ℚ) (threshold : ℝ)
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1))
    (hindex : HasIndexAtLeast degree point threshold
      (map (Int.castRingHom ℚ) polynomial)) :
    HasIndexAtLeast
      (Sum.elim (fun i => degree i.castSucc) (fun _ => degree (Fin.last n)))
      (Sum.elim (fun i => point i.castSucc) (fun _ => point (Fin.last n)))
      (lastCoefficientRank polynomial * threshold -
        ∑ i, weightedOrder (fun v => degree v.castSucc) (frontOrders i) -
        ∑ i, weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i))
      (map (Int.castRingHom ℚ)
        (integralMixedHasseDeterminant polynomial frontOrders lastOrders)) := by
  have horiginal := originalMixedHasseDeterminant_hasIndexAtLeast
    degree point threshold polynomial frontOrders lastOrders hindex
  let blockDegree : Fin n ⊕ Fin 1 → ℕ :=
    Sum.elim (fun i => degree i.castSucc) (fun _ => degree (Fin.last n))
  let blockPoint : Fin n ⊕ Fin 1 → ℚ :=
    Sum.elim (fun i => point i.castSucc) (fun _ => point (Fin.last n))
  have hdegreeEq : (fun v => blockDegree (finSumFinEquiv.symm v)) = degree := by
    funext v
    refine Fin.lastCases ?_ (fun i => ?_) v
    · simp [blockDegree, finSumFinEquiv_symm_last]
    · simp [blockDegree, finSumFinEquiv_symm_apply_castSucc]
  have hpointEq : (fun v => blockPoint (finSumFinEquiv.symm v)) = point := by
    funext v
    refine Fin.lastCases ?_ (fun i => ?_) v
    · simp [blockPoint, finSumFinEquiv_symm_last]
    · simp [blockPoint, finSumFinEquiv_symm_apply_castSucc]
  have hsource : HasIndexAtLeast
      (fun v => blockDegree (finSumFinEquiv.symm v))
      (fun v => blockPoint (finSumFinEquiv.symm v))
      (lastCoefficientRank polynomial * threshold -
        ∑ i, weightedOrder (fun v => degree v.castSucc) (frontOrders i) -
        ∑ i, weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i))
      (map (Int.castRingHom ℚ)
        (Matrix.det
          (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders))) := by
    rw [hdegreeEq, hpointEq]
    exact horiginal
  have hrenamed := hsource.renameEquiv finSumFinEquiv.symm blockDegree blockPoint
  simpa only [blockDegree, blockPoint, ← MvPolynomial.map_rename,
    ← integralMixedHasseDeterminant_eq_rename_original] using hrenamed

theorem hasseValue_disjoint_mul
    {R σ τ : Type*} [CommRing R]
    (frontPoint : σ → R) (lastPoint : τ → R)
    (frontOrder : MultiIndex σ) (lastOrder : MultiIndex τ)
    (front : MvPolynomial σ R) (last : MvPolynomial τ R) :
    hasseValue (Sum.elim frontPoint lastPoint)
        (combinedHasseOrder frontOrder lastOrder)
        (rename Sum.inl front * rename Sum.inr last) =
      hasseValue frontPoint frontOrder front *
        hasseValue lastPoint lastOrder last := by
  rw [← eval_hasseDerivative, hasseDerivative_disjoint_mul, eval_mul,
    eval_rename, eval_rename, eval_hasseDerivative, eval_hasseDerivative]
  have hfrontPoint : Sum.elim frontPoint lastPoint ∘ Sum.inl = frontPoint := by
    funext i
    rfl
  have hlastPoint : Sum.elim frontPoint lastPoint ∘ Sum.inr = lastPoint := by
    funext i
    rfl
  rw [hfrontPoint, hlastPoint]

theorem disjointProduct_hasIndexAtLeast
    {σ τ : Type*} [Fintype σ] [Fintype τ]
    (frontDegree : σ → ℕ) (lastDegree : τ → ℕ)
    (frontPoint : σ → ℚ) (lastPoint : τ → ℚ)
    (front : MvPolynomial σ ℚ) (last : MvPolynomial τ ℚ)
    (hfront : front ≠ 0) (hlast : last ≠ 0) :
    HasIndexAtLeast (Sum.elim frontDegree lastDegree)
      (Sum.elim frontPoint lastPoint)
      (weightedIndex frontDegree frontPoint front +
        weightedIndex lastDegree lastPoint last)
      (rename Sum.inl front * rename Sum.inr last) := by
  classical
  have hfrontIndex := (hasIndexAtLeast_iff_le_weightedIndex
    frontDegree frontPoint (weightedIndex frontDegree frontPoint front)
    front hfront).2 le_rfl
  have hlastIndex := (hasIndexAtLeast_iff_le_weightedIndex
    lastDegree lastPoint (weightedIndex lastDegree lastPoint last)
    last hlast).2 le_rfl
  intro index hweight
  let frontOrder := Finsupp.comapDomain Sum.inl index Sum.inl_injective.injOn
  let lastOrder := Finsupp.comapDomain Sum.inr index Sum.inr_injective.injOn
  have hindex : combinedHasseOrder frontOrder lastOrder = index := by
    exact Finsupp.comapDomain_sumElim_comapDomain index
  rw [← hindex, hasseValue_disjoint_mul]
  have hweightSplit :
      weightedOrder frontDegree frontOrder + weightedOrder lastDegree lastOrder <
        weightedIndex frontDegree frontPoint front +
          weightedIndex lastDegree lastPoint last := by
    rw [← weightedOrder_combinedHasseOrder, hindex]
    exact hweight
  by_cases hfrontWeight :
      weightedOrder frontDegree frontOrder < weightedIndex frontDegree frontPoint front
  · rw [hfrontIndex frontOrder hfrontWeight, zero_mul]
  · have hlastWeight :
        weightedOrder lastDegree lastOrder < weightedIndex lastDegree lastPoint last := by
      exact lt_of_not_ge fun hge => hfrontWeight (by linarith)
    rw [hlastIndex lastOrder hlastWeight, mul_zero]

theorem weightedIndex_disjoint_mul
    {σ τ : Type*} [Fintype σ] [Fintype τ]
    (frontDegree : σ → ℕ) (lastDegree : τ → ℕ)
    (frontPoint : σ → ℚ) (lastPoint : τ → ℚ)
    (front : MvPolynomial σ ℚ) (last : MvPolynomial τ ℚ)
    (hfront : front ≠ 0) (hlast : last ≠ 0) :
    weightedIndex (Sum.elim frontDegree lastDegree)
        (Sum.elim frontPoint lastPoint)
        (rename Sum.inl front * rename Sum.inr last) =
      weightedIndex frontDegree frontPoint front +
        weightedIndex lastDegree lastPoint last := by
  classical
  have hproduct : rename Sum.inl front * rename Sum.inr last ≠ 0 :=
    mul_ne_zero
      ((rename_injective Sum.inl Sum.inl_injective).ne hfront)
      ((rename_injective Sum.inr Sum.inr_injective).ne hlast)
  apply le_antisymm
  · obtain ⟨frontOrder, hfrontOrder, hfrontWeight⟩ :=
      exists_weightedOrder_eq_weightedIndex frontDegree frontPoint front hfront
    obtain ⟨lastOrder, hlastOrder, hlastWeight⟩ :=
      exists_weightedOrder_eq_weightedIndex lastDegree lastPoint last hlast
    have hcoefficient :
        hasseValue (Sum.elim frontPoint lastPoint)
          (combinedHasseOrder frontOrder lastOrder)
          (rename Sum.inl front * rename Sum.inr last) ≠ 0 := by
      rw [hasseValue_disjoint_mul]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hfrontOrder)
        (MvPolynomial.mem_support_iff.mp hlastOrder)
    calc
      weightedIndex (Sum.elim frontDegree lastDegree)
          (Sum.elim frontPoint lastPoint)
          (rename Sum.inl front * rename Sum.inr last) ≤
        weightedOrder (Sum.elim frontDegree lastDegree)
          (combinedHasseOrder frontOrder lastOrder) :=
        weightedIndex_le_weightedOrder _ _ _ hproduct
          (MvPolynomial.mem_support_iff.mpr hcoefficient)
      _ = weightedIndex frontDegree frontPoint front +
          weightedIndex lastDegree lastPoint last := by
        rw [weightedOrder_combinedHasseOrder, hfrontWeight, hlastWeight]
  · exact (hasIndexAtLeast_iff_le_weightedIndex _ _ _ _ hproduct).1
      (disjointProduct_hasIndexAtLeast frontDegree lastDegree
        frontPoint lastPoint front last hfront hlast)

theorem weightedIndex_mul_degree
    {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (rank : ℕ) (degree : σ → ℕ) (point : σ → R)
    (polynomial : MvPolynomial σ R) (hpolynomial : polynomial ≠ 0)
    (hrank : 0 < rank) (hdegree : ∀ v, 0 < degree v) :
    (rank : ℝ) * weightedIndex (fun v => rank * degree v) point polynomial =
      weightedIndex degree point polynomial := by
  obtain ⟨scaledOrder, hscaledOrder, hscaledWeight⟩ :=
    exists_weightedOrder_eq_weightedIndex (fun v => rank * degree v)
      point polynomial hpolynomial
  obtain ⟨parentOrder, hparentOrder, hparentWeight⟩ :=
    exists_weightedOrder_eq_weightedIndex degree point polynomial hpolynomial
  apply le_antisymm
  · calc
      (rank : ℝ) * weightedIndex (fun v => rank * degree v) point polynomial ≤
          (rank : ℝ) * weightedOrder (fun v => rank * degree v) parentOrder :=
        mul_le_mul_of_nonneg_left
          (weightedIndex_le_weightedOrder _ point polynomial hpolynomial hparentOrder)
          (by positivity)
      _ = weightedOrder degree parentOrder :=
        weightedOrder_mul_degree rank degree hrank hdegree parentOrder
      _ = weightedIndex degree point polynomial := hparentWeight
  · calc
      weightedIndex degree point polynomial ≤ weightedOrder degree scaledOrder :=
        weightedIndex_le_weightedOrder _ point polynomial hpolynomial hscaledOrder
      _ = (rank : ℝ) *
          weightedOrder (fun v => rank * degree v) scaledOrder :=
        (weightedOrder_mul_degree rank degree hrank hdegree scaledOrder).symm
      _ = (rank : ℝ) *
          weightedIndex (fun v => rank * degree v) point polynomial := by
        rw [hscaledWeight]

end Submission.Roth
