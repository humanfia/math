import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Symmetric

open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace Submission

noncomputable section

namespace SignedMatrixCongruence

local instance frobeniusMatrixTopologicalSpace (n : ℕ) :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  (Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

def symmetricMatrices (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

def lowerTriangularMatrices (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | ∀ i j, i < j → A i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB i j hij
    simp [hA i j hij, hB i j hij]
  smul_mem' := by
    intro c A hA i j hij
    simp [hA i j hij]

abbrev SymmetricMatrix (n : ℕ) := ↥(symmetricMatrices n)

abbrev LowerTriangularMatrix (n : ℕ) := ↥(lowerTriangularMatrices n)

def signedDiagonal {n : ℕ} (weights : Fin n → ℝ) : SymmetricMatrix n :=
  ⟨Matrix.diagonal weights, Matrix.isSymm_diagonal weights⟩

def lowerIdentity (n : ℕ) : LowerTriangularMatrix n :=
  ⟨1, by
    intro i j hij
    rw [Matrix.one_apply]
    simp [ne_of_lt hij]⟩

def lowerToSymmetricLinearEquiv {n : ℕ} (weights : Fin n → ℝ)
    (weights_sign : ∀ i, weights i = -1 ∨ weights i = 1) :
    LowerTriangularMatrix n ≃ₗ[ℝ] SymmetricMatrix n where
  toFun X := ⟨fun i j => weights j * X.1 j i + weights i * X.1 i j, by
    apply Matrix.IsSymm.ext
    intro i j
    ring⟩
  invFun B := ⟨fun i j =>
    if i < j then 0 else if i = j then (weights i / 2) * B.1 i i
      else weights i * B.1 i j, by
    intro i j hij
    simp [hij]⟩
  map_add' X Y := by
    ext i j
    change weights j * (X.1 j i + Y.1 j i) + weights i * (X.1 i j + Y.1 i j) =
      (weights j * X.1 j i + weights i * X.1 i j) +
        (weights j * Y.1 j i + weights i * Y.1 i j)
    ring
  map_smul' c X := by
    ext i j
    change weights j * (c * X.1 j i) + weights i * (c * X.1 i j) =
      c * (weights j * X.1 j i + weights i * X.1 i j)
    ring
  left_inv X := by
    ext i j
    have hweight (k : Fin n) : weights k * weights k = 1 := by
      rcases weights_sign k with hk | hk <;> norm_num [hk]
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, X.2 i j hij]
    · subst j
      simp
      calc
        weights i / 2 * (weights i * X.1 i i + weights i * X.1 i i) =
            (weights i * weights i) * X.1 i i := by ring
        _ = X.1 i i := by rw [hweight, one_mul]
    · have hji : ¬i < j := not_lt_of_ge hij.le
      have hne : i ≠ j := ne_of_gt hij
      have hzero := X.2 j i hij
      simp [hji, hne, hzero]
      calc
        weights i * (weights i * X.1 i j) =
            (weights i * weights i) * X.1 i j := by ring
        _ = X.1 i j := by rw [hweight, one_mul]
  right_inv B := by
    ext i j
    change weights j *
          (if j < i then 0 else if j = i then (weights j / 2) * B.1 j j
            else weights j * B.1 j i) +
        weights i *
          (if i < j then 0 else if i = j then (weights i / 2) * B.1 i i
            else weights i * B.1 i j) = B.1 i j
    have hweight (k : Fin n) : weights k * weights k = 1 := by
      rcases weights_sign k with hk | hk <;> norm_num [hk]
    rcases lt_trichotomy i j with hij | hij | hij
    · have hji : ¬j < i := not_lt_of_ge hij.le
      have hne : j ≠ i := ne_of_gt hij
      simp [hij, hji, hne]
      rw [show B.1 j i = B.1 i j from B.2.apply i j]
      calc
        weights j * (weights j * B.1 i j) =
            (weights j * weights j) * B.1 i j := by ring
        _ = B.1 i j := by rw [hweight, one_mul]
    · subst j
      simp
      calc
        weights i * (weights i / 2 * B.1 i i) +
            weights i * (weights i / 2 * B.1 i i) =
            (weights i * weights i) * B.1 i i := by ring
        _ = B.1 i i := by rw [hweight, one_mul]
    · have hji : ¬i < j := not_lt_of_ge hij.le
      have hne : i ≠ j := ne_of_gt hij
      simp [hij, hji, hne]
      calc
        weights i * (weights i * B.1 i j) =
            (weights i * weights i) * B.1 i j := by ring
        _ = B.1 i j := by rw [hweight, one_mul]

def lowerToSymmetricContinuousLinearEquiv {n : ℕ} (weights : Fin n → ℝ)
    (weights_sign : ∀ i, weights i = -1 ∨ weights i = 1) :
    LowerTriangularMatrix n ≃L[ℝ] SymmetricMatrix n :=
  (lowerToSymmetricLinearEquiv weights weights_sign).toContinuousLinearEquiv

def symmetricPartLinearMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] SymmetricMatrix n where
  toFun A := ⟨(2 : ℝ)⁻¹ • (A + A.transpose), by
    change Matrix.IsSymm _
    rw [Matrix.IsSymm.ext_iff]
    intro i j
    simp [add_comm]⟩
  map_add' A B := by
    ext i j
    simp
    ring
  map_smul' c A := by
    ext i j
    simp
    ring

def symmetricPart (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] SymmetricMatrix n :=
  (symmetricPartLinearMap n).toContinuousLinearMap

@[simp]
theorem symmetricPart_apply_symmetric {n : ℕ} (A : SymmetricMatrix n) :
    symmetricPart n A.1 = A := by
  ext i j
  simp [symmetricPart, symmetricPartLinearMap, A.2.apply]
  ring

def transposeMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem transposeMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    transposeMatrix n A = A.transpose := rfl

def matrixToContinuousLinearMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  ({
    toFun := fun A => (Matrix.toLin' A).toContinuousLinearMap
    map_add' := by
      intro A B
      ext v i
      simp [Matrix.mulVec]
    map_smul' := by
      intro c A
      ext v i
      simp [Matrix.mulVec]
  } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).toContinuousLinearMap

@[simp]
theorem matrixToContinuousLinearMap_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixToContinuousLinearMap n A v = Matrix.mulVec A v := rfl

def congruenceMatrix {n : ℕ} (A : SymmetricMatrix n) (L : LowerTriangularMatrix n) :
    SymmetricMatrix n :=
  ⟨L.1.transpose * A.1 * L.1, by
    change Matrix.IsSymm _
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [A.2]
    simp [mul_assoc]⟩

def congruenceEquation (n : ℕ) :
    SymmetricMatrix n × LowerTriangularMatrix n → SymmetricMatrix n :=
  fun p => symmetricPart n
    (transposeMatrix n p.2.1 * p.1.1 * p.2.1)

@[simp]
theorem congruenceEquation_apply {n : ℕ}
    (A : SymmetricMatrix n) (L : LowerTriangularMatrix n) :
    congruenceEquation n (A, L) = congruenceMatrix A L := by
  exact symmetricPart_apply_symmetric (congruenceMatrix A L)

@[simp]
theorem congruenceMatrix_lowerIdentity {n : ℕ} (A : SymmetricMatrix n) :
    congruenceMatrix A (lowerIdentity n) = A := by
  ext i j
  simp [congruenceMatrix, lowerIdentity]

theorem toBilin_congruenceMatrix {n : ℕ} (A : SymmetricMatrix n)
    (L : LowerTriangularMatrix n) (z w : Fin n → ℝ) :
    Matrix.toBilin' (congruenceMatrix A L).1 z w =
      Matrix.toBilin' A.1 (Matrix.mulVec L.1 z) (Matrix.mulVec L.1 w) := by
  simp only [Matrix.toBilin'_apply', congruenceMatrix]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

theorem contDiff_congruenceEquation (n : ℕ) :
    ContDiff ℝ ∞ (congruenceEquation n) := by
  unfold congruenceEquation
  have hA : ContDiff ℝ ∞
      (fun p : SymmetricMatrix n × LowerTriangularMatrix n => p.1.1) :=
    ((symmetricMatrices n).subtypeL.comp
      (ContinuousLinearMap.fst ℝ (SymmetricMatrix n) (LowerTriangularMatrix n))).contDiff
  have hL : ContDiff ℝ ∞
      (fun p : SymmetricMatrix n × LowerTriangularMatrix n => p.2.1) :=
    ((lowerTriangularMatrices n).subtypeL.comp
      (ContinuousLinearMap.snd ℝ (SymmetricMatrix n) (LowerTriangularMatrix n))).contDiff
  exact (symmetricPart n).contDiff.comp
    (((transposeMatrix n).contDiff.comp hL).mul hA |>.mul hL)

theorem analyticAt_congruenceEquation (n : ℕ)
    (p : SymmetricMatrix n × LowerTriangularMatrix n) :
    AnalyticAt ℝ (congruenceEquation n) p := by
  unfold congruenceEquation
  apply ((symmetricPart n).analyticAt _).comp
  have hA : AnalyticAt ℝ
      (fun q : SymmetricMatrix n × LowerTriangularMatrix n => q.1.1) p :=
    ((symmetricMatrices n).subtypeL.comp
      (ContinuousLinearMap.fst ℝ (SymmetricMatrix n) (LowerTriangularMatrix n))).analyticAt p
  have hL : AnalyticAt ℝ
      (fun q : SymmetricMatrix n × LowerTriangularMatrix n => q.2.1) p :=
    ((lowerTriangularMatrices n).subtypeL.comp
      (ContinuousLinearMap.snd ℝ (SymmetricMatrix n) (LowerTriangularMatrix n))).analyticAt p
  have htranspose : AnalyticAt ℝ
      (fun q : SymmetricMatrix n × LowerTriangularMatrix n => transposeMatrix n q.2.1) p :=
    ((transposeMatrix n).analyticAt _).comp hL
  exact (htranspose.mul hA).mul hL

set_option backward.defeqAttrib.useBackward true in
theorem hasFDerivAt_congruenceEquation_lower {n : ℕ} (weights : Fin n → ℝ)
    (weights_sign : ∀ i, weights i = -1 ∨ weights i = 1) :
    HasFDerivAt
      (fun L : LowerTriangularMatrix n =>
        congruenceEquation n (signedDiagonal weights, L))
      (lowerToSymmetricContinuousLinearEquiv weights weights_sign).toContinuousLinearMap
      (lowerIdentity n) := by
  let inclusion : LowerTriangularMatrix n →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (lowerTriangularMatrices n).subtypeL
  have hL : HasFDerivAt (fun L : LowerTriangularMatrix n => L.1) inclusion
      (lowerIdentity n) := inclusion.hasFDerivAt
  have htranspose : HasFDerivAt
      (fun L : LowerTriangularMatrix n => transposeMatrix n L.1)
      ((transposeMatrix n).comp inclusion) (lowerIdentity n) :=
    (transposeMatrix n).hasFDerivAt.comp (lowerIdentity n) hL
  have hleft := htranspose.mul_const' (signedDiagonal weights).1
  have hproduct := hleft.mul' hL
  have hresult := (symmetricPart n).hasFDerivAt.comp (lowerIdentity n) hproduct
  apply hresult.congr_fderiv
  apply ContinuousLinearMap.ext
  intro X
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply]
  simp [inclusion, lowerIdentity, signedDiagonal, transposeMatrix]
  change symmetricPart n (Matrix.diagonal weights * X.1) +
      symmetricPart n (X.1.transpose * Matrix.diagonal weights) =
    (lowerToSymmetricContinuousLinearEquiv weights weights_sign) X
  rw [← map_add]
  ext i j
  simp [lowerToSymmetricContinuousLinearEquiv, lowerToSymmetricLinearEquiv,
    symmetricPart, symmetricPartLinearMap, Matrix.mul_apply, Matrix.diagonal_apply]
  ring

theorem fderiv_congruenceEquation_comp_inr {n : ℕ} (weights : Fin n → ℝ)
    (weights_sign : ∀ i, weights i = -1 ∨ weights i = 1) :
    fderiv ℝ (congruenceEquation n) (signedDiagonal weights, lowerIdentity n) ∘L
        ContinuousLinearMap.inr ℝ (SymmetricMatrix n) (LowerTriangularMatrix n) =
      (lowerToSymmetricContinuousLinearEquiv weights weights_sign).toContinuousLinearMap := by
  have hpartial := hasFDerivAt_congruenceEquation_lower weights weights_sign
  rw [← hpartial.fderiv]
  have hfull : DifferentiableAt ℝ (congruenceEquation n)
      (signedDiagonal weights, lowerIdentity n) :=
    ((contDiff_congruenceEquation n).differentiable (by simp)).differentiableAt
  have hembed : DifferentiableAt ℝ
      (fun L : LowerTriangularMatrix n => (signedDiagonal weights, L))
      (lowerIdentity n) := by fun_prop
  rw [show (fun L : LowerTriangularMatrix n =>
      congruenceEquation n (signedDiagonal weights, L)) =
      congruenceEquation n ∘ (fun L => (signedDiagonal weights, L)) by rfl]
  have hembed_fderiv :
      fderiv ℝ (fun L : LowerTriangularMatrix n => (signedDiagonal weights, L))
          (lowerIdentity n) =
        ContinuousLinearMap.inr ℝ (SymmetricMatrix n) (LowerTriangularMatrix n) := by
    have hconst : DifferentiableAt ℝ
        (fun _ : LowerTriangularMatrix n => signedDiagonal weights) (lowerIdentity n) :=
      differentiableAt_const (c := signedDiagonal weights)
    have hid : DifferentiableAt ℝ (fun L : LowerTriangularMatrix n => L)
        (lowerIdentity n) := differentiableAt_id
    calc
      _ = (fderiv ℝ (fun _ : LowerTriangularMatrix n => signedDiagonal weights)
              (lowerIdentity n)).prod
            (fderiv ℝ (fun L : LowerTriangularMatrix n => L) (lowerIdentity n)) :=
        hconst.fderiv_prodMk hid
      _ = _ := by ext X <;> simp
  rw [← hembed_fderiv]
  exact (fderiv_comp (x := lowerIdentity n)
    (f := fun L : LowerTriangularMatrix n => (signedDiagonal weights, L))
    (g := congruenceEquation n) hfull hembed).symm

theorem exists_local_signed_congruence {n : ℕ} (weights : Fin n → ℝ)
    (weights_sign : ∀ i, weights i = -1 ∨ weights i = 1) :
    ∃ L : SymmetricMatrix n → LowerTriangularMatrix n,
      L (signedDiagonal weights) = lowerIdentity n ∧
      ContDiffAt ℝ ω L (signedDiagonal weights) ∧
      ∀ᶠ A in 𝓝 (signedDiagonal weights),
        congruenceEquation n (A, L A) = signedDiagonal weights := by
  let center : SymmetricMatrix n × LowerTriangularMatrix n :=
    (signedDiagonal weights, lowerIdentity n)
  let cdf : ContDiffAt ℝ ω (congruenceEquation n) center :=
    (analyticAt_congruenceEquation n center).contDiffAt
  have hpartial :
      fderiv ℝ (congruenceEquation n) center ∘L
          ContinuousLinearMap.inr ℝ (SymmetricMatrix n) (LowerTriangularMatrix n) =
        (lowerToSymmetricContinuousLinearEquiv weights weights_sign).toContinuousLinearMap := by
    simpa [center] using fderiv_congruenceEquation_comp_inr weights weights_sign
  have hinvertible :
      (fderiv ℝ (congruenceEquation n) center ∘L
        ContinuousLinearMap.inr ℝ (SymmetricMatrix n) (LowerTriangularMatrix n)).IsInvertible := by
    rw [hpartial]
    exact ContinuousLinearMap.isInvertible_equiv
  let L := cdf.implicitFunction (by simp) hinvertible
  refine ⟨L, ?_, ?_, ?_⟩
  · exact cdf.implicitFunction_apply_self (by simp) hinvertible
  · exact cdf.contDiffAt_implicitFunction (by simp) hinvertible
  · have heq := cdf.eventually_apply_implicitFunction (by simp) hinvertible
    filter_upwards [heq] with A hA
    simpa [L, center] using hA

theorem exists_local_signed_equivalence {n : ℕ} (weights : Fin n → ℝ)
    (weights_sign : ∀ i, weights i = -1 ∨ weights i = 1) :
    ∃ (L : SymmetricMatrix n → LowerTriangularMatrix n)
        (R : SymmetricMatrix n → (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
      L (signedDiagonal weights) = lowerIdentity n ∧
      R (signedDiagonal weights) = ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) ∧
      ContDiffAt ℝ ω L (signedDiagonal weights) ∧
      ContDiffAt ℝ ω
        (fun A => (R A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
        (signedDiagonal weights) ∧
      ∀ᶠ A in 𝓝 (signedDiagonal weights),
        congruenceEquation n (A, L A) = signedDiagonal weights ∧
        (R A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
          matrixToContinuousLinearMap n (L A).1 := by
  obtain ⟨L, hL_center, hL_smooth, hcongruence⟩ :=
    exists_local_signed_congruence weights weights_sign
  let T : SymmetricMatrix n → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    fun A => matrixToContinuousLinearMap n (L A).1
  let lowerToMap : LowerTriangularMatrix n →L[ℝ]
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    (matrixToContinuousLinearMap n).comp (lowerTriangularMatrices n).subtypeL
  have hT_smooth : ContDiffAt ℝ ω T (signedDiagonal weights) := by
    change ContDiffAt ℝ ω (lowerToMap ∘ L) (signedDiagonal weights)
    exact lowerToMap.contDiff.comp_contDiffAt (signedDiagonal weights) hL_smooth
  have hT_center : T (signedDiagonal weights) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    rw [show T (signedDiagonal weights) = matrixToContinuousLinearMap n (L (signedDiagonal weights)).1
      by rfl, hL_center]
    apply ContinuousLinearMap.ext
    intro v
    change Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℝ) v = v
    exact Matrix.one_mulVec v
  have hdet_center : (T (signedDiagonal weights)).det ≠ 0 := by
    rw [hT_center]
    change LinearMap.det LinearMap.id ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  have hdet_eventually : ∀ᶠ A in 𝓝 (signedDiagonal weights), (T A).det ≠ 0 :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hT_smooth.continuousAt).eventually_ne
      hdet_center
  let R : SymmetricMatrix n → (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := fun A =>
    if h : (T A).det ≠ 0 then (T A).toContinuousLinearEquivOfDetNeZero h
    else ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)
  have hR_center : R (signedDiagonal weights) =
      ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) := by
    apply ContinuousLinearEquiv.coe_injective
    rw [show (R (signedDiagonal weights) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
        T (signedDiagonal weights) by simp [R, hdet_center]]
    exact hT_center
  have hR_eventually : ∀ᶠ A in 𝓝 (signedDiagonal weights),
      (R A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = T A := by
    filter_upwards [hdet_eventually] with A hA
    simp [R, hA]
  refine ⟨L, R, hL_center, hR_center, hL_smooth,
    hT_smooth.congr_of_eventuallyEq hR_eventually, ?_⟩
  filter_upwards [hcongruence, hR_eventually] with A hA hRA
  exact ⟨hA, by simpa [T] using hRA⟩

end SignedMatrixCongruence

end

end Submission
