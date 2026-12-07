import Submission.MorseFactorization
import Submission.SignedMatrixCongruence
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open LeanEval.Geometry.MorseInequalities
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace Submission

noncomputable section

namespace MorseCongruence

abbrev CoordinateSpace (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  Fin (Module.finrank ℝ E) → ℝ

noncomputable def coordinateEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x) :
    E ≃L[ℝ] CoordinateSpace E :=
  splitting.isometry.toLinearEquiv.toContinuousLinearEquiv

def matrixUnit (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun p q => if p = i ∧ q = j then 1 else 0

noncomputable def hessianToMatrixContinuousLinearMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  ∑ i, ∑ j,
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
      ![(coordinateEquiv splitting).symm (Pi.single i 1),
        (coordinateEquiv splitting).symm (Pi.single j 1)]).smulRight
      (matrixUnit (Module.finrank ℝ E) i j)

noncomputable def hessianToMatrix
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  hessianToMatrixContinuousLinearMap splitting A

theorem hessianToMatrix_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    hessianToMatrix splitting A i j =
      A ![(coordinateEquiv splitting).symm (Pi.single i 1),
        (coordinateEquiv splitting).symm (Pi.single j 1)] := by
  classical
  simp only [hessianToMatrix, hessianToMatrixContinuousLinearMap,
    sum_apply, ContinuousLinearMap.smulRight_apply]
  simp_rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [matrixUnit]
    · intro q _ hq
      simp [matrixUnit, hq.symm]
    · simp
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro q _
    simp [matrixUnit, hp.symm]
  · simp

noncomputable def hessianToSymmetricMatrix
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) :
    SignedMatrixCongruence.SymmetricMatrix (Module.finrank ℝ E) :=
  SignedMatrixCongruence.symmetricPart (Module.finrank ℝ E)
    (hessianToMatrix splitting A)

noncomputable def hessianToSymmetricMatrixContinuousLinearMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ →L[ℝ]
      SignedMatrixCongruence.SymmetricMatrix (Module.finrank ℝ E) :=
  (SignedMatrixCongruence.symmetricPart (Module.finrank ℝ E)).comp
    (hessianToMatrixContinuousLinearMap splitting)

theorem hessianToSymmetricMatrixContinuousLinearMap_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) :
    hessianToSymmetricMatrixContinuousLinearMap splitting A =
      hessianToSymmetricMatrix splitting A := by
  rfl

noncomputable def normalizedHessianCoordinateMatrix
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) (splitting : MorseHessianSplitting I f x) (v : E) :
    SignedMatrixCongruence.SymmetricMatrix (Module.finrank ℝ E) :=
  hessianToSymmetricMatrix splitting <|
    normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x) v

theorem contDiffOn_normalizedHessianCoordinateMatrix
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    {s : Set E}
    (h : ContDiffOn ℝ ∞
      (normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x)) s) :
    ContDiffOn ℝ ∞ (normalizedHessianCoordinateMatrix f x splitting) s := by
  let g := normalizedHessianAverage
    (f ∘ (extChartAt I x).symm) (extChartAt I x x)
  have hsmooth :=
    (hessianToSymmetricMatrixContinuousLinearMap splitting).contDiff.comp_contDiffOn h
  have heq : normalizedHessianCoordinateMatrix f x splitting =
      fun v => hessianToSymmetricMatrixContinuousLinearMap splitting (g v) := by
    funext v
    exact (hessianToSymmetricMatrixContinuousLinearMap_apply splitting (g v)).symm
  rw [heq]
  change ContDiffOn ℝ ∞
    ((hessianToSymmetricMatrixContinuousLinearMap splitting) ∘ g) s
  exact hsmooth

theorem hessianToSymmetricMatrix_apply_of_symmetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ)
    (hA : ∀ v w, A ![v, w] = A ![w, v])
    (i j : Fin (Module.finrank ℝ E)) :
    (hessianToSymmetricMatrix splitting A).1 i j =
      A ![(coordinateEquiv splitting).symm (Pi.single i 1),
        (coordinateEquiv splitting).symm (Pi.single j 1)] := by
  let B : SignedMatrixCongruence.SymmetricMatrix (Module.finrank ℝ E) :=
    ⟨hessianToMatrix splitting A, by
      change Matrix.IsSymm (hessianToMatrix splitting A)
      rw [Matrix.IsSymm.ext_iff]
      intro p q
      rw [hessianToMatrix_apply, hessianToMatrix_apply]
      exact hA _ _⟩
  have hB := SignedMatrixCongruence.symmetricPart_apply_symmetric B
  change (SignedMatrixCongruence.symmetricPart (Module.finrank ℝ E)
      (hessianToMatrix splitting A)).1 i j = _
  rw [show hessianToMatrix splitting A = B.1 by rfl, hB]
  exact hessianToMatrix_apply splitting A i j

theorem twoInvEndApply (y : ℝ) : (2⁻¹ : Module.End ℝ ℝ) y = y / 2 := by
  have h2 : ∀ v : ℝ, (2 : Module.End ℝ ℝ) v = v + v := by
    intro v; rw [← one_add_one_eq_two, LinearMap.add_apply, one_apply_eq_self]
  have hne : (2 : Module.End ℝ ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun T : Module.End ℝ ℝ => T 1) h
    simp only [h2, LinearMap.zero_apply] at this
    norm_num at this
  have hinv : (2 : Module.End ℝ ℝ) * 2⁻¹ = 1 := mul_inv_cancel₀ hne
  have h := congrArg (fun T : Module.End ℝ ℝ => T y) hinv
  simp only [mul_apply_eq_comp, one_apply_eq_self, h2] at h
  linarith

theorem localHessian_coordinate_eq_signedDiagonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M}
    (splitting : MorseHessianSplitting I f x) (z w : CoordinateSpace E) :
    localHessian I f x ![(coordinateEquiv splitting).symm z,
        (coordinateEquiv splitting).symm w] =
      Matrix.toBilin' (Matrix.diagonal splitting.weights) z w := by
  rw [← localHessianBilin_apply, ← localHessianQuadratic_associated hf]
  simp only [QuadraticMap.associated_apply]
  rw [← map_add]
  rw [← splitting.isometry.map_app ((coordinateEquiv splitting).symm (z + w)),
    ← splitting.isometry.map_app ((coordinateEquiv splitting).symm z),
    ← splitting.isometry.map_app ((coordinateEquiv splitting).symm w)]
  have hcoordinate (y : CoordinateSpace E) :
      splitting.isometry ((coordinateEquiv splitting).symm y) = y := by
    change coordinateEquiv splitting ((coordinateEquiv splitting).symm y) = y
    exact (coordinateEquiv splitting).apply_symm_apply y
  rw [hcoordinate, hcoordinate, hcoordinate]
  simp [QuadraticMap.weightedSumSquares_apply, Matrix.toBilin'_apply,
    Matrix.diagonal_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [twoInvEndApply]
  ring

theorem normalizedHessianCoordinateMatrix_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M)
    (splitting : MorseHessianSplitting I f x) :
    normalizedHessianCoordinateMatrix f x splitting 0 =
      SignedMatrixCongruence.signedDiagonal splitting.weights := by
  ext i j
  rw [normalizedHessianCoordinateMatrix, normalizedHessianAverage_localRepresentation_zero]
  rw [hessianToSymmetricMatrix_apply_of_symmetric splitting (localHessian I f x)
    (localHessian_symmetric hf x)]
  rw [localHessian_coordinate_eq_signedDiagonal hf splitting]
  simp [SignedMatrixCongruence.signedDiagonal]

theorem normalizedHessian_eq_coordinateBilin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M)
    (splitting : MorseHessianSplitting I f x) {v : E}
    (hsegment : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      extChartAt I x x + t • v ∈ (extChartAt I x).target)
    (z w : CoordinateSpace E) :
    normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x) v
        ![(coordinateEquiv splitting).symm z, (coordinateEquiv splitting).symm w] =
      Matrix.toBilin' (normalizedHessianCoordinateMatrix f x splitting v).1 z w := by
  let B : LinearMap.BilinForm ℝ (CoordinateSpace E) :=
    (normalizedHessianAverageBilin (f ∘ (extChartAt I x).symm)
      (extChartAt I x x) v).compl₁₂
        (coordinateEquiv splitting).symm.toLinearMap
        (coordinateEquiv splitting).symm.toLinearMap
  have hmatrix : LinearMap.BilinForm.toMatrix' B =
      (normalizedHessianCoordinateMatrix f x splitting v).1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix'_apply]
    change normalizedHessianAverageBilin (f ∘ (extChartAt I x).symm)
        (extChartAt I x x) v
        ((coordinateEquiv splitting).symm (Pi.single i 1))
        ((coordinateEquiv splitting).symm (Pi.single j 1)) = _
    rw [normalizedHessianAverageBilin_apply]
    exact (hessianToSymmetricMatrix_apply_of_symmetric splitting _
      (normalizedHessianAverage_localRepresentation_symmetric hf x hsegment) i j).symm
  calc
    _ = B z w := by
      rw [← normalizedHessianAverageBilin_apply]
      rfl
    _ = Matrix.toBilin' (LinearMap.BilinForm.toMatrix' B) z w := by
      rw [Matrix.toBilin'_toMatrix']
    _ = _ := by rw [hmatrix]

noncomputable def transportCoordinateEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    (S : CoordinateSpace E ≃L[ℝ] CoordinateSpace E) : E ≃L[ℝ] E :=
  (coordinateEquiv splitting).trans (S.trans (coordinateEquiv splitting).symm)

noncomputable def transportCoordinateMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x) :
    (CoordinateSpace E →L[ℝ] CoordinateSpace E) ≃L[ℝ] (E →L[ℝ] E) :=
  (coordinateEquiv splitting).symm.arrowCongr (coordinateEquiv splitting).symm

theorem transportCoordinateEquiv_coe
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    (S : CoordinateSpace E ≃L[ℝ] CoordinateSpace E) :
    (transportCoordinateEquiv splitting S : E →L[ℝ] E) =
      transportCoordinateMap splitting (S : CoordinateSpace E →L[ℝ] CoordinateSpace E) := by
  apply ContinuousLinearMap.ext
  intro u
  rfl

theorem coordinateEquiv_transportCoordinateEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (splitting : MorseHessianSplitting I f x)
    (S : CoordinateSpace E ≃L[ℝ] CoordinateSpace E) (u : E) :
    coordinateEquiv splitting (transportCoordinateEquiv splitting S u) =
      S (coordinateEquiv splitting u) := by
  simp [transportCoordinateEquiv]

theorem normalizedHessian_congruence_of_matrix
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M)
    (splitting : MorseHessianSplitting I f x) {v : E}
    (hsegment : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      extChartAt I x x + t • v ∈ (extChartAt I x).target)
    (L : SignedMatrixCongruence.LowerTriangularMatrix (Module.finrank ℝ E))
    (S : CoordinateSpace E ≃L[ℝ] CoordinateSpace E)
    (hS : (S : CoordinateSpace E →L[ℝ] CoordinateSpace E) =
      SignedMatrixCongruence.matrixToContinuousLinearMap (Module.finrank ℝ E) L.1)
    (hcongruence : SignedMatrixCongruence.congruenceEquation (Module.finrank ℝ E)
      (normalizedHessianCoordinateMatrix f x splitting v, L) =
        SignedMatrixCongruence.signedDiagonal splitting.weights)
    (u w : E) :
    normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x) v
        ![transportCoordinateEquiv splitting S u, transportCoordinateEquiv splitting S w] =
      localHessian I f x ![u, w] := by
  let A := normalizedHessianCoordinateMatrix f x splitting v
  calc
    _ = Matrix.toBilin' A.1
        (coordinateEquiv splitting (transportCoordinateEquiv splitting S u))
        (coordinateEquiv splitting (transportCoordinateEquiv splitting S w)) := by
      simpa [A] using normalizedHessian_eq_coordinateBilin hf x splitting hsegment
        (coordinateEquiv splitting (transportCoordinateEquiv splitting S u))
        (coordinateEquiv splitting (transportCoordinateEquiv splitting S w))
    _ = Matrix.toBilin' A.1
        (Matrix.mulVec L.1 (coordinateEquiv splitting u))
        (Matrix.mulVec L.1 (coordinateEquiv splitting w)) := by
      rw [coordinateEquiv_transportCoordinateEquiv,
        coordinateEquiv_transportCoordinateEquiv]
      rw [show S (coordinateEquiv splitting u) =
          Matrix.mulVec L.1 (coordinateEquiv splitting u) by
            change (S : CoordinateSpace E →L[ℝ] CoordinateSpace E)
              (coordinateEquiv splitting u) = _
            rw [hS]
            exact SignedMatrixCongruence.matrixToContinuousLinearMap_apply L.1 _]
      rw [show S (coordinateEquiv splitting w) =
          Matrix.mulVec L.1 (coordinateEquiv splitting w) by
            change (S : CoordinateSpace E →L[ℝ] CoordinateSpace E)
              (coordinateEquiv splitting w) = _
            rw [hS]
            exact SignedMatrixCongruence.matrixToContinuousLinearMap_apply L.1 _]
    _ = Matrix.toBilin' (SignedMatrixCongruence.congruenceMatrix A L).1
        (coordinateEquiv splitting u) (coordinateEquiv splitting w) :=
      (SignedMatrixCongruence.toBilin_congruenceMatrix A L _ _).symm
    _ = Matrix.toBilin' (SignedMatrixCongruence.signedDiagonal splitting.weights).1
        (coordinateEquiv splitting u) (coordinateEquiv splitting w) := by
      rw [← SignedMatrixCongruence.congruenceEquation_apply, hcongruence]
    _ = _ := by
      simpa [SignedMatrixCongruence.signedDiagonal] using
        (localHessian_coordinate_eq_signedDiagonal hf splitting
          (coordinateEquiv splitting u) (coordinateEquiv splitting w)).symm

theorem exists_chartBall_smooth_signedCongruence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M)
    (splitting : MorseHessianSplitting I f x) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.ball (extChartAt I x x) radius ⊆ (extChartAt I x).target ∧
      ∃ R : E → E ≃L[ℝ] E,
        R 0 = ContinuousLinearEquiv.refl ℝ E ∧
        ContDiffOn ℝ ∞ (fun v => (R v : E →L[ℝ] E)) (Metric.ball 0 radius) ∧
        ∀ v ∈ Metric.ball 0 radius, ∀ u w,
          normalizedHessianAverage (f ∘ (extChartAt I x).symm)
              (extChartAt I x x) v ![R v u, R v w] =
            localHessian I f x ![u, w] := by
  let A := normalizedHessianCoordinateMatrix f x splitting
  obtain ⟨chartRadius, hchartRadius, hchartBall, hHessianSmooth⟩ :=
    exists_chartBall_contDiffOn_infty_normalizedHessianAverage hf x
  have hASmooth : ContDiffOn ℝ ∞ A (Metric.ball 0 chartRadius) := by
    exact contDiffOn_normalizedHessianCoordinateMatrix splitting hHessianSmooth
  have hAZero : A 0 = SignedMatrixCongruence.signedDiagonal splitting.weights := by
    exact normalizedHessianCoordinateMatrix_zero hf x splitting
  obtain ⟨L, S, _hLCenter, hSCenter, _hLSmooth, hSSmooth, hcongruence⟩ :=
    SignedMatrixCongruence.exists_local_signed_equivalence
      splitting.weights splitting.weights_sign
  let R : E → E ≃L[ℝ] E := fun v => transportCoordinateEquiv splitting (S (A v))
  have hRZero : R 0 = ContinuousLinearEquiv.refl ℝ E := by
    apply ContinuousLinearEquiv.coe_injective
    apply ContinuousLinearMap.ext
    intro u
    rw [show R 0 = transportCoordinateEquiv splitting
        (ContinuousLinearEquiv.refl ℝ (CoordinateSpace E)) by simp [R, hAZero, hSCenter]]
    simp [transportCoordinateEquiv]
  have hchartNhds : Metric.ball 0 chartRadius ∈ 𝓝 (0 : E) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hchartRadius)
  have hAAt : ContDiffAt ℝ ∞ A 0 := hASmooth.contDiffAt hchartNhds
  obtain ⟨matrixSmoothSet, hmatrixSmoothSet, hSOn⟩ :=
    hSSmooth.contDiffOn (m := ∞) (by simp) (by simp)
  have hATendsto : Filter.Tendsto A (𝓝 0)
      (𝓝 (SignedMatrixCongruence.signedDiagonal splitting.weights)) := by
    rw [← hAZero]
    exact hAAt.continuousAt
  have hcongruenceAt : ∀ᶠ v in 𝓝 (0 : E),
      SignedMatrixCongruence.congruenceEquation (Module.finrank ℝ E) (A v, L (A v)) =
          SignedMatrixCongruence.signedDiagonal splitting.weights ∧
        (S (A v) : CoordinateSpace E →L[ℝ] CoordinateSpace E) =
          SignedMatrixCongruence.matrixToContinuousLinearMap
            (Module.finrank ℝ E) (L (A v)).1 :=
    hATendsto.eventually hcongruence
  have hmatrixSmoothAt : ∀ᶠ v in 𝓝 (0 : E), A v ∈ matrixSmoothSet :=
    hATendsto.eventually hmatrixSmoothSet
  have hall : ∀ᶠ v in 𝓝 (0 : E),
      A v ∈ matrixSmoothSet ∧ v ∈ Metric.ball 0 chartRadius ∧
        (SignedMatrixCongruence.congruenceEquation (Module.finrank ℝ E)
              (A v, L (A v)) =
            SignedMatrixCongruence.signedDiagonal splitting.weights ∧
          (S (A v) : CoordinateSpace E →L[ℝ] CoordinateSpace E) =
            SignedMatrixCongruence.matrixToContinuousLinearMap
              (Module.finrank ℝ E) (L (A v)).1) := by
    filter_upwards [hmatrixSmoothAt, hchartNhds, hcongruenceAt] with v hvSmooth hvChart hvEq
    exact ⟨hvSmooth, hvChart, hvEq⟩
  obtain ⟨radius, hradius, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨radius, hradius, ?_, R, hRZero, ?_, ?_⟩
  · intro y hy
    have hv : dist (y - extChartAt I x x) 0 < radius := by
      simpa [dist_eq_norm] using hy
    have hvAll := hball hv
    apply hchartBall
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [Metric.mem_ball, dist_eq_norm] using hvAll.2.1
  · have hAOn : ContDiffOn ℝ ∞ A (Metric.ball 0 radius) :=
      hASmooth.mono fun v hv =>
        (hball (show dist v 0 < radius from hv)).2.1
    have hSAOn : ContDiffOn ℝ ∞
        (fun v => (S (A v) : CoordinateSpace E →L[ℝ] CoordinateSpace E))
        (Metric.ball 0 radius) := by
      have hcomp := hSOn.comp hAOn fun v hv =>
        (hball (show dist v 0 < radius from hv)).1
      change ContDiffOn ℝ ∞
        ((fun B => (S B : CoordinateSpace E →L[ℝ] CoordinateSpace E)) ∘ A)
        (Metric.ball 0 radius)
      exact hcomp
    have htransport :=
      (transportCoordinateMap splitting).contDiff.comp_contDiffOn hSAOn
    have heq : (fun v => (R v : E →L[ℝ] E)) =
        transportCoordinateMap splitting ∘
          (fun v => (S (A v) : CoordinateSpace E →L[ℝ] CoordinateSpace E)) := by
      funext v
      exact transportCoordinateEquiv_coe splitting (S (A v))
    rw [heq]
    exact htransport
  · intro v hv u w
    have hvAll := hball (show dist v 0 < radius from hv)
    have hvNorm : ‖v‖ < chartRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hvAll.2.1
    have hsegment : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        extChartAt I x x + t • v ∈ (extChartAt I x).target := by
      intro t ht
      exact segment_mem_chartTarget_of_mem_ball hchartBall hvNorm ht
    exact normalizedHessian_congruence_of_matrix hf x splitting hsegment
      (L (A v)) (S (A v)) hvAll.2.2.2 hvAll.2.2.1 u w

end MorseCongruence

end

end Submission
