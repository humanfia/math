-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/SymmetryPreservation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Remainder/Symmetry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.LowOrderOperators
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Forcing.SmoothIdentification
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.Basic
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Basic.ExponentCongruence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/SymmetryPreservation.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)

omit [BoundarylessManifold I M] in
private lemma l2_ext_coeff {U V : TensorL2 0 2 g}
    (h : ∀ k, tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g) U k =
      tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g) V k) :
    U = V := by
  apply (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (hCompact (I := I) (M := M) g)).repr.injective
  ext k
  exact h k

omit [BoundarylessManifold I M] in
private lemma eigenbasis_toL2
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
        (hCompact (I := I) (M := M) g) i =
      SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i) := by
  rw [tensorResolventHilbertEigenbasisSigma_apply (I := I) (M := M)
      (hCompact (I := I) (M := M) g) i,
    SmoothCcTensor.toL2_apply (eigenSmooth (I := I) (M := M) g i)]
  exact (eigenvectorSmooth_toL2 (I := I) (M := M) g 0 2 i).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma toL2_ccTensor02Symm (X : SmoothCcTensor g 0 2) :
    SmoothCcTensor.toL2 (ccTensor02Symm (I := I) (M := M) g X) =
      (1 / 2 : ℝ) • (SmoothCcTensor.toL2 X +
        SmoothCcTensor.toL2
          (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) X)) := by
  simp only [ccTensor02Symm, ccTensor02Symm]
  rw [map_smul, map_add]

omit [NeZero (Module.finrank ℝ E)] in
private lemma inner_toL2_swap (A B : SmoothCcTensor g 0 2) :
    ⟪SmoothCcTensor.toL2
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) A),
      SmoothCcTensor.toL2 B⟫_ℝ =
    ⟪SmoothCcTensor.toL2 A,
      SmoothCcTensor.toL2
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) B)⟫_ℝ := by
  rw [SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_toL2]
  exact inner_domDomCongrSection_swap (I := I) (M := M) g A B

private lemma coeff_toL2_swap (X : SmoothCcTensor g 0 2)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2) :
    tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (SmoothCcTensor.toL2
          (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) X)) i =
      ⟪SmoothCcTensor.toL2 (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
          (eigenSmooth (I := I) (M := M) g i)),
        SmoothCcTensor.toL2 X⟫_ℝ := by
  rw [tensorL2Coeff_eq_inner, eigenbasis_toL2 (I := I) (M := M) g i]
  exact (inner_toL2_swap (I := I) (M := M) g
    (eigenSmooth (I := I) (M := M) g i) X).symm

def eigenBlock (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2) :=
  Finset.map ⟨Sigma.mk i.1, sigma_mk_injective⟩ Finset.univ

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem mem_eigenBlock
    {i j : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2} :
    j ∈ eigenBlock (I := I) (M := M) g i ↔ j.1 = i.1 := by
  classical
  simp only [eigenBlock, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · intro hj
    obtain ⟨μ, c⟩ := j
    have hμ : μ = i.1 := hj
    subst hμ
    exact ⟨c, rfl⟩

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lambda_of_mem_eigenBlock
    {i j : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2}
    (hj : j ∈ eigenBlock (I := I) (M := M) g i) :
    TensorEigenIdx.lambda (I := I) (M := M) j =
      TensorEigenIdx.lambda (I := I) (M := M) i :=
  congrArg (fun μ : TensorNonzeroResolventEigenvalue (I := I) (M := M) g 0 2 =>
    tensorLaplacianEigenvalueOf μ.val) ((mem_eigenBlock (I := I) (M := M) g).mp hj)

def symmMat (i j : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
    (I := I) (M := M) g 0 2) : ℝ :=
  tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
    (SmoothCcTensor.toL2 (ccTensor02Symm (I := I) (M := M) g
      (eigenSmooth (I := I) (M := M) g i))) j

theorem symmMat_eq_zero
    {i j : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2}
    (hij : j.1 ≠ i.1) : symmMat (I := I) (M := M) g i j = 0 := by
  have hne : j ≠ i := fun h => hij (by rw [h])
  have hdiag : tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
      (SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i)) j = 0 := by
    rw [SmoothCcTensor.toL2_apply,
      tensorL2Coeff_ofCompact_eigenSmooth (I := I) (M := M) g j i, ite_eq_right hne]
  have hswap := tensorL2Coeff_toL2_swap_eigenSmooth_eq_zero_of_fst_ne
    (I := I) (M := M) g i j (fun h => hij h.symm)
  rw [symmMat, toL2_ccTensor02Symm (I := I) (M := M) g, tensorL2Coeff_smul,
    tensorL2Coeff_add, hdiag, hswap]
  ring

omit [BoundarylessManifold I M] in
open scoped Classical in
private lemma coeff_block_sum
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2)
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (k : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2) :
    tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (∑ j ∈ eigenBlock (I := I) (M := M) g i, c j •
          tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
            (hCompact (I := I) (M := M) g) j) k =
      (if k ∈ eigenBlock (I := I) (M := M) g i then c k else 0) := by
  classical
  rw [tensorL2Coeff_eq_inner, inner_sum]
  have h_term : ∀ j ∈ eigenBlock (I := I) (M := M) g i,
      ⟪tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
          (hCompact (I := I) (M := M) g) k,
        c j • tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
          (hCompact (I := I) (M := M) g) j⟫_ℝ =
      (if k = j then c j else 0) := by
    intro j _
    rw [inner_smul_right]
    have horth := (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
      (hCompact (I := I) (M := M) g)).orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [horth k j]
    by_cases h : k = j <;> simp [h]
  rw [Finset.sum_congr rfl h_term]
  by_cases hkS : k ∈ eigenBlock (I := I) (M := M) g i
  · rw [Finset.sum_eq_single k]
    · simp [hkS]
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm)]
    · intro h
      exact absurd hkS h
  · rw [ite_eq_right hkS, Finset.sum_eq_zero]
    intro j hj
    rw [ite_eq_right (fun h => hkS (by rw [h]; exact hj))]

theorem toL2_ccTensor02Symm_eigen_eq_sum
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    SmoothCcTensor.toL2 (ccTensor02Symm (I := I) (M := M) g
        (eigenSmooth (I := I) (M := M) g i)) =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j •
          tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
            (hCompact (I := I) (M := M) g) j := by
  classical
  refine l2_ext_coeff (I := I) (M := M) g (fun k => ?_)
  rw [coeff_block_sum (I := I) (M := M) g i
    (fun j => symmMat (I := I) (M := M) g i j) k]
  by_cases hk : k ∈ eigenBlock (I := I) (M := M) g i
  · rw [ite_eq_left hk]
    rfl
  · rw [ite_eq_right hk]
    exact symmMat_eq_zero (I := I) (M := M) g
      (fun h => hk ((mem_eigenBlock (I := I) (M := M) g).mpr h))

theorem ccTensor02Symm_toL2_coeff (X : SmoothCcTensor g 0 2)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2) :
    tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (SmoothCcTensor.toL2 (ccTensor02Symm (I := I) (M := M) g X)) i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j *
          tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
            (SmoothCcTensor.toL2 X) j := by
  classical
  have hL : tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
      (SmoothCcTensor.toL2 (ccTensor02Symm (I := I) (M := M) g X)) i =
      (1 / 2 : ℝ) *
        (⟪SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i),
            SmoothCcTensor.toL2 X⟫_ℝ +
          ⟪SmoothCcTensor.toL2 (domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1) (eigenSmooth (I := I) (M := M) g i)),
            SmoothCcTensor.toL2 X⟫_ℝ) := by
    rw [toL2_ccTensor02Symm (I := I) (M := M) g X, tensorL2Coeff_smul, tensorL2Coeff_add,
      coeff_toL2_swap (I := I) (M := M) g X i, tensorL2Coeff_eq_inner,
      eigenbasis_toL2 (I := I) (M := M) g i]
  have hR : ⟪SmoothCcTensor.toL2 (ccTensor02Symm (I := I) (M := M) g
          (eigenSmooth (I := I) (M := M) g i)),
        SmoothCcTensor.toL2 X⟫_ℝ =
      (1 / 2 : ℝ) *
        (⟪SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i),
            SmoothCcTensor.toL2 X⟫_ℝ +
          ⟪SmoothCcTensor.toL2 (domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1) (eigenSmooth (I := I) (M := M) g i)),
            SmoothCcTensor.toL2 X⟫_ℝ) := by
    rw [toL2_ccTensor02Symm (I := I) (M := M) g (eigenSmooth (I := I) (M := M) g i),
      real_inner_smul_left, inner_add_left]
  rw [hL, ← hR, toL2_ccTensor02Symm_eigen_eq_sum (I := I) (M := M) g i, sum_inner]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [real_inner_smul_left, ← tensorL2Coeff_eq_inner]

theorem symmHs_coeff {σ : ℝ} (hσ : 0 ≤ σ)
    (u : TensorHs (I := I) (M := M) g 0 2 σ)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    (symmHs (I := I) (M := M) g hσ u).coeff i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j * u.coeff j := by
  classical
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 σ) :=
    ccToHsLin_dense (I := I) (M := M) g 2 hσ
  refine hdense.induction_on u (isClosed_eq ?_ ?_) ?_
  · exact (tensorHsCoeffL (I := I) (M := M) (a := σ) i).continuous.comp
      (symmHs (I := I) (M := M) g hσ).continuous
  · refine continuous_finsetSum _ (fun j _ => ?_)
    exact (tensorHsCoeffL (I := I) (M := M) (a := σ) j).continuous.const_mul _
  · intro X
    rw [symmHs_apply_ccToHsLin (I := I) (M := M) g hσ X]
    simp only [ccToHsLin_apply, ccTensorToHs_coeff]
    exact ccTensor02Symm_toL2_coeff (I := I) (M := M) g X i

theorem isClosed_symmFixed {σ : ℝ} (hσ : 0 ≤ σ) :
    IsClosed {u : TensorHs (I := I) (M := M) g 0 2 σ |
      symmHs (I := I) (M := M) g hσ u = u} :=
  isClosed_eq (symmHs (I := I) (M := M) g hσ).continuous continuous_id

theorem symmHs_smoothCc_eq_self {σ : ℝ} (hσ : 0 ≤ σ) (X : SmoothCcTensor g 0 2)
    (hX : ccTensor02Symm (I := I) (M := M) g X = X) :
    symmHs (I := I) (M := M) g hσ
        (smoothCcToTensorHs (I := I) (M := M) g σ X) =
      smoothCcToTensorHs (I := I) (M := M) g σ X := by
  have hEq : smoothCcToTensorHs (I := I) (M := M) g σ X =
      ccToHsLin (I := I) (M := M) g 2 σ X := by
    apply TensorHs.ext
    funext i
    rfl
  rw [hEq, symmHs_apply_ccToHsLin (I := I) (M := M) g hσ X, hX]

def symmTimeL2 {σ : ℝ} (hσ : 0 ≤ σ) (T : ℝ) :
    timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T →L[ℝ]
      timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T :=
  (symmHs (I := I) (M := M) g hσ).compLpL 2 (timeMeasure T)

theorem symmTimeL2_coeFn {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T) :
    symmTimeL2 (I := I) (M := M) g hσ T F =ᵐ[timeMeasure T]
      fun t => symmHs (I := I) (M := M) g hσ (F t) :=
  (symmHs (I := I) (M := M) g hσ).coeFn_compLpL (p := 2) (μ := timeMeasure T) F

theorem symmTimeL2_eq_self_iff {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T) :
    symmTimeL2 (I := I) (M := M) g hσ T F = F ↔
      ∀ᵐ t ∂timeMeasure T, symmHs (I := I) (M := M) g hσ (F t) = F t := by
  constructor
  · intro h
    filter_upwards [symmTimeL2_coeFn (I := I) (M := M) g hσ F] with t ht
    rw [← ht, h]
  · intro h
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [symmTimeL2_coeFn (I := I) (M := M) g hσ F, h] with t ht hh
    rw [ht, hh]

omit [BoundarylessManifold I M] in
private lemma coeFn_smul_sum {ι : Type*} {T : ℝ} (s : Finset ι) (c : ι → ℝ)
    (f : ι → timeL2 ℝ T) :
    ⇑(∑ k ∈ s, c k • f k) =ᵐ[timeMeasure T]
      fun t => ∑ k ∈ s, c k * (f k) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (timeMeasure T)] with t ht
      simpa using ht
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (c a • f a) (∑ k ∈ s, c k • f k),
        MeasureTheory.Lp.coeFn_smul (c a) (f a), ih] with t ht1 ht2 ht3
      rw [ht1, Pi.add_apply, ht2, Pi.smul_apply, ht3, Finset.sum_insert ha,
        smul_eq_mul]

theorem timeModeCoeff_symmTimeL2 {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    timeModeCoeff (I := I) (M := M)
        (symmTimeL2 (I := I) (M := M) g hσ T F) i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j •
          timeModeCoeff (I := I) (M := M) F j := by
  refine MeasureTheory.Lp.ext ?_
  have h4 : ∀ᵐ t ∂timeMeasure T,
      ∀ j ∈ eigenBlock (I := I) (M := M) g i,
        (timeModeCoeff (I := I) (M := M) F j) t = (F t).coeff j :=
    (Filter.eventually_all_finset _).2
      (fun j _ => timeModeCoeff_coeFn (I := I) (M := M) F j)
  filter_upwards [timeModeCoeff_coeFn (I := I) (M := M)
      (symmTimeL2 (I := I) (M := M) g hσ T F) i,
    symmTimeL2_coeFn (I := I) (M := M) g hσ F,
    coeFn_smul_sum (T := T) (eigenBlock (I := I) (M := M) g i)
      (fun j => symmMat (I := I) (M := M) g i j)
      (fun j => timeModeCoeff (I := I) (M := M) F j), h4] with t ht1 ht2 ht3 ht4
  rw [ht1, ht2, ht3, symmHs_coeff (I := I) (M := M) g hσ (F t) i]
  exact Finset.sum_congr rfl (fun j hj => by rw [ht4 j hj])

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma homModeCoeff_coeFn {a T : ℝ}
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (j : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    ⇑(homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j) =ᵐ[timeMeasure T]
      fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) j) * t) *
        u₀.coeff j :=
  coeFn_ofContinuousOn _

private lemma perModeConvolution_congr {lam lam' T : ℝ} (h : lam = lam')
    (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam') (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    perModeConvolutionL2 lam hlam hT f = perModeConvolutionL2 lam' hlam' hT f := by
  subst h
  rfl

theorem symmHs_homModeCoeff {a T : ℝ} (h2 : (0 : ℝ) ≤ a + 2)
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    homModeCoeff (I := I) (M := M) (a := a) (T := T)
        (symmHs (I := I) (M := M) g h2 u₀) i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j •
          homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j := by
  refine MeasureTheory.Lp.ext ?_
  have h4 : ∀ᵐ t ∂timeMeasure T,
      ∀ j ∈ eigenBlock (I := I) (M := M) g i,
        (homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j) t =
          Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) j) * t) *
            u₀.coeff j :=
    (Filter.eventually_all_finset _).2
      (fun j _ => homModeCoeff_coeFn (I := I) (M := M) (a := a) (T := T) g u₀ j)
  filter_upwards [homModeCoeff_coeFn (I := I) (M := M) (a := a) (T := T) g
      (symmHs (I := I) (M := M) g h2 u₀) i,
    coeFn_smul_sum (T := T) (eigenBlock (I := I) (M := M) g i)
      (fun j => symmMat (I := I) (M := M) g i j)
      (fun j => homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j),
    h4] with t ht1 ht2 ht3
  rw [ht1, ht2, symmHs_coeff (I := I) (M := M) g h2 u₀ i, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [ht3 j hj, lambda_of_mem_eigenBlock (I := I) (M := M) g hj]
  ring

theorem symmHs_solutionModeCoeff {a T : ℝ} (ha : (0 : ℝ) ≤ a) (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    solutionModeCoeff (I := I) (M := M) (a := a) hT
        (symmTimeL2 (I := I) (M := M) g ha T f) i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j •
          solutionModeCoeff (I := I) (M := M) (a := a) hT f j := by
  rw [solutionModeCoeff, timeModeCoeff_symmTimeL2 (I := I) (M := M) g ha f i, map_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [map_smul, solutionModeCoeff]
  refine congrArg (fun z => symmMat (I := I) (M := M) g i j • z) ?_
  exact (perModeConvolution_congr
    (lambda_of_mem_eigenBlock (I := I) (M := M) g hj)
    (tensor_lambda_nonneg (I := I) (M := M) j)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f j)).symm

theorem symmHs_homField_comm {a T : ℝ} (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2)) :
    symmTimeL2 (I := I) (M := M) g h2 T
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) =
      maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T
        (symmHs (I := I) (M := M) g h2 u₀) := by
  refine timeModeCoeff_injective (I := I) (M := M)
    (hCompact (I := I) (M := M) g) (fun i => ?_)
  rw [timeModeCoeff_symmTimeL2 (I := I) (M := M) g h2 _ i,
    maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a) (T := T)
      hT (symmHs (I := I) (M := M) g h2 u₀) i,
    symmHs_homModeCoeff (I := I) (M := M) (a := a) (T := T) g h2 u₀ i]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a) (T := T)
    hT u₀ j]

theorem symmHs_solutionField_comm {a T : ℝ} (ha : (0 : ℝ) ≤ a)
    (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    symmTimeL2 (I := I) (M := M) g h2 T
        (maximalRegularitySolutionField (I := I) (M := M) a hT f) =
      maximalRegularitySolutionField (I := I) (M := M) a hT
        (symmTimeL2 (I := I) (M := M) g ha T f) := by
  refine timeModeCoeff_injective (I := I) (M := M)
    (hCompact (I := I) (M := M) g) (fun i => ?_)
  rw [timeModeCoeff_symmTimeL2 (I := I) (M := M) g h2 _ i,
    maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a)
      hT (hCompact (I := I) (M := M) g)
      (symmTimeL2 (I := I) (M := M) g ha T f) i,
    symmHs_solutionModeCoeff (I := I) (M := M) g ha hT f i]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a)
    hT (hCompact (I := I) (M := M) g) f j]

theorem symmHs_duhamel_comm {a T : ℝ} (ha : (0 : ℝ) ≤ a)
    (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    symmTimeL2 (I := I) (M := M) g h2 T
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (symmHs (I := I) (M := M) g h2 u₀)
        (symmTimeL2 (I := I) (M := M) g ha T f) := by
  rw [maximalRegularityDuhamelSolutionField, maximalRegularityDuhamelSolutionField, map_add,
    symmHs_homField_comm (I := I) (M := M) g h2 hT.le u₀,
    symmHs_solutionField_comm (I := I) (M := M) g ha h2 hT.le f]

theorem duhamel_symm_ae {a T : ℝ} (ha : (0 : ℝ) ≤ a) (h2 : (0 : ℝ) ≤ a + 2)
    (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T)
    (hu₀ : symmHs (I := I) (M := M) g h2 u₀ = u₀)
    (hf : ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g ha (f t) = f t) :
    ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g h2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f t) =
        maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f t := by
  have hfL : symmTimeL2 (I := I) (M := M) g ha T f = f :=
    (symmTimeL2_eq_self_iff (I := I) (M := M) g ha f).2 hf
  refine (symmTimeL2_eq_self_iff (I := I) (M := M) g h2 _).1 ?_
  rw [symmHs_duhamel_comm (I := I) (M := M) g ha h2 hT u₀ f, hu₀, hfL]

theorem duhamel_solution_symmetric_ae {a T : ℝ} (ha : (0 : ℝ) ≤ a) (h2 : (0 : ℝ) ≤ a + 2)
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T)
    (hf : ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g ha (f t) = f t) :
    ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g h2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
            (0 : TensorHs (I := I) (M := M) g 0 2 (a + 2)) f t) =
        maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
          (0 : TensorHs (I := I) (M := M) g 0 2 (a + 2)) f t :=
  duhamel_symm_ae (I := I) (M := M) g ha h2 hT 0 f (map_zero _) hf

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/SymmetryPreservation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Remainder/Symmetry.lean ======
section


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor_ext_bilin (g : SmoothRiemannianMetric I M)
    {S S' : SmoothCcTensor g 0 2}
    (h : ∀ (x : M) (u w : TangentSpace I x),
      ccTensorBilin (I := I) g S x u w = ccTensorBilin (I := I) g S' x u w) :
    S = S' := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  have key : ∀ W : SmoothCcTensor g 0 2,
      unitModel (I := I) (M := M) g 2 W x v =
        ccTensorBilin (I := I) g W x (v 0) (v 1) := by
    intro W
    rw [← unitModel_eq_ccTensorBilin_local (I := I) (M := M) g W x (v 0) (v 1)]
    congr 1
    funext k
    fin_cases k <;> rfl
  rw [key S, key S']
  exact h x (v 0) (v 1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem bilin_ddc_swap (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (b : M) (u w : TangentSpace I b) :
    ccTensorBilin (I := I) g
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) T) b u w =
      ccTensorBilin (I := I) g T b w u := by
  rw [← unitModel_eq_ccTensorBilin_local (I := I) (M := M) g
      (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) T) b u w,
    ← unitModel_eq_ccTensorBilin_local (I := I) (M := M) g T b w u,
    domDomCongrSection_unitModel (I := I) g (Equiv.swap (0 : Fin 2) 1) T b,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ddc_swap_swap (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) T) = T := by
  refine ccTensor_ext_bilin (I := I) (M := M) g (fun x u w => ?_)
  rw [bilin_ddc_swap (I := I) (M := M) g, bilin_ddc_swap (I := I) (M := M) g]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ddc_swap_sub (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 0 2) :
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) (A - B) =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) A -
        domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) B := by
  refine ccTensor_ext_bilin (I := I) (M := M) g (fun x u w => ?_)
  simp only [bilin_ddc_swap (I := I) (M := M) g,
    ccTensorBilin_sub (I := I) (M := M) g]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_of_swap (g₀ : SmoothRiemannianMetric I M) {X : SmoothCcTensor g₀ 0 2}
    (h : domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) X = X) :
    ccTensor02Symm (I := I) (M := M) g₀ X = X := by
  simp only [ccTensor02Symm, ccTensor02Symm, h, ← two_smul ℝ X, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem swap_ccTensor02Symm (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
        (ccTensor02Symm (I := I) (M := M) g₀ T) =
      ccTensor02Symm (I := I) (M := M) g₀ T := by
  refine ccTensor_ext_bilin (I := I) (M := M) g₀ (fun x u w => ?_)
  rw [bilin_ddc_swap (I := I) (M := M) g₀]
  simp only [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀]
  exact ccTensorBilinSymm_symm (I := I) g₀ T x w u

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_idem (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) =
      ccTensor02Symm (I := I) (M := M) g₀ T :=
  ccTensor02Symm_of_swap (I := I) (M := M) g₀ (swap_ccTensor02Symm (I := I) (M := M) g₀ T)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem swap_of_ccTensor02Symm (g₀ : SmoothRiemannianMetric I M) {X : SmoothCcTensor g₀ 0 2}
    (h : ccTensor02Symm (I := I) (M := M) g₀ X = X) :
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) X = X := by
  conv_lhs => rw [← h]
  rw [swap_ccTensor02Symm (I := I) (M := M) g₀, h]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem bilin_symm_of_ccTensor02Symm (g₀ : SmoothRiemannianMetric I M)
    {X : SmoothCcTensor g₀ 0 2} (h : ccTensor02Symm (I := I) (M := M) g₀ X = X)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilin (I := I) g₀ X x v w = ccTensorBilin (I := I) g₀ X x w v := by
  conv_lhs => rw [← h]
  conv_rhs => rw [← h]
  rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ X x v w,
    smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ X x w v,
    ccTensorBilinSymm_symm (I := I) g₀ X x v w]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem swap_deTurckRHSTerm (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ) :
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
        (deTurckRHSTermG0 (I := I) g₀ g_bg T hδ_lt hδ) =
      deTurckRHSTermG0 (I := I) g₀ g_bg T hδ_lt hδ := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
  rw [domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
    (deTurckRHSTermG0 (I := I) g₀ g_bg T hδ_lt hδ) x]
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  have h1 := unitModel_of_deTurckRHSSection_realize (I := I) (M := M) g₀ g_bg T
    hδ_lt hδ (deTurckRHSTermG0 (I := I) g₀ g_bg T hδ_lt hδ) rfl x
    (fun i => v ((Equiv.swap (0 : Fin 2) 1) i))
  have h2 := unitModel_of_deTurckRHSSection_realize (I := I) (M := M) g₀ g_bg T
    hδ_lt hδ (deTurckRHSTermG0 (I := I) g₀ g_bg T hδ_lt hδ) rfl x v
  rw [h1, h2]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact deTurckRicciRHS_symm (I := I) g_bg
    (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x (v 1) (v 0)

omit [SigmaCompactSpace M] in
private theorem smoothRem_eq_term_sub (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ) :
    deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ =
      deTurckRHSTermG0 (I := I) g₀ g_bg T hδ_lt hδ -
        rawTensorConnLapSmooth (I := I) g₀ 0 2 T :=
  rfl

omit [SigmaCompactSpace M] in
theorem swap_smoothRem (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hT : domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T = T) :
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) =
      deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ := by
  rw [smoothRem_eq_term_sub (I := I) (M := M) g₀ g_bg T hδ_lt hδ,
    ddc_swap_sub (I := I) (M := M) g₀,
    swap_deTurckRHSTerm (I := I) (M := M) g₀ g_bg T hδ_lt hδ,
    ← rawTensorConnLapSmooth_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 2) 1) T,
    hT]

omit [SigmaCompactSpace M] in
theorem ccTensor02Symm_smoothRem (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hT : ccTensor02Symm (I := I) (M := M) g₀ T = T) :
    ccTensor02Symm (I := I) (M := M) g₀
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) =
      deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ :=
  ccTensor02Symm_of_swap (I := I) (M := M) g₀
    (swap_smoothRem (I := I) (M := M) g₀ g_bg T hδ_lt hδ
      (swap_of_ccTensor02Symm (I := I) (M := M) g₀ hT))

omit [SigmaCompactSpace M] in
theorem ccTensor02Symm_deTurckSmoothRemainder_of_ccTensor02Symm (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T)) δ) :
    ccTensor02Symm (I := I) (M := M) g₀
        (deTurckSmoothRemainder (I := I) g₀ g_bg
          (ccTensor02Symm (I := I) (M := M) g₀ T) hδ_lt hδ) =
      deTurckSmoothRemainder (I := I) g₀ g_bg
        (ccTensor02Symm (I := I) (M := M) g₀ T) hδ_lt hδ :=
  ccTensor02Symm_smoothRem (I := I) (M := M) g₀ g_bg _ hδ_lt hδ
    (ccTensor02Symm_idem (I := I) (M := M) g₀ T)

omit [SigmaCompactSpace M] in
theorem bilin_smoothRem_symm (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hT : ccTensor02Symm (I := I) (M := M) g₀ T = T)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilin (I := I) g₀
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) x v w =
      ccTensorBilin (I := I) g₀
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) x w v :=
  bilin_symm_of_ccTensor02Symm (I := I) (M := M) g₀
    (ccTensor02Symm_smoothRem (I := I) (M := M) g₀ g_bg T hδ_lt hδ hT) x v w

theorem smoothN_eq_embed (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ) :
    deTurckSmoothN (I := I) (M := M) g₀ g_bg a T hδ_lt hδ =
      smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) := by
  ext i
  rfl

theorem symmHs_smoothN (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (hσ : (0 : ℝ) ≤ (a : ℝ)) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hT : ccTensor02Symm (I := I) (M := M) g₀ T = T) :
    symmHs (I := I) (M := M) g₀ hσ
        (deTurckSmoothN (I := I) (M := M) g₀ g_bg a T hδ_lt hδ) =
      deTurckSmoothN (I := I) (M := M) g₀ g_bg a T hδ_lt hδ := by
  rw [smoothN_eq_embed (I := I) (M := M) g₀ g_bg a T hδ_lt hδ]
  exact symmHs_smoothCc_eq_self (I := I) (M := M) g₀ hσ _
    (ccTensor02Symm_smoothRem (I := I) (M := M) g₀ g_bg T hδ_lt hδ hT)

theorem symmHs_deTurckRemainderOnSmoothCore (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hσ : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    (x : smoothCore (I := I) (M := M) g₀ R) :
    symmHs (I := I) (M := M) g₀ hσ
        (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal x) =
      deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal x :=
  symmHs_smoothN (I := I) (M := M) g₀ g_bg 1 hσ
    (ccTensor02Symm (I := I) (M := M) g₀ (coreRep g₀ x)) hδ
    (hreal _ (coreSymm_h2 (I := I) (M := M) g₀ x))
    (ccTensor02Symm_idem (I := I) (M := M) g₀ (coreRep g₀ x))

theorem symmHs_deTurckRemainderOnLowerState (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (hσ : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    (u : lowerState (I := I) (M := M) g₀ 1 R) :
    symmHs (I := I) (M := M) g₀ hσ
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal u) =
      deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal u := by
  set C : Set (lowerState (I := I) (M := M) g₀ 1 R) :=
    {w | symmHs (I := I) (M := M) g₀ hσ
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal w) =
      deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal w} with hC_def
  have hclosed : IsClosed C :=
    isClosed_eq ((symmHs (I := I) (M := M) g₀ hσ).continuous.comp hcont) hcont
  have hsub : smoothCore (I := I) (M := M) g₀ R ⊆ C := by
    intro w hw
    have hx := deTurckRemainderOnLowerState_on_smoothCore (I := I) (M := M) g₀ g_bg hR hδ hreal hcore ⟨w, hw⟩
    change symmHs (I := I) (M := M) g₀ hσ
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal w) =
      deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal w
    rw [hx]
    exact symmHs_deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal hσ ⟨w, hw⟩
  have hCuniv : C = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (smoothCore_dense (I := I) (M := M) g₀ hR).closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  have hu : u ∈ C := by rw [hCuniv]; trivial
  exact hu

theorem deTurck_remainder_forcing_symmetric_ae (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (hσ : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hforce : gforce =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (u t)) :
    ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g₀ hσ (gforce t) = gforce t := by
  filter_upwards [hforce] with t ht
  rw [ht]
  exact symmHs_deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal hcont hcore hσ (u t)

theorem duhamel_solution_of_deTurck_remainder_symmetric_ae (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (ha : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)) (h2 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    (hT : 0 < T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hforce : gforce =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (u t)) :
    ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g₀ h2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) gforce t) =
        maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) gforce t :=
  duhamel_solution_symmetric_ae (I := I) (M := M) g₀ ha h2 hT gforce
    (deTurck_remainder_forcing_symmetric_ae (I := I) (M := M) g₀ g_bg hR hδ hreal hcont hcore ha u
      gforce hforce)

theorem symmHs_congr (g : SmoothRiemannianMetric I M) {a b : ℝ} (hab : a = b)
    (ha : (0 : ℝ) ≤ a) (hb : (0 : ℝ) ≤ b)
    (u : TensorHs (I := I) (M := M) g 0 2 a) :
    symmHs (I := I) (M := M) g hb
        (tensorHsCongr (I := I) (M := M) g 0 2 hab u) =
      tensorHsCongr (I := I) (M := M) g 0 2 hab
        (symmHs (I := I) (M := M) g ha u) := by
  cases hab
  rfl

theorem duhamel_solution_of_deTurck_remainder_symmetric_h3_ae (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (ha : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)) (h2 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    (h3 : (0 : ℝ) ≤ (3 : ℝ)) (hex : ((1 : ℕ) : ℝ) + 2 = (3 : ℝ))
    (hT : 0 < T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hforce : gforce =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (u t)) :
    ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g₀ h3
          (tensorHsCongr (I := I) (M := M) g₀ 0 2 hex
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              gforce t)) =
        tensorHsCongr (I := I) (M := M) g₀ 0 2 hex
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
            gforce t) := by
  filter_upwards [duhamel_solution_of_deTurck_remainder_symmetric_ae (I := I) (M := M) g₀ g_bg hR hδ hreal
    hcont hcore ha h2 hT u gforce hforce] with t ht
  rw [symmHs_congr (I := I) (M := M) g₀ hex h2 h3, ht]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Remainder/Symmetry.lean ======
