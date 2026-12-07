-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Ricci/Components.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/TimeRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Ricci/Tower.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Recurrence
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.TimeRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.AllTimes
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import Submission.DG.Geometry.Curvature.Sections.Connection
import Submission.DG.Geometry.Metric.Convergence.Coordinates.GoodFrame
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Ricci/Components.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem connection_difference_component_bound_in_frame {u : Set M} (hu : IsOpen u)
    (gRef : SmoothRiemannianMetric I M)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hframeS : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelSymbolInFrame
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
        frame hframe y d i j) u)
    (C0 K : Real) (m : ℕ) :
    ∀ (g : SmoothRiemannianMetric I M),
      (∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun y => christoffelSymbolInFrame
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
          frame hframe y d i j) u) →
      (∀ k : Fin (1 + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun y => frameComp0S (I := I) (metricTensorField (I := I) g) frame y k) u) →
    ∀ (Ginv : M → (Fin (1 + 1) → Idx) → Real),
      (∀ x ∈ u, ∀ c e : Idx,
        (∑ l : Idx, frameComp0S (I := I) (metricTensorField (I := I) g) frame x
            (Fin.snoc (fun _ : Fin 1 => l) c) *
          Ginv x (Fin.snoc (fun _ : Fin 1 => e) l)) = if c = e then 1 else 0) →
      (∀ x ∈ u, compL2 (Ginv x) ≤ C0) →
      (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ m →
        compL2 (iterCovComp (I := I) frame
          (fun z => christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
            frame hframe z)
          (frameComp0S (I := I) (metricTensorField (I := I) g) frame) j x) ≤ K) →
      ∀ x ∈ u,
      compL2 (iterCovCompU (I := I) frame
        (fun z => christoffelSymbolInFrame
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
          frame hframe z)
        (christoffelDifferenceField
          (fun z => christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
            frame hframe z)
          (fun z => christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
            frame hframe z)) m x) ≤
        inverseContractionAffineRecurrenceConstant C0 (3 / 2) K m * (1 + compL2 (iterCovComp (I := I) frame
          (fun z => christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
            frame hframe z)
          (frameComp0S (I := I) (metricTensorField (I := I) g) frame) (m + 1) x)) := by
  classical
  intro g hchrG hgsm Ginv hinv hGinv hK
  have hDsm : ∀ k : Fin (2 + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelDifferenceField
        (fun z => christoffelSymbolInFrame
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
          frame hframe z)
        (fun z => christoffelSymbolInFrame
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
          frame hframe z) y k) u :=
    fun k => (hchrG _ _ _).sub (hchrH _ _ _)
  have hmain := iterated_covariant_tensor_bound_of_koszul_contraction hu frame
    (fun z => christoffelSymbolInFrame
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
      frame hframe z) hframeS hchrH
    (1 / 2) (1 / 2) (-(1 / 2))
    (Equiv.refl (Fin 3)) (Equiv.swap (0 : Fin 3) 1) ((finRotate 3).symm)
    C0 K m (frameComp0S (I := I) (metricTensorField (I := I) g) frame) hgsm Ginv
    (christoffelDifferenceField
      (fun z => christoffelSymbolInFrame
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
        frame hframe z)
      (fun z => christoffelSymbolInFrame
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
        frame hframe z)) hDsm hinv
    (fun y hy => christoffel_difference_contraction_eq_of_levi_civita hu g gRef frame hframe y hy)
    hGinv hK
  have hKR : |(1 / 2 : Real)| + |(1 / 2 : Real)| + |(-(1 / 2 : Real))| = 3 / 2 := by
    norm_num
  simpa only [hKR] using hmain

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem exists_connection_difference_component_bound_in_frame {u : Set M} (hu : IsOpen u)
    (gRef : SmoothRiemannianMetric I M)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hframeS : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelSymbolInFrame
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
        frame hframe y d i j) u)
    (C0 K : Real) (m : ℕ) :
    ∃ C, 0 ≤ C ∧
      ∀ (g : SmoothRiemannianMetric I M),
        (∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun y => christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
            frame hframe y d i j) u) →
        (∀ k : Fin (1 + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun y => frameComp0S (I := I) (metricTensorField (I := I) g) frame y k) u) →
      ∀ (Ginv : M → (Fin (1 + 1) → Idx) → Real),
        (∀ x ∈ u, ∀ c e : Idx,
          (∑ l : Idx, frameComp0S (I := I) (metricTensorField (I := I) g) frame x
              (Fin.snoc (fun _ : Fin 1 => l) c) *
            Ginv x (Fin.snoc (fun _ : Fin 1 => e) l)) = if c = e then 1 else 0) →
        (∀ x ∈ u, compL2 (Ginv x) ≤ C0) →
        (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ m →
          compL2 (iterCovComp (I := I) frame
            (fun z => christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
              frame hframe z)
            (frameComp0S (I := I) (metricTensorField (I := I) g) frame) j x) ≤ K) →
        ∀ x ∈ u,
      compL2 (iterCovCompU (I := I) frame
        (fun z => christoffelSymbolInFrame
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
          frame hframe z)
        (christoffelDifferenceField
          (fun z => christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
            frame hframe z)
          (fun z => christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
            frame hframe z)) m x) ≤
        C * (1 + compL2 (iterCovComp (I := I) frame
          (fun z => christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) gRef)
            frame hframe z)
          (frameComp0S (I := I) (metricTensorField (I := I) g) frame) (m + 1) x)) := by
  exact ⟨inverseContractionAffineRecurrenceConstant C0 (3 / 2) K m, inverse_contraction_affine_recurrence_constant_nonneg C0 (3 / 2) K m,
    connection_difference_component_bound_in_frame hu gRef frame hframe hframeS hchrH C0 K m⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem contMDiffOn_finsetSum' {ι : Type*} {u : Set M} (t : Finset ι)
    (f : ι → M → Real) (hf : ∀ i ∈ t, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => f i y) u) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i ∈ t, f i y) u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (contMDiffOn_const : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ => (0 : Real)) u)
  | insert a t ha ih =>
    rw [show (fun y => ∑ i ∈ insert a t, f i y) = fun y => f a y + ∑ i ∈ t, f i y from by
      funext y; rw [Finset.sum_insert ha]]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [DecidableEq Idx] in
private theorem component_l2_finset_sum_le {ι : Type*} {r : ℕ} (t : Finset ι)
    (f : ι → (Fin r → Idx) → Real) :
    compL2 (fun n : Fin r → Idx => ∑ i ∈ t, f i n) ≤ ∑ i ∈ t, compL2 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : compL2 (fun _ : Fin r → Idx => (0 : Real)) = 0 := by
      simp [compL2, compL2Sq]
    exact le_of_eq h0
  | insert b t hb ih =>
    have hrw : (fun n : Fin r → Idx => ∑ i ∈ insert b t, f i n) =
        fun n => f b n + ∑ i ∈ t, f i n := by
      funext n; rw [Finset.sum_insert hb]
    rw [hrw, Finset.sum_insert hb]
    exact le_trans (compL2_add_le _ _) (by linarith [ih])

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem mixed_oneStep_rev {r : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrG chrH : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrG : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (X : M → (Fin r → Idx) → Real)
    (hX : ∀ k : Fin r → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => X y k) u)
    (B : ℕ → Real) (hB : ∀ i : ℕ, 0 ≤ B i) (eps : Real) (heps0 : 0 ≤ eps)
    (k : ℕ)
    (hDbound : ∀ c : ℕ, c ≤ k → ∀ z ∈ u,
      compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) c z) ≤ B c * eps)
    {x : M} (hx : x ∈ u) :
    compL2 (iterCovComp (I := I) frame chrH X (k + 1) x) ≤
      compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        eps * oneStepConst B k r *
          ∑ j ∈ Finset.range (k + 1),
            compL2 (iterCovComp (I := I) frame chrH X j x) := by
  classical
  set D : M → Idx → Idx → Idx → Real := fun z d b p => chrG z d b p - chrH z d b p with hDdef
  have hDsm : ∀ d b p : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => D y d b p) u :=
    fun d b p => (hchrG d b p).sub (hchrH d b p)
  have hsplit : (fun y => iterCovComp (I := I) frame chrG X 1 y) =
      fun z (n : Fin (r + 1) → Idx) =>
        iterCovComp (I := I) frame chrH X 1 z n -
          ∑ s : Fin r, christoffelCorrectionField D X s z n := by
    funext z n
    exact iter_cov_one_christoffel_change frame chrG chrH X z n
  have hHstep_sm : ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => iterCovComp (I := I) frame chrH X 1 y m) u :=
    fun m => iterCovComp_contMDiffOn hu frame chrH X hframe hchrH hX 1 m
  have hcorr_sm : ∀ s : Fin r, ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => christoffelCorrectionField D X s y m) u :=
    fun s m => cont_mdiff_on_christoffel_correction_field D hDsm X hX s m
  have hcorrSum_sm : ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ s : Fin r, christoffelCorrectionField D X s y m) u :=
    fun m => contMDiffOn_finsetSum' Finset.univ _ (fun s _ => hcorr_sm s m)
  have htri : compL2 (iterCovComp (I := I) frame chrH
      (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) ≤
      compL2 (iterCovComp (I := I) frame chrH
        (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
      ∑ s : Fin r, compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) := by
    have harr' : iterCovComp (I := I) frame chrH
        (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x =
        fun n => iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n +
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n := by
      funext n
      show iterCovComp (I := I) frame chrH
          (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x n =
        iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n +
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n
      have h : iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n =
          iterCovComp (I := I) frame chrH
            (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x n -
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n := by
        rw [hsplit,
          iter_cov_comp_sub hu frame chrH
            (fun z m => iterCovComp (I := I) frame chrH X 1 z m)
            (fun z m => ∑ s : Fin r, christoffelCorrectionField D X s z m)
            hframe hchrH hHstep_sm hcorrSum_sm k x hx n,
          iter_cov_comp_finset_sum hu frame chrH hframe hchrH Finset.univ
            (fun s => christoffelCorrectionField D X s) (fun s _ m => hcorr_sm s m) k x hx n]
      linarith
    rw [harr']
    refine le_trans (compL2_add_le _ _) ?_
    have hsum := component_l2_finset_sum_le (Finset.univ : Finset (Fin r))
      (fun s => iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)
    linarith
  have hshift : compL2 (iterCovComp (I := I) frame chrH X (k + 1) x) =
      compL2 (iterCovComp (I := I) frame chrH
        (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) :=
    compL2_iterCovComp_shift frame chrH X k x
  have hXsum0 : (0 : Real) ≤ ∑ j ∈ Finset.range (k + 1),
      compL2 (iterCovComp (I := I) frame chrH X j x) :=
    Finset.sum_nonneg fun j _ => compL2_nonneg _
  have hcorrBound : (∑ s : Fin r,
      compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)) ≤
      eps * oneStepConst B k r *
        ∑ j ∈ Finset.range (k + 1),
          compL2 (iterCovComp (I := I) frame chrH X j x) := by
    cases r with
    | zero =>
      rw [show (∑ s : Fin 0,
          compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)) = 0 from
        Finset.sum_of_isEmpty _]
      have h0 : oneStepConst B k 0 = 0 := by
        rw [oneStepConst]
        norm_num
      rw [h0, mul_zero, zero_mul]
    | succ r' =>
      have hslot : ∀ s : Fin (r' + 1),
          compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) ≤
            eps * (∑ c ∈ Finset.range (k + 1), (k.choose c : Real) * B c) *
              ∑ j ∈ Finset.range (k + 1),
                compL2 (iterCovComp (I := I) frame chrH X j x) := by
        intro s
        refine le_trans (component_l2_iter_cov_christoffel_correction_le hu frame chrH hframe hchrH D hDsm X hX
          s k hx) ?_
        have hterm : ∀ c ∈ Finset.range (k + 1),
            (k.choose c : Real) *
              compL2 (iterCovCompU (I := I) frame chrH
                (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
              compL2 (iterCovComp (I := I) frame chrH X (k - c) x) ≤
            (k.choose c : Real) * (B c * eps) *
              ∑ j ∈ Finset.range (k + 1),
                compL2 (iterCovComp (I := I) frame chrH X j x) := by
          intro c hc
          have hc' := Finset.mem_range.mp hc
          have hDc : compL2 (iterCovCompU (I := I) frame chrH
              (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) ≤ B c * eps :=
            hDbound c (by omega) x hx
          have hXc : compL2 (iterCovComp (I := I) frame chrH X (k - c) x) ≤
              ∑ j ∈ Finset.range (k + 1),
                compL2 (iterCovComp (I := I) frame chrH X j x) :=
            Finset.single_le_sum
              (f := fun j => compL2 (iterCovComp (I := I) frame chrH X j x))
              (fun j _ => compL2_nonneg _) (Finset.mem_range.mpr (by omega))
          calc (k.choose c : Real) *
                compL2 (iterCovCompU (I := I) frame chrH
                  (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
                compL2 (iterCovComp (I := I) frame chrH X (k - c) x)
              ≤ (k.choose c : Real) * (B c * eps) *
                  compL2 (iterCovComp (I := I) frame chrH X (k - c) x) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hDc (Nat.cast_nonneg _)) (compL2_nonneg _)
            _ ≤ (k.choose c : Real) * (B c * eps) *
                  ∑ j ∈ Finset.range (k + 1),
                    compL2 (iterCovComp (I := I) frame chrH X j x) :=
                mul_le_mul_of_nonneg_left hXc
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB c) heps0))
        refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      calc (∑ s : Fin (r' + 1),
            compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x))
          ≤ ∑ _s : Fin (r' + 1),
              eps * (∑ c ∈ Finset.range (k + 1), (k.choose c : Real) * B c) *
                ∑ j ∈ Finset.range (k + 1),
                  compL2 (iterCovComp (I := I) frame chrH X j x) :=
            Finset.sum_le_sum fun s _ => hslot s
        _ = eps * oneStepConst B k (r' + 1) *
              ∑ j ∈ Finset.range (k + 1),
                compL2 (iterCovComp (I := I) frame chrH X j x) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, oneStepConst]
            push_cast
            ring
  calc compL2 (iterCovComp (I := I) frame chrH X (k + 1) x)
      = compL2 (iterCovComp (I := I) frame chrH
          (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) := hshift
    _ ≤ compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        ∑ s : Fin r, compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) :=
        htri
    _ ≤ compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        eps * oneStepConst B k r *
          ∑ j ∈ Finset.range (k + 1),
            compL2 (iterCovComp (I := I) frame chrH X j x) := by
        linarith [hcorrBound]

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem mixed_oneStep_top {r : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrG chrH : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrG : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (X : M → (Fin r → Idx) → Real)
    (hX : ∀ k : Fin r → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => X y k) u)
    (B : ℕ → Real) (hB : ∀ i : ℕ, 0 ≤ B i)
    (k : ℕ)
    (hDbound : ∀ c : ℕ, c < k → ∀ z ∈ u,
      compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) c z) ≤ B c)
    {x : M} (hx : x ∈ u) :
    compL2 (iterCovComp (I := I) frame chrH X (k + 1) x) ≤
      compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
      (r : Real) * compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
        compL2 (X x) +
      oneStepConst B k r *
        ∑ j ∈ Finset.range (k + 1),
          compL2 (iterCovComp (I := I) frame chrH X j x) := by
  classical
  set D : M → Idx → Idx → Idx → Real := fun z d b p => chrG z d b p - chrH z d b p with hDdef
  have hDsm : ∀ d b p : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => D y d b p) u :=
    fun d b p => (hchrG d b p).sub (hchrH d b p)
  have hsplit : (fun y => iterCovComp (I := I) frame chrG X 1 y) =
      fun z (n : Fin (r + 1) → Idx) =>
        iterCovComp (I := I) frame chrH X 1 z n -
          ∑ s : Fin r, christoffelCorrectionField D X s z n := by
    funext z n
    exact iter_cov_one_christoffel_change frame chrG chrH X z n
  have hHstep_sm : ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => iterCovComp (I := I) frame chrH X 1 y m) u :=
    fun m => iterCovComp_contMDiffOn hu frame chrH X hframe hchrH hX 1 m
  have hcorr_sm : ∀ s : Fin r, ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => christoffelCorrectionField D X s y m) u :=
    fun s m => cont_mdiff_on_christoffel_correction_field D hDsm X hX s m
  have hcorrSum_sm : ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ s : Fin r, christoffelCorrectionField D X s y m) u :=
    fun m => contMDiffOn_finsetSum' Finset.univ _ (fun s _ => hcorr_sm s m)
  have htri : compL2 (iterCovComp (I := I) frame chrH
      (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) ≤
      compL2 (iterCovComp (I := I) frame chrH
        (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
      ∑ s : Fin r, compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) := by
    have harr' : iterCovComp (I := I) frame chrH
        (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x =
        fun n => iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n +
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n := by
      funext n
      show iterCovComp (I := I) frame chrH
          (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x n =
        iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n +
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n
      have h : iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n =
          iterCovComp (I := I) frame chrH
            (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x n -
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n := by
        rw [hsplit,
          iter_cov_comp_sub hu frame chrH
            (fun z m => iterCovComp (I := I) frame chrH X 1 z m)
            (fun z m => ∑ s : Fin r, christoffelCorrectionField D X s z m)
            hframe hchrH hHstep_sm hcorrSum_sm k x hx n,
          iter_cov_comp_finset_sum hu frame chrH hframe hchrH Finset.univ
            (fun s => christoffelCorrectionField D X s) (fun s _ m => hcorr_sm s m) k x hx n]
      linarith
    rw [harr']
    refine le_trans (compL2_add_le _ _) ?_
    have hsum := component_l2_finset_sum_le (Finset.univ : Finset (Fin r))
      (fun s => iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)
    linarith
  have hshift : compL2 (iterCovComp (I := I) frame chrH X (k + 1) x) =
      compL2 (iterCovComp (I := I) frame chrH
        (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) :=
    compL2_iterCovComp_shift frame chrH X k x
  have hXsum0 : (0 : Real) ≤ ∑ j ∈ Finset.range (k + 1),
      compL2 (iterCovComp (I := I) frame chrH X j x) :=
    Finset.sum_nonneg fun j _ => compL2_nonneg _
  have hcorrBound : (∑ s : Fin r,
      compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)) ≤
      (r : Real) * compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
        compL2 (X x) +
      oneStepConst B k r *
        ∑ j ∈ Finset.range (k + 1),
          compL2 (iterCovComp (I := I) frame chrH X j x) := by
    cases r with
    | zero =>
      rw [show (∑ s : Fin 0,
          compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)) = 0 from
        Finset.sum_of_isEmpty _]
      have h0 : oneStepConst B k 0 = 0 := by
        rw [oneStepConst]
        norm_num
      rw [h0, Nat.cast_zero]
      norm_num
    | succ r' =>
      have htopEq : (k.choose k : Real) *
          compL2 (iterCovCompU (I := I) frame chrH
            (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) k x) *
          compL2 (iterCovComp (I := I) frame chrH X (k - k) x) =
          compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
            compL2 (X x) := by
        rw [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul]
        rfl
      have hslot : ∀ s : Fin (r' + 1),
          compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) ≤
            compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
              compL2 (X x) +
            (∑ c ∈ Finset.range (k + 1), (k.choose c : Real) * B c) *
              ∑ j ∈ Finset.range (k + 1),
                compL2 (iterCovComp (I := I) frame chrH X j x) := by
        intro s
        refine le_trans (component_l2_iter_cov_christoffel_correction_le hu frame chrH hframe hchrH D hDsm X hX
          s k hx) ?_
        rw [Finset.sum_range_succ, htopEq]
        have hblock : (∑ c ∈ Finset.range k, (k.choose c : Real) *
              compL2 (iterCovCompU (I := I) frame chrH
                (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
              compL2 (iterCovComp (I := I) frame chrH X (k - c) x)) ≤
            (∑ c ∈ Finset.range (k + 1), (k.choose c : Real) * B c) *
              ∑ j ∈ Finset.range (k + 1),
                compL2 (iterCovComp (I := I) frame chrH X j x) := by
          have hterm : ∀ c ∈ Finset.range k,
              (k.choose c : Real) *
                compL2 (iterCovCompU (I := I) frame chrH
                  (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
                compL2 (iterCovComp (I := I) frame chrH X (k - c) x) ≤
              (k.choose c : Real) * B c *
                ∑ j ∈ Finset.range (k + 1),
                  compL2 (iterCovComp (I := I) frame chrH X j x) := by
            intro c hc
            have hc' := Finset.mem_range.mp hc
            have hDc : compL2 (iterCovCompU (I := I) frame chrH
                (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) ≤ B c :=
              hDbound c (by omega) x hx
            have hXc : compL2 (iterCovComp (I := I) frame chrH X (k - c) x) ≤
                ∑ j ∈ Finset.range (k + 1),
                  compL2 (iterCovComp (I := I) frame chrH X j x) :=
              Finset.single_le_sum
                (f := fun j => compL2 (iterCovComp (I := I) frame chrH X j x))
                (fun j _ => compL2_nonneg _) (Finset.mem_range.mpr (by omega))
            calc (k.choose c : Real) *
                  compL2 (iterCovCompU (I := I) frame chrH
                    (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
                  compL2 (iterCovComp (I := I) frame chrH X (k - c) x)
                ≤ (k.choose c : Real) * B c *
                    compL2 (iterCovComp (I := I) frame chrH X (k - c) x) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hDc (Nat.cast_nonneg _)) (compL2_nonneg _)
              _ ≤ (k.choose c : Real) * B c *
                    ∑ j ∈ Finset.range (k + 1),
                      compL2 (iterCovComp (I := I) frame chrH X j x) :=
                  mul_le_mul_of_nonneg_left hXc
                    (mul_nonneg (Nat.cast_nonneg _) (hB c))
          refine le_trans (Finset.sum_le_sum hterm) ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ hXsum0
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.mpr (Nat.le_succ k))
            (fun c _ _ => mul_nonneg (Nat.cast_nonneg _) (hB c))
        linarith
      have hsumslot := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin (r' + 1)))) =>
        hslot s
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsumslot
      refine le_trans hsumslot (le_of_eq ?_)
      rw [oneStepConst]
      push_cast
      ring
  calc compL2 (iterCovComp (I := I) frame chrH X (k + 1) x)
      = compL2 (iterCovComp (I := I) frame chrH
          (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) := hshift
    _ ≤ compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        ∑ s : Fin r, compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) :=
        htri
    _ ≤ compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        (r : Real) * compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
          compL2 (X x) +
        oneStepConst B k r *
          ∑ j ∈ Finset.range (k + 1),
            compL2 (iterCovComp (I := I) frame chrH X j x) := by
        linarith [hcorrBound]

private theorem exists_uniform_bound_of_two_index_recurrence (L : ℕ) (A : ℕ → Real) (hA : ∀ n : ℕ, 0 ≤ A n)
    (K : Real) (hK0 : 0 ≤ K) :
    ∀ k : ℕ, ∃ Ck : Real, 0 ≤ Ck ∧
      ∀ W : ℕ → ℕ → Real, (∀ i' k', 0 ≤ W i' k') →
        (∀ i', i' ≤ L → W i' 0 ≤ K) →
        (∀ i' k', i' + k' + 1 ≤ L →
          W i' (k' + 1) ≤ W (i' + 1) k' + A k' * ∑ j ∈ Finset.range (k' + 1), W i' j) →
        ∀ i', i' + k ≤ L → W i' k ≤ Ck := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      exact ⟨K, hK0, fun W hW0 hBase hOne i' hi' => hBase i' (by omega)⟩
    | succ k' =>
      have hCj : ∀ j : ℕ, ∃ Cj : Real, 0 ≤ Cj ∧ (j < k' + 1 →
          ∀ W : ℕ → ℕ → Real, (∀ i' k'', 0 ≤ W i' k'') →
            (∀ i', i' ≤ L → W i' 0 ≤ K) →
            (∀ i' k'', i' + k'' + 1 ≤ L →
              W i' (k'' + 1) ≤ W (i' + 1) k'' +
                A k'' * ∑ j' ∈ Finset.range (k'' + 1), W i' j') →
            ∀ i', i' + j ≤ L → W i' j ≤ Cj) := by
        intro j
        by_cases hj : j < k' + 1
        · obtain ⟨C, hC0, hCb⟩ := ih j hj
          exact ⟨C, hC0, fun _ => hCb⟩
        · exact ⟨0, le_rfl, fun h => absurd h hj⟩
      choose Cj hCj0 hCjB using hCj
      have hsum0 : (0 : Real) ≤ ∑ j ∈ Finset.range (k' + 1), Cj j :=
        Finset.sum_nonneg fun j _ => hCj0 j
      refine ⟨Cj k' + A k' * ∑ j ∈ Finset.range (k' + 1), Cj j,
        add_nonneg (hCj0 k') (mul_nonneg (hA k') hsum0), ?_⟩
      intro W hW0 hBase hOne i' hik
      have h1 : W i' (k' + 1) ≤ W (i' + 1) k' +
          A k' * ∑ j ∈ Finset.range (k' + 1), W i' j :=
        hOne i' k' (by omega)
      have h2 : W (i' + 1) k' ≤ Cj k' :=
        hCjB k' (by omega) W hW0 hBase hOne (i' + 1) (by omega)
      have h3 : (∑ j ∈ Finset.range (k' + 1), W i' j) ≤
          ∑ j ∈ Finset.range (k' + 1), Cj j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        exact hCjB j (by omega) W hW0 hBase hOne i' (by omega)
      have h4 : A k' * (∑ j ∈ Finset.range (k' + 1), W i' j) ≤
          A k' * ∑ j ∈ Finset.range (k' + 1), Cj j :=
        mul_le_mul_of_nonneg_left h3 (hA k')
      linarith

theorem exists_joint_uniform_bound_of_two_index_recurrence (L : ℕ) (A : ℕ → Real) (hA : ∀ n : ℕ, 0 ≤ A n)
    (K : Real) (hK0 : 0 ≤ K) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ W : ℕ → ℕ → Real, (∀ i k, 0 ≤ W i k) →
        (∀ i, i ≤ L → W i 0 ≤ K) →
        (∀ i k, i + k + 1 ≤ L →
          W i (k + 1) ≤ W (i + 1) k + A k * ∑ j ∈ Finset.range (k + 1), W i j) →
        ∀ i k, i + k ≤ L → W i k ≤ C := by
  choose Ck hCk0 hCkB using exists_uniform_bound_of_two_index_recurrence L A hA K hK0
  refine ⟨∑ k ∈ Finset.range (L + 1), Ck k,
    Finset.sum_nonneg fun k _ => hCk0 k, ?_⟩
  intro W hW0 hBase hOne i k hik
  have h1 : W i k ≤ Ck k := hCkB k W hW0 hBase hOne i hik
  have h2 : Ck k ≤ ∑ k' ∈ Finset.range (L + 1), Ck k' :=
    Finset.single_le_sum (f := fun k' => Ck k') (fun k' _ => hCk0 k')
      (Finset.mem_range.mpr (by omega))
  linarith

noncomputable def twoIndexRecurrenceUniformBound (L : ℕ) (A : ℕ → Real) (K : Real) : Real :=
  Classical.choose <|
    exists_joint_uniform_bound_of_two_index_recurrence L (fun n => max (A n) 0) (fun n => le_max_right (A n) 0)
      (max K 0) (le_max_right K 0)

theorem two_index_recurrence_uniform_bound_nonneg (L : ℕ) (A : ℕ → Real) (K : Real) :
    0 ≤ twoIndexRecurrenceUniformBound L A K :=
  (Classical.choose_spec <|
    exists_joint_uniform_bound_of_two_index_recurrence L (fun n => max (A n) 0) (fun n => le_max_right (A n) 0)
      (max K 0) (le_max_right K 0)).1

theorem two_index_recurrence_uniform_bound_spec (L : ℕ) (A : ℕ → Real) (hA : ∀ n : ℕ, 0 ≤ A n)
    (K : Real) (hK0 : 0 ≤ K)
    (W : ℕ → ℕ → Real) (hW0 : ∀ i k, 0 ≤ W i k)
    (hBase : ∀ i, i ≤ L → W i 0 ≤ K)
    (hOne : ∀ i k, i + k + 1 ≤ L →
      W i (k + 1) ≤ W (i + 1) k + A k * ∑ j ∈ Finset.range (k + 1), W i j) :
    ∀ i k, i + k ≤ L → W i k ≤ twoIndexRecurrenceUniformBound L A K := by
  have hAmax : ∀ n, max (A n) 0 = A n := fun n => max_eq_left (hA n)
  have hKmax : max K 0 = K := max_eq_left hK0
  have hBase' : ∀ i, i ≤ L → W i 0 ≤ max K 0 := by
    intro i hi
    simpa only [hKmax] using hBase i hi
  have hOne' : ∀ i k, i + k + 1 ≤ L →
      W i (k + 1) ≤
        W (i + 1) k + max (A k) 0 * ∑ j ∈ Finset.range (k + 1), W i j := by
    intro i k hik
    simpa only [hAmax] using hOne i k hik
  simpa only [twoIndexRecurrenceUniformBound] using
    (Classical.choose_spec <|
      exists_joint_uniform_bound_of_two_index_recurrence L (fun n => max (A n) 0) (fun n => le_max_right (A n) 0)
        (max K 0) (le_max_right K 0)).2 W hW0 hBase' hOne'

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem mixed_covariant_component_bound {r₀ : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrH : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (B : ℕ → Real) (hB : ∀ n : ℕ, 0 ≤ B n)
    (L : ℕ) (K : Real) (hK0 : 0 ≤ K) :
    ∀ (chrG : M → Idx → Idx → Idx → Real),
      (∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u) →
    ∀ (T : M → (Fin r₀ → Idx) → Real),
      (∀ k : Fin r₀ → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => T y k) u) →
      (∀ c : ℕ, c < L → ∀ z ∈ u,
        compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) c z) ≤ B c) →
      (∀ z ∈ u, ∀ s : ℕ, s ≤ L →
        compL2 (iterCovComp (I := I) frame chrG T s z) ≤ K) →
      ∀ x ∈ u, ∀ b a : ℕ, a + b ≤ L →
        compL2 (iterCovComp (I := I) frame chrH
          (iterCovComp (I := I) frame chrG T b) a x) ≤
            twoIndexRecurrenceUniformBound L (fun k => oneStepConst B k (r₀ + L)) K := by
  classical
  intro chrG hchrG T hT hDbound hShi x hx b a hab
  have hX_sm : ∀ i : ℕ, ∀ kk : Fin (r₀ + i) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => iterCovComp (I := I) frame chrG T i y kk) u :=
    fun i => iterCovComp_contMDiffOn hu frame chrG T hframe hchrG hT i
  have hbase : ∀ i : ℕ, i ≤ L →
      compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T i) 0 x) ≤ K :=
    fun i hi => hShi x hx i hi
  have hone : ∀ i k : ℕ, i + k + 1 ≤ L →
      compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T i) (k + 1) x) ≤
      compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T (i + 1)) k x) +
      oneStepConst B k (r₀ + L) *
        ∑ j ∈ Finset.range (k + 1),
          compL2 (iterCovComp (I := I) frame chrH
            (iterCovComp (I := I) frame chrG T i) j x) := by
    intro i k hik
    have hrev : compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T i) (k + 1) x) ≤
        compL2 (iterCovComp (I := I) frame chrH
          (iterCovComp (I := I) frame chrG T (i + 1)) k x) +
        1 * oneStepConst B k (r₀ + i) *
          ∑ j ∈ Finset.range (k + 1),
            compL2 (iterCovComp (I := I) frame chrH
              (iterCovComp (I := I) frame chrG T i) j x) :=
      mixed_oneStep_rev hu frame chrG chrH hframe hchrG hchrH
        (iterCovComp (I := I) frame chrG T i) (hX_sm i) B hB 1 zero_le_one k
        (fun c hck z hz => by rw [mul_one]; exact hDbound c (by omega) z hz) hx
    have hS0 : (0 : Real) ≤ ∑ a' ∈ Finset.range (k + 1), (k.choose a' : Real) * B a' :=
      Finset.sum_nonneg fun a' _ => mul_nonneg (Nat.cast_nonneg _) (hB a')
    have hmono : oneStepConst B k (r₀ + i) ≤ oneStepConst B k (r₀ + L) := by
      have hcast : ((r₀ + i : ℕ) : Real) ≤ ((r₀ + L : ℕ) : Real) := by
        exact_mod_cast Nat.add_le_add_left (show i ≤ L by omega) r₀
      calc oneStepConst B k (r₀ + i)
          = ((r₀ + i : ℕ) : Real) *
              ∑ a' ∈ Finset.range (k + 1), (k.choose a' : Real) * B a' := rfl
        _ ≤ ((r₀ + L : ℕ) : Real) *
              ∑ a' ∈ Finset.range (k + 1), (k.choose a' : Real) * B a' :=
            mul_le_mul_of_nonneg_right hcast hS0
        _ = oneStepConst B k (r₀ + L) := rfl
    have hSig0 : (0 : Real) ≤ ∑ j ∈ Finset.range (k + 1),
        compL2 (iterCovComp (I := I) frame chrH
          (iterCovComp (I := I) frame chrG T i) j x) :=
      Finset.sum_nonneg fun j _ => compL2_nonneg _
    have hconst : 1 * oneStepConst B k (r₀ + i) *
        (∑ j ∈ Finset.range (k + 1),
          compL2 (iterCovComp (I := I) frame chrH
            (iterCovComp (I := I) frame chrG T i) j x)) ≤
        oneStepConst B k (r₀ + L) *
        ∑ j ∈ Finset.range (k + 1),
          compL2 (iterCovComp (I := I) frame chrH
            (iterCovComp (I := I) frame chrG T i) j x) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right hmono hSig0
    linarith
  exact two_index_recurrence_uniform_bound_spec L (fun k => oneStepConst B k (r₀ + L))
    (fun k => oneStepConst_nonneg hB k (r₀ + L)) K hK0
    (fun i k => compL2 (iterCovComp (I := I) frame chrH
      (iterCovComp (I := I) frame chrG T i) k x))
    (fun i k => compL2_nonneg _) hbase hone b a (by omega)

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem exists_mixed_covariant_component_bound {r₀ : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrH : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (B : ℕ → Real) (hB : ∀ n : ℕ, 0 ≤ B n)
    (L : ℕ) (K : Real) (hK0 : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧
      ∀ (chrG : M → Idx → Idx → Idx → Real),
        (∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u) →
      ∀ (T : M → (Fin r₀ → Idx) → Real),
        (∀ k : Fin r₀ → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => T y k) u) →
        (∀ c : ℕ, c < L → ∀ z ∈ u,
          compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) c z) ≤ B c) →
        (∀ z ∈ u, ∀ s : ℕ, s ≤ L →
          compL2 (iterCovComp (I := I) frame chrG T s z) ≤ K) →
        ∀ x ∈ u, ∀ b a : ℕ, a + b ≤ L →
          compL2 (iterCovComp (I := I) frame chrH
            (iterCovComp (I := I) frame chrG T b) a x) ≤ C := by
  exact ⟨twoIndexRecurrenceUniformBound L (fun k => oneStepConst B k (r₀ + L)) K,
    two_index_recurrence_uniform_bound_nonneg L (fun k => oneStepConst B k (r₀ + L)) K,
    mixed_covariant_component_bound hu frame chrH hframe hchrH B hB L K hK0⟩

private theorem chain_le (V Q : ℕ → Real) (N : ℕ)
    (hstep : ∀ i, i < N → V i ≤ V (i + 1) + Q i) :
    V 0 ≤ V N + ∑ i ∈ Finset.range N, Q i := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 : V 0 ≤ V n + ∑ i ∈ Finset.range n, Q i :=
      ih fun i hi => hstep i (by omega)
    have h2 : V n ≤ V (n + 1) + Q n := hstep n (by omega)
    rw [Finset.sum_range_succ]
    linarith

def mixedDescentConst (r₀ N : ℕ) (B : ℕ → Real) (C₂ K : Real) : Real :=
  K + (N : Real) *
    ((((r₀ + N : ℕ) : Real) * (1 + ∑ c ∈ Finset.range N, B c) * C₂) +
      (∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N)) * ((N : Real) * C₂))

theorem mixedDescentConst_nonneg {r₀ N : ℕ} {B : ℕ → Real} {C₂ K : Real}
    (hB : ∀ n, 0 ≤ B n) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) :
    0 ≤ mixedDescentConst r₀ N B C₂ K := by
  have hBsum : (0 : Real) ≤ ∑ c ∈ Finset.range N, B c :=
    Finset.sum_nonneg fun c _ => hB c
  have hOS : (0 : Real) ≤ ∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N) :=
    Finset.sum_nonneg fun k _ => oneStepConst_nonneg hB k _
  rw [mixedDescentConst]
  exact add_nonneg hK (mul_nonneg (Nat.cast_nonneg N)
    (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hC₂)
      (mul_nonneg hOS (mul_nonneg (Nat.cast_nonneg N) hC₂))))

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem mixed_descent_bound {r₀ : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrH : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (B : ℕ → Real) (hB : ∀ n : ℕ, 0 ≤ B n)
    (N : ℕ) (hN : 1 ≤ N)
    (C₂ : Real) (hC₂0 : 0 ≤ C₂)
    (K : Real) (hK0 : 0 ≤ K) :
    ∀ (chrG : M → Idx → Idx → Idx → Real),
      (∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u) →
    ∀ (T : M → (Fin r₀ → Idx) → Real),
      (∀ k : Fin r₀ → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => T y k) u) →
      (∀ c : ℕ, c + 1 < N → ∀ z ∈ u,
        compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) c z) ≤ B c) →
      (∀ z ∈ u, ∀ b a : ℕ, a + b ≤ N - 1 →
        compL2 (iterCovComp (I := I) frame chrH
          (iterCovComp (I := I) frame chrG T b) a z) ≤ C₂) →
      (∀ z ∈ u, compL2 (iterCovComp (I := I) frame chrG T N z) ≤ K) →
      ∀ x ∈ u,
        compL2 (iterCovComp (I := I) frame chrH T N x) ≤
          mixedDescentConst r₀ N B C₂ K *
            (1 + compL2 (iterCovCompU (I := I) frame chrH
              (christoffelDifferenceField chrG chrH) (N - 1) x)) := by
  classical
  have hBmax0 : (0 : Real) ≤ ∑ c ∈ Finset.range N, B c :=
    Finset.sum_nonneg fun c _ => hB c
  have hOS0 : (0 : Real) ≤ ∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N) :=
    Finset.sum_nonneg fun k _ => oneStepConst_nonneg hB k _
  intro chrG hchrG T hT hDlow hmix hShiN x hx
  have hX_sm : ∀ i : ℕ, ∀ kk : Fin (r₀ + i) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => iterCovComp (I := I) frame chrG T i y kk) u :=
    fun i => iterCovComp_contMDiffOn hu frame chrG T hframe hchrG hT i
  have hd0 : (0 : Real) ≤ compL2 (iterCovCompU (I := I) frame chrH
      (christoffelDifferenceField chrG chrH) (N - 1) x) := compL2_nonneg _
  have hstep : ∀ i, i < N →
      compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T i) (N - i) x) ≤
      compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T (i + 1)) (N - (i + 1)) x) +
      (((r₀ + N : ℕ) : Real) *
          (compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) +
            ∑ c ∈ Finset.range N, B c) * C₂ +
        (∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N)) * ((N : Real) * C₂)) := by
    intro i hi
    have e1 : N - i = (N - i - 1) + 1 := by omega
    have e2 : N - (i + 1) = N - i - 1 := by omega
    rw [e1, e2]
    have htop : compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T i) ((N - i - 1) + 1) x) ≤
        compL2 (iterCovComp (I := I) frame chrH
          (iterCovComp (I := I) frame chrG T (i + 1)) (N - i - 1) x) +
        ((r₀ + i : ℕ) : Real) *
          compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - i - 1) x) *
          compL2 (iterCovComp (I := I) frame chrG T i x) +
        oneStepConst B (N - i - 1) (r₀ + i) *
          ∑ j ∈ Finset.range ((N - i - 1) + 1),
            compL2 (iterCovComp (I := I) frame chrH
              (iterCovComp (I := I) frame chrG T i) j x) :=
      mixed_oneStep_top hu frame chrG chrH hframe hchrG hchrH
        (iterCovComp (I := I) frame chrG T i) (hX_sm i) B hB (N - i - 1)
        (fun c hc z hz => hDlow c (by omega) z hz) hx
    have hDfac : compL2 (iterCovCompU (I := I) frame chrH
        (christoffelDifferenceField chrG chrH) (N - i - 1) x) ≤
        compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) +
          ∑ c ∈ Finset.range N, B c := by
      by_cases hi0 : i = 0
      · subst hi0
        have he : compL2 (iterCovCompU (I := I) frame chrH
            (christoffelDifferenceField chrG chrH) (N - 0 - 1) x) =
            compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) := rfl
        rw [he]
        linarith
      · have hDle := hDlow (N - i - 1) (by omega) x hx
        have hBle : B (N - i - 1) ≤ ∑ c ∈ Finset.range N, B c :=
          Finset.single_le_sum (f := fun c => B c) (fun c _ => hB c)
            (Finset.mem_range.mpr (by omega))
        linarith
    have hXi : compL2 (iterCovComp (I := I) frame chrG T i x) ≤ C₂ :=
      hmix x hx i 0 (by omega)
    have hcast : ((r₀ + i : ℕ) : Real) ≤ ((r₀ + N : ℕ) : Real) := by
      exact_mod_cast Nat.add_le_add_left (le_of_lt hi) r₀
    have hmid : ((r₀ + i : ℕ) : Real) *
        compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - i - 1) x) *
        compL2 (iterCovComp (I := I) frame chrG T i x) ≤
        ((r₀ + N : ℕ) : Real) *
          (compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) +
            ∑ c ∈ Finset.range N, B c) * C₂ := by
      have h12 : ((r₀ + i : ℕ) : Real) *
          compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - i - 1) x) ≤
          ((r₀ + N : ℕ) : Real) *
            (compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) +
              ∑ c ∈ Finset.range N, B c) :=
        mul_le_mul hcast hDfac (compL2_nonneg _) (Nat.cast_nonneg _)
      exact mul_le_mul h12 hXi (compL2_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    have hSum : (∑ j ∈ Finset.range ((N - i - 1) + 1),
        compL2 (iterCovComp (I := I) frame chrH
          (iterCovComp (I := I) frame chrG T i) j x)) ≤ (N : Real) * C₂ := by
      have hb : ∀ j ∈ Finset.range ((N - i - 1) + 1),
          compL2 (iterCovComp (I := I) frame chrH
            (iterCovComp (I := I) frame chrG T i) j x) ≤ C₂ :=
        fun j hj => hmix x hx i j (by have := Finset.mem_range.mp hj; omega)
      have h1 := Finset.sum_le_card_nsmul _ _ _ hb
      rw [Finset.card_range, nsmul_eq_mul] at h1
      have h2 : ((N - i - 1 + 1 : ℕ) : Real) * C₂ ≤ (N : Real) * C₂ :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show N - i - 1 + 1 ≤ N by omega)) hC₂0
      linarith
    have hOSi : oneStepConst B (N - i - 1) (r₀ + i) ≤
        ∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N) := by
      have hS0' : (0 : Real) ≤ ∑ a ∈ Finset.range ((N - i - 1) + 1),
          ((N - i - 1).choose a : Real) * B a :=
        Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (hB a)
      have hrank : oneStepConst B (N - i - 1) (r₀ + i) ≤
          oneStepConst B (N - i - 1) (r₀ + N) := by
        calc oneStepConst B (N - i - 1) (r₀ + i)
            = ((r₀ + i : ℕ) : Real) * ∑ a ∈ Finset.range ((N - i - 1) + 1),
                ((N - i - 1).choose a : Real) * B a := rfl
          _ ≤ ((r₀ + N : ℕ) : Real) * ∑ a ∈ Finset.range ((N - i - 1) + 1),
                ((N - i - 1).choose a : Real) * B a :=
              mul_le_mul_of_nonneg_right hcast hS0'
          _ = oneStepConst B (N - i - 1) (r₀ + N) := rfl
      have hmem : oneStepConst B (N - i - 1) (r₀ + N) ≤
          ∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N) :=
        Finset.single_le_sum (f := fun k => oneStepConst B k (r₀ + N))
          (fun k _ => oneStepConst_nonneg hB k _) (Finset.mem_range.mpr (by omega))
      linarith
    have hlast : oneStepConst B (N - i - 1) (r₀ + i) *
        (∑ j ∈ Finset.range ((N - i - 1) + 1),
          compL2 (iterCovComp (I := I) frame chrH
            (iterCovComp (I := I) frame chrG T i) j x)) ≤
        (∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N)) * ((N : Real) * C₂) :=
      mul_le_mul hOSi hSum (Finset.sum_nonneg fun j _ => compL2_nonneg _) hOS0
    linarith
  have hchain : compL2 (iterCovComp (I := I) frame chrH
      (iterCovComp (I := I) frame chrG T 0) (N - 0) x) ≤
      compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T N) (N - N) x) +
      ∑ _i ∈ Finset.range N,
        (((r₀ + N : ℕ) : Real) *
            (compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) +
              ∑ c ∈ Finset.range N, B c) * C₂ +
          (∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N)) * ((N : Real) * C₂)) :=
    chain_le
      (fun i => compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T i) (N - i) x))
      (fun _ => ((r₀ + N : ℕ) : Real) *
          (compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) +
            ∑ c ∈ Finset.range N, B c) * C₂ +
        (∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N)) * ((N : Real) * C₂))
      N hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hchain
  have hVN : compL2 (iterCovComp (I := I) frame chrH
      (iterCovComp (I := I) frame chrG T N) (N - N) x) ≤ K := by
    rw [Nat.sub_self]
    exact hShiN x hx
  have hhead : compL2 (iterCovComp (I := I) frame chrH T N x) ≤
      compL2 (iterCovComp (I := I) frame chrH
        (iterCovComp (I := I) frame chrG T N) (N - N) x) +
      (N : Real) * (((r₀ + N : ℕ) : Real) *
          (compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) +
            ∑ c ∈ Finset.range N, B c) * C₂ +
        (∑ k ∈ Finset.range N, oneStepConst B k (r₀ + N)) * ((N : Real) * C₂)) := hchain
  rw [mixedDescentConst]
  nlinarith [hhead, hVN, hd0, hK0, hC₂0, hBmax0, hOS0,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg (r₀ + N))) hC₂0,
    mul_nonneg hK0 hd0,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N)
      (Nat.cast_nonneg (r₀ + N))) hBmax0) hC₂0) hd0,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N)
      (Nat.cast_nonneg N)) hOS0) hC₂0) hd0]

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem mixed_descent {r₀ : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrH : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (B : ℕ → Real) (hB : ∀ n : ℕ, 0 ≤ B n)
    (N : ℕ) (hN : 1 ≤ N)
    (C₂ : Real) (hC₂0 : 0 ≤ C₂)
    (K : Real) (hK0 : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧
      ∀ (chrG : M → Idx → Idx → Idx → Real),
        (∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u) →
      ∀ (T : M → (Fin r₀ → Idx) → Real),
        (∀ k : Fin r₀ → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => T y k) u) →
        (∀ c : ℕ, c + 1 < N → ∀ z ∈ u,
          compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) c z) ≤ B c) →
        (∀ z ∈ u, ∀ b a : ℕ, a + b ≤ N - 1 →
          compL2 (iterCovComp (I := I) frame chrH
            (iterCovComp (I := I) frame chrG T b) a z) ≤ C₂) →
        (∀ z ∈ u, compL2 (iterCovComp (I := I) frame chrG T N z) ≤ K) →
        ∀ x ∈ u,
          compL2 (iterCovComp (I := I) frame chrH T N x) ≤
            C * (1 + compL2 (iterCovCompU (I := I) frame chrH
              (christoffelDifferenceField chrG chrH) (N - 1) x)) := by
  exact ⟨mixedDescentConst r₀ N B C₂ K,
    mixedDescentConst_nonneg hB hC₂0 hK0,
    mixed_descent_bound hu frame chrH hframe hchrH B hB N hN C₂ hC₂0 K hK0⟩

noncomputable def aNConst (r₀ N : ℕ) (B : ℕ → Real) (Ctop KShi : Real) :
    Real × Real :=
  let C₂ := twoIndexRecurrenceUniformBound (N - 1) (fun k => oneStepConst B k (r₀ + (N - 1))) KShi
  let Cdesc := mixedDescentConst r₀ N B C₂ KShi
  (Cdesc * Ctop, Cdesc * (1 + Ctop))

theorem aNConst_fst_nonneg {r₀ N : ℕ} {B : ℕ → Real} {Ctop KShi : Real}
    (hB : ∀ n, 0 ≤ B n) (hCtop : 0 ≤ Ctop) (hKShi : 0 ≤ KShi) :
    0 ≤ (aNConst r₀ N B Ctop KShi).1 := by
  rw [aNConst]
  exact mul_nonneg
    (mixedDescentConst_nonneg hB
      (two_index_recurrence_uniform_bound_nonneg (N - 1) (fun k => oneStepConst B k (r₀ + (N - 1))) KShi)
      hKShi)
    hCtop

theorem aNConst_snd_nonneg {r₀ N : ℕ} {B : ℕ → Real} {Ctop KShi : Real}
    (hB : ∀ n, 0 ≤ B n) (hCtop : 0 ≤ Ctop) (hKShi : 0 ≤ KShi) :
    0 ≤ (aNConst r₀ N B Ctop KShi).2 := by
  rw [aNConst]
  exact mul_nonneg
    (mixedDescentConst_nonneg hB
      (two_index_recurrence_uniform_bound_nonneg (N - 1) (fun k => oneStepConst B k (r₀ + (N - 1))) KShi)
      hKShi)
    (by linarith)

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem aN_component_bound {r₀ rg : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrH : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (N : ℕ) (hN : 1 ≤ N)
    (B : ℕ → Real) (hB0 : ∀ n : ℕ, 0 ≤ B n)
    (Ctop : Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi) :
    ∀ (chrG : M → Idx → Idx → Idx → Real),
      (∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u) →
    ∀ (T : M → (Fin r₀ → Idx) → Real),
      (∀ k : Fin r₀ → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => T y k) u) →
      (∀ c : ℕ, c < N - 1 → ∀ z ∈ u,
        compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) c z) ≤ B c) →
    ∀ (gComp : M → (Fin rg → Idx) → Real),
      (∀ x ∈ u,
        compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) ≤
          Ctop * (1 + compL2 (iterCovComp (I := I) frame chrH gComp N x))) →
      (∀ z ∈ u, ∀ s : ℕ, s ≤ N →
        compL2 (iterCovComp (I := I) frame chrG T s z) ≤ KShi) →
      ∀ x ∈ u,
        compL2 (iterCovComp (I := I) frame chrH T N x) ≤
          (aNConst r₀ N B Ctop KShi).1 *
              compL2 (iterCovComp (I := I) frame chrH gComp N x) +
            (aNConst r₀ N B Ctop KShi).2 := by
  classical
  let C₂ := twoIndexRecurrenceUniformBound (N - 1) (fun k => oneStepConst B k (r₀ + (N - 1))) KShi
  have hC₂0 : 0 ≤ C₂ :=
    two_index_recurrence_uniform_bound_nonneg (N - 1) (fun k => oneStepConst B k (r₀ + (N - 1))) KShi
  let Cdesc := mixedDescentConst r₀ N B C₂ KShi
  have hCdesc0 : 0 ≤ Cdesc := mixedDescentConst_nonneg hB0 hC₂0 hKShi0
  intro chrG hchrG T hT hDlow gComp hDtop hShi x hx
  have hmixU := mixed_covariant_component_bound (r₀ := r₀) hu frame chrH hframe hchrH
    B hB0 (N - 1) KShi hKShi0
  have hdescU := mixed_descent_bound (r₀ := r₀) hu frame chrH hframe hchrH
    B hB0 N hN C₂ hC₂0 KShi hKShi0
  have hmix := hmixU chrG hchrG T hT (fun c hc z hz => hDlow c hc z hz)
    (fun z hz s hs => hShi z hz s (by omega))
  have hdesc := hdescU chrG hchrG T hT (fun c hc z hz => hDlow c (by omega) z hz)
    (fun z hz b a hab => hmix z hz b a hab)
    (fun z hz => hShi z hz N le_rfl)
  have hd := hdesc x hx
  have ht := hDtop x hx
  have hkey : Cdesc *
      compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) ≤
      Cdesc * (Ctop * (1 + compL2 (iterCovComp (I := I) frame chrH gComp N x))) :=
    mul_le_mul_of_nonneg_left ht hCdesc0
  change compL2 (iterCovComp (I := I) frame chrH T N x) ≤
    Cdesc * Ctop * compL2 (iterCovComp (I := I) frame chrH gComp N x) +
      Cdesc * (1 + Ctop)
  nlinarith [hd, hkey]

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem aN_component {r₀ rg : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrH : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (N : ℕ) (hN : 1 ≤ N)
    (B : ℕ → Real) (hB0 : ∀ n : ℕ, 0 ≤ B n)
    (Ctop : Real) (hCtop0 : 0 ≤ Ctop)
    (KShi : Real) (hKShi0 : 0 ≤ KShi) :
    ∃ Cpp Cppp : Real, 0 ≤ Cpp ∧ 0 ≤ Cppp ∧
      ∀ (chrG : M → Idx → Idx → Idx → Real),
        (∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u) →
      ∀ (T : M → (Fin r₀ → Idx) → Real),
        (∀ k : Fin r₀ → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => T y k) u) →
        (∀ c : ℕ, c < N - 1 → ∀ z ∈ u,
          compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) c z) ≤ B c) →
      ∀ (gComp : M → (Fin rg → Idx) → Real),
        (∀ x ∈ u,
          compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) (N - 1) x) ≤
            Ctop * (1 + compL2 (iterCovComp (I := I) frame chrH gComp N x))) →
        (∀ z ∈ u, ∀ s : ℕ, s ≤ N →
          compL2 (iterCovComp (I := I) frame chrG T s z) ≤ KShi) →
        ∀ x ∈ u,
          compL2 (iterCovComp (I := I) frame chrH T N x) ≤
            Cpp * compL2 (iterCovComp (I := I) frame chrH gComp N x) + Cppp := by
  exact ⟨(aNConst r₀ N B Ctop KShi).1, (aNConst r₀ N B Ctop KShi).2,
    aNConst_fst_nonneg hB0 hCtop0 hKShi0,
    aNConst_snd_nonneg hB0 hCtop0 hKShi0,
    aN_component_bound hu frame chrH hframe hchrH N hN B hB0 Ctop KShi hKShi0⟩

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Ricci/Components.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/TimeRegularity.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology
open Bundle DifferentialGeometry.Tensor0SBundle


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
noncomputable def solutionMetricField
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (r : Real) :
    Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  Tensor0SBundle.metricTensorField (I := I) (S.family.metric r)

noncomputable def solutionRicField
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  CovariantDerivative.ricciSection (I := I) (M := M)
    (leviCivitaConnectionOfMetric (I := I) (S.family.metric t))
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) (S.family.metric t))

noncomputable def solutionEvolutionField
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  (-2 : Real) • solutionRicField (I := I) S t

omit [I.Boundaryless] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem solutionRicField_eq_ricciAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M) :
    (solutionRicField (I := I) S t) x = S.ricciAt t x := by
  have h := CovariantDerivative.ricciSection_apply (I := I) (M := M)
    (leviCivitaConnectionOfMetric (I := I) (S.family.metric t))
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) (S.family.metric t)) x
  exact h

omit [I.Boundaryless] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem solutionMetricDeriv
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    ∀ t ∈ D.regular, ∀ x : M, ∀ v : Fin 2 → TangentSpace I x,
      HasDerivWithinAt
        (fun r : Real => (solutionMetricField (I := I) S r) x v)
        ((solutionEvolutionField (I := I) S t) x v)
        D.carrier t := by
  intro t ht x v
  have heq := metric_derivWithin_eq_neg_two_ricci (I := I) S hS ⟨t, ht⟩ x (v 0) (v 1)
  have hvec : vec2 (I := I) (v 0) (v 1) = v := by
    funext i
    fin_cases i <;> simp [vec2]
  rw [hvec] at heq
  have hfun : (fun r : Real => (solutionMetricField (I := I) S r) x v)
      = fun s : Real => (S.family.metric s).inner x (v 0) (v 1) := by
    funext r
    exact Tensor0SBundle.metricTensorField_apply (I := I) (S.family.metric r) x v
  have hval : (solutionEvolutionField (I := I) S t) x v
      = (-2 : Real) * S.ricciAt t x v := by
    simp only [solutionEvolutionField]
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, solutionRicField_eq_ricciAt]
    rw [Tensor0SSpace.smul_apply]
    simp [smul_eq_mul]
  rw [hfun, hval]
  exact heq

omit [I.Boundaryless] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem solutionTower_hasDerivAt
    {D : RealTimeInterval}
    (gRef : SmoothRiemannianMetric I M)
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (N : ℕ)
    (hswap : ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ x₀ : M,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) D.carrier D.regular
        ({x₀} : Set M)
        (fun r p' => (covDerivOfField (I := I) gRef (solutionMetricField (I := I) S r) p) p'
          (fun a : Fin (p + 2) => V a p'))
        (fun r p' => (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) S r) p) p'
          (fun a : Fin (p + 2) => V a p'))) :
    ∀ p : ℕ, p ≤ N → ∀ t ∈ D.regular, ∀ x : M,
      ∀ v : Fin (p + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real =>
            (covDerivOfField (I := I) gRef (solutionMetricField (I := I) S r) p) x v)
          ((covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) S t) p) x v) t := by
  intro p hp t ht x v
  have h := covDerivOfField_eval_hasDerivWithinAt (I := I) gRef
    (fun r => solutionMetricField (I := I) S r)
    (fun t' => solutionEvolutionField (I := I) S t')
    D.carrier D.regular N
    (solutionMetricDeriv (I := I) S hS) hswap p hp t ht x v
  exact h.hasDerivAt (D.regular_mem_nhds ht)

omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem solutionTowerSwap_of_smooth
    {D : RealTimeInterval}
    (gRef : SmoothRiemannianMetric I M)
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (N : ℕ)
    (hSmooth : ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ t ∈ D.regular, ∀ x : M,
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun q : Real × M =>
          (covDerivOfField (I := I) gRef (solutionMetricField (I := I) S q.1) p) q.2
            (fun a : Fin (p + 2) => V a q.2)) (t, x))
    (hFdiff : ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ s ∈ D.carrier, ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M =>
          (covDerivOfField (I := I) gRef (solutionMetricField (I := I) S s) p) y
            (fun a : Fin (p + 2) => V a y)) x)
    (hFtdiff : ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ t ∈ D.regular, ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M =>
          (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) S t) p) y
            (fun a : Fin (p + 2) => V a y)) x) :
    ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ x₀ : M,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) D.carrier D.regular
        ({x₀} : Set M)
        (fun r p' => (covDerivOfField (I := I) gRef (solutionMetricField (I := I) S r) p) p'
          (fun a : Fin (p + 2) => V a p'))
        (fun r p' => (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) S r) p) p'
          (fun a : Fin (p + 2) => V a p')) :=
  covDerivOfField_swapRegularity (I := I) gRef
    (fun r => solutionMetricField (I := I) S r)
    (fun t => solutionEvolutionField (I := I) S t)
    D.carrier D.regular D.regular_subset
    (fun ht => D.regular_mem_nhds ht) N
    (solutionMetricDeriv (I := I) S hS) hSmooth hFdiff hFtdiff

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem solutionMetricJointAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t : Real} {x : M}
    (hDreg : D.regular ∈ 𝓝 t)
    (V : Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun q : Real × M =>
        (solutionMetricField (I := I) S q.1) q.2 (fun a : Fin 2 => V a q.2))
      (t, x) := by
  classical
  set e := trivializationAt E (TangentSpace I : M → Type _) x with he
  set b := Module.finBasis Real E with hb
  have hxe : x ∈ e.baseSet := by simp [he]
  have hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) (e.localFrame b) e.baseSet :=
    Bundle.Trivialization.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) e b
  have hcompOn := hS.smoothMetric.frameCompSmooth (e.localFrame b) hframe
  have hmemProd : (D.regular ×ˢ e.baseSet : Set (Real × M)) ∈ 𝓝 (t, x) :=
    prod_mem_nhds hDreg (e.open_baseSet.mem_nhds hxe)
  have hcompAt : ∀ i j, ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real)
      (∞ : WithTop ℕ∞)
      (fun q : Real × M =>
        (S.family.metric q.1).inner q.2 (e.localFrame b i q.2) (e.localFrame b j q.2))
      (t, x) := fun i j =>
    (hcompOn i j).contMDiffAt hmemProd
  have hcoeff : ∀ (a : Fin 2) i, ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun y : M => e.localFrameCoeff I b i y ((V a) y)) x := fun a i =>
    _root_.contMDiffAt_localFrameCoeff (I := I) b hxe
      ((V a).contMDiff.contMDiffAt) i
  have hsum : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun q : Real × M =>
        ∑ i, ∑ j,
          (e.localFrameCoeff I b i q.2 ((V 0) q.2)) *
            (e.localFrameCoeff I b j q.2 ((V 1) q.2)) *
            (S.family.metric q.1).inner q.2 (e.localFrame b i q.2)
              (e.localFrame b j q.2)) (t, x) := by
    refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
    exact (((hcoeff 0 i).comp (t, x) contMDiffAt_snd).mul
      ((hcoeff 1 j).comp (t, x) contMDiffAt_snd)).mul (hcompAt i j)
  refine hsum.congr_of_eventuallyEq ?_
  have hev0 := Bundle.Trivialization.eventually_eq_localFrame_sum_coeff_smul
    (I := I) e b (s := fun y => (V 0) y) hxe
  have hev1 := Bundle.Trivialization.eventually_eq_localFrame_sum_coeff_smul
    (I := I) e b (s := fun y => (V 1) y) hxe
  have hev : ∀ᶠ q : Real × M in 𝓝 (t, x),
      ((V 0) q.2 = ∑ i, e.localFrameCoeff I b i q.2 ((V 0) q.2) • e.localFrame b i q.2) ∧
      ((V 1) q.2 = ∑ i, e.localFrameCoeff I b i q.2 ((V 1) q.2) • e.localFrame b i q.2) :=
    (continuous_snd.tendsto (t, x)).eventually (hev0.and hev1)
  filter_upwards [hev] with q hq
  have h0 := hq.1
  have h1 := hq.2
  have happ : (solutionMetricField (I := I) S q.1) q.2 (fun a : Fin 2 => V a q.2)
      = (S.family.metric q.1).inner q.2 ((V 0) q.2) ((V 1) q.2) :=
    Tensor0SBundle.metricTensorField_apply (I := I) (S.family.metric q.1) q.2 _
  have hexp : (S.family.metric q.1).inner q.2 ((V 0) q.2) ((V 1) q.2)
      = (S.family.metric q.1).inner q.2
          (∑ i, (Trivialization.localFrameCoeff I e b i q.2) ((V 0) q.2)
            • e.localFrame b i q.2)
          (∑ j, (Trivialization.localFrameCoeff I e b j q.2) ((V 1) q.2)
            • e.localFrame b j q.2) := by
    rw [← h0, ← h1]
  rw [happ, hexp]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem solutionTowerSwap_of_joint
    {D : RealTimeInterval}
    (gRef : SmoothRiemannianMetric I M)
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (N : ℕ)
    (hSmooth : ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ t ∈ D.regular, ∀ x : M,
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun q : Real × M =>
          (covDerivOfField (I := I) gRef (solutionMetricField (I := I) S q.1) p) q.2
            (fun a : Fin (p + 2) => V a q.2)) (t, x)) :
    ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ x₀ : M,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) D.carrier D.regular
        ({x₀} : Set M)
        (fun r p' => (covDerivOfField (I := I) gRef (solutionMetricField (I := I) S r) p) p'
          (fun a : Fin (p + 2) => V a p'))
        (fun r p' => (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) S r) p) p'
          (fun a : Fin (p + 2) => V a p')) :=
  solutionTowerSwap_of_smooth (I := I) gRef S hS N hSmooth
    (fun p _ V s _ x =>
      covDerivOfField_eval_mdiffAt (I := I) gRef (solutionMetricField (I := I) S s) p V x)
    (fun p _ V t _ x =>
      covDerivOfField_eval_mdiffAt (I := I) gRef (solutionEvolutionField (I := I) S t) p V x)

omit [SigmaCompactSpace M] in
theorem solutionTowerSwap_regularity
    {D : RealTimeInterval}
    (gRef : SmoothRiemannianMetric I M)
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (N : ℕ)
    (hDreg : ∀ {t : Real}, t ∈ D.regular → D.regular ∈ 𝓝 t) :
    ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ x₀ : M,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) D.carrier D.regular
        ({x₀} : Set M)
        (fun r p' => (covDerivOfField (I := I) gRef (solutionMetricField (I := I) S r) p) p'
          (fun a : Fin (p + 2) => V a p'))
        (fun r p' => (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) S r) p) p'
          (fun a : Fin (p + 2) => V a p')) :=
  solutionTowerSwap_of_joint (I := I) gRef S hS N
    (fun p _ V _t ht _x =>
      (covDerivOfField_eval_contMDiffAt (I := I) gRef
        (fun r => solutionMetricField (I := I) S r)
        (fun W => solutionMetricJointAt (I := I) S hS (hDreg ht) W)
        p V).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/TimeRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Ricci/Tower.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology
open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem normSq0S_nonneg'
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : Tensor0SBundle.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    0 ≤ Tensor0SBundle.normSq0S (I := I) g x s A := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) g x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h i j
  rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv A]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Module.Finite ℝ E] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [IsManifold I 1 M] [I.Boundaryless] [IsManifold I 2 M]
    [SigmaCompactSpace M] in
private theorem mcdNorm_eq_at
    [Module.Finite ℝ E]
    (h gRef : SmoothRiemannianMetric I M) (N : Nat) (x : M) :
    metricCovDerivNorm (I := I) N h gRef x =
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
        (iterCov (I := I) gRef 2
          (Tensor0SBundle.metricTensorField (I := I) h) N x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) gRef x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) gRef x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i j
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h' i j
  exact metricCovDerivNorm_eq_iterCov (I := I) h gRef N basis hinv

noncomputable def ricCovTower
    (g gRef : SmoothRiemannianMetric I M) (s : Nat) :
    Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (2 + s) :=
  iterCov (I := I) gRef 2
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
      (I := I) (M := M)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)) s

def MovingShiBoundOn
    (U : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (N : Nat) (KShi : Real) : Prop :=
  forall s : Nat, s <= N -> forall i : Nat,
    forall t : Real, t ∈ Set.Icc β ψ -> forall x : M, x ∈ U ->
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) (gSeq i t) x (2 + s)
          (ricCovTower (I := I) (gSeq i t) (gSeq i t) s x)) <= KShi

private noncomputable def ricKg (N : Nat) (Cg : Nat → Real) : Real :=
  ∑ j ∈ Finset.range N, 2 ^ (2 + j) * max (Cg j) 0

private noncomputable def ricInvC (d : Nat) (Bmax : Real) : Real :=
  Real.sqrt d * (2 * Bmax)

private noncomputable def ricShiC (N : Nat) (Bmax KShi : Real) : Real :=
  2 ^ (2 + N) * Bmax ^ (2 + N) * KShi

private noncomputable def ricCL
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) : Real :=
  inverseContractionAffineRecurrenceConstant (ricInvC d Bmax) (3 / 2) (ricKg N Cg) c

private noncomputable def ricDBound
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) : Real :=
  ricCL d N Bmax Cg c * (1 + ricKg N Cg)

private noncomputable def ricCompC
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real) : Real × Real :=
  aNConst 2 N (ricDBound d N Bmax Cg)
    (ricCL d N Bmax Cg (N - 1)) (ricShiC N Bmax KShi)

private noncomputable def ricFrameC (d : Nat) : Real :=
  (3 / 2) * ((d : Real) + 1)

structure RicTowerCoeffs where
  slope : Real
  offset : Real

noncomputable def ricTowerCoeffs
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real) :
    RicTowerCoeffs :=
  { slope := ricFrameC d ^ (2 + N) *
      (ricCompC d N Bmax Cg KShi).1 * 2 ^ (2 + N)
    offset := ricFrameC d ^ (2 + N) *
      (ricCompC d N Bmax Cg KShi).2 }

private theorem ricKg_nonneg (N : Nat) (Cg : Nat → Real) :
    0 ≤ ricKg N Cg := by
  exact Finset.sum_nonneg fun j _ => by positivity

private theorem ricShiC_nonneg
    {N : Nat} {Bmax KShi : Real} (hBmax1 : 1 ≤ Bmax) (hKShi0 : 0 ≤ KShi) :
    0 ≤ ricShiC N Bmax KShi := by
  unfold ricShiC
  positivity

private theorem ricCL_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) :
    0 ≤ ricCL d N Bmax Cg c :=
  inverse_contraction_affine_recurrence_constant_nonneg _ _ _ _

private theorem ricDBound_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) :
    0 ≤ ricDBound d N Bmax Cg c := by
  exact mul_nonneg (ricCL_nonneg d N Bmax Cg c)
    (by linarith [ricKg_nonneg N Cg])

private theorem ricCompC_fst_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real)
    (hBmax1 : 1 ≤ Bmax) (hKShi0 : 0 ≤ KShi) :
    0 ≤ (ricCompC d N Bmax Cg KShi).1 :=
  aNConst_fst_nonneg (fun c => ricDBound_nonneg d N Bmax Cg c)
    (ricCL_nonneg d N Bmax Cg (N - 1))
    (ricShiC_nonneg hBmax1 hKShi0)

private theorem ricCompC_snd_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real)
    (hBmax1 : 1 ≤ Bmax) (hKShi0 : 0 ≤ KShi) :
    0 ≤ (ricCompC d N Bmax Cg KShi).2 :=
  aNConst_snd_nonneg (fun c => ricDBound_nonneg d N Bmax Cg c)
    (ricCL_nonneg d N Bmax Cg (N - 1))
    (ricShiC_nonneg hBmax1 hKShi0)

theorem ricCoeffs_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real)
    (hBmax1 : 1 ≤ Bmax) (hKShi0 : 0 ≤ KShi) :
    0 ≤ (ricTowerCoeffs d N Bmax Cg KShi).slope ∧
      0 ≤ (ricTowerCoeffs d N Bmax Cg KShi).offset := by
  have hComp1 := ricCompC_fst_nonneg d N Bmax Cg KShi hBmax1 hKShi0
  have hComp2 := ricCompC_snd_nonneg d N Bmax Cg KShi hBmax1 hKShi0
  have hFrame : 0 ≤ ricFrameC d := by
    unfold ricFrameC
    positivity
  change
    0 ≤ ricFrameC d ^ (2 + N) * (ricCompC d N Bmax Cg KShi).1 * 2 ^ (2 + N) ∧
      0 ≤ ricFrameC d ^ (2 + N) * (ricCompC d N Bmax Cg KShi).2
  exact ⟨mul_nonneg (mul_nonneg (pow_nonneg hFrame _) hComp1) (by positivity),
    mul_nonneg (pow_nonneg hFrame _) hComp2⟩

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem perDomain_bound
    [Module.Finite ℝ E]
    (gRef : SmoothRiemannianMetric I M)
    (e₀ : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e₀]
    (basisE : Module.Basis (Fin (Module.finrank Real E)) Real E)
    {w : Set M} (hwopen : IsOpen w) (hwsub : w ⊆ e₀.baseSet)
    (eps : Real) (heps0 : 0 ≤ eps)
    (hepsSm : (Fintype.card (Fin (Module.finrank Real E)) : Real) * eps ≤ 1 / 2)
    (hGnear : ∀ z ∈ w, ∀ i j : Fin (Module.finrank Real E),
      |gramE (I := I) e₀ gRef basisE z i j - (if i = j then 1 else 0)| ≤ eps)
    (hFwd : ∀ z, ∀ hz : z ∈ e₀.baseSet, z ∈ w →
      ∀ (s : ℕ) (A : Tensor0SBundle.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) s z),
        (∑ I0 : Fin s → Fin (Module.finrank Real E),
          Tensor0SBundle.component0S (I := I)
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).toBasisAt hz) A I0 ^ 2) ≤
          2 ^ s * Tensor0SBundle.normSq0S (I := I) gRef z s A)
    (N : ℕ) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : ℕ → Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi) :
      ∀ g : SmoothRiemannianMetric I M,
        (∀ z ∈ w, ∀ v : TangentSpace I z,
          Bmax⁻¹ * gRef.inner z v v ≤ g.inner z v v ∧
          Bmax⁻¹ * g.inner z v v ≤ gRef.inner z v v ∧
          gRef.inner z v v ≤ Bmax * g.inner z v v) →
        (∀ z ∈ w, ∀ j : ℕ, 1 ≤ j → j < N →
          metricCovDerivNorm (I := I) j g gRef z ≤ Cg j) →
        (∀ z ∈ w, ∀ s : ℕ, s ≤ N →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
            (iterCov (I := I) g 2
              (CovariantDerivative.ricciSection (I := I) (M := M)
                (leviCivitaConnectionOfMetric (I := I) g)
                (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                  (I := I) (M := M) g)) s z)) ≤ KShi) →
        ∀ x ∈ w,
          compL2 (iterCovComp (I := I)
              (fun a y' => e₀.localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => e₀.localFrame basisE a y'')
                ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I)
                (CovariantDerivative.ricciSection (I := I) (M := M)
                  (leviCivitaConnectionOfMetric (I := I) g)
                  (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                    (I := I) (M := M) g))
                (fun a y' => e₀.localFrame basisE a y')) N x) ≤
            (ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 *
              compL2 (iterCovComp (I := I)
              (fun a y' => e₀.localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => e₀.localFrame basisE a y'')
                ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I) (metricTensorField (I := I) g)
                (fun a y' => e₀.localFrame basisE a y')) N x) +
              (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2 := by
  classical
  have hBmax0 : (0 : Real) < Bmax := lt_of_lt_of_le one_pos hBmax1
  have hKg0 : 0 ≤ ricKg N Cg := ricKg_nonneg N Cg
  have hKShiC0 : 0 ≤ ricShiC N Bmax KShi :=
    ricShiC_nonneg hBmax1 hKShi0
  have hCLb := fun c : ℕ => connection_difference_component_bound_in_frame (I := I) hwopen gRef
    (fun a y' => e₀.localFrame basisE a y')
    ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub)
    (fun d => (frame_e_mdiffOn e₀ basisE d).mono hwsub)
    (fun d i j => ((lcChrist_e_mdiffOn e₀ gRef basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j))
    (ricInvC (Module.finrank Real E) Bmax) (ricKg N Cg) c
  have hCL0 := fun c : ℕ =>
    ricCL_nonneg (Module.finrank Real E) N Bmax Cg c
  have haN := aN_component_bound (r₀ := 2) (rg := 2) (I := I) hwopen
    (fun a y' => e₀.localFrame basisE a y')
    (fun y' => christoffelSymbolInFrame
      (leviCivitaConnectionOfMetric (I := I) gRef)
      (fun a y'' => e₀.localFrame basisE a y'')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
    (fun d => (frame_e_mdiffOn e₀ basisE d).mono hwsub)
    (fun d i j => ((lcChrist_e_mdiffOn e₀ gRef basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j))
    N hN (ricDBound (Module.finrank Real E) N Bmax Cg)
    (fun c => ricDBound_nonneg (Module.finrank Real E) N Bmax Cg c)
    (ricCL (Module.finrank Real E) N Bmax Cg (N - 1))
    (ricShiC N Bmax KShi) hKShiC0
  intro g hequivW hmcd hShiPt x hx
  have hchrGw : ∀ d i j : Fin (Module.finrank Real E), ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelSymbolInFrame
        (leviCivitaConnectionOfMetric (I := I) g)
        (fun a y'' => e₀.localFrame basisE a y'')
        ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y d i j) w :=
    fun d i j => ((lcChrist_e_mdiffOn e₀ g basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) g)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j)
  have hgsmW := fun k => (gCompField_mdiffOn e₀ g basisE k).mono hwsub
  have hRicSmW := fun k => (ricCompField_mdiffOn e₀ g basisE k).mono hwsub
  have hGinvW : ∀ z ∈ w, compL2 (ginvCompField (I := I) e₀ g basisE z) ≤
      ricInvC (Module.finrank Real E) Bmax := by
    intro z hz
    simpa only [ricInvC, Fintype.card_fin] using
      movingGinv_le (I := I) e₀ g gRef basisE Bmax hBmax0
        (fun v => (hequivW z hz v).1) eps heps0 hepsSm (fun i j => hGnear z hz i j)
  have hinvW : ∀ z ∈ w, ∀ c e : Fin (Module.finrank Real E),
      (∑ l, frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y') z
          (Fin.snoc (fun _ : Fin 1 => l) c) *
        ginvCompField (I := I) e₀ g basisE z (Fin.snoc (fun _ : Fin 1 => e) l)) =
      if c = e then 1 else 0 :=
    fun z hz c e => ginv_hinv (I := I) e₀ g basisE (hwsub hz) c e
  have hgB : ∀ z ∈ w, ∀ j : ℕ, 1 ≤ j → j ≤ N - 1 →
      compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) j z) ≤ ricKg N Cg := by
    intro z hz j h1 hjN
    have htow := compL2_tower_le (I := I) gRef gRef
      (Tensor0SBundle.metricTensorField (I := I) g)
      (fun a y' => e₀.localFrame basisE a y')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) hwopen hz
      (fun s A => hFwd z (hwsub hz) hz s A) j
    have hmc := mcdNorm_eq_at (I := I) g gRef j z
    have hcg := hmcd z hz j h1 (by omega)
    have hKgterm : (2 : Real) ^ (2 + j) * max (Cg j) 0 ≤ ricKg N Cg := by
      rw [ricKg]
      exact Finset.single_le_sum
        (f := fun j' => (2 : Real) ^ (2 + j') * max (Cg j') 0)
        (fun j' _ => by positivity) (Finset.mem_range.mpr (by omega))
    have h2p : (0 : Real) ≤ 2 ^ (2 + j) := by positivity
    calc compL2 (iterCovComp (I := I)
          (fun a y' => e₀.localFrame basisE a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (frameComp0S (I := I) (metricTensorField (I := I) g)
            (fun a y' => e₀.localFrame basisE a y')) j z)
        ≤ 2 ^ (2 + j) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + j)
            (iterCov (I := I) gRef 2
              (Tensor0SBundle.metricTensorField (I := I) g) j z)) := htow
      _ = 2 ^ (2 + j) * metricCovDerivNorm (I := I) j g gRef z := by rw [hmc]
      _ ≤ 2 ^ (2 + j) * max (Cg j) 0 :=
          mul_le_mul_of_nonneg_left (le_trans hcg (le_max_left _ _)) h2p
      _ ≤ ricKg N Cg := hKgterm
  have hDlow : ∀ c : ℕ, c < N - 1 → ∀ z ∈ w,
      compL2 (iterCovCompU (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (christoffelDifferenceField
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')) c z) ≤
      ricDBound (Module.finrank Real E) N Bmax Cg c := by
    intro c hc z hz
    have h := hCLb c g hchrGw hgsmW (ginvCompField (I := I) e₀ g basisE)
      hinvW hGinvW (fun z' hz' j h1 h2 => hgB z' hz' j h1 (by omega)) z hz
    have hg := hgB z hz (c + 1) (by omega) (by omega)
    have hnn : (0 : Real) ≤ compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) (c + 1) z) := compL2_nonneg _
    rw [ricDBound, ricCL]
    exact h.trans
      (mul_le_mul_of_nonneg_left (by nlinarith [hg]) (hCL0 c))
  have hDtop : ∀ z ∈ w,
      compL2 (iterCovCompU (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (christoffelDifferenceField
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')) (N - 1) z) ≤
      ricCL (Module.finrank Real E) N Bmax Cg (N - 1) *
        (1 + compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) N z)) := by
    intro z hz
    have h := hCLb (N - 1) g hchrGw hgsmW (ginvCompField (I := I) e₀ g basisE)
      hinvW hGinvW (fun z' hz' j h1 h2 => hgB z' hz' j h1 h2) z hz
    rw [show N - 1 + 1 = N from by omega] at h
    simpa only [ricCL] using h
  have hShiComp : ∀ z ∈ w, ∀ s : ℕ, s ≤ N →
      compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) g)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I)
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnectionOfMetric (I := I) g)
            (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g))
          (fun a y' => e₀.localFrame basisE a y')) s z) ≤ ricShiC N Bmax KShi := by
    intro z hz s hsN
    have htow := compL2_tower_le (I := I) g gRef
      (CovariantDerivative.ricciSection (I := I) (M := M)
        (leviCivitaConnectionOfMetric (I := I) g)
        (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g))
      (fun a y' => e₀.localFrame basisE a y')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) hwopen hz
      (fun s' A => hFwd z (hwsub hz) hz s' A) s
    have hswap := (Tensor0SBundle.normSq0S_le_of_metric_equiv (I := I) g gRef z (2 + s)
      hBmax1 (fun v => ⟨(hequivW z hz v).2.1, (hequivW z hz v).2.2⟩)
      (iterCov (I := I) g 2
        (CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnectionOfMetric (I := I) g)
          (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) g)) s z)).2
    rw [zpow_natCast] at hswap
    have hnn := normSq0S_nonneg' (I := I) g z (2 + s)
      (iterCov (I := I) g 2
        (CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnectionOfMetric (I := I) g)
          (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) g)) s z)
    have hsqv := hShiPt z hz s hsN
    have hval : Tensor0SBundle.normSq0S (I := I) g z (2 + s)
        (iterCov (I := I) g 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnectionOfMetric (I := I) g)
            (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g)) s z) ≤ KShi ^ 2 := by
      calc Tensor0SBundle.normSq0S (I := I) g z (2 + s)
            (iterCov (I := I) g 2
              (CovariantDerivative.ricciSection (I := I) (M := M)
                (leviCivitaConnectionOfMetric (I := I) g)
                (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                  (I := I) (M := M) g)) s z)
          = Real.sqrt (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
              (iterCov (I := I) g 2
                (CovariantDerivative.ricciSection (I := I) (M := M)
                  (leviCivitaConnectionOfMetric (I := I) g)
                  (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                    (I := I) (M := M) g)) s z)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ KShi ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqv 2
    have hBp : (0 : Real) ≤ Bmax ^ (2 + s) := by positivity
    have hgRefBound : Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
        (iterCov (I := I) g 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnectionOfMetric (I := I) g)
            (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g)) s z) ≤ Bmax ^ (2 + s) * KShi ^ 2 :=
      le_trans hswap (mul_le_mul_of_nonneg_left hval hBp)
    have hsqrtBound : Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
        (iterCov (I := I) g 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnectionOfMetric (I := I) g)
            (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g)) s z)) ≤ Bmax ^ (2 + s) * KShi := by
      calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
            (iterCov (I := I) g 2
              (CovariantDerivative.ricciSection (I := I) (M := M)
                (leviCivitaConnectionOfMetric (I := I) g)
                (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                  (I := I) (M := M) g)) s z))
          ≤ Real.sqrt (Bmax ^ (2 + s) * KShi ^ 2) := Real.sqrt_le_sqrt hgRefBound
        _ = Real.sqrt (Bmax ^ (2 + s)) * Real.sqrt (KShi ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (Bmax ^ (2 + s)) * KShi := by
            rw [Real.sqrt_sq hKShi0]
        _ ≤ Bmax ^ (2 + s) * KShi := by
            refine mul_le_mul_of_nonneg_right ?_ hKShi0
            have h2 : (Bmax ^ (2 + s)) ≤ (Bmax ^ (2 + s)) ^ 2 := by
              have h1 : (1 : Real) ≤ Bmax ^ (2 + s) := one_le_pow₀ hBmax1
              nlinarith
            calc Real.sqrt (Bmax ^ (2 + s))
                ≤ Real.sqrt ((Bmax ^ (2 + s)) ^ 2) := Real.sqrt_le_sqrt h2
              _ = Bmax ^ (2 + s) := Real.sqrt_sq (by positivity)
    have h2mono : (2 : Real) ^ (2 + s) ≤ 2 ^ (2 + N) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hBmono : Bmax ^ (2 + s) ≤ Bmax ^ (2 + N) :=
      pow_le_pow_right₀ hBmax1 (by omega)
    calc compL2 (iterCovComp (I := I)
          (fun a y' => e₀.localFrame basisE a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (frameComp0S (I := I)
            (CovariantDerivative.ricciSection (I := I) (M := M)
              (leviCivitaConnectionOfMetric (I := I) g)
              (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                (I := I) (M := M) g))
            (fun a y' => e₀.localFrame basisE a y')) s z)
        ≤ 2 ^ (2 + s) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
            (iterCov (I := I) g 2
              (CovariantDerivative.ricciSection (I := I) (M := M)
                (leviCivitaConnectionOfMetric (I := I) g)
                (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                  (I := I) (M := M) g)) s z)) := htow
      _ ≤ 2 ^ (2 + s) * (Bmax ^ (2 + s) * KShi) :=
          mul_le_mul_of_nonneg_left hsqrtBound (by positivity)
      _ ≤ 2 ^ (2 + N) * (Bmax ^ (2 + N) * KShi) := by
          have hb : Bmax ^ (2 + s) * KShi ≤ Bmax ^ (2 + N) * KShi :=
            mul_le_mul_of_nonneg_right hBmono hKShi0
          have hnn2 : (0 : Real) ≤ Bmax ^ (2 + s) * KShi := by positivity
          calc (2 : Real) ^ (2 + s) * (Bmax ^ (2 + s) * KShi)
              ≤ 2 ^ (2 + N) * (Bmax ^ (2 + s) * KShi) :=
                mul_le_mul_of_nonneg_right h2mono hnn2
            _ ≤ 2 ^ (2 + N) * (Bmax ^ (2 + N) * KShi) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ricShiC N Bmax KShi := by rw [ricShiC]; ring
  exact haN
    (fun y' => christoffelSymbolInFrame
      (leviCivitaConnectionOfMetric (I := I) g)
      (fun a y'' => e₀.localFrame basisE a y'')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
    hchrGw
    (frameComp0S (I := I)
      (CovariantDerivative.ricciSection (I := I) (M := M)
        (leviCivitaConnectionOfMetric (I := I) g)
        (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g))
      (fun a y' => e₀.localFrame basisE a y'))
    hRicSmW hDlow
    (frameComp0S (I := I) (metricTensorField (I := I) g)
      (fun a y' => e₀.localFrame basisE a y'))
    hDtop hShiComp x hx

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_tower_on
    [Module.Finite ℝ E]
    {U : Set M} (hU : IsOpen U)
    (gRef g : SmoothRiemannianMetric I M)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat → Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hequiv : MetricUniformEquivalentOn (I := I) U gRef g Bmax)
    (hBprev : ∀ r : Nat, 1 ≤ r → r < N → ∀ x ∈ U,
      metricCovDerivNorm (I := I) r g gRef x ≤ Cg r)
    (hShi : ∀ s : Nat, s ≤ N → ∀ x ∈ U,
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) g x (2 + s)
          (ricCovTower (I := I) g g s x)) ≤ KShi) :
    ∀ x ∈ U,
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
          (ricCovTower (I := I) g gRef N x)) ≤
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope *
            metricCovDerivNorm (I := I) N g gRef x +
          (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset := by
  classical
  intro x hxU
  obtain ⟨basisE, u', eps, hopen, hxu, hsubB, heps0, hepsSm, hGnear,
      _hON, hFwd, hRev⟩ := exists_goodFrame_compBound (I := I) gRef x
  have hwopen : IsOpen (u' ∩ U) := hopen.inter hU
  have hxw : x ∈ u' ∩ U := ⟨hxu, hxU⟩
  have hwsub : u' ∩ U ⊆
      (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    Set.inter_subset_left.trans hsubB
  have hequivSymm := metricUniformEquivalentOn_symm (I := I) hequiv
  have hpack : ∀ z ∈ u' ∩ U, ∀ v : TangentSpace I z,
      Bmax⁻¹ * gRef.inner z v v ≤ g.inner z v v ∧
      Bmax⁻¹ * g.inner z v v ≤ gRef.inner z v v ∧
      gRef.inner z v v ≤ Bmax * g.inner z v v := by
    intro z hz v
    exact ⟨(hequiv.2 z hz.2 v).1, (hequivSymm.2 z hz.2 v).1,
      (hequivSymm.2 z hz.2 v).2⟩
  have hmcdW : ∀ z ∈ u' ∩ U, ∀ j : Nat, 1 ≤ j → j < N →
      metricCovDerivNorm (I := I) j g gRef z ≤ Cg j :=
    fun z hz j h1 hj => hBprev j h1 hj z hz.2
  have hShiW : ∀ z ∈ u' ∩ U, ∀ s : Nat, s ≤ N →
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
          (iterCov (I := I) g 2
            (CovariantDerivative.ricciSection (I := I) (M := M)
              (leviCivitaConnectionOfMetric (I := I) g)
              (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                (I := I) (M := M) g)) s z)) ≤ KShi := by
    intro z hz s hs
    simpa only [ricCovTower] using hShi s hs z hz.2
  have hAN := perDomain_bound (I := I) gRef
    (trivializationAt E (TangentSpace I : M → Type _) x) basisE
    hwopen hwsub eps heps0 hepsSm
    (fun z hz i j => hGnear z hz.1 i j)
    (fun z hz hzw s A => hFwd z hz hzw.1 s A)
    N hN Bmax hBmax1 Cg KShi hKShi0 g hpack hmcdW hShiW x hxw
  have hxbase : x ∈
      (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    hsubB hxu
  have hCu1 : (1 : Real) ≤ ricFrameC (Module.finrank Real E) := by
    unfold ricFrameC
    have hd0 : (0 : Real) ≤ Module.finrank Real E := Nat.cast_nonneg _
    nlinarith
  have hCuP0 : (0 : Real) ≤ ricFrameC (Module.finrank Real E) ^ (2 + N) := by
    positivity
  have hframeBase :=
    (trivializationAt E (TangentSpace I : M → Type _) x)
      |>.isLocalFrameOn_localFrame_baseSet I 1 basisE
  have hframeW := hframeBase.mono hwsub
  have hLHS := sqrt_tower_le_compL2 (I := I) gRef
    (CovariantDerivative.ricciSection (I := I) (M := M)
      (leviCivitaConnectionOfMetric (I := I) g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g))
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x).localFrame
      basisE a y')
    hframeW
    hwopen hxw (ricFrameC (Module.finrank Real E)) hCu1
    (fun s A => by
      have hsum :
          (∑ I0, Tensor0SBundle.component0S (I := I)
            (hframeW.toBasisAt hxw) A I0 ^ 2) =
            ∑ I0, Tensor0SBundle.component0S (I := I)
              (hframeBase.toBasisAt hxbase) A I0 ^ 2 := by
        apply Finset.sum_congr rfl
        intro I0 _
        congr 1
      rw [ricFrameC, hsum]
      simpa only [Fintype.card_fin] using hRev x hxbase hxu s A) N
  have hRHS := compL2_tower_le (I := I) gRef gRef
    (Tensor0SBundle.metricTensorField (I := I) g)
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x).localFrame
      basisE a y')
    (((trivializationAt E (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
      I 1 basisE).mono hwsub)
    hwopen hxw (fun s A => hFwd x hxbase hxu s A) N
  have hmc := mcdNorm_eq_at (I := I) g gRef N x
  have hComp0 :
      0 ≤ (ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 :=
    ricCompC_fst_nonneg (Module.finrank Real E) N Bmax Cg KShi hBmax1 hKShi0
  calc
    Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
          (ricCovTower (I := I) g gRef N x))
        ≤ ricFrameC (Module.finrank Real E) ^ (2 + N) *
            compL2 (iterCovComp (I := I)
              (fun a y' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y'')
                (((trivializationAt E
                  (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                    I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I)
                (CovariantDerivative.ricciSection (I := I) (M := M)
                  (leviCivitaConnectionOfMetric (I := I) g)
                  (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                    (I := I) (M := M) g))
                (fun a y' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x) := hLHS
    _ ≤ ricFrameC (Module.finrank Real E) ^ (2 + N) *
          ((ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 *
              compL2 (iterCovComp (I := I)
                (fun a y' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y')
                (fun y' => christoffelSymbolInFrame
                  (leviCivitaConnectionOfMetric (I := I) gRef)
                  (fun a y'' => (trivializationAt E
                    (TangentSpace I : M → Type _) x).localFrame basisE a y'')
                  (((trivializationAt E
                    (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                      I 1 basisE).mono hwsub) y')
                (frameComp0S (I := I) (metricTensorField (I := I) g)
                  (fun a y' => (trivializationAt E
                    (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x) +
            (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2) :=
      mul_le_mul_of_nonneg_left hAN hCuP0
    _ ≤ ricFrameC (Module.finrank Real E) ^ (2 + N) *
          ((ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 *
              (2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x) +
            (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2) := by
      refine mul_le_mul_of_nonneg_left ?_ hCuP0
      refine add_le_add ?_ le_rfl
      refine mul_le_mul_of_nonneg_left ?_ hComp0
      calc
        compL2 (iterCovComp (I := I)
            (fun a y' => (trivializationAt E
              (TangentSpace I : M → Type _) x).localFrame basisE a y')
            (fun y' => christoffelSymbolInFrame
              (leviCivitaConnectionOfMetric (I := I) gRef)
              (fun a y'' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y'')
              (((trivializationAt E
                (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                  I 1 basisE).mono hwsub) y')
            (frameComp0S (I := I) (metricTensorField (I := I) g)
              (fun a y' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x)
            ≤ 2 ^ (2 + N) *
                Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
                  (iterCov (I := I) gRef 2
                    (Tensor0SBundle.metricTensorField (I := I) g) N x)) := hRHS
        _ = 2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x := by
          rw [hmc]
    _ = (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope *
          metricCovDerivNorm (I := I) N g gRef x +
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset := by
      change
        ricFrameC (Module.finrank Real E) ^ (2 + N) *
            ((ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 *
                (2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x) +
              (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2) =
          (ricFrameC (Module.finrank Real E) ^ (2 + N) *
              (ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 * 2 ^ (2 + N)) *
              metricCovDerivNorm (I := I) N g gRef x +
            ricFrameC (Module.finrank Real E) ^ (2 + N) *
              (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2
      ring

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem ric_tower_const
    [Module.Finite ℝ E]
    {K U : Set M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat -> Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi) :
    exists Cpp Cppp : Real, 0 <= Cpp ∧ 0 <= Cppp ∧
      forall {β ψ : Real}
        {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
        (B : Real -> Real)
        (_hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
        (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
        (_hBprev : forall r : Nat, 1 <= r -> r < N ->
          MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
        (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi),
        forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
          forall x : M, x ∈ K ->
            Real.sqrt
              (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
                (ricCovTower (I := I) (gSeq i t) gRef N x)) <=
              Cpp * metricCovDerivNorm (I := I) N (gSeq i t) gRef x + Cppp := by
  classical
  choose basisE u' eps hopen hxu hsubB heps0 hepsSm hGnear hON hFwd hRev using
    fun x : M => exists_goodFrame_compBound (I := I) gRef x
  obtain ⟨tF, htF⟩ := hKc.elim_finite_subcover (fun x : M => u' x ∩ U)
    (fun x => (hopen x).inter hU)
    (fun z hz => Set.mem_iUnion.mpr ⟨z, ⟨hxu z, hKU hz⟩⟩)
  let Cpp' : M → Real :=
    fun _ => (ricCompC (Module.finrank Real E) N Bmax Cg KShi).1
  let Cppp' : M → Real :=
    fun _ => (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2
  have hpp0 : ∀ x₀ : M, 0 ≤ Cpp' x₀ := fun _ =>
    ricCompC_fst_nonneg (Module.finrank Real E) N Bmax Cg KShi hBmax1 hKShi0
  have hppp0 : ∀ x₀ : M, 0 ≤ Cppp' x₀ := fun _ =>
    ricCompC_snd_nonneg (Module.finrank Real E) N Bmax Cg KShi hBmax1 hKShi0
  have hPDb := fun x₀ : M => perDomain_bound (I := I) gRef
    (trivializationAt E (TangentSpace I : M → Type _) x₀) (basisE x₀)
    ((hopen x₀).inter hU)
    ((Set.inter_subset_left).trans (hsubB x₀))
    (eps x₀) (heps0 x₀) (hepsSm x₀)
    (fun z hz i j => hGnear x₀ z hz.1 i j)
    (fun z hz hzw s A => hFwd x₀ z hz hzw.1 s A)
    N hN Bmax hBmax1 Cg KShi hKShi0
  set Cu : Real :=
    (3 / 2) * ((Fintype.card (Fin (Module.finrank Real E)) : Real) + 1) with hCudef
  have hCu1 : (1 : Real) ≤ Cu := by
    rw [hCudef]
    have hc0 : (0 : Real) ≤ (Fintype.card (Fin (Module.finrank Real E)) : Real) :=
      Nat.cast_nonneg _
    nlinarith
  have hCuP0 : (0 : Real) ≤ Cu ^ (2 + N) := by positivity
  set CppF : Real := ∑ x₀ ∈ tF, Cu ^ (2 + N) * Cpp' x₀ * 2 ^ (2 + N) with hCppFdef
  set CpppF : Real := ∑ x₀ ∈ tF, Cu ^ (2 + N) * Cppp' x₀ with hCpppFdef
  have hCppF0 : 0 ≤ CppF := Finset.sum_nonneg fun x₀ _ =>
    mul_nonneg (mul_nonneg hCuP0 (hpp0 x₀)) (by positivity)
  have hCpppF0 : 0 ≤ CpppF := Finset.sum_nonneg fun x₀ _ =>
    mul_nonneg hCuP0 (hppp0 x₀)
  refine ⟨CppF, CpppF, hCppF0, hCpppF0, ?_⟩
  intro β ψ gSeq B hequiv hBmax hBprev hShi i t ht x hxK
  have hxcov := htF hxK
  rw [Set.mem_iUnion₂] at hxcov
  obtain ⟨x₀, hx₀F, hxw⟩ := hxcov
  have hequivIt := hequiv i t ht
  have hBt1 : (1 : Real) ≤ B t := hequivIt.1
  have hBtBm : B t ≤ Bmax := hBmax t ht
  have hBt0 : (0 : Real) < B t := lt_of_lt_of_le one_pos hBt1
  have hBm0 : (0 : Real) < Bmax := lt_of_lt_of_le one_pos hBmax1
  have hpack : ∀ z ∈ (u' x₀ ∩ U), ∀ v : TangentSpace I z,
      Bmax⁻¹ * gRef.inner z v v ≤ (gSeq i t).inner z v v ∧
      Bmax⁻¹ * (gSeq i t).inner z v v ≤ gRef.inner z v v ∧
      gRef.inner z v v ≤ Bmax * (gSeq i t).inner z v v := by
    intro z hz v
    have h2 := hequivIt.2 z hz.2 v
    have hgr0 : 0 ≤ gRef.inner z v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (gRef.pos z v hv).le
    have hg0 : 0 ≤ (gSeq i t).inner z v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((gSeq i t).pos z v hv).le
    have hinvBB : Bmax⁻¹ ≤ (B t)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le hBt0 hBtBm
    refine ⟨?_, ?_, ?_⟩
    · have h1' := h2.1
      nlinarith [hinvBB, hgr0, h2.1]
    · have hup : (gSeq i t).inner z v v ≤ Bmax * gRef.inner z v v :=
        le_trans h2.2 (by nlinarith [hgr0])
      calc Bmax⁻¹ * (gSeq i t).inner z v v
          ≤ Bmax⁻¹ * (Bmax * gRef.inner z v v) :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = gRef.inner z v v := by field_simp
    · have hstep : gRef.inner z v v ≤ B t * (gSeq i t).inner z v v := by
        calc gRef.inner z v v
            = B t * ((B t)⁻¹ * gRef.inner z v v) := by field_simp
          _ ≤ B t * (gSeq i t).inner z v v :=
              mul_le_mul_of_nonneg_left h2.1 hBt0.le
      nlinarith [hg0, hBtBm, hstep]
  have hmcdW : ∀ z ∈ (u' x₀ ∩ U), ∀ j : ℕ, 1 ≤ j → j < N →
      metricCovDerivNorm (I := I) j (gSeq i t) gRef z ≤ Cg j :=
    fun z hz j h1 hj => hBprev j h1 hj i t ht z hz.2
  have hShiW : ∀ z ∈ (u' x₀ ∩ U), ∀ s : ℕ, s ≤ N →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) (gSeq i t) z (2 + s)
        (iterCov (I := I) (gSeq i t) 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnectionOfMetric (I := I) (gSeq i t))
            (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) (gSeq i t))) s z)) ≤ KShi :=
    fun z hz s hs => hShi s hs i t ht z hz.2
  have hAN := hPDb x₀ (gSeq i t) hpack hmcdW hShiW x hxw
  have hxbase : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    ((Set.inter_subset_left).trans (hsubB x₀)) hxw
  have hwsub₀ : (u' x₀ ∩ U) ⊆ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    (Set.inter_subset_left).trans (hsubB x₀)
  have hLHS := sqrt_tower_le_compL2 (I := I) gRef
    (CovariantDerivative.ricciSection (I := I) (M := M)
      (leviCivitaConnectionOfMetric (I := I) (gSeq i t))
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) (gSeq i t)))
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame (basisE x₀) a y')
    (((trivializationAt E (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
        I 1 (basisE x₀)).mono hwsub₀)
    ((hopen x₀).inter hU) hxw Cu hCu1
    (fun s A => hRev x₀ x hxbase hxw.1 s A) N
  have hRHS := compL2_tower_le (I := I) gRef gRef
    (Tensor0SBundle.metricTensorField (I := I) (gSeq i t))
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame (basisE x₀) a y')
    (((trivializationAt E (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
        I 1 (basisE x₀)).mono hwsub₀)
    ((hopen x₀).inter hU) hxw
    (fun s A => hFwd x₀ x hxbase hxw.1 s A) N
  have hmc := mcdNorm_eq_at (I := I) (gSeq i t) gRef N x
  have hmcd0 : 0 ≤ metricCovDerivNorm (I := I) N (gSeq i t) gRef x := by
    rw [hmc]
    exact Real.sqrt_nonneg _
  have hppF : Cu ^ (2 + N) * Cpp' x₀ * 2 ^ (2 + N) ≤ CppF := by
    rw [hCppFdef]
    exact Finset.single_le_sum
      (f := fun x₁ => Cu ^ (2 + N) * Cpp' x₁ * 2 ^ (2 + N))
      (fun x₁ _ => mul_nonneg (mul_nonneg hCuP0 (hpp0 x₁)) (by positivity)) hx₀F
  have hpppF : Cu ^ (2 + N) * Cppp' x₀ ≤ CpppF := by
    rw [hCpppFdef]
    exact Finset.single_le_sum
      (f := fun x₁ => Cu ^ (2 + N) * Cppp' x₁)
      (fun x₁ _ => mul_nonneg hCuP0 (hppp0 x₁)) hx₀F
  have hcompRic0 : 0 ≤ compL2 (iterCovComp (I := I)
      (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
        (basisE x₀) a y')
      (fun y' => christoffelSymbolInFrame
        (leviCivitaConnectionOfMetric (I := I) gRef)
        (fun a y'' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
          (basisE x₀) a y'')
        (((trivializationAt E (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
            I 1 (basisE x₀)).mono hwsub₀) y')
      (frameComp0S (I := I) (metricTensorField (I := I) (gSeq i t))
        (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
          (basisE x₀) a y')) N x) :=
    compL2_nonneg _
  calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
        (ricCovTower (I := I) (gSeq i t) gRef N x))
      ≤ Cu ^ (2 + N) * compL2 (iterCovComp (I := I)
          (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
            (basisE x₀) a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
              (basisE x₀) a y'')
            (((trivializationAt E
              (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
                I 1 (basisE x₀)).mono hwsub₀) y')
          (frameComp0S (I := I)
            (CovariantDerivative.ricciSection (I := I) (M := M)
              (leviCivitaConnectionOfMetric (I := I) (gSeq i t))
              (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
                (I := I) (M := M) (gSeq i t)))
            (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
              (basisE x₀) a y')) N x) := hLHS
    _ ≤ Cu ^ (2 + N) * (Cpp' x₀ * compL2 (iterCovComp (I := I)
          (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
            (basisE x₀) a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
              (basisE x₀) a y'')
            (((trivializationAt E
              (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
                I 1 (basisE x₀)).mono hwsub₀) y')
          (frameComp0S (I := I) (metricTensorField (I := I) (gSeq i t))
            (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
              (basisE x₀) a y')) N x) + Cppp' x₀) :=
        mul_le_mul_of_nonneg_left hAN hCuP0
    _ ≤ Cu ^ (2 + N) * (Cpp' x₀ * (2 ^ (2 + N) *
          metricCovDerivNorm (I := I) N (gSeq i t) gRef x) + Cppp' x₀) := by
        refine mul_le_mul_of_nonneg_left ?_ hCuP0
        refine add_le_add ?_ le_rfl
        refine mul_le_mul_of_nonneg_left ?_ (hpp0 x₀)
        calc compL2 (iterCovComp (I := I)
              (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
                (basisE x₀) a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
                  (basisE x₀) a y'')
                (((trivializationAt E
                  (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
                    I 1 (basisE x₀)).mono hwsub₀) y')
              (frameComp0S (I := I) (metricTensorField (I := I) (gSeq i t))
                (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
                  (basisE x₀) a y')) N x)
            ≤ 2 ^ (2 + N) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
                (iterCov (I := I) gRef 2
                  (Tensor0SBundle.metricTensorField (I := I) (gSeq i t)) N x)) := hRHS
          _ = 2 ^ (2 + N) * metricCovDerivNorm (I := I) N (gSeq i t) gRef x := by
              rw [hmc]
    _ = (Cu ^ (2 + N) * Cpp' x₀ * 2 ^ (2 + N)) *
          metricCovDerivNorm (I := I) N (gSeq i t) gRef x +
        Cu ^ (2 + N) * Cppp' x₀ := by ring
    _ ≤ CppF * metricCovDerivNorm (I := I) N (gSeq i t) gRef x + CpppF :=
        add_le_add (mul_le_mul_of_nonneg_right hppF hmcd0) hpppF

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_bound
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi) :
    exists Cpp Cppp : Real, 0 <= Cpp ∧ 0 <= Cppp ∧
      forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
        forall x : M, x ∈ K ->
          Real.sqrt
            (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
              (ricCovTower (I := I) (gSeq i t) gRef N x)) <=
            Cpp * metricCovDerivNorm (I := I) N (gSeq i t) gRef x + Cppp := by
  obtain ⟨Cpp, Cppp, hCpp, hCppp, hfield⟩ :=
    ric_tower_const (I := I) hKc hU hKU N hN Bmax hBmax1 Cg KShi hKShi0
  exact ⟨Cpp, Cppp, hCpp, hCppp,
    hfield (β := β) (ψ := ψ) (gSeq := gSeq) B hequiv hBmax hBprev hShi⟩

noncomputable def nablaRicReal
    (gSeq : Nat → Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (p : Nat) :
    Nat → Real → (x : M) →
      Tensor0SBundle.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (p + 2) x :=
  fun i s x =>
    (ricCovTower (I := I) (gSeq i s) gRef p x).domDomCongr (acEquiv p)

omit [Module.Finite ℝ E] [I.Boundaryless]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [IsManifold I 2 M] [SigmaCompactSpace M] in
theorem nablaRicReal_normSq
    [Module.Finite ℝ E]
    (gSeq : Nat → Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (p i : Nat) (s : Real) (x : M) :
    Tensor0SBundle.normSq0S (I := I) gRef x (p + 2)
        (nablaRicReal (I := I) gSeq gRef p i s x) =
      Tensor0SBundle.normSq0S (I := I) gRef x (2 + p)
        (ricCovTower (I := I) (gSeq i s) gRef p x) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) gRef x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) gRef x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i' j'
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h' i' j'
  exact Tensor0SBundle.normSq0S_domDomCongr (I := I) gRef x basis hinv (acEquiv p)
    (ricCovTower (I := I) (gSeq i s) gRef p x)

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_bound_field_on
    [Module.Finite ℝ E]
    {U : Set M} {β ψ : Real}
    {gSeq : Nat → Real → SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hU : IsOpen U)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hequiv : ∀ i : Nat, ∀ t ∈ Set.Icc β ψ,
      MetricUniformEquivalentOn (I := I) U gRef (gSeq i t) Bmax)
    (Cg : Nat → Real)
    (hBprev : ∀ r : Nat, 1 ≤ r → r < N →
      MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi) :
    ∀ i : Nat, ∀ t ∈ Set.Icc β ψ, ∀ x ∈ U,
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) gRef x (N + 2)
          (nablaRicReal (I := I) gSeq gRef N i t x)) ≤
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope *
            metricCovDerivNorm (I := I) N (gSeq i t) gRef x +
          (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset := by
  intro i t ht x hx
  rw [nablaRicReal_normSq]
  exact ric_tower_on (I := I) hU gRef (gSeq i t) N hN Bmax hBmax1 Cg KShi hKShi0
    (hequiv i t ht)
    (fun r h1 hr z hz => hBprev r h1 hr i t ht z hz)
    (fun s hs z hz => hShi s hs i t ht z hz) x hx

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_bound_const
    [Module.Finite ℝ E]
    {K U : Set M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat -> Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi) :
    exists Cpp Cppp : Real, 0 <= Cpp ∧ 0 <= Cppp ∧
      forall {β ψ : Real}
        {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
        (B : Real -> Real)
        (_hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
        (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
        (_hBprev : forall r : Nat, 1 <= r -> r < N ->
          MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
        (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi),
        forall i : Nat, forall s : Real, s ∈ Set.Icc β ψ ->
          forall x : M, x ∈ K ->
            Real.sqrt
              (Tensor0SBundle.normSq0S (I := I) gRef x (N + 2)
                (nablaRicReal (I := I) gSeq gRef N i s x)) <=
              Cpp * metricCovDerivNorm (I := I) N (gSeq i s) gRef x + Cppp := by
  obtain ⟨Cpp, Cppp, hCpp, hCppp, hfield⟩ :=
    ric_tower_const (I := I) hKc hU hKU N hN Bmax hBmax1 Cg KShi hKShi0
  refine ⟨Cpp, Cppp, hCpp, hCppp, ?_⟩
  intro β ψ gSeq B hequiv hBmax hBprev hShi i s hs x hx
  rw [nablaRicReal_normSq]
  exact hfield B hequiv hBmax hBprev hShi i s hs x hx

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_bound_field
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi) :
    exists Cpp Cppp : Real, 0 <= Cpp ∧ 0 <= Cppp ∧
      forall i : Nat, forall s : Real, s ∈ Set.Icc β ψ ->
        forall x : M, x ∈ K ->
          Real.sqrt
            (Tensor0SBundle.normSq0S (I := I) gRef x (N + 2)
              (nablaRicReal (I := I) gSeq gRef N i s x)) <=
            Cpp * metricCovDerivNorm (I := I) N (gSeq i s) gRef x + Cppp := by
  obtain ⟨Cpp, Cppp, h0, h1, hb⟩ :=
    ric_bound_const (I := I) hKc hU hKU N hN Bmax hBmax1 Cg KShi hKShi0
  exact ⟨Cpp, Cppp, h0, h1,
    hb (β := β) (ψ := ψ) (gSeq := gSeq) B hequiv hBmax hBprev hShi⟩

omit [Module.Finite ℝ E] [I.Boundaryless] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [SigmaCompactSpace M] in
theorem normsq_evolution_of_comp
    [Module.Finite ℝ E]
    {K : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {p : Nat}
    {nablaRic : Nat -> Real -> (x : M) ->
      Tensor0SBundle.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (p + 2) x}
    (hev : ∀ i : Nat, ∀ x ∈ K, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (p + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real => metricCovDeriv (I := I) (gSeq i r) gRef p x v)
          (((-2 : Real) • nablaRic i s x) v) s) :
    MetricCovOrderNormSqEvolutionOn (I := I) K β ψ gSeq gRef p nablaRic := by
  intro i x hx s hs
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) gRef x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) gRef x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i' j'
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h' i' j'
  have hcomp : ∀ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
      HasDerivAt
        (fun r => Tensor0SBundle.component0S (I := I) basis
          (metricCovDeriv (I := I) (gSeq i r) gRef p x) I0)
        (Tensor0SBundle.component0S (I := I) basis
          ((-2 : Real) • nablaRic i s x) I0) s := by
    intro I0
    have happ := hev i x hx s hs (fun q => basis (I0 q))
    simpa [Tensor0SBundle.component0S_apply] using happ
  have hU_eq : (fun r : Real => metricCovDerivNorm (I := I) p (gSeq i r) gRef x ^ 2) =
      (fun r : Real => ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        Tensor0SBundle.component0S (I := I) basis
          (metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2) := by
    funext r
    have hnn := normSq0S_nonneg' (I := I) gRef x (p + 2)
      (metricCovDeriv (I := I) (gSeq i r) gRef p x)
    rw [metricCovDerivNorm, Real.sq_sqrt hnn,
      Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I) gRef x (p + 2) basis hinv]
  have hders : HasDerivAt
      (fun r : Real => ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        Tensor0SBundle.component0S (I := I) basis
          (metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2)
      (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        2 * Tensor0SBundle.component0S (I := I) basis
          (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
        Tensor0SBundle.component0S (I := I) basis
          ((-2 : Real) • nablaRic i s x) I0) s := by
    have hterms : ∀ I0 ∈ (Finset.univ :
        Finset (Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)))),
        HasDerivAt
          (fun r => Tensor0SBundle.component0S (I := I) basis
            (metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2)
          (2 * Tensor0SBundle.component0S (I := I) basis
            (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
           Tensor0SBundle.component0S (I := I) basis
            ((-2 : Real) • nablaRic i s x) I0) s := by
      intro I0 _
      apply ((hcomp I0).pow 2).congr_deriv
      norm_num
    have hsum := HasDerivAt.sum hterms
    have hfn : (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        fun r : Real => Tensor0SBundle.component0S (I := I) basis
          (metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2) =
        (fun r : Real =>
          ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
            Tensor0SBundle.component0S (I := I) basis
              (metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2) := by
      funext r
      simp [Finset.sum_apply]
    rw [hfn] at hsum
    exact hsum
  refine ⟨∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
    2 * Tensor0SBundle.component0S (I := I) basis
      (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
    Tensor0SBundle.component0S (I := I) basis
      ((-2 : Real) • nablaRic i s x) I0, ?_, ?_⟩
  · rw [hU_eq]
    exact hders
  · have habs : |∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        2 * Tensor0SBundle.component0S (I := I) basis
          (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
        Tensor0SBundle.component0S (I := I) basis
          ((-2 : Real) • nablaRic i s x) I0| ≤
        (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
          Tensor0SBundle.component0S (I := I) basis
            (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 ^ 2) +
        ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
          Tensor0SBundle.component0S (I := I) basis
            ((-2 : Real) • nablaRic i s x) I0 ^ 2 := by
      calc |∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
            2 * Tensor0SBundle.component0S (I := I) basis
              (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
            Tensor0SBundle.component0S (I := I) basis
              ((-2 : Real) • nablaRic i s x) I0|
          ≤ ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
            |2 * Tensor0SBundle.component0S (I := I) basis
              (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
            Tensor0SBundle.component0S (I := I) basis
              ((-2 : Real) • nablaRic i s x) I0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
            (Tensor0SBundle.component0S (I := I) basis
              (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 ^ 2 +
             Tensor0SBundle.component0S (I := I) basis
              ((-2 : Real) • nablaRic i s x) I0 ^ 2) := by
            refine Finset.sum_le_sum fun I0 _ => ?_
            refine abs_le.mpr ⟨?_, ?_⟩
            · nlinarith [sq_nonneg (Tensor0SBundle.component0S (I := I) basis
                (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 +
              Tensor0SBundle.component0S (I := I) basis
                ((-2 : Real) • nablaRic i s x) I0)]
            · nlinarith [sq_nonneg (Tensor0SBundle.component0S (I := I) basis
                (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 -
              Tensor0SBundle.component0S (I := I) basis
                ((-2 : Real) • nablaRic i s x) I0)]
        _ = (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
              Tensor0SBundle.component0S (I := I) basis
                (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 ^ 2) +
            ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
              Tensor0SBundle.component0S (I := I) basis
                ((-2 : Real) • nablaRic i s x) I0 ^ 2 :=
            Finset.sum_add_distrib
    have hUs : (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        Tensor0SBundle.component0S (I := I) basis
          (metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 ^ 2) =
        metricCovDerivNorm (I := I) p (gSeq i s) gRef x ^ 2 := by
      have := congrFun hU_eq s
      exact this.symm
    have hnablaSq : (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        Tensor0SBundle.component0S (I := I) basis
          ((-2 : Real) • nablaRic i s x) I0 ^ 2) =
        (2 * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (p + 2)
          (nablaRic i s x))) ^ 2 := by
      have hnn := normSq0S_nonneg' (I := I) gRef x (p + 2) (nablaRic i s x)
      have hsum : (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
          Tensor0SBundle.component0S (I := I) basis
            ((-2 : Real) • nablaRic i s x) I0 ^ 2) =
          Tensor0SBundle.normSq0S (I := I) gRef x (p + 2)
            ((-2 : Real) • nablaRic i s x) :=
        (Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I) gRef x (p + 2)
          basis hinv _).symm
      have hsmul : Tensor0SBundle.normSq0S (I := I) gRef x (p + 2)
          ((-2 : Real) • nablaRic i s x) =
          4 * Tensor0SBundle.normSq0S (I := I) gRef x (p + 2) (nablaRic i s x) := by
        rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I) gRef x (p + 2) basis hinv,
          Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I) gRef x (p + 2) basis hinv,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun I0 _ => ?_
        have hc : Tensor0SBundle.component0S (I := I) basis
            ((-2 : Real) • nablaRic i s x) I0 =
            (-2 : Real) * Tensor0SBundle.component0S (I := I) basis
              (nablaRic i s x) I0 := by
          rw [Tensor0SBundle.component0S_apply, Tensor0SBundle.component0S_apply]
          simp
        rw [hc]
        ring
      rw [hsum, hsmul, mul_pow, Real.sq_sqrt hnn]
      norm_num
    rw [hUs, hnablaSq] at habs
    exact habs

omit [Module.Finite ℝ E] [I.Boundaryless]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [SigmaCompactSpace M] in
theorem hevComp_of_solutions
    [Module.Finite ℝ E]
    {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {N : Nat}
    (D : Nat -> RealTimeInterval)
    (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i))
    (hS : ∀ i : Nat, IsSolutionOn (I := I) (S i))
    (hmet : ∀ (i : Nat) (r : Real), (S i).family.metric r = gSeq i r)
    (hreg : ∀ i : Nat, Set.Icc β ψ ⊆ (D i).regular)
    (hswap : ∀ i : Nat, ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ x₀ : M,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) (D i).carrier (D i).regular
        ({x₀} : Set M)
        (fun r p' => (covDerivOfField (I := I) gRef (solutionMetricField (I := I) (S i) r) p) p'
          (fun a : Fin (p + 2) => V a p'))
        (fun r p' => (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) (S i) r) p) p'
          (fun a : Fin (p + 2) => V a p'))) :
    ∀ i : Nat, ∀ x, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (N + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real => metricCovDeriv (I := I) (gSeq i r) gRef N x v)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v) s := by
  intro i x s hs v
  have h := solutionTower_hasDerivAt (I := I) gRef (S i) (hS i) N (hswap i)
    N le_rfl s (hreg i hs) x v
  have hfun : (fun r : Real =>
      (covDerivOfField (I := I) gRef (solutionMetricField (I := I) (S i) r) N) x v)
      = fun r : Real => metricCovDeriv (I := I) (gSeq i r) gRef N x v := by
    funext r
    simp only [solutionMetricField, hmet i r]
    rfl
  have hsolng : solutionRicField (I := I) (S i) s
      = CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnectionOfMetric (I := I) (gSeq i s))
          (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) (gSeq i s)) := by
    simp only [solutionRicField, hmet i s]
  have hric : ricCovTower (I := I) (gSeq i s) gRef N
      = iterCov (I := I) gRef 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnectionOfMetric (I := I) (gSeq i s))
            (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) (gSeq i s))) N := rfl
  have hsec : (covDerivOfField (I := I) gRef (solutionRicField (I := I) (S i) s) N) x
      = nablaRicReal (I := I) gSeq gRef N i s x := by
    rw [hsolng, covDerivOfField_eq_iterCov, ← hric]
    change ContinuousMultilinearMap.domDomCongr (acEquiv N)
        (ricCovTower (I := I) (gSeq i s) gRef N x)
      = nablaRicReal (I := I) gSeq gRef N i s x
    change
      (ricCovTower (I := I) (gSeq i s) gRef N x).domDomCongr (acEquiv N) =
        (ricCovTower (I := I) (gSeq i s) gRef N x).domDomCongr (acEquiv N)
    rfl
  have hval : (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) (S i) s) N) x v
      = ((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v := by
    simp only [solutionEvolutionField]
    rw [covDerivOfField_smul, ContMDiffSection.coe_smul, Pi.smul_apply, hsec]
  rw [hfun, hval] at h
  exact h

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covOrderBound_stage_on
    [Module.Finite ℝ E]
    {U : Set M} {β ψ t0 : Real}
    {gSeq : Nat → Real → SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hU : IsOpen U)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hequiv : ∀ i : Nat, ∀ t ∈ Set.Icc β ψ,
      MetricUniformEquivalentOn (I := I) U gRef (gSeq i t) Bmax)
    (Cg : Nat → Real)
    (hBprev : ∀ r : Nat, 1 ≤ r → r < N →
      MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hevComp : ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (N + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real => metricCovDeriv (I := I) (gSeq i r) gRef N x v)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v) s)
    (initialC : Real) (hinitC0 : 0 ≤ initialC)
    (hinit : ∀ i : Nat, ∀ x ∈ U,
      metricCovDerivNorm (I := I) N (gSeq i t0) gRef x ≤ initialC)
    (timeRadius : Real)
    (htime : ∀ t ∈ Set.Icc β ψ, |t - t0| ≤ timeRadius) :
    MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef N
      (metricCovOrderEvolutionConstant
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset
        timeRadius initialC) := by
  have hcoeff := ricCoeffs_nonneg (Module.finrank Real E) N Bmax Cg KShi
    hBmax1 hKShi0
  exact metricCovOrderWindow_of_evolution (I := I)
    { t0_mem := ht0
      nablaRic := nablaRicReal (I := I) gSeq gRef N
      normsq_evolution := normsq_evolution_of_comp (I := I) hevComp
      Cpp := (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope
      Cppp := (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset
      Cpp_nonneg := hcoeff.1
      Cppp_nonneg := hcoeff.2
      ric_bound := ric_bound_field_on (I := I) hU N hN Bmax hBmax1 hequiv
        Cg hBprev KShi hKShi0 hShi
      initialC := initialC
      initialC_nonneg := hinitC0
      initial_bound := hinit
      timeRadius := timeRadius
      time_abs_le := htime }

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covOrderBound_stage
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ t0 : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hevComp : ∀ i : Nat, ∀ x ∈ K, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (N + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real => metricCovDeriv (I := I) (gSeq i r) gRef N x v)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v) s)
    (initialC : Real) (hinitC0 : 0 ≤ initialC)
    (hinit : forall i : Nat, forall x : M, x ∈ K ->
      metricCovDerivNorm (I := I) N (gSeq i t0) gRef x <= initialC)
    (timeRadius : Real)
    (htime : forall t : Real, t ∈ Set.Icc β ψ -> |t - t0| <= timeRadius) :
    exists Cw : Real,
      MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N Cw := by
  obtain ⟨Cpp, Cppp, hpp0, hppp0, hfield⟩ := ric_bound_field (I := I) hKc hU hKU
    N hN B hequiv Bmax hBmax1 hBmax Cg hBprev KShi hKShi0 hShi
  refine ⟨metricCovOrderEvolutionConstant Cpp Cppp timeRadius initialC, ?_⟩
  exact metricCovOrderWindow_of_evolution (I := I)
    { t0_mem := ht0
      nablaRic := nablaRicReal (I := I) gSeq gRef N
      normsq_evolution := normsq_evolution_of_comp (I := I) hevComp
      Cpp := Cpp
      Cppp := Cppp
      Cpp_nonneg := hpp0
      Cppp_nonneg := hppp0
      ric_bound := hfield
      initialC := initialC
      initialC_nonneg := hinitC0
      initial_bound := hinit
      timeRadius := timeRadius
      time_abs_le := htime }

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covOrderBound_tower
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ t0 : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat)
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hev : ∀ r : Nat, 1 ≤ r → r ≤ N → ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (r + 2) → TangentSpace I x,
        HasDerivAt
          (fun r' : Real => metricCovDeriv (I := I) (gSeq i r') gRef r x v)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef r i s x) v) s)
    (initialC : Nat -> Real) (hinitC0 : ∀ r : Nat, 0 ≤ initialC r)
    (hinit : ∀ r : Nat, 1 ≤ r → r ≤ N → ∀ i : Nat, ∀ x ∈ U,
      metricCovDerivNorm (I := I) r (gSeq i t0) gRef x <= initialC r)
    (timeRadius : Real)
    (htime : forall t : Real, t ∈ Set.Icc β ψ -> |t - t0| <= timeRadius) :
    ∀ r : Nat, 1 ≤ r → r ≤ N →
      exists Cw : Real,
        MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef r Cw := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  suffices hmain : ∀ r : Nat, 1 ≤ r → r ≤ N →
      ∀ K' : Set M, IsCompact K' → ∀ U' : Set M, IsOpen U' → K' ⊆ U' → U' ⊆ U →
        exists Cw : Real,
          MetricCovDerivOrderBoundOnWindow (I := I) K' β ψ gSeq gRef r Cw by
    intro r h1 hrN
    exact hmain r h1 hrN K hKc U hU hKU (subset_refl U)
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
    intro h1 hrN K' hK'c U' hU' hK'U' hU'U
    obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hK'c hU' hK'U'
    have hLsubU : (interior L : Set M) ⊆ U := fun x hx =>
      hU'U (hLU (interior_subset hx))
    have hex : ∀ q : Nat, ∃ Cq : Real, 1 ≤ q → q < r →
        MetricCovDerivOrderBoundOnWindow (I := I) (interior L) β ψ gSeq gRef q Cq := by
      intro q
      by_cases hq : 1 ≤ q ∧ q < r
      · obtain ⟨Cq, hCq⟩ := ihr q hq.2 hq.1 (le_trans (le_of_lt hq.2) hrN)
          L hLc U' hU' hLU hU'U
        exact ⟨Cq, fun _ _ =>
          metricCovOrderWindow_mono (I := I) interior_subset hCq⟩
      · exact ⟨0, fun ha hb => absurd ⟨ha, hb⟩ hq⟩
    choose Cg hCg using hex
    exact covOrderBound_stage (I := I) hK'c isOpen_interior hKL r h1 B
      (metricUniformEquivalentOnWindow_mono (I := I) hLsubU hequiv)
      Bmax hBmax1 hBmax Cg
      (fun q hq1 hqr => hCg q hq1 hqr)
      KShi hKShi0
      (fun s hs i t ht x hx => hShi s (le_trans hs hrN) i t ht x (hLsubU hx))
      ht0
      (fun i x hx s hs v => hev r h1 hrN i x (hU'U (hK'U' hx)) s hs v)
      (initialC r) (hinitC0 r)
      (fun i x hx => hinit r h1 hrN i x (hU'U (hK'U' hx)))
      timeRadius htime

omit [Module.Finite ℝ E] [SigmaCompactSpace M] in
theorem covOrderBound_of_solution
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ t0 : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat)
    (D : Nat -> RealTimeInterval)
    (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i))
    (hS : ∀ i : Nat, IsSolutionOn (I := I) (S i))
    (hmet : ∀ (i : Nat) (r : Real), (S i).family.metric r = gSeq i r)
    (hreg : ∀ i : Nat, Set.Icc β ψ ⊆ (D i).regular)
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hDreg : ∀ i : Nat, ∀ {t : Real}, t ∈ (D i).regular → (D i).regular ∈ 𝓝 t)
    (initialC : Nat -> Real) (hinitC0 : ∀ r : Nat, 0 ≤ initialC r)
    (hinit : ∀ r : Nat, 1 ≤ r → r ≤ N → ∀ i : Nat, ∀ x ∈ U,
      metricCovDerivNorm (I := I) r (gSeq i t0) gRef x <= initialC r)
    (timeRadius : Real)
    (htime : forall t : Real, t ∈ Set.Icc β ψ -> |t - t0| <= timeRadius) :
    ∀ r : Nat, 1 ≤ r → r ≤ N →
      exists Cw : Real,
        MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef r Cw := by
  refine covOrderBound_tower (I := I) hKc hU hKU N B hequiv Bmax hBmax1 hBmax
    KShi hKShi0 hShi ht0 ?_ initialC hinitC0 hinit timeRadius htime
  intro r h1 hrN i x _hx
  exact hevComp_of_solutions (I := I) D S hS hmet hreg
    (fun j p hp V x₀ =>
      solutionTowerSwap_regularity (I := I) gRef (S j) (hS j) N (hDreg j)
        p (lt_of_lt_of_le hp hrN) V x₀) i x

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Ricci/Tower.lean ======
