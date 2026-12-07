-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/RHS/FirstDerivativeBound.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/RHS/FirstDerivativeLipschitz.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/RHS/Bounds/FirstDerivativeUniform.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/RHS/Bounds/UniformFamily.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Coefficients/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.SecondDerivative
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.AbsoluteBound
import Submission.DG.Geometry.Metric.Coordinates.JetDifference
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
import Submission.DG.Analysis.Spectral.Tensor.UniformChartBounds.Metric.InverseGramLowerBound
import Submission.DG.Geometry.Metric.Convergence.Compactness.Precompactness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/RHS/FirstDerivativeBound.lean ======
section

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma abs_mul_le {a b A B : ℝ} (hA_nn : 0 ≤ A)
    (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) hA_nn

private lemma abs_add4_le (a b c d : ℝ) :
    |a + b + c + d| ≤ ((|a| + |b|) + |c|) + |d| := by
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

private lemma abs_sum2_mul_le {n : ℕ} (A B C D : Fin n → ℝ)
    {CA CB CC CD : ℝ} (hCA_nn : 0 ≤ CA) (hCC_nn : 0 ≤ CC)
    (hA : ∀ k, |A k| ≤ CA) (hB : ∀ k, |B k| ≤ CB)
    (hC : ∀ k, |C k| ≤ CC) (hD : ∀ k, |D k| ≤ CD) :
    |∑ k, (A k * B k + C k * D k)| ≤ (n : ℝ) * (CA * CB + CC * CD) := by
  classical
  calc
    |∑ k, (A k * B k + C k * D k)| ≤
        ∑ k, |A k * B k + C k * D k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, (CA * CB + CC * CD) := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact (abs_add_le _ _).trans
        (add_le_add (abs_mul_le hCA_nn (hA k) (hB k))
          (abs_mul_le hCC_nn (hC k) (hD k)))
    _ = (n : ℝ) * (CA * CB + CC * CD) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
private lemma christ_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartChristoffel (I := I) g α i j k) y := by
  exact ((chartChristoffel_contDiffOn_interior (I := I) g α i j k).contDiffAt
    (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma christD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (d i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α i j k)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    (chartChristoffel_contDiffOn_interior (I := I) g α i j k) d
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma inv_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y := by
  have h := (chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma invD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (d a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) d
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma riemann_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartRiemannTensor (I := I) g α i j k l) y := by
  have h1 := christD_diffAt (I := I) g α j i k l hy
  have h2 := christD_diffAt (I := I) g α k i j l hy
  have hquad : ∀ m : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => chartChristoffel (I := I) g α j m l z *
          chartChristoffel (I := I) g α i k m z -
        chartChristoffel (I := I) g α k m l z *
          chartChristoffel (I := I) g α i j m z) y := by
    intro m
    exact ((christ_diffAt (I := I) g α j m l hy).mul
      (christ_diffAt (I := I) g α i k m hy)).sub
        ((christ_diffAt (I := I) g α k m l hy).mul
          (christ_diffAt (I := I) g α i j m hy))
  rw [show chartRiemannTensor (I := I) g α i j k l = fun z =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l) z -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l) z +
        ∑ m : Fin (Module.finrank ℝ E),
          (chartChristoffel (I := I) g α j m l z *
              chartChristoffel (I := I) g α i k m z -
            chartChristoffel (I := I) g α k m l z *
              chartChristoffel (I := I) g α i j m z) by
        funext z; rw [chartRiemannTensor_def]]
  exact (h1.sub h2).add (DifferentiableAt.fun_sum fun m _ => hquad m)

omit [NeZero (Module.finrank ℝ E)] in
theorem partial_chartRiemann
    (g : SmoothRiemannianMetric I M) (α : M)
    (d i j k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g α i j k l) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l)) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l)) y +
        ∑ m : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α j m l) y *
                chartChristoffel (I := I) g α i k m y +
              chartChristoffel (I := I) g α j m l y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α i k m) y -
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α k m l) y *
                chartChristoffel (I := I) g α i j m y +
              chartChristoffel (I := I) g α k m l y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α i j m) y)) := by
  classical
  have h1 := christD_diffAt (I := I) g α j i k l hy
  have h2 := christD_diffAt (I := I) g α k i j l hy
  have hA : ∀ m, DifferentiableAt ℝ
      (fun z => chartChristoffel (I := I) g α j m l z *
        chartChristoffel (I := I) g α i k m z) y := by
    intro m
    exact (christ_diffAt (I := I) g α j m l hy).mul
      (christ_diffAt (I := I) g α i k m hy)
  have hB : ∀ m, DifferentiableAt ℝ
      (fun z => chartChristoffel (I := I) g α k m l z *
        chartChristoffel (I := I) g α i j m z) y := by
    intro m
    exact (christ_diffAt (I := I) g α k m l hy).mul
      (christ_diffAt (I := I) g α i j m hy)
  have hquad : ∀ m, DifferentiableAt ℝ
      (fun z => chartChristoffel (I := I) g α j m l z *
          chartChristoffel (I := I) g α i k m z -
        chartChristoffel (I := I) g α k m l z *
          chartChristoffel (I := I) g α i j m z) y := fun m => (hA m).sub (hB m)
  rw [show chartRiemannTensor (I := I) g α i j k l = fun z =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l) z -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l) z +
        ∑ m : Fin (Module.finrank ℝ E),
          (chartChristoffel (I := I) g α j m l z *
              chartChristoffel (I := I) g α i k m z -
            chartChristoffel (I := I) g α k m l z *
              chartChristoffel (I := I) g α i j m z) by
        funext z; rw [chartRiemannTensor_def],
    partialDeriv_add (i := d)
      (fun z => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (chartChristoffel (I := I) g α i k l) z -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (chartChristoffel (I := I) g α i j l) z)
      (fun z => ∑ m : Fin (Module.finrank ℝ E),
        (chartChristoffel (I := I) g α j m l z *
              chartChristoffel (I := I) g α i k m z -
            chartChristoffel (I := I) g α k m l z *
              chartChristoffel (I := I) g α i j m z)) (h1.sub h2)
      (DifferentiableAt.fun_sum fun m _ => hquad m),
    partialDeriv_sub (i := d)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l))
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l)) h1 h2,
    partialDeriv_sum (i := d) Finset.univ
      (fun m z => chartChristoffel (I := I) g α j m l z *
          chartChristoffel (I := I) g α i k m z -
        chartChristoffel (I := I) g α k m l z *
          chartChristoffel (I := I) g α i j m z)
      (fun m _ => hquad m)]
  apply congrArg (fun z =>
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l)) y + z)
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [partialDeriv_sub (i := d) _ _ (hA m) (hB m),
    partialDeriv_mul (i := d) _ _
      (christ_diffAt (I := I) g α j m l hy)
      (christ_diffAt (I := I) g α i k m hy),
    partialDeriv_mul (i := d) _ _
      (christ_diffAt (I := I) g α k m l hy)
      (christ_diffAt (I := I) g α i j m hy)]

omit [NeZero (Module.finrank ℝ E)] in
theorem partial_chartRicci
    (g : SmoothRiemannianMetric I M) (α : M)
    (d i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRicciTensor (I := I) g α i k) y =
      ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g α i j k j) y := by
  classical
  rw [show chartRicciTensor (I := I) g α i k = fun z =>
      ∑ j : Fin (Module.finrank ℝ E), chartRiemannTensor (I := I) g α i j k j z by
        funext z; rw [chartRicciTensor_def],
    partialDeriv_sum (i := d) Finset.univ _
      (fun j _ => riemann_diffAt (I := I) g α i j k j hy)]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannD_le
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d i j k l : Fin (Module.finrank ℝ E))
    {CΓ CdΓ Cd2Γ : ℝ} (hCΓ_nn : 0 ≤ CΓ) (hCdΓ_nn : 0 ≤ CdΓ)
    (hΓ : ∀ a b c, |chartChristoffel (I := I) g α a b c y| ≤ CΓ)
    (hdΓ : ∀ e a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartChristoffel (I := I) g α a b c) y| ≤ CdΓ)
    (hd2Γ : ∀ e r a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g α a b c)) y| ≤ Cd2Γ) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g α i j k l) y| ≤
      2 * Cd2Γ + 4 * (Module.finrank ℝ E : ℝ) * (CΓ * CdΓ) := by
  classical
  rw [partial_chartRiemann (I := I) g α d i j k l hy]
  have hquad : |∑ m : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α j m l) y *
            chartChristoffel (I := I) g α i k m y +
          chartChristoffel (I := I) g α j m l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α i k m) y -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α k m l) y *
            chartChristoffel (I := I) g α i j m y +
          chartChristoffel (I := I) g α k m l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α i j m) y))| ≤
      4 * (Module.finrank ℝ E : ℝ) * (CΓ * CdΓ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ m : Fin (Module.finrank ℝ E), |_| ≤
          ∑ _m : Fin (Module.finrank ℝ E), 4 * (CΓ * CdΓ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        calc
          |_ + _ - (_ + _)| ≤ (|_| + |_|) + (|_| + |_|) := by
            exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
          _ ≤ (CdΓ * CΓ + CΓ * CdΓ) +
              (CdΓ * CΓ + CΓ * CdΓ) := by
            exact add_le_add
              (add_le_add (abs_mul_le hCdΓ_nn (hdΓ d j m l) (hΓ i k m))
                (abs_mul_le hCΓ_nn (hΓ j m l) (hdΓ d i k m)))
              (add_le_add (abs_mul_le hCdΓ_nn (hdΓ d k m l) (hΓ i j m))
                (abs_mul_le hCΓ_nn (hΓ k m l) (hdΓ d i j m)))
          _ = 4 * (CΓ * CdΓ) := by ring
      _ = 4 * (Module.finrank ℝ E : ℝ) * (CΓ * CdΓ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  calc
    |_ - _ + _| ≤ (|_| + |_|) + |_| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (Cd2Γ + Cd2Γ) + 4 * (Module.finrank ℝ E : ℝ) * (CΓ * CdΓ) :=
      add_le_add (add_le_add (hd2Γ d j i k l) (hd2Γ d k i j l)) hquad
    _ = 2 * Cd2Γ + 4 * (Module.finrank ℝ E : ℝ) * (CΓ * CdΓ) := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciD_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d i k : Fin (Module.finrank ℝ E))
    {CΓ CdΓ Cd2Γ : ℝ} (hCΓ_nn : 0 ≤ CΓ) (hCdΓ_nn : 0 ≤ CdΓ)
    (hΓ : ∀ a b c, |chartChristoffel (I := I) g α a b c y| ≤ CΓ)
    (hdΓ : ∀ e a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartChristoffel (I := I) g α a b c) y| ≤ CdΓ)
    (hd2Γ : ∀ e r a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g α a b c)) y| ≤ Cd2Γ) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRicciTensor (I := I) g α i k) y| ≤
      (Module.finrank ℝ E : ℝ) *
        (2 * Cd2Γ + 4 * (Module.finrank ℝ E : ℝ) * (CΓ * CdΓ)) := by
  classical
  rw [partial_chartRicci (I := I) g α d i k hy]
  calc
    |∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g α i j k j) y| ≤
      ∑ j : Fin (Module.finrank ℝ E),
        |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g α i j k j) y| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (Module.finrank ℝ E),
        (2 * Cd2Γ + 4 * (Module.finrank ℝ E : ℝ) * (CΓ * CdΓ)) := by
      exact Finset.sum_le_sum fun j _ =>
        chartRiemannD_le (I := I) (M := M) g α hy d i j k j hCΓ_nn hCdΓ_nn hΓ hdΓ hd2Γ
    _ = (Module.finrank ℝ E : ℝ) *
        (2 * Cd2Γ + 4 * (Module.finrank ℝ E : ℝ) * (CΓ * CdΓ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem partial2_deTurckVF
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (d m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g g_bg α k)) y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b)) y *
            (chartChristoffel (I := I) g α a b k y -
              chartChristoffel (I := I) g_bg α a b k y) +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α a b k) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g_bg α a b k) y) +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y) +
          chartInvGramOnE (I := I) g α a b y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k)) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y)) := by
  classical
  let s : Set E := interior (extChartAt I α).target
  have hs_open : IsOpen s := isOpen_interior
  have hEqOn : Set.EqOn
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g g_bg α k))
      (fun z => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) z *
            (chartChristoffel (I := I) g α a b k z -
              chartChristoffel (I := I) g_bg α a b k z) +
          chartInvGramOnE (I := I) g α a b z *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k) z -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) z))) s := by
    intro z hz
    exact partialDeriv_chartDeTurckVFComp_eq (I := I) g g_bg α m k hz
  have hCongr := partialDerivWithin_congr_of_eqOn_of_mem
    (E := E) (i := d) hEqOn hy
  rw [partialDerivWithin_eq_partialDeriv_of_isOpen hs_open hy,
    partialDerivWithin_eq_partialDeriv_of_isOpen hs_open hy] at hCongr
  rw [hCongr]
  have hSummand : ∀ a b : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) z *
          (chartChristoffel (I := I) g α a b k z -
            chartChristoffel (I := I) g_bg α a b k z) +
        chartInvGramOnE (I := I) g α a b z *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k) z -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) z)) y := by
    intro a b
    exact ((invD_diffAt (I := I) g α m a b hy).mul
      ((christ_diffAt (I := I) g α a b k hy).sub
        (christ_diffAt (I := I) g_bg α a b k hy))).add
      ((inv_diffAt (I := I) g α a b hy).mul
        ((christD_diffAt (I := I) g α m a b k hy).sub
          (christD_diffAt (I := I) g_bg α m a b k hy)))
  rw [partialDeriv_sum (i := d) Finset.univ _
      (fun a _ => DifferentiableAt.fun_sum fun b _ => hSummand a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialDeriv_sum (i := d) Finset.univ _ (fun b _ => hSummand a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hInvD := invD_diffAt (I := I) g α m a b hy
  have hΓdiff := (christ_diffAt (I := I) g α a b k hy).sub
    (christ_diffAt (I := I) g_bg α a b k hy)
  have hInv := inv_diffAt (I := I) g α a b hy
  have hΓDdiff := (christD_diffAt (I := I) g α m a b k hy).sub
    (christD_diffAt (I := I) g_bg α m a b k hy)
  rw [partialDeriv_add (i := d)
      (fun z => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) z *
        (chartChristoffel (I := I) g α a b k z -
          chartChristoffel (I := I) g_bg α a b k z))
      (fun z => chartInvGramOnE (I := I) g α a b z *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k) z -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) z))
      (hInvD.mul hΓdiff) (hInv.mul hΓDdiff),
    partialDeriv_mul (i := d)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b))
      (fun z => chartChristoffel (I := I) g α a b k z -
        chartChristoffel (I := I) g_bg α a b k z) hInvD hΓdiff,
    partialDeriv_mul (i := d) (chartInvGramOnE (I := I) g α a b)
      (fun z => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k) z -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) z)
      hInv hΓDdiff,
    partialDeriv_sub (i := d) (chartChristoffel (I := I) g α a b k)
      (chartChristoffel (I := I) g_bg α a b k)
      (christ_diffAt (I := I) g α a b k hy)
      (christ_diffAt (I := I) g_bg α a b k hy),
    partialDeriv_sub (i := d)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k))
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k))
      (christD_diffAt (I := I) g α m a b k hy)
      (christD_diffAt (I := I) g_bg α m a b k hy)]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem deTurckVFD2_le
    (g g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m k : Fin (Module.finrank ℝ E))
    {M_b D T P R S : ℝ} (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hMb : ∀ a b, |chartInvGramOnE (I := I) g α a b y| ≤ M_b)
    (hD : ∀ e a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g α a b) y| ≤ D)
    (hT : ∀ e r a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g α a b)) y| ≤ T)
    (hP : ∀ a b, |chartChristoffel (I := I) g α a b k y -
      chartChristoffel (I := I) g_bg α a b k y| ≤ P)
    (hR : ∀ e a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartChristoffel (I := I) g α a b k) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g_bg α a b k) y| ≤ R)
    (hS : ∀ e r a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g α a b k)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g_bg α a b k)) y| ≤ S) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g g_bg α k)) y| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (T * P + 2 * D * R + M_b * S) := by
  classical
  rw [partial2_deTurckVF (I := I) g g_bg α d m k hy]
  have hterm : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b)) y *
          (chartChristoffel (I := I) g α a b k y -
            chartChristoffel (I := I) g_bg α a b k y) +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g α a b k) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g_bg α a b k) y) +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y) +
        chartInvGramOnE (I := I) g α a b y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k)) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y)| ≤
        T * P + 2 * D * R + M_b * S := by
    intro a b
    calc
      |_ + _ + _ + _| ≤ ((|_| + |_|) + |_|) + |_| := abs_add4_le _ _ _ _
      _ ≤ ((T * P + D * R) + D * R) + M_b * S := by
        exact add_le_add
          (add_le_add
            (add_le_add (abs_mul_le hT_nn (hT d m a b) (hP a b))
              (abs_mul_le hD_nn (hD m a b) (hR d a b)))
            (abs_mul_le hD_nn (hD d a b) (hR m a b)))
          (abs_mul_le hMb_nn (hMb a b) (hS d m a b))
      _ = T * P + 2 * D * R + M_b * S := by ring
  calc
    |∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), _| ≤
        ∑ a : Fin (Module.finrank ℝ E), |∑ b : Fin (Module.finrank ℝ E), _| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin (Module.finrank ℝ E),
        ∑ _b : Fin (Module.finrank ℝ E), (T * P + 2 * D * R + M_b * S) := by
      refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun b _ => hterm a b
    _ = (Module.finrank ℝ E : ℝ) ^ 2 * (T * P + 2 * D * R + M_b * S) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma gram_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartGramOnE (I := I) g α i j) y := by
  exact (((chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset).contDiffAt
    (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma gramD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (d i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α i j)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset) d
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma vf_diffAt
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartDeTurckVFComp (I := I) g g_bg α k) y := by
  rw [show chartDeTurckVFComp (I := I) g g_bg α k = fun z =>
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α a b z *
          (chartChristoffel (I := I) g α a b k z -
            chartChristoffel (I := I) g_bg α a b k z) from rfl]
  exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    (inv_diffAt (I := I) g α a b hy).mul
      ((christ_diffAt (I := I) g α a b k hy).sub
        (christ_diffAt (I := I) g_bg α a b k hy))

omit [NeZero (Module.finrank ℝ E)] in
private lemma vfD_diffAt
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g g_bg α k)) y := by
  classical
  let F : E → ℝ := fun z =>
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) z *
          (chartChristoffel (I := I) g α a b k z -
            chartChristoffel (I := I) g_bg α a b k z) +
        chartInvGramOnE (I := I) g α a b z *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α a b k) z -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) z))
  have hF : DifferentiableAt ℝ F y := by
    dsimp [F]
    exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((invD_diffAt (I := I) g α m a b hy).mul
        ((christ_diffAt (I := I) g α a b k hy).sub
          (christ_diffAt (I := I) g_bg α a b k hy))).add
        ((inv_diffAt (I := I) g α a b hy).mul
          ((christD_diffAt (I := I) g α m a b k hy).sub
            (christD_diffAt (I := I) g_bg α m a b k hy)))
  have hEq : F =ᶠ[𝓝 y]
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g g_bg α k) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact (partialDeriv_chartDeTurckVFComp_eq (I := I) g g_bg α m k hz).symm
  exact hF.congr_of_eventuallyEq hEq.symm

omit [NeZero (Module.finrank ℝ E)] in
private lemma ricci_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartRicciTensor (I := I) g α i j) y := by
  classical
  rw [show chartRicciTensor (I := I) g α i j = fun z =>
      ∑ k : Fin (Module.finrank ℝ E), chartRiemannTensor (I := I) g α i k j k z by
        funext z; rw [chartRicciTensor_def]]
  exact DifferentiableAt.fun_sum fun k _ => riemann_diffAt (I := I) g α i k j k hy

omit [NeZero (Module.finrank ℝ E)] in
private lemma lie_diffAt
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartLieDeTurckComp (I := I) g g_bg α i j) y := by
  classical
  have hA : ∀ k : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => chartDeTurckVFComp (I := I) g g_bg α k z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) z) y := fun k =>
    (vf_diffAt (I := I) g g_bg α k hy).mul (gramD_diffAt (I := I) g α k i j hy)
  have hB : ∀ k : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) z) y :=
    fun k => (gram_diffAt (I := I) g α k j hy).mul
      (vfD_diffAt (I := I) g g_bg α i k hy)
  have hC : ∀ k : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) z) y :=
    fun k => (gram_diffAt (I := I) g α i k hy).mul
      (vfD_diffAt (I := I) g g_bg α j k hy)
  rw [show chartLieDeTurckComp (I := I) g g_bg α i j = fun z =>
      (∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g g_bg α k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) z) +
      (∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) z) +
      (∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) z) from rfl]
  exact ((DifferentiableAt.fun_sum fun k _ => hA k).add
    (DifferentiableAt.fun_sum fun k _ => hB k)).add
      (DifferentiableAt.fun_sum fun k _ => hC k)

omit [NeZero (Module.finrank ℝ E)] in
theorem partial_chartLie
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (d i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartLieDeTurckComp (I := I) g g_bg α i j) y =
      (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartDeTurckVFComp (I := I) g g_bg α k) y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) y +
          chartDeTurckVFComp (I := I) g g_bg α k y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)) y)) +
      (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α k j) y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) y +
          chartGramOnE (I := I) g α k j y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (chartDeTurckVFComp (I := I) g g_bg α k)) y)) +
      (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α i k) y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) y +
          chartGramOnE (I := I) g α i k y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (chartDeTurckVFComp (I := I) g g_bg α k)) y)) := by
  classical
  have hA : ∀ k : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => chartDeTurckVFComp (I := I) g g_bg α k z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) z) y := fun k =>
    (vf_diffAt (I := I) g g_bg α k hy).mul (gramD_diffAt (I := I) g α k i j hy)
  have hB : ∀ k : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) z) y :=
    fun k => (gram_diffAt (I := I) g α k j hy).mul
      (vfD_diffAt (I := I) g g_bg α i k hy)
  have hC : ∀ k : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) z) y :=
    fun k => (gram_diffAt (I := I) g α i k hy).mul
      (vfD_diffAt (I := I) g g_bg α j k hy)
  have hAsum : DifferentiableAt ℝ
      (fun z => ∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g g_bg α k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) z) y :=
    DifferentiableAt.fun_sum fun k _ => hA k
  have hBsum : DifferentiableAt ℝ
      (fun z => ∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) z) y :=
    DifferentiableAt.fun_sum fun k _ => hB k
  have hCsum : DifferentiableAt ℝ
      (fun z => ∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) z) y :=
    DifferentiableAt.fun_sum fun k _ => hC k
  rw [show chartLieDeTurckComp (I := I) g g_bg α i j = fun z =>
      (∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g g_bg α k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) z) +
      (∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) z) +
      (∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) z) from rfl,
    partialDeriv_add (i := d)
      (fun z =>
        (∑ k : Fin (Module.finrank ℝ E),
          chartDeTurckVFComp (I := I) g g_bg α k z *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) z) +
        (∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α k j z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) z))
      (fun z => ∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) z)
      (hAsum.add hBsum) hCsum,
    partialDeriv_add (i := d)
      (fun z => ∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g g_bg α k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) z)
      (fun z => ∑ k : Fin (Module.finrank ℝ E), chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) z)
      hAsum hBsum,
    partialDeriv_sum (i := d) Finset.univ _ (fun k _ => hA k),
    partialDeriv_sum (i := d) Finset.univ _ (fun k _ => hB k),
    partialDeriv_sum (i := d) Finset.univ _ (fun k _ => hC k)]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply congrArg₂ (fun a b : ℝ => a + b)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [partialDeriv_mul (i := d)
        (chartDeTurckVFComp (I := I) g g_bg α k)
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j))
        (vf_diffAt (I := I) g g_bg α k hy)
        (gramD_diffAt (I := I) g α k i j hy)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [partialDeriv_mul (i := d)
        (chartGramOnE (I := I) g α k j)
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k))
        (gram_diffAt (I := I) g α k j hy)
        (vfD_diffAt (I := I) g g_bg α i k hy)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_mul (i := d)
      (chartGramOnE (I := I) g α i k)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k))
      (gram_diffAt (I := I) g α i k hy)
      (vfD_diffAt (I := I) g g_bg α j k hy)]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartLieD_abs_le
    (g g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d i j : Fin (Module.finrank ℝ E))
    {Q₀ Q₁ Q₂ V DV D2V : ℝ}
    (hQ₀_nn : 0 ≤ Q₀) (hQ₁_nn : 0 ≤ Q₁) (hV_nn : 0 ≤ V) (hDV_nn : 0 ≤ DV)
    (hgram : ∀ a c, |chartGramOnE (I := I) g α a c y| ≤ Q₀)
    (hdgram : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartGramOnE (I := I) g α a c) y| ≤ Q₁)
    (hd2gram : ∀ e r a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartGramOnE (I := I) g α a c)) y| ≤ Q₂)
    (hvf : ∀ k, |chartDeTurckVFComp (I := I) g g_bg α k y| ≤ V)
    (hdvf : ∀ e k, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartDeTurckVFComp (I := I) g g_bg α k) y| ≤ DV)
    (hd2vf : ∀ e r k, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartDeTurckVFComp (I := I) g g_bg α k)) y| ≤ D2V) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartLieDeTurckComp (I := I) g g_bg α i j) y| ≤
      (Module.finrank ℝ E : ℝ) *
        (3 * DV * Q₁ + V * Q₂ + 2 * Q₀ * D2V) := by
  rw [partial_chartLie (I := I) g g_bg α d i j hy]
  have hA := abs_sum2_mul_le
    (CA := DV) (CB := Q₁) (CC := V) (CD := Q₂)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (chartDeTurckVFComp (I := I) g g_bg α k) y)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) y)
    (fun k => chartDeTurckVFComp (I := I) g g_bg α k y)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)) y)
    hDV_nn hV_nn (fun k => hdvf d k) (fun k => hdgram k i j)
      (fun k => hvf k) (fun k => hd2gram d k i j)
  have hB := abs_sum2_mul_le
    (CA := Q₁) (CB := DV) (CC := Q₀) (CD := D2V)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α k j) y)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
      (chartDeTurckVFComp (I := I) g g_bg α k) y)
    (fun k => chartGramOnE (I := I) g α k j y)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k)) y)
    hQ₁_nn hQ₀_nn (fun k => hdgram d k j) (fun k => hdvf i k)
      (fun k => hgram k j) (fun k => hd2vf d i k)
  have hC := abs_sum2_mul_le
    (CA := Q₁) (CB := DV) (CC := Q₀) (CD := D2V)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α i k) y)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
      (chartDeTurckVFComp (I := I) g g_bg α k) y)
    (fun k => chartGramOnE (I := I) g α i k y)
    (fun k => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k)) y)
    hQ₁_nn hQ₀_nn (fun k => hdgram d i k) (fun k => hdvf j k)
      (fun k => hgram i k) (fun k => hd2vf d j k)
  calc
    |_ + _ + _| ≤ (|_| + |_|) + |_| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (Module.finrank ℝ E : ℝ) * (DV * Q₁ + V * Q₂) +
          (Module.finrank ℝ E : ℝ) * (Q₁ * DV + Q₀ * D2V) +
          (Module.finrank ℝ E : ℝ) * (Q₁ * DV + Q₀ * D2V) :=
      add_le_add (add_le_add hA hB) hC
    _ = (Module.finrank ℝ E : ℝ) *
        (3 * DV * Q₁ + V * Q₂ + 2 * Q₀ * D2V) := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem partial_chartRHS
    (g_bg g : SmoothRiemannianMetric I M) (α : M)
    (d i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartDeTurckRHSComp (I := I) g_bg g α i j) y =
      (-2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRicciTensor (I := I) g α i j) y +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartLieDeTurckComp (I := I) g g_bg α i j) y := by
  have hRic := ricci_diffAt (I := I) g α i j hy
  have hLie := lie_diffAt (I := I) g g_bg α i j hy
  rw [show chartDeTurckRHSComp (I := I) g_bg g α i j = fun z =>
      (-2 : ℝ) * chartRicciTensor (I := I) g α i j z +
        chartLieDeTurckComp (I := I) g g_bg α i j z from rfl,
    partialDeriv_add (i := d)
      (fun z => (-2 : ℝ) * chartRicciTensor (I := I) g α i j z)
      (chartLieDeTurckComp (I := I) g g_bg α i j)
      (hRic.const_mul (-2 : ℝ)) hLie,
    partialDeriv_const_mul (i := d) (-2 : ℝ)
      (chartRicciTensor (I := I) g α i j) hRic]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRHSD_abs_le
    (g_bg g : SmoothRiemannianMetric I M) (α : M)
    (d i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    {CRicD CLieD : ℝ}
    (hRic : |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRicciTensor (I := I) g α i j) y| ≤ CRicD)
    (hLie : |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (chartLieDeTurckComp (I := I) g g_bg α i j) y| ≤ CLieD) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartDeTurckRHSComp (I := I) g_bg g α i j) y| ≤
      2 * CRicD + CLieD := by
  rw [partial_chartRHS (I := I) g_bg g α d i j hy]
  calc
    |(-2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRicciTensor (I := I) g α i j) y +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartLieDeTurckComp (I := I) g g_bg α i j) y| ≤
      |(-2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartRicciTensor (I := I) g α i j) y| +
        |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartLieDeTurckComp (I := I) g g_bg α i j) y| := abs_add_le _ _
    _ ≤ 2 * CRicD + CLieD := by
      apply add_le_add
      · rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left hRic (by norm_num)
      · exact hLie

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/RHS/FirstDerivativeBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/RHS/FirstDerivativeLipschitz.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma prod_sub_bnd
    {a₁ a₂ b₁ b₂ A B Cₐ Cb J : ℝ}
    (hA_nn : 0 ≤ A) (hCa_nn : 0 ≤ Cₐ) (hJ_nn : 0 ≤ J)
    (ha₂ : |a₂| ≤ A) (hb₁ : |b₁| ≤ B)
    (ha : |a₁ - a₂| ≤ Cₐ * J) (hb : |b₁ - b₂| ≤ Cb * J) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Cₐ * B + A * Cb) * J := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  calc
    |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| ≤
        |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ (Cₐ * J) * B + A * (Cb * J) := add_le_add
      (mul_le_mul ha hb₁ (abs_nonneg _) (mul_nonneg hCa_nn hJ_nn))
      (mul_le_mul ha₂ hb (abs_nonneg _) hA_nn)
    _ = (Cₐ * B + A * Cb) * J := by ring

private lemma abs_sum2_bnd
    {n : ℕ} (F : Fin n → Fin n → ℝ) {C : ℝ}
    (hF : ∀ a b, |F a b| ≤ C) :
    |∑ a, ∑ b, F a b| ≤ (n : ℝ) ^ 2 * C := by
  classical
  calc
    |∑ a, ∑ b, F a b| ≤ ∑ a, |∑ b, F a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, C := by
      refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun b _ => hF a b
    _ = (n : ℝ) ^ 2 * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private lemma abs_sum_bnd
    {n : ℕ} (F : Fin n → ℝ) {C : ℝ} (hF : ∀ a, |F a| ≤ C) :
    |∑ a, F a| ≤ (n : ℝ) * C := by
  classical
  calc
    |∑ a, F a| ≤ ∑ a, |F a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, C := Finset.sum_le_sum fun a _ => hF a
    _ = (n : ℝ) * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_pair_sub_bnd
    {n : ℕ} (A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : Fin n → ℝ)
    {A B C D Cₐ Cb Cc Cd J : ℝ}
    (hA_nn : 0 ≤ A) (hCa_nn : 0 ≤ Cₐ) (hC_nn : 0 ≤ C)
    (hCc_nn : 0 ≤ Cc) (hJ_nn : 0 ≤ J)
    (hA₂ : ∀ k, |A₂ k| ≤ A) (hB₁ : ∀ k, |B₁ k| ≤ B)
    (hC₂ : ∀ k, |C₂ k| ≤ C) (hD₁ : ∀ k, |D₁ k| ≤ D)
    (hA : ∀ k, |A₁ k - A₂ k| ≤ Cₐ * J)
    (hB : ∀ k, |B₁ k - B₂ k| ≤ Cb * J)
    (hC : ∀ k, |C₁ k - C₂ k| ≤ Cc * J)
    (hD : ∀ k, |D₁ k - D₂ k| ≤ Cd * J) :
    |Finset.univ.sum (fun k : Fin n => A₁ k * B₁ k + C₁ k * D₁ k) -
      Finset.univ.sum (fun k : Fin n => A₂ k * B₂ k + C₂ k * D₂ k)| ≤
      (n : ℝ) * ((Cₐ * B + A * Cb) + (Cc * D + C * Cd)) * J := by
  classical
  rw [← Finset.sum_sub_distrib]
  let F : Fin n → ℝ := fun k =>
    (A₁ k * B₁ k + C₁ k * D₁ k) - (A₂ k * B₂ k + C₂ k * D₂ k)
  change |∑ k : Fin n, F k| ≤
    (n : ℝ) * ((Cₐ * B + A * Cb) + (Cc * D + C * Cd)) * J
  refine (abs_sum_bnd F (C := ((Cₐ * B + A * Cb) + (Cc * D + C * Cd)) * J) ?_).trans_eq ?_
  · intro k
    dsimp only [F]
    rw [show (A₁ k * B₁ k + C₁ k * D₁ k) - (A₂ k * B₂ k + C₂ k * D₂ k) =
      (A₁ k * B₁ k - A₂ k * B₂ k) + (C₁ k * D₁ k - C₂ k * D₂ k) by ring]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add
      (prod_sub_bnd hA_nn hCa_nn hJ_nn (hA₂ k) (hB₁ k) (hA k) (hB k))
      (prod_sub_bnd hC_nn hCc_nn hJ_nn (hC₂ k) (hD₁ k) (hC k) (hD k))).trans_eq ?_
    ring
  · ring

omit [NeZero (Module.finrank ℝ E)] in
theorem deTurckVFD2_sub
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m k : Fin (Module.finrank ℝ E))
    {M_b D T P R S C₀ C₁ C₂ G₀ G₁ G₂ : ℝ}
    (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hC₀_nn : 0 ≤ C₀) (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hMb₂ : ∀ a b, |chartInvGramOnE (I := I) g₂ α a b y| ≤ M_b)
    (hD₂ : ∀ e a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g₂ α a b) y| ≤ D)
    (hT₂ : ∀ e r a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a b)) y| ≤ T)
    (hP₁ : ∀ a b, |chartChristoffel (I := I) g₁ α a b k y -
      chartChristoffel (I := I) g_bg α a b k y| ≤ P)
    (hR₁ : ∀ e a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartChristoffel (I := I) g₁ α a b k) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g_bg α a b k) y| ≤ R)
    (hS₁ : ∀ e r a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g₁ α a b k)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g_bg α a b k)) y| ≤ S)
    (hInv : ∀ a b, |chartInvGramOnE (I := I) g₁ α a b y -
      chartInvGramOnE (I := I) g₂ α a b y| ≤
        C₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD : ∀ e a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) g₁ α a b) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartInvGramOnE (I := I) g₂ α a b) y| ≤
        C₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD2 : ∀ e r a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₁ α a b)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a b)) y| ≤
        C₂ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓ : ∀ a b q, |chartChristoffel (I := I) g₁ α a b q y -
      chartChristoffel (I := I) g₂ α a b q y| ≤
        G₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓD : ∀ e a b q, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartChristoffel (I := I) g₁ α a b q) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g₂ α a b q) y| ≤
        G₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓD2 : ∀ e r a b q, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g₁ α a b q)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g₂ α a b q)) y| ≤
        G₂ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₂ g_bg α k)) y| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        ((C₂ * P + T * G₀) + 2 * (C₁ * R + D * G₁) + (C₀ * S + M_b * G₂)) *
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set J : ℝ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y with hJ_def
  have hJ_nn : 0 ≤ J := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y
  let K : ℝ := (C₂ * P + T * G₀) + 2 * (C₁ * R + D * G₁) + (C₀ * S + M_b * G₂)
  rw [partial2_deTurckVF (I := I) g₁ g_bg α d m k hy,
    partial2_deTurckVF (I := I) g₂ g_bg α d m k hy,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  let F : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun a b =>
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b)) y *
        (chartChristoffel (I := I) g₁ α a b k y -
          chartChristoffel (I := I) g_bg α a b k y) +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g_bg α a b k) y) +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₁ α a b) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y) +
      chartInvGramOnE (I := I) g₁ α a b y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y)) -
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b)) y *
        (chartChristoffel (I := I) g₂ α a b k y -
          chartChristoffel (I := I) g_bg α a b k y) +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g_bg α a b k) y) +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₂ α a b) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y) +
      chartInvGramOnE (I := I) g₂ α a b y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y))
  change |∑ a, ∑ b, F a b| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * K * J
  refine (abs_sum2_bnd F (C := K * J) ?_).trans_eq ?_
  · intro a b
    dsimp only [F]
    let A₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b)) y *
      (chartChristoffel (I := I) g₁ α a b k y -
        chartChristoffel (I := I) g_bg α a b k y)
    let A₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b)) y *
      (chartChristoffel (I := I) g₂ α a b k y -
        chartChristoffel (I := I) g_bg α a b k y)
    let B₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α a b k) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g_bg α a b k) y)
    let B₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α a b k) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g_bg α a b k) y)
    let C₁' : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₁ α a b) y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y)
    let C₂' : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₂ α a b) y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y)
    let L₁ : ℝ := chartInvGramOnE (I := I) g₁ α a b y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k)) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y)
    let L₂ : ℝ := chartInvGramOnE (I := I) g₂ α a b y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k)) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y)
    change |(A₁ + B₁ + C₁' + L₁) - (A₂ + B₂ + C₂' + L₂)| ≤ K * J
    have hΓ0 : |(chartChristoffel (I := I) g₁ α a b k y -
          chartChristoffel (I := I) g_bg α a b k y) -
        (chartChristoffel (I := I) g₂ α a b k y -
          chartChristoffel (I := I) g_bg α a b k y)| ≤ G₀ * J := by
      rw [show (chartChristoffel (I := I) g₁ α a b k y -
          chartChristoffel (I := I) g_bg α a b k y) -
        (chartChristoffel (I := I) g₂ α a b k y -
          chartChristoffel (I := I) g_bg α a b k y) =
        chartChristoffel (I := I) g₁ α a b k y -
          chartChristoffel (I := I) g₂ α a b k y by ring]
      exact hΓ a b k
    have hΓ1 : ∀ e, |(DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g_bg α a b k) y) -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g₂ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g_bg α a b k) y)| ≤
        G₁ * J := by
      intro e
      rw [show (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g_bg α a b k) y) -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g₂ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g_bg α a b k) y) =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g₂ α a b k) y by ring]
      exact hΓD e a b k
    have hΓ2 : |(DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y) -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y)| ≤
        G₂ * J := by
      rw [show (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y) -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k)) y) =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k)) y by ring]
      exact hΓD2 d m a b k
    have hA : |A₁ - A₂| ≤ (C₂ * P + T * G₀) * J := by
      dsimp only [A₁, A₂]
      exact prod_sub_bnd hT_nn hC₂_nn hJ_nn (hT₂ d m a b) (hP₁ a b)
        (hInvD2 d m a b) hΓ0
    have hB : |B₁ - B₂| ≤ (C₁ * R + D * G₁) * J := by
      dsimp only [B₁, B₂]
      exact prod_sub_bnd hD_nn hC₁_nn hJ_nn (hD₂ m a b) (hR₁ d a b)
        (hInvD m a b) (hΓ1 d)
    have hC : |C₁' - C₂'| ≤ (C₁ * R + D * G₁) * J := by
      dsimp only [C₁', C₂']
      exact prod_sub_bnd hD_nn hC₁_nn hJ_nn (hD₂ d a b) (hR₁ m a b)
        (hInvD d a b) (hΓ1 m)
    have hL : |L₁ - L₂| ≤ (C₀ * S + M_b * G₂) * J := by
      dsimp only [L₁, L₂]
      exact prod_sub_bnd hMb_nn hC₀_nn hJ_nn (hMb₂ a b) (hS₁ d m a b)
        (hInv a b) hΓ2
    rw [show (A₁ + B₁ + C₁' + L₁) - (A₂ + B₂ + C₂' + L₂) =
      (A₁ - A₂) + (B₁ - B₂) + (C₁' - C₂') + (L₁ - L₂) by ring]
    calc
      |(A₁ - A₂) + (B₁ - B₂) + (C₁' - C₂') + (L₁ - L₂)| ≤
          ((|A₁ - A₂| + |B₁ - B₂|) + |C₁' - C₂'|) + |L₁ - L₂| := by
        exact (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (((C₂ * P + T * G₀) * J + (C₁ * R + D * G₁) * J) +
          (C₁ * R + D * G₁) * J) + (C₀ * S + M_b * G₂) * J :=
        add_le_add (add_le_add (add_le_add hA hB) hC) hL
      _ = K * J := by dsimp [K]; ring
  · ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannD_sub
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d i j k l : Fin (Module.finrank ℝ E))
    {CΓ CdΓ G₀ G₁ G₂ : ℝ} (hCdΓ_nn : 0 ≤ CdΓ) (hG₁_nn : 0 ≤ G₁)
    (hΓ₁ : ∀ a b c, |chartChristoffel (I := I) g₁ α a b c y| ≤ CΓ)
    (hΓD₂ : ∀ e a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartChristoffel (I := I) g₂ α a b c) y| ≤ CdΓ)
    (hΓ : ∀ a b c, |chartChristoffel (I := I) g₁ α a b c y -
      chartChristoffel (I := I) g₂ α a b c y| ≤
        G₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓD : ∀ e a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartChristoffel (I := I) g₁ α a b c) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g₂ α a b c) y| ≤
        G₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓD2 : ∀ e r a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g₁ α a b c)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g₂ α a b c)) y| ≤
        G₂ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g₁ α i j k l) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g₂ α i j k l) y| ≤
      (2 * G₂ + 4 * (Module.finrank ℝ E : ℝ) * (G₁ * CΓ + CdΓ * G₀)) *
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set J : ℝ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y with hJ_def
  have hJ_nn : 0 ≤ J := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y
  let K : ℝ := G₁ * CΓ + CdΓ * G₀
  rw [partial_chartRiemann (I := I) g₁ α d i j k l hy,
    partial_chartRiemann (I := I) g₂ α d i j k l hy]
  let A₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₁ α i k l)) y
  let A₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₂ α i k l)) y
  let B₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₁ α i j l)) y
  let B₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₂ α i j l)) y
  let Q₁ : ℝ := ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α j q l) y *
          chartChristoffel (I := I) g₁ α i k q y +
        chartChristoffel (I := I) g₁ α j q l y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i k q) y -
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α k q l) y *
          chartChristoffel (I := I) g₁ α i j q y +
        chartChristoffel (I := I) g₁ α k q l y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i j q) y))
  let Q₂ : ℝ := ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α j q l) y *
          chartChristoffel (I := I) g₂ α i k q y +
        chartChristoffel (I := I) g₂ α j q l y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i k q) y -
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α k q l) y *
          chartChristoffel (I := I) g₂ α i j q y +
        chartChristoffel (I := I) g₂ α k q l y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i j q) y))
  change |(A₁ - B₁ + Q₁) - (A₂ - B₂ + Q₂)| ≤ _
  have hQ : |Q₁ - Q₂| ≤ 4 * (Module.finrank ℝ E : ℝ) * K * J := by
    dsimp only [Q₁, Q₂]
    rw [← Finset.sum_sub_distrib]
    let F : Fin (Module.finrank ℝ E) → ℝ := fun q =>
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α j q l) y *
            chartChristoffel (I := I) g₁ α i k q y +
          chartChristoffel (I := I) g₁ α j q l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i k q) y -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α k q l) y *
            chartChristoffel (I := I) g₁ α i j q y +
          chartChristoffel (I := I) g₁ α k q l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i j q) y)) -
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α j q l) y *
            chartChristoffel (I := I) g₂ α i k q y +
          chartChristoffel (I := I) g₂ α j q l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i k q) y -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α k q l) y *
            chartChristoffel (I := I) g₂ α i j q y +
          chartChristoffel (I := I) g₂ α k q l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i j q) y))
    change |∑ q, F q| ≤ 4 * (Module.finrank ℝ E : ℝ) * K * J
    refine (abs_sum_bnd F (C := 4 * K * J) ?_).trans_eq ?_
    · intro q
      dsimp only [F]
      let U₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartChristoffel (I := I) g₁ α j q l) y *
        chartChristoffel (I := I) g₁ α i k q y
      let U₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartChristoffel (I := I) g₂ α j q l) y *
        chartChristoffel (I := I) g₂ α i k q y
      let V₁ : ℝ := chartChristoffel (I := I) g₁ α j q l y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i k q) y
      let V₂ : ℝ := chartChristoffel (I := I) g₂ α j q l y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i k q) y
      let W₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartChristoffel (I := I) g₁ α k q l) y *
        chartChristoffel (I := I) g₁ α i j q y
      let W₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartChristoffel (I := I) g₂ α k q l) y *
        chartChristoffel (I := I) g₂ α i j q y
      let Z₁ : ℝ := chartChristoffel (I := I) g₁ α k q l y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i j q) y
      let Z₂ : ℝ := chartChristoffel (I := I) g₂ α k q l y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i j q) y
      change |(U₁ + V₁ - (W₁ + Z₁)) - (U₂ + V₂ - (W₂ + Z₂))| ≤ 4 * K * J
      have hU : |U₁ - U₂| ≤ K * J := by
        dsimp only [U₁, U₂]
        exact prod_sub_bnd hCdΓ_nn hG₁_nn hJ_nn (hΓD₂ d j q l) (hΓ₁ i k q)
          (hΓD d j q l) (hΓ i k q)
      have hV : |V₁ - V₂| ≤ K * J := by
        dsimp only [V₁, V₂]
        rw [show chartChristoffel (I := I) g₁ α j q l y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i k q) y -
            chartChristoffel (I := I) g₂ α j q l y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i k q) y =
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i k q) y *
              chartChristoffel (I := I) g₁ α j q l y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i k q) y *
              chartChristoffel (I := I) g₂ α j q l y by ring]
        refine (prod_sub_bnd hCdΓ_nn hG₁_nn hJ_nn
          (hΓD₂ d i k q) (hΓ₁ j q l) (hΓD d i k q) (hΓ j q l)).trans_eq ?_
        dsimp [K]
      have hW : |W₁ - W₂| ≤ K * J := by
        dsimp only [W₁, W₂]
        exact prod_sub_bnd hCdΓ_nn hG₁_nn hJ_nn (hΓD₂ d k q l) (hΓ₁ i j q)
          (hΓD d k q l) (hΓ i j q)
      have hZ : |Z₁ - Z₂| ≤ K * J := by
        dsimp only [Z₁, Z₂]
        rw [show chartChristoffel (I := I) g₁ α k q l y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i j q) y -
            chartChristoffel (I := I) g₂ α k q l y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i j q) y =
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₁ α i j q) y *
              chartChristoffel (I := I) g₁ α k q l y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g₂ α i j q) y *
              chartChristoffel (I := I) g₂ α k q l y by ring]
        refine (prod_sub_bnd hCdΓ_nn hG₁_nn hJ_nn
          (hΓD₂ d i j q) (hΓ₁ k q l) (hΓD d i j q) (hΓ k q l)).trans_eq ?_
        dsimp [K]
      rw [show (U₁ + V₁ - (W₁ + Z₁)) - (U₂ + V₂ - (W₂ + Z₂)) =
        (U₁ - U₂) + (V₁ - V₂) - ((W₁ - W₂) + (Z₁ - Z₂)) by ring]
      calc
        |(U₁ - U₂) + (V₁ - V₂) - ((W₁ - W₂) + (Z₁ - Z₂))| ≤
            (|U₁ - U₂| + |V₁ - V₂|) + (|W₁ - W₂| + |Z₁ - Z₂|) := by
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
        _ ≤ (K * J + K * J) + (K * J + K * J) :=
          add_le_add (add_le_add hU hV) (add_le_add hW hZ)
        _ = 4 * K * J := by ring
    · ring
  rw [show (A₁ - B₁ + Q₁) - (A₂ - B₂ + Q₂) =
    (A₁ - A₂) - (B₁ - B₂) + (Q₁ - Q₂) by ring]
  calc
    |(A₁ - A₂) - (B₁ - B₂) + (Q₁ - Q₂)| ≤
        (|A₁ - A₂| + |B₁ - B₂|) + |Q₁ - Q₂| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (G₂ * J + G₂ * J) + 4 * (Module.finrank ℝ E : ℝ) * K * J :=
      add_le_add (add_le_add (hΓD2 d j i k l) (hΓD2 d k i j l)) hQ
    _ = (2 * G₂ + 4 * (Module.finrank ℝ E : ℝ) *
        (G₁ * CΓ + CdΓ * G₀)) * J := by
      dsimp [K]
      ring


omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciD_sub
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d i k : Fin (Module.finrank ℝ E))
    {CΓ CdΓ G₀ G₁ G₂ : ℝ} (hCdΓ_nn : 0 ≤ CdΓ) (hG₁_nn : 0 ≤ G₁)
    (hΓ₁ : ∀ a b c, |chartChristoffel (I := I) g₁ α a b c y| ≤ CΓ)
    (hΓD₂ : ∀ e a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartChristoffel (I := I) g₂ α a b c) y| ≤ CdΓ)
    (hΓ : ∀ a b c, |chartChristoffel (I := I) g₁ α a b c y -
      chartChristoffel (I := I) g₂ α a b c y| ≤
        G₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓD : ∀ e a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartChristoffel (I := I) g₁ α a b c) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartChristoffel (I := I) g₂ α a b c) y| ≤
        G₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓD2 : ∀ e r a b c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g₁ α a b c)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartChristoffel (I := I) g₂ α a b c)) y| ≤
        G₂ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRicciTensor (I := I) g₁ α i k) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRicciTensor (I := I) g₂ α i k) y| ≤
      (Module.finrank ℝ E : ℝ) *
        (2 * G₂ + 4 * (Module.finrank ℝ E : ℝ) * (G₁ * CΓ + CdΓ * G₀)) *
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  rw [partial_chartRicci (I := I) g₁ α d i k hy,
    partial_chartRicci (I := I) g₂ α d i k hy,
    ← Finset.sum_sub_distrib]
  set J : ℝ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y with hJ_def
  let K : ℝ := 2 * G₂ + 4 * (Module.finrank ℝ E : ℝ) * (G₁ * CΓ + CdΓ * G₀)
  let F : Fin (Module.finrank ℝ E) → ℝ := fun j =>
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g₁ α i j k j) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartRiemannTensor (I := I) g₂ α i j k j) y
  change |∑ j, F j| ≤ (Module.finrank ℝ E : ℝ) * K * J
  refine (abs_sum_bnd F (C := K * J) ?_).trans_eq ?_
  · intro j
    dsimp only [F, K]
    exact chartRiemannD_sub (I := I) (M := M) g₁ g₂ α hy d i j k j
      hCdΓ_nn hG₁_nn hΓ₁ hΓD₂ hΓ hΓD hΓD2
  · ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartLieD_sub
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d i j : Fin (Module.finrank ℝ E))
    {Q₀ Q₁ Q₂ V DV D2V W₀ W₁ W₂ : ℝ}
    (hV_nn : 0 ≤ V) (hDV_nn : 0 ≤ DV) (hD2V_nn : 0 ≤ D2V)
    (hW₀_nn : 0 ≤ W₀) (hW₁_nn : 0 ≤ W₁) (hW₂_nn : 0 ≤ W₂)
    (hG₁ : ∀ a b, |chartGramOnE (I := I) g₁ α a b y| ≤ Q₀)
    (hGD₁ : ∀ e a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartGramOnE (I := I) g₁ α a b) y| ≤ Q₁)
    (hGD2₁ : ∀ e r a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartGramOnE (I := I) g₁ α a b)) y| ≤ Q₂)
    (hV₂ : ∀ q, |chartDeTurckVFComp (I := I) g₂ g_bg α q y| ≤ V)
    (hVD₂ : ∀ e q, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartDeTurckVFComp (I := I) g₂ g_bg α q) y| ≤ DV)
    (hVD2₂ : ∀ e r q, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y| ≤ D2V)
    (hVsub : ∀ q, |chartDeTurckVFComp (I := I) g₁ g_bg α q y -
      chartDeTurckVFComp (I := I) g₂ g_bg α q y| ≤
        W₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hVDsub : ∀ e q, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartDeTurckVFComp (I := I) g₁ g_bg α q) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartDeTurckVFComp (I := I) g₂ g_bg α q) y| ≤
        W₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hVD2sub : ∀ e r q, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y| ≤
        W₂ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartLieDeTurckComp (I := I) g₁ g_bg α i j) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartLieDeTurckComp (I := I) g₂ g_bg α i j) y| ≤
      (Module.finrank ℝ E : ℝ) *
        (((W₁ * Q₁ + DV) + (W₀ * Q₂ + V)) +
          2 * ((W₁ * Q₁ + DV) + (W₂ * Q₀ + D2V))) *
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set J : ℝ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y with hJ_def
  have hJ_nn : 0 ≤ J := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y
  have hJ₂_le : DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y ≤ J :=
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_le_chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y
  have hJ₁_le : DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y ≤ J :=
    (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y).trans hJ₂_le
  have hGram : ∀ a b, |chartGramOnE (I := I) g₁ α a b y -
      chartGramOnE (I := I) g₂ α a b y| ≤ 1 * J := by
    intro a b
    rw [one_mul, chartGramOnE_def, chartGramOnE_def]
    exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_sub_entry_abs_le_chartGramDiffSum (I := I) (M := M)
      g₁ g₂ α ((extChartAt I α).symm y) a b).trans
        ((DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans hJ₁_le)
  have hGramD : ∀ e a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartGramOnE (I := I) g₁ α a b) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartGramOnE (I := I) g₂ α a b) y| ≤ 1 * J := by
    intro e a b
    rw [one_mul]
    exact (DifferentialGeometry.Tensor.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
      (I := I) (M := M) g₁ g₂ α y e a b).trans
        ((DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans hJ₁_le)
  have hGramD2 : ∀ e r a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartGramOnE (I := I) g₁ α a b)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartGramOnE (I := I) g₂ α a b)) y| ≤ 1 * J := by
    intro e r a b
    rw [one_mul]
    exact (DifferentialGeometry.Tensor.Coordinates.partialDeriv2_chartGramOnE_sub_abs_le_chartGramPartial2DiffSum
      (I := I) (M := M) g₁ g₂ α y e r a b).trans
        ((DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y).trans hJ₂_le)
  let K_A : ℝ := (W₁ * Q₁ + DV) + (W₀ * Q₂ + V)
  let K_B : ℝ := (W₁ * Q₁ + DV) + (W₂ * Q₀ + D2V)
  rw [partial_chartLie (I := I) g₁ g_bg α d i j hy,
    partial_chartLie (I := I) g₂ g_bg α d i j hy]
  let A₁ : ℝ := ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartDeTurckVFComp (I := I) g₁ g_bg α q) y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) g₁ α i j) y +
      chartDeTurckVFComp (I := I) g₁ g_bg α q y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) g₁ α i j)) y)
  let A₂ : ℝ := ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartDeTurckVFComp (I := I) g₂ g_bg α q) y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) g₂ α i j) y +
      chartDeTurckVFComp (I := I) g₂ g_bg α q y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) g₂ α i j)) y)
  let B₁ : ℝ := ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α q j) y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α q) y +
      chartGramOnE (I := I) g₁ α q j y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y)
  let B₂ : ℝ := ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α q j) y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α q) y +
      chartGramOnE (I := I) g₂ α q j y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y)
  let C₁ : ℝ := ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α i q) y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α q) y +
      chartGramOnE (I := I) g₁ α i q y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y)
  let C₂ : ℝ := ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α i q) y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α q) y +
      chartGramOnE (I := I) g₂ α i q y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y)
  change |(A₁ + B₁ + C₁) - (A₂ + B₂ + C₂)| ≤
    (Module.finrank ℝ E : ℝ) * (K_A + 2 * K_B) * J
  have hA : |A₁ - A₂| ≤ (Module.finrank ℝ E : ℝ) * K_A * J := by
    dsimp only [A₁, A₂]
    refine (sum_pair_sub_bnd
      (A₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartDeTurckVFComp (I := I) g₁ g_bg α q) y)
      (A₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartDeTurckVFComp (I := I) g₂ g_bg α q) y)
      (B₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) g₁ α i j) y)
      (B₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) g₂ α i j) y)
      (C₁ := fun q => chartDeTurckVFComp (I := I) g₁ g_bg α q y)
      (C₂ := fun q => chartDeTurckVFComp (I := I) g₂ g_bg α q y)
      (D₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) g₁ α i j)) y)
      (D₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) g₂ α i j)) y)
      hDV_nn hW₁_nn hV_nn hW₀_nn hJ_nn
      (fun q => hVD₂ d q) (fun q => hGD₁ q i j) hV₂ (fun q => hGD2₁ d q i j)
      (fun q => hVDsub d q) (fun q => hGramD q i j) hVsub
      (fun q => hGramD2 d q i j)).trans_eq ?_
    dsimp [K_A]
    ring
  have hB : |B₁ - B₂| ≤ (Module.finrank ℝ E : ℝ) * K_B * J := by
    dsimp only [B₁, B₂]
    rw [show (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α q j) y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α q) y +
            chartGramOnE (I := I) g₁ α q j y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y)) =
        ∑ q, (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (chartDeTurckVFComp (I := I) g₁ g_bg α q) y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α q j) y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y *
            chartGramOnE (I := I) g₁ α q j y) by
          apply Finset.sum_congr rfl
          intro q _
          ring,
      show (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α q j) y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α q) y +
            chartGramOnE (I := I) g₂ α q j y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y)) =
        ∑ q, (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (chartDeTurckVFComp (I := I) g₂ g_bg α q) y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α q j) y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y *
            chartGramOnE (I := I) g₂ α q j y) by
          apply Finset.sum_congr rfl
          intro q _
          ring]
    refine (sum_pair_sub_bnd
      (A₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (chartDeTurckVFComp (I := I) g₁ g_bg α q) y)
      (A₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (chartDeTurckVFComp (I := I) g₂ g_bg α q) y)
      (B₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α q j) y)
      (B₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α q j) y)
      (C₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y)
      (C₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y)
      (D₁ := fun q => chartGramOnE (I := I) g₁ α q j y)
      (D₂ := fun q => chartGramOnE (I := I) g₂ α q j y)
      hDV_nn hW₁_nn hD2V_nn hW₂_nn hJ_nn
      (fun q => hVD₂ i q) (fun q => hGD₁ d q j) (fun q => hVD2₂ d i q)
      (fun q => hG₁ q j) (fun q => hVDsub i q) (fun q => hGramD d q j)
      (fun q => hVD2sub d i q) (fun q => hGram q j)).trans_eq ?_
    dsimp [K_B]
    ring
  have hC : |C₁ - C₂| ≤ (Module.finrank ℝ E : ℝ) * K_B * J := by
    dsimp only [C₁, C₂]
    rw [show (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α i q) y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α q) y +
            chartGramOnE (I := I) g₁ α i q y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y)) =
        ∑ q, (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartDeTurckVFComp (I := I) g₁ g_bg α q) y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α i q) y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y *
            chartGramOnE (I := I) g₁ α i q y) by
          apply Finset.sum_congr rfl
          intro q _
          ring,
      show (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α i q) y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α q) y +
            chartGramOnE (I := I) g₂ α i q y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y)) =
        ∑ q, (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartDeTurckVFComp (I := I) g₂ g_bg α q) y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α i q) y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y *
            chartGramOnE (I := I) g₂ α i q y) by
          apply Finset.sum_congr rfl
          intro q _
          ring]
    refine (sum_pair_sub_bnd
      (A₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (chartDeTurckVFComp (I := I) g₁ g_bg α q) y)
      (A₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (chartDeTurckVFComp (I := I) g₂ g_bg α q) y)
      (B₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α i q) y)
      (B₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α i q) y)
      (C₁ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α q)) y)
      (C₂ := fun q => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α q)) y)
      (D₁ := fun q => chartGramOnE (I := I) g₁ α i q y)
      (D₂ := fun q => chartGramOnE (I := I) g₂ α i q y)
      hDV_nn hW₁_nn hD2V_nn hW₂_nn hJ_nn
      (fun q => hVD₂ j q) (fun q => hGD₁ d i q) (fun q => hVD2₂ d j q)
      (fun q => hG₁ i q) (fun q => hVDsub j q) (fun q => hGramD d i q)
      (fun q => hVD2sub d j q) (fun q => hGram i q)).trans_eq ?_
    dsimp [K_B]
    ring
  rw [show (A₁ + B₁ + C₁) - (A₂ + B₂ + C₂) =
    (A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂) by ring]
  calc
    |(A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂)| ≤
        (|A₁ - A₂| + |B₁ - B₂|) + |C₁ - C₂| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((Module.finrank ℝ E : ℝ) * K_A * J +
          (Module.finrank ℝ E : ℝ) * K_B * J) +
        (Module.finrank ℝ E : ℝ) * K_B * J := add_le_add (add_le_add hA hB) hC
    _ = (Module.finrank ℝ E : ℝ) * (K_A + 2 * K_B) * J := by ring

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/RHS/FirstDerivativeLipschitz.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/RHS/Bounds/FirstDerivativeUniform.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Analysis.Spectral

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRHSD_pou_lip
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₀ : ℝ) (hQ₀_nn : 0 ≤ Q₀)
    (hQ₀ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ a c : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ Q₀)
    (Q₁ : ℝ) (hQ₁_nn : 0 ≤ Q₁)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₁Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) gBase α a c)
              (extChartAt I α b)| ≤ Q₁)
    (Q₂ : ℝ) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂)
    (hQ₂Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) gBase α a c)) (extChartAt I α b)| ≤ Q₂)
    (Q₃ : ℝ) (hQ₃_nn : 0 ≤ Q₃)
    (hQ₃ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gSeq k) α a c))) (extChartAt I α b)| ≤ Q₃)
    (hQ₃Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) gBase α a c))) (extChartAt I α b)| ≤ Q₃) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d i j : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α i j)
                  (extChartAt I α b) -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α i j)
                  (extChartAt I α b)| ≤
              C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
                (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  let gAll : Option ι → SmoothRiemannianMetric I M := fun k => k.elim gBase gSeq
  have hequivAll : ∀ k : Option ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gAll k).inner b v v ∧
        (gAll k).inner b v v ≤ Λ * gBase.inner b v v := by
    intro k b v
    cases k with
    | none =>
        have hnonneg : 0 ≤ gBase.inner b v v := by
          rcases eq_or_ne v 0 with rfl | hv
          · simp
          · exact (gBase.pos b v hv).le
        have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
        constructor
        · simpa [gAll] using mul_le_mul_of_nonneg_right
            ((inv_le_one₀ hΛpos).2 hΛ) hnonneg
        · simpa [gAll] using mul_le_mul_of_nonneg_right hΛ hnonneg
    | some k => simpa [gAll] using hequiv k b v
  have hQ₁All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gAll k) α a c)
              (extChartAt I α b)| ≤ Q₁ := by
    intro α hα k b hb m a c
    cases k with
    | none => simpa [gAll] using hQ₁Base α hα b hb m a c
    | some k => simpa [gAll] using hQ₁ α hα k b hb m a c
  have hQ₂All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gAll k) α a c)) (extChartAt I α b)| ≤ Q₂ := by
    intro α hα k b hb d m a c
    cases k with
    | none => simpa [gAll] using hQ₂Base α hα b hb d m a c
    | some k => simpa [gAll] using hQ₂ α hα k b hb d m a c
  have hQ₃All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gAll k) α a c))) (extChartAt I α b)| ≤ Q₃ := by
    intro α hα k b hb e d m a c
    cases k with
    | none => simpa [gAll] using hQ₃Base α hα b hb e d m a c
    | some k => simpa [gAll] using hQ₃ α hα k b hb e d m a c
  obtain ⟨Mb, hMb, hMbAll⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
  obtain ⟨T, hT, hTAll⟩ :=
    DeTurckCoefficients.invGramD2_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁All hQ₂All
  obtain ⟨CΓ, hCΓ, hΓAll⟩ :=
    DeTurckCoefficients.christoffel_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll Q₁ hQ₁_nn hQ₁All
  obtain ⟨CdΓ, hCdΓ, hΓDAll⟩ :=
    DeTurckCoefficients.christoffelD_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
      Q₁ hQ₁_nn hQ₁All Q₂ hQ₂_nn hQ₂All
  obtain ⟨Cd2Γ, hCd2Γ, hΓD2All⟩ :=
    DeTurckCoefficients.christD2_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
      Q₁ Q₂ Q₃ hQ₁_nn hQ₂_nn hQ₃_nn hQ₁All hQ₂All hQ₃All
  obtain ⟨Cinv, hCinv, hInvLip⟩ :=
    DeTurckCoefficients.chartInvGram_pou_lip
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨CD, hCD, hInvDLip⟩ :=
    DeTurckCoefficients.invGramD_pou_lip
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv Q₁ hQ₁_nn hQ₁
  obtain ⟨CT, hCT, hInvD2Lip⟩ :=
    DeTurckCoefficients.invGramD2_pou_lip
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁ hQ₂
  obtain ⟨G₀, hG₀, hΓLip⟩ :=
    DeTurckCoefficients.christoffel_pou_lip
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv Q₁ hQ₁_nn hQ₁
  obtain ⟨G₁, hG₁, hΓDLip⟩ :=
    DeTurckCoefficients.christoffelD_pou_lip
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁ Q₂ hQ₂_nn hQ₂
  obtain ⟨G₂, hG₂, hΓD2Lip⟩ :=
    DeTurckCoefficients.christD2_pou_lip
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ Q₂ Q₃ hQ₁_nn hQ₂_nn hQ₃_nn hQ₁ hQ₂ hQ₃
  let n : ℝ := Module.finrank ℝ E
  let D : ℝ := n ^ 2 * Mb ^ 2 * Q₁
  let P : ℝ := 2 * CΓ
  let R : ℝ := 2 * CdΓ
  let S : ℝ := 2 * Cd2Γ
  let V : ℝ := n ^ 2 * Mb * P
  let DV : ℝ := n ^ 2 * (D * P + Mb * R)
  let D2V : ℝ := n ^ 2 * (T * P + 2 * D * R + Mb * S)
  let W₀ : ℝ := n ^ 2 * (Cinv * P + Mb * G₀)
  let W₁ : ℝ := n ^ 2 * (CD * P + D * G₀ + Cinv * R + Mb * G₁)
  let W₂ : ℝ := n ^ 2 *
    ((CT * P + T * G₀) + 2 * (CD * R + D * G₁) + (Cinv * S + Mb * G₂))
  let RicL : ℝ := n * (2 * G₂ + 4 * n * (G₁ * CΓ + CdΓ * G₀))
  let LieL : ℝ := n *
    (((W₁ * Q₁ + DV) + (W₀ * Q₂ + V)) +
      2 * ((W₁ * Q₁ + DV) + (W₂ * Q₀ + D2V)))
  let C : ℝ := 2 * RicL + LieL + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hDV : 0 ≤ DV := by dsimp [DV]; positivity
  have hD2V : 0 ≤ D2V := by dsimp [D2V]; positivity
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀]; positivity
  have hW₁ : 0 ≤ W₁ := by dsimp [W₁]; positivity
  have hW₂ : 0 ≤ W₂ := by dsimp [W₂]; positivity
  have hRicL : 0 ≤ RicL := by dsimp [RicL]; positivity
  have hLieL : 0 ≤ LieL := by
    dsimp only [LieL]
    have hn0 : (0 : ℝ) ≤ n := by dsimp only [n]; positivity
    have h1 : 0 ≤ W₁ * Q₁ + DV := add_nonneg (mul_nonneg hW₁ hQ₁_nn) hDV
    have h2 : 0 ≤ W₀ * Q₂ + V := add_nonneg (mul_nonneg hW₀ hQ₂_nn) hV
    have h3 : 0 ≤ W₂ * Q₀ + D2V := add_nonneg (mul_nonneg hW₂ hQ₀_nn) hD2V
    exact mul_nonneg hn0 (by linarith)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro α hα k₁ k₂ b hb d i j
  have hbBase : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hbSource : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hbBase
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hbSource
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hbSource)
  have hMb₂ : ∀ a c : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤ Mb := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    simpa [gAll] using hMbAll α hα (some k₂) b hb a c
  have hD₂ : ∀ e a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤ D := by
    intro e a c
    simpa [D, n] using DeTurckCoefficients.invGramD_abs_le
      (I := I) (M := M) (gSeq k₂) α hy hMb.le hMb₂
      (hQ₁ α hα k₂ b hb) e a c
  have hT₂ : ∀ e r a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartInvGramOnE (I := I) (gSeq k₂) α a c)) (extChartAt I α b)| ≤ T := by
    intro e r a c
    simpa [gAll] using hTAll α hα (some k₂) b hb e r a c
  have hΓ₁ : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₁) α a c l (extChartAt I α b)| ≤ CΓ := by
    intro a c l
    simpa [gAll] using hΓAll α hα (some k₁) b hb a c l
  have hΓ₂ : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₂) α a c l (extChartAt I α b)| ≤ CΓ := by
    intro a c l
    simpa [gAll] using hΓAll α hα (some k₂) b hb a c l
  have hΓBase : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| ≤ CΓ := by
    intro a c l
    simpa [gAll] using hΓAll α hα none b hb a c l
  have hΓD₁ : ∀ e a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartChristoffel (I := I) (gSeq k₁) α a c l) (extChartAt I α b)| ≤ CdΓ := by
    intro e a c l
    simpa [gAll] using hΓDAll α hα (some k₁) b hb e a c l
  have hΓD₂ : ∀ e a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartChristoffel (I := I) (gSeq k₂) α a c l) (extChartAt I α b)| ≤ CdΓ := by
    intro e a c l
    simpa [gAll] using hΓDAll α hα (some k₂) b hb e a c l
  have hΓDBase : ∀ e a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| ≤ CdΓ := by
    intro e a c l
    simpa [gAll] using hΓDAll α hα none b hb e a c l
  have hΓD2₁ : ∀ e r a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartChristoffel (I := I) (gSeq k₁) α a c l)) (extChartAt I α b)| ≤ Cd2Γ := by
    intro e r a c l
    simpa [gAll] using hΓD2All α hα (some k₁) b hb e r a c l
  have hΓD2₂ : ∀ e r a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartChristoffel (I := I) (gSeq k₂) α a c l)) (extChartAt I α b)| ≤ Cd2Γ := by
    intro e r a c l
    simpa [gAll] using hΓD2All α hα (some k₂) b hb e r a c l
  have hΓD2Base : ∀ e r a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartChristoffel (I := I) gBase α a c l)) (extChartAt I α b)| ≤ Cd2Γ := by
    intro e r a c l
    simpa [gAll] using hΓD2All α hα none b hb e r a c l
  have hΓBackground₁ : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₁) α a c l (extChartAt I α b) -
        chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| ≤ P := by
    intro a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ CΓ + CΓ := add_le_add (hΓ₁ a c l) (hΓBase a c l)
      _ = P := by dsimp [P]; ring
  have hΓBackground₂ : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₂) α a c l (extChartAt I α b) -
        chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| ≤ P := by
    intro a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ CΓ + CΓ := add_le_add (hΓ₂ a c l) (hΓBase a c l)
      _ = P := by dsimp [P]; ring
  have hΓDBackground₁ : ∀ e a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartChristoffel (I := I) (gSeq k₁) α a c l) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| ≤ R := by
    intro e a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ CdΓ + CdΓ := add_le_add (hΓD₁ e a c l) (hΓDBase e a c l)
      _ = R := by dsimp [R]; ring
  have hΓDBackground₂ : ∀ e a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartChristoffel (I := I) (gSeq k₂) α a c l) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| ≤ R := by
    intro e a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ CdΓ + CdΓ := add_le_add (hΓD₂ e a c l) (hΓDBase e a c l)
      _ = R := by dsimp [R]; ring
  have hΓD2Background₁ : ∀ e r a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartChristoffel (I := I) (gSeq k₁) α a c l)) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartChristoffel (I := I) gBase α a c l)) (extChartAt I α b)| ≤ S := by
    intro e r a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ Cd2Γ + Cd2Γ := add_le_add (hΓD2₁ e r a c l) (hΓD2Base e r a c l)
      _ = S := by dsimp [S]; ring
  have hΓD2Background₂ : ∀ e r a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartChristoffel (I := I) (gSeq k₂) α a c l)) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartChristoffel (I := I) gBase α a c l)) (extChartAt I α b)| ≤ S := by
    intro e r a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ Cd2Γ + Cd2Γ := add_le_add (hΓD2₂ e r a c l) (hΓD2Base e r a c l)
      _ = S := by dsimp [S]; ring
  have hInv : ∀ a c : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α ((extChartAt I α).symm (extChartAt I α b)) := by
    intro a c
    rw [chartInvGramOnE_def, chartInvGramOnE_def, hleft]
    exact hInvLip α hα k₁ k₂ b hb a c
  have hInvD : ∀ e a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₁) α a c) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤
          CD * DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e a c
    exact hInvDLip α hα k₁ k₂ b hb e a c
  have hInvD2 : ∀ e r a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartInvGramOnE (I := I) (gSeq k₁) α a c)) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartInvGramOnE (I := I) (gSeq k₂) α a c)) (extChartAt I α b)| ≤
          CT * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e r a c
    exact hInvD2Lip α hα k₁ k₂ b hb e r a c
  have hΓ : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₁) α a c l (extChartAt I α b) -
        chartChristoffel (I := I) (gSeq k₂) α a c l (extChartAt I α b)| ≤
          G₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro a c l
    exact hΓLip α hα k₁ k₂ b hb a c l
  have hΓD : ∀ e a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartChristoffel (I := I) (gSeq k₁) α a c l) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartChristoffel (I := I) (gSeq k₂) α a c l) (extChartAt I α b)| ≤
          G₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e a c l
    exact hΓDLip α hα k₁ k₂ b hb e a c l
  have hΓD2 : ∀ e r a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartChristoffel (I := I) (gSeq k₁) α a c l)) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartChristoffel (I := I) (gSeq k₂) α a c l)) (extChartAt I α b)| ≤
          G₂ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e r a c l
    exact hΓD2Lip α hα k₁ k₂ b hb e r a c l
  have hJ₂_le : DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_le_chartMetricJet3DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)
  have hJ₁_le : DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)).trans hJ₂_le
  have hG_le : DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α
        ((extChartAt I α).symm (extChartAt I α b)) ≤
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    exact (DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)).trans hJ₁_le
  have hInv3 : ∀ a c : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro a c
    exact (hInv a c).trans (mul_le_mul_of_nonneg_left hG_le hCinv.le)
  have hInvD3 : ∀ e a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₁) α a c) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤
          CD * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e a c
    exact (hInvD e a c).trans (mul_le_mul_of_nonneg_left hJ₁_le hCD.le)
  have hInvD23 : ∀ e r a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartInvGramOnE (I := I) (gSeq k₁) α a c)) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartInvGramOnE (I := I) (gSeq k₂) α a c)) (extChartAt I α b)| ≤
          CT * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e r a c
    exact (hInvD2 e r a c).trans (mul_le_mul_of_nonneg_left hJ₂_le hCT.le)
  have hΓ3 : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₁) α a c l (extChartAt I α b) -
        chartChristoffel (I := I) (gSeq k₂) α a c l (extChartAt I α b)| ≤
          G₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro a c l
    exact (hΓ a c l).trans (mul_le_mul_of_nonneg_left hJ₁_le hG₀.le)
  have hΓD3 : ∀ e a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartChristoffel (I := I) (gSeq k₁) α a c l) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartChristoffel (I := I) (gSeq k₂) α a c l) (extChartAt I α b)| ≤
          G₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e a c l
    exact (hΓD e a c l).trans (mul_le_mul_of_nonneg_left hJ₂_le hG₁.le)
  have hVF₂ : ∀ l : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) (gSeq k₂) gBase α l (extChartAt I α b)| ≤ V := by
    intro l
    simpa [V, n] using DeTurckCoefficients.deTurckVF_abs_le
      (I := I) (M := M) (gSeq k₂) gBase α (extChartAt I α b) l
      hMb.le hMb₂ (fun a c => hΓBackground₂ a c l)
  have hVFD₂ : ∀ e l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartDeTurckVFComp (I := I) (gSeq k₂) gBase α l) (extChartAt I α b)| ≤ DV := by
    intro e l
    simpa [DV, n] using DeTurckCoefficients.deTurckVFD_abs_le
      (I := I) (M := M) (gSeq k₂) gBase α hy e l hD hMb.le
      (hD₂ e) (fun a c => hΓBackground₂ a c l) hMb₂ (fun a c => hΓDBackground₂ e a c l)
  have hVFD2₂ : ∀ e r l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartDeTurckVFComp (I := I) (gSeq k₂) gBase α l)) (extChartAt I α b)| ≤ D2V := by
    intro e r l
    simpa [D2V, n] using DeTurckCoefficients.deTurckVFD2_le
      (I := I) (M := M) (gSeq k₂) gBase α hy e r l
      hMb.le hD hT hMb₂ hD₂ hT₂
      (fun a c => hΓBackground₂ a c l)
      (fun q a c => hΓDBackground₂ q a c l)
      (fun q s a c => hΓD2Background₂ q s a c l)
  have hVFsub : ∀ l : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) (gSeq k₁) gBase α l (extChartAt I α b) -
        chartDeTurckVFComp (I := I) (gSeq k₂) gBase α l (extChartAt I α b)| ≤
          W₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro l
    have h := DeTurckCoefficients.chartDeTurckVFComp_sub_abs_le
      (I := I) (M := M) (gSeq k₁) (gSeq k₂) gBase α
      hCinv.le hMb.le hP hΓBackground₁ hMb₂ hInv hΓ l
    have h' : |chartDeTurckVFComp (I := I) (gSeq k₁) gBase α l (extChartAt I α b) -
        chartDeTurckVFComp (I := I) (gSeq k₂) gBase α l (extChartAt I α b)| ≤
          W₀ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
      simpa [W₀, n] using h
    exact h'.trans (mul_le_mul_of_nonneg_left hJ₁_le hW₀)
  have hVFDsub : ∀ e l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartDeTurckVFComp (I := I) (gSeq k₁) gBase α l) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartDeTurckVFComp (I := I) (gSeq k₂) gBase α l) (extChartAt I α b)| ≤
          W₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e l
    have h := DeTurckCoefficients.partialDeriv_chartDeTurckVFComp_sub_abs_le
      (I := I) (M := M) (gSeq k₁) (gSeq k₂) gBase α hy
      hCD.le hCinv.le hG₀.le hMb.le hP hD hR e l
      (hInvD e) hInv hΓ (hΓD e) hΓBackground₁ hMb₂ (hD₂ e)
      (fun a c q => hΓDBackground₁ e a c q)
    have h' : |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartDeTurckVFComp (I := I) (gSeq k₁) gBase α l) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartDeTurckVFComp (I := I) (gSeq k₂) gBase α l) (extChartAt I α b)| ≤
          W₁ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
      simpa [W₁, n] using h
    exact h'.trans (mul_le_mul_of_nonneg_left hJ₂_le hW₁)
  have hVFD2sub : ∀ e r l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartDeTurckVFComp (I := I) (gSeq k₁) gBase α l)) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
            (chartDeTurckVFComp (I := I) (gSeq k₂) gBase α l)) (extChartAt I α b)| ≤
          W₂ * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e r l
    simpa [W₂, n] using DeTurckCoefficients.deTurckVFD2_sub
      (I := I) (M := M) (gSeq k₁) (gSeq k₂) gBase α hy e r l
      hMb.le hD hT hCinv.le hCD.le hCT.le hMb₂ hD₂ hT₂
      (fun a c => hΓBackground₁ a c l)
      (fun q a c => hΓDBackground₁ q a c l)
      (fun q s a c => hΓD2Background₁ q s a c l)
      hInv3 hInvD3 hInvD23 hΓ3 hΓD3 hΓD2
  have hRic : |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartRicciTensor (I := I) (gSeq k₁) α i j) (extChartAt I α b) -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartRicciTensor (I := I) (gSeq k₂) α i j) (extChartAt I α b)| ≤
        RicL * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    simpa [RicL, n] using DeTurckCoefficients.chartRicciD_sub
      (I := I) (M := M) (gSeq k₁) (gSeq k₂) α hy d i j
      hCdΓ hG₁.le hΓ₁ hΓD₂ hΓ3 hΓD3 hΓD2
  have hLie : |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartLieDeTurckComp (I := I) (gSeq k₁) gBase α i j) (extChartAt I α b) -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartLieDeTurckComp (I := I) (gSeq k₂) gBase α i j) (extChartAt I α b)| ≤
        LieL * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    simpa [LieL, n] using DeTurckCoefficients.chartLieD_sub
      (I := I) (M := M) (gSeq k₁) (gSeq k₂) gBase α hy d i j
      hV hDV hD2V hW₀ hW₁ hW₂
      (hQ₀ α hα k₁ b hb) (hQ₁ α hα k₁ b hb) (hQ₂ α hα k₁ b hb)
      hVF₂ hVFD₂ hVFD2₂ hVFsub hVFDsub hVFD2sub
  rw [partial_chartRHS (I := I) gBase (gSeq k₁) α d i j hy,
    partial_chartRHS (I := I) gBase (gSeq k₂) α d i j hy]
  rw [show ((-2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartRicciTensor (I := I) (gSeq k₁) α i j) (extChartAt I α b) +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartLieDeTurckComp (I := I) (gSeq k₁) gBase α i j) (extChartAt I α b)) -
      ((-2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartRicciTensor (I := I) (gSeq k₂) α i j) (extChartAt I α b) +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartLieDeTurckComp (I := I) (gSeq k₂) gBase α i j) (extChartAt I α b)) =
      (-2 : ℝ) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartRicciTensor (I := I) (gSeq k₁) α i j) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartRicciTensor (I := I) (gSeq k₂) α i j) (extChartAt I α b)) +
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartLieDeTurckComp (I := I) (gSeq k₁) gBase α i j) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartLieDeTurckComp (I := I) (gSeq k₂) gBase α i j) (extChartAt I α b)) by ring]
  refine (abs_add_le _ _).trans ?_
  calc
    |(-2 : ℝ) * (_ - _)| + |_ - _| ≤
        2 * (RicL * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b)) +
        LieL * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      exact add_le_add (mul_le_mul_of_nonneg_left hRic (by norm_num)) hLie
    _ = (2 * RicL + LieL) * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by ring
    _ ≤ C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
        (DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b))

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRHSD_pou_bnd
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₀ : ℝ) (hQ₀_nn : 0 ≤ Q₀)
    (hQ₀ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ a c : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ Q₀)
    (Q₁ : ℝ) (hQ₁_nn : 0 ≤ Q₁)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₁Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) gBase α a c)
              (extChartAt I α b)| ≤ Q₁)
    (Q₂ : ℝ) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂)
    (hQ₂Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) gBase α a c)) (extChartAt I α b)| ≤ Q₂)
    (Q₃ : ℝ) (hQ₃_nn : 0 ≤ Q₃)
    (hQ₃ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gSeq k) α a c))) (extChartAt I α b)| ≤ Q₃)
    (hQ₃Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) gBase α a c))) (extChartAt I α b)| ≤ Q₃) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d i j : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k) α i j)
                (extChartAt I α b)| ≤ C := by
  classical
  let gAll : Option ι → SmoothRiemannianMetric I M := fun k => k.elim gBase gSeq
  have hequivAll : ∀ k : Option ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gAll k).inner b v v ∧
        (gAll k).inner b v v ≤ Λ * gBase.inner b v v := by
    intro k b v
    cases k with
    | none =>
        have hnonneg : 0 ≤ gBase.inner b v v := by
          rcases eq_or_ne v 0 with rfl | hv
          · simp
          · exact (gBase.pos b v hv).le
        have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
        constructor
        · simpa [gAll] using mul_le_mul_of_nonneg_right
            ((inv_le_one₀ hΛpos).2 hΛ) hnonneg
        · simpa [gAll] using mul_le_mul_of_nonneg_right hΛ hnonneg
    | some k => simpa [gAll] using hequiv k b v
  have hQ₁All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gAll k) α a c)
              (extChartAt I α b)| ≤ Q₁ := by
    intro α hα k b hb m a c
    cases k with
    | none => simpa [gAll] using hQ₁Base α hα b hb m a c
    | some k => simpa [gAll] using hQ₁ α hα k b hb m a c
  have hQ₂All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gAll k) α a c)) (extChartAt I α b)| ≤ Q₂ := by
    intro α hα k b hb d m a c
    cases k with
    | none => simpa [gAll] using hQ₂Base α hα b hb d m a c
    | some k => simpa [gAll] using hQ₂ α hα k b hb d m a c
  have hQ₃All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gAll k) α a c))) (extChartAt I α b)| ≤ Q₃ := by
    intro α hα k b hb e d m a c
    cases k with
    | none => simpa [gAll] using hQ₃Base α hα b hb e d m a c
    | some k => simpa [gAll] using hQ₃ α hα k b hb e d m a c
  obtain ⟨Mb, hMb, hMbAll⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
  obtain ⟨T, hT, hTAll⟩ :=
    DeTurckCoefficients.invGramD2_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁All hQ₂All
  obtain ⟨CΓ, hCΓ, hΓAll⟩ :=
    DeTurckCoefficients.christoffel_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll Q₁ hQ₁_nn hQ₁All
  obtain ⟨CdΓ, hCdΓ, hdΓAll⟩ :=
    DeTurckCoefficients.christoffelD_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
      Q₁ hQ₁_nn hQ₁All Q₂ hQ₂_nn hQ₂All
  obtain ⟨Cd2Γ, hCd2Γ, hd2ΓAll⟩ :=
    DeTurckCoefficients.christD2_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
      Q₁ Q₂ Q₃ hQ₁_nn hQ₂_nn hQ₃_nn hQ₁All hQ₂All hQ₃All
  let n : ℝ := Module.finrank ℝ E
  let D : ℝ := n ^ 2 * Mb ^ 2 * Q₁
  let P : ℝ := 2 * CΓ
  let R : ℝ := 2 * CdΓ
  let S : ℝ := 2 * Cd2Γ
  let V : ℝ := n ^ 2 * Mb * P
  let DV : ℝ := n ^ 2 * (D * P + Mb * R)
  let D2V : ℝ := n ^ 2 * (T * P + 2 * D * R + Mb * S)
  let RicD : ℝ := n * (2 * Cd2Γ + 4 * n * (CΓ * CdΓ))
  let LieD : ℝ := n * (3 * DV * Q₁ + V * Q₂ + 2 * Q₀ * D2V)
  let C : ℝ := 2 * RicD + LieD + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hDV : 0 ≤ DV := by dsimp [DV]; positivity
  have hD2V : 0 ≤ D2V := by dsimp [D2V]; positivity
  have hRicD : 0 ≤ RicD := by dsimp [RicD]; positivity
  have hLieD : 0 ≤ LieD := by
    dsimp only [LieD]
    have hn0 : (0 : ℝ) ≤ n := by dsimp only [n]; positivity
    have h1 : 0 ≤ 3 * DV * Q₁ := mul_nonneg (by linarith) hQ₁_nn
    have h2 : 0 ≤ V * Q₂ := mul_nonneg hV hQ₂_nn
    have h3 : 0 ≤ 2 * Q₀ * D2V := mul_nonneg (by linarith) hD2V
    exact mul_nonneg hn0 (by linarith)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro α hα k b hb d i j
  have hbBase : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hbSource : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hbBase
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hbSource
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hbSource)
  have hMbG : ∀ a c : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ Mb := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    simpa [gAll] using hMbAll α hα (some k) b hb a c
  have hDG : ∀ m a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartInvGramOnE (I := I) (gSeq k) α a c) (extChartAt I α b)| ≤ D := by
    intro m a c
    simpa [D, n] using DeTurckCoefficients.invGramD_abs_le
      (I := I) (M := M) (gSeq k) α hy hMb.le hMbG
      (hQ₁ α hα k b hb) m a c
  have hTG : ∀ e m a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartInvGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ T := by
    intro e m a c
    simpa [gAll] using hTAll α hα (some k) b hb e m a c
  have hΓG : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k) α a c l (extChartAt I α b)| ≤ CΓ := by
    intro a c l
    simpa [gAll] using hΓAll α hα (some k) b hb a c l
  have hΓBase : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| ≤ CΓ := by
    intro a c l
    simpa [gAll] using hΓAll α hα none b hb a c l
  have hdΓG : ∀ m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartChristoffel (I := I) (gSeq k) α a c l) (extChartAt I α b)| ≤ CdΓ := by
    intro m a c l
    simpa [gAll] using hdΓAll α hα (some k) b hb m a c l
  have hdΓBase : ∀ m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| ≤ CdΓ := by
    intro m a c l
    simpa [gAll] using hdΓAll α hα none b hb m a c l
  have hd2ΓG : ∀ e m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) (gSeq k) α a c l)) (extChartAt I α b)| ≤ Cd2Γ := by
    intro e m a c l
    simpa [gAll] using hd2ΓAll α hα (some k) b hb e m a c l
  have hd2ΓBase : ∀ e m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) gBase α a c l)) (extChartAt I α b)| ≤ Cd2Γ := by
    intro e m a c l
    simpa [gAll] using hd2ΓAll α hα none b hb e m a c l
  have hΓdiff : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k) α a c l (extChartAt I α b) -
        chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| ≤ P := by
    intro a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ CΓ + CΓ := add_le_add (hΓG a c l) (hΓBase a c l)
      _ = P := by dsimp [P]; ring
  have hdΓdiff : ∀ m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) (gSeq k) α a c l) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| ≤ R := by
    intro m a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ CdΓ + CdΓ := add_le_add (hdΓG m a c l) (hdΓBase m a c l)
      _ = R := by dsimp [R]; ring
  have hd2Γdiff : ∀ e m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (chartChristoffel (I := I) (gSeq k) α a c l)) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (chartChristoffel (I := I) gBase α a c l)) (extChartAt I α b)| ≤ S := by
    intro e m a c l
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ Cd2Γ + Cd2Γ := add_le_add (hd2ΓG e m a c l) (hd2ΓBase e m a c l)
      _ = S := by dsimp [S]; ring
  have hVF : ∀ l : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) (gSeq k) gBase α l (extChartAt I α b)| ≤ V := by
    intro l
    simpa [V, n] using DeTurckCoefficients.deTurckVF_abs_le
      (I := I) (M := M) (gSeq k) gBase α (extChartAt I α b) l hMb.le hMbG
      (fun a c => hΓdiff a c l)
  have hVFD : ∀ m l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartDeTurckVFComp (I := I) (gSeq k) gBase α l) (extChartAt I α b)| ≤ DV := by
    intro m l
    simpa [DV, n] using DeTurckCoefficients.deTurckVFD_abs_le
      (I := I) (M := M) (gSeq k) gBase α hy m l hD hMb.le
      (fun a c => hDG m a c) (fun a c => hΓdiff a c l) hMbG
      (fun a c => hdΓdiff m a c l)
  have hVFD2 : ∀ e m l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartDeTurckVFComp (I := I) (gSeq k) gBase α l)) (extChartAt I α b)| ≤ D2V := by
    intro e m l
    simpa [D2V, n] using DeTurckCoefficients.deTurckVFD2_le
      (I := I) (M := M) (gSeq k) gBase α hy e m l hMb.le hD hT
      hMbG hDG hTG (fun a c => hΓdiff a c l)
      (fun r a c => hdΓdiff r a c l) (fun q r a c => hd2Γdiff q r a c l)
  have hRicci :
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartRicciTensor (I := I) (gSeq k) α i j) (extChartAt I α b)| ≤ RicD := by
    simpa [RicD, n] using DeTurckCoefficients.chartRicciD_abs_le
      (I := I) (M := M) (gSeq k) α hy d i j hCΓ hCdΓ hΓG hdΓG hd2ΓG
  have hLie :
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartLieDeTurckComp (I := I) (gSeq k) gBase α i j) (extChartAt I α b)| ≤ LieD := by
    simpa [LieD, n] using DeTurckCoefficients.chartLieD_abs_le
      (I := I) (M := M) (gSeq k) gBase α hy d i j
      hQ₀_nn hQ₁_nn hV hDV (hQ₀ α hα k b hb) (hQ₁ α hα k b hb)
      (hQ₂ α hα k b hb) hVF hVFD hVFD2
  refine (DeTurckCoefficients.chartRHSD_abs_le
    (I := I) (M := M) gBase (gSeq k) α d i j hy hRicci hLie).trans ?_
  dsimp [C]
  linarith

end DifferentialGeometry.Analysis.Spectral
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/RHS/Bounds/FirstDerivativeUniform.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/RHS/Bounds/UniformFamily.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Analysis.Spectral

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRHS_pou_lip
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₀ : ℝ) (hQ₀_nn : 0 ≤ Q₀)
    (hQ₀ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ a c : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ Q₀)
    (Q₁ : ℝ) (hQ₁_nn : 0 ≤ Q₁)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₁Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) gBase α a c)
              (extChartAt I α b)| ≤ Q₁)
    (Q₂ : ℝ) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a q)) (extChartAt I α b)| ≤ Q₂)
    (hQ₂Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) gBase α a q)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ i j : Fin (Module.finrank ℝ E),
            |chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α i j (extChartAt I α b) -
              chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α i j (extChartAt I α b)| ≤
                C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
                  (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨Cric, hCric_pos, hCric⟩ :=
    DeTurckCoefficients.chartRicci_pou_lip
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁ Q₂ hQ₂_nn hQ₂
  obtain ⟨Clie, hClie_pos, hClie⟩ :=
    DeTurckCoefficients.chartLie_pou_lip
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₀ hQ₀_nn hQ₀ Q₁ hQ₁_nn hQ₁ hQ₁Base Q₂ hQ₂_nn hQ₂ hQ₂Base
  refine ⟨2 * Cric + Clie, by positivity, ?_⟩
  intro α hα k₁ k₂ b hb i j
  have hsplit :
      chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α i j (extChartAt I α b) -
          chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α i j (extChartAt I α b) =
        (-2 : ℝ) *
            (chartRicciTensor (I := I) (gSeq k₁) α i j (extChartAt I α b) -
              chartRicciTensor (I := I) (gSeq k₂) α i j (extChartAt I α b)) +
          (chartLieDeTurckComp (I := I) (gSeq k₁) gBase α i j (extChartAt I α b) -
            chartLieDeTurckComp (I := I) (gSeq k₂) gBase α i j (extChartAt I α b)) := by
    rw [chartDeTurckRHSComp_def, chartDeTurckRHSComp_def]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hric := hCric α hα k₁ k₂ b hb i j
  have hlie := hClie α hα k₁ k₂ b hb i j
  calc
    |(-2 : ℝ) *
          (chartRicciTensor (I := I) (gSeq k₁) α i j (extChartAt I α b) -
            chartRicciTensor (I := I) (gSeq k₂) α i j (extChartAt I α b))| +
        |chartLieDeTurckComp (I := I) (gSeq k₁) gBase α i j (extChartAt I α b) -
          chartLieDeTurckComp (I := I) (gSeq k₂) gBase α i j (extChartAt I α b)|
      ≤ 2 * (Cric * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b)) +
        Clie * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
        apply add_le_add
        · rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
          have htwo : (0 : ℝ) ≤ 2 := by norm_num
          exact mul_le_mul_of_nonneg_left hric htwo
        · exact hlie
    _ = (2 * Cric + Clie) * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRHS_pou_bnd
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₀ : ℝ) (hQ₀_nn : 0 ≤ Q₀)
    (hQ₀ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ a c : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ Q₀)
    (hQ₀Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ a c : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) gBase α a c (extChartAt I α b)| ≤ Q₀)
    (Q₁ : ℝ) (hQ₁_nn : 0 ≤ Q₁)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₁Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) gBase α a c)
              (extChartAt I α b)| ≤ Q₁)
    (Q₂ : ℝ) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a q)) (extChartAt I α b)| ≤ Q₂)
    (hQ₂Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) gBase α a q)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ i j : Fin (Module.finrank ℝ E),
            |chartDeTurckRHSComp (I := I) gBase (gSeq k) α i j
              (extChartAt I α b)| ≤ C := by
  classical
  let gAll : Option ι → SmoothRiemannianMetric I M := fun k => k.elim gBase gSeq
  have hequivAll : ∀ k : Option ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gAll k).inner b v v ∧
        (gAll k).inner b v v ≤ Λ * gBase.inner b v v := by
    intro k b v
    cases k with
    | none =>
        have hnonneg : 0 ≤ gBase.inner b v v := by
          rcases eq_or_ne v 0 with rfl | hv
          · simp
          · exact (gBase.pos b v hv).le
        have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
        constructor
        · simpa [gAll] using mul_le_mul_of_nonneg_right
            ((inv_le_one₀ hΛpos).2 hΛ) hnonneg
        · simpa [gAll] using mul_le_mul_of_nonneg_right hΛ hnonneg
    | some k => simpa [gAll] using hequiv k b v
  have hQ₀All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ a c : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) (gAll k) α a c (extChartAt I α b)| ≤ Q₀ := by
    intro α hα k b hb a c
    cases k with
    | none => simpa [gAll] using hQ₀Base α hα b hb a c
    | some k => simpa [gAll] using hQ₀ α hα k b hb a c
  have hQ₁All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gAll k) α a c)
              (extChartAt I α b)| ≤ Q₁ := by
    intro α hα k b hb m a c
    cases k with
    | none => simpa [gAll] using hQ₁Base α hα b hb m a c
    | some k => simpa [gAll] using hQ₁ α hα k b hb m a c
  have hQ₂All : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : Option ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gAll k) α a q)) (extChartAt I α b)| ≤ Q₂ := by
    intro α hα k b hb c m a q
    cases k with
    | none => simpa [gAll] using hQ₂Base α hα b hb c m a q
    | some k => simpa [gAll] using hQ₂ α hα k b hb c m a q
  obtain ⟨Mb, hMb, hMbAll⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
  obtain ⟨CΓ, hCΓ, hΓAll⟩ :=
    DeTurckCoefficients.christoffel_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll Q₁ hQ₁_nn hQ₁All
  obtain ⟨CdΓ, hCdΓ, hdΓAll⟩ :=
    DeTurckCoefficients.christoffelD_pou_bnd
      (I := I) (M := M) gBase gAll Λ hΛ hequivAll
      Q₁ hQ₁_nn hQ₁All Q₂ hQ₂_nn hQ₂All
  let n : ℝ := Module.finrank ℝ E
  let D : ℝ := n ^ 2 * Mb ^ 2 * Q₁
  let P : ℝ := 2 * CΓ
  let R : ℝ := 2 * CdΓ
  let V : ℝ := n ^ 2 * Mb * P
  let DV : ℝ := n ^ 2 * (D * P + Mb * R)
  let RicB : ℝ := n * (2 * CdΓ + 2 * n * CΓ ^ 2)
  let LieB : ℝ := n * (V * Q₁ + 2 * Q₀ * DV)
  let C : ℝ := 2 * RicB + LieB + 1
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hDV : 0 ≤ DV := by dsimp [DV]; positivity
  have hRicB : 0 ≤ RicB := by dsimp [RicB]; positivity
  have hLieB : 0 ≤ LieB := by dsimp [LieB]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro α hα k b hb i j
  have hbBase : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hbSource : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hbBase
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hbSource
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hbSource)
  have hMbG : ∀ a c : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ Mb := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    simpa [gAll] using hMbAll α hα (some k) b hb a c
  have hΓG : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k) α a c l (extChartAt I α b)| ≤ CΓ := by
    intro a c l
    simpa [gAll] using hΓAll α hα (some k) b hb a c l
  have hΓBase : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| ≤ CΓ := by
    intro a c l
    simpa [gAll] using hΓAll α hα none b hb a c l
  have hdΓG : ∀ m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartChristoffel (I := I) (gSeq k) α a c l) (extChartAt I α b)| ≤ CdΓ := by
    intro m a c l
    simpa [gAll] using hdΓAll α hα (some k) b hb m a c l
  have hdΓBase : ∀ m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| ≤ CdΓ := by
    intro m a c l
    simpa [gAll] using hdΓAll α hα none b hb m a c l
  have hDG : ∀ m a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartInvGramOnE (I := I) (gSeq k) α a c) (extChartAt I α b)| ≤ D := by
    intro m a c
    simpa [D, n] using DeTurckCoefficients.invGramD_abs_le
      (I := I) (M := M) (gSeq k) α hy hMb.le hMbG
      (fun mm aa cc => hQ₁ α hα k b hb mm aa cc) m a c
  have hΓdiff : ∀ a c l : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k) α a c l (extChartAt I α b) -
        chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| ≤ P := by
    intro a c l
    rw [sub_eq_add_neg]
    calc
      |chartChristoffel (I := I) (gSeq k) α a c l (extChartAt I α b) +
          -chartChristoffel (I := I) gBase α a c l (extChartAt I α b)|
          ≤ |chartChristoffel (I := I) (gSeq k) α a c l (extChartAt I α b)| +
            |-chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| :=
              abs_add_le _ _
      _ = |chartChristoffel (I := I) (gSeq k) α a c l (extChartAt I α b)| +
            |chartChristoffel (I := I) gBase α a c l (extChartAt I α b)| := by
              rw [abs_neg]
      _ ≤ CΓ + CΓ := add_le_add (hΓG a c l) (hΓBase a c l)
      _ = P := by dsimp [P]; ring
  have hdΓdiff : ∀ m a c l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) (gSeq k) α a c l) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| ≤ R := by
    intro m a c l
    rw [sub_eq_add_neg]
    calc
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) (gSeq k) α a c l) (extChartAt I α b) +
          -DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)|
          ≤ |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartChristoffel (I := I) (gSeq k) α a c l) (extChartAt I α b)| +
            |-DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| :=
                abs_add_le _ _
      _ = |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartChristoffel (I := I) (gSeq k) α a c l) (extChartAt I α b)| +
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartChristoffel (I := I) gBase α a c l) (extChartAt I α b)| := by
                rw [abs_neg]
      _ ≤ CdΓ + CdΓ := add_le_add (hdΓG m a c l) (hdΓBase m a c l)
      _ = R := by dsimp [R]; ring
  have hvf : ∀ l : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) (gSeq k) gBase α l (extChartAt I α b)| ≤ V := by
    intro l
    simpa [V, n] using DeTurckCoefficients.deTurckVF_abs_le
      (I := I) (M := M) (gSeq k) gBase α (extChartAt I α b) l
      hMb.le hMbG (hΓdiff (l := l))
  have hdvf : ∀ m l : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartDeTurckVFComp (I := I) (gSeq k) gBase α l) (extChartAt I α b)| ≤ DV := by
    intro m l
    simpa [DV, n] using DeTurckCoefficients.deTurckVFD_abs_le
      (I := I) (M := M) (gSeq k) gBase α hy m l hD hMb.le
      (hDG m) (hΓdiff (l := l)) hMbG (hdΓdiff m (l := l))
  have hRic :
      |chartRicciTensor (I := I) (gSeq k) α i j (extChartAt I α b)| ≤ RicB := by
    simpa [RicB, n] using DeTurckCoefficients.chartRicci_abs_le
      (I := I) (M := M) (gSeq k) α i j (extChartAt I α b) hCΓ hΓG hdΓG
  have hLie :
      |chartLieDeTurckComp (I := I) (gSeq k) gBase α i j (extChartAt I α b)| ≤ LieB := by
    simpa [LieB, n] using DeTurckCoefficients.chartLie_abs_le
      (I := I) (M := M) (gSeq k) gBase α i j (extChartAt I α b)
      hQ₀_nn hQ₁_nn hV hDV (hQ₀ α hα k b hb)
      (hQ₁ α hα k b hb) hvf hdvf
  have hRHS := DeTurckCoefficients.chartRHS_abs_le
    (I := I) (M := M) gBase (gSeq k) α i j (extChartAt I α b) hRic hLie
  exact hRHS.trans (by dsimp [C]; linarith)

end DifferentialGeometry.Analysis.Spectral
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/RHS/Bounds/UniformFamily.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Coefficients/Basic.lean ======
section

open DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.PDE.RicciFlow

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

structure LowRegularityCoefficientBounds where
  ellMin : ℝ
  ellMax : ℝ
  gram0 : ℝ
  gram1 : ℝ
  gram2 : ℝ
  gram3 : ℝ
  rhsBound : ℝ
  rhsD1Bound : ℝ
  rhsLip : ℝ
  rhsD1Lip : ℝ

structure HasLowRegularityCoefficientBounds {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds) : Prop where
  ellMin_pos : 0 < D.ellMin
  ellMax_pos : 0 < D.ellMax
  gram0_nonneg : 0 ≤ D.gram0
  gram1_nonneg : 0 ≤ D.gram1
  gram2_nonneg : 0 ≤ D.gram2
  gram3_nonneg : 0 ≤ D.gram3
  rhsBound_pos : 0 < D.rhsBound
  rhsD1Bound_pos : 0 < D.rhsD1Bound
  rhsLip_pos : 0 < D.rhsLip
  rhsD1Lip_pos : 0 < D.rhsD1Lip
  elliptic :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          D.ellMin * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ j : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j ∧
            (∑ i : Fin (Module.finrank ℝ E),
                ∑ j : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j) ≤
              D.ellMax * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2)
  gram0_bound :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ i j : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) (gSeq k) α i j (extChartAt I α b)| ≤ D.gram0
  gram1_bound :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α i j)
              (extChartAt I α b)| ≤ D.gram1
  gram2_bound :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α i j)) (extChartAt I α b)| ≤ D.gram2
  gram3_bound :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d c m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gSeq k) α i j))) (extChartAt I α b)| ≤ D.gram3
  rhs_bound :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ i j : Fin (Module.finrank ℝ E),
          |chartDeTurckRHSComp (I := I) gBase (gSeq k) α i j
            (extChartAt I α b)| ≤ D.rhsBound
  rhs_d1_bound :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (chartDeTurckRHSComp (I := I) gBase (gSeq k) α i j)
              (extChartAt I α b)| ≤ D.rhsD1Bound
  rhs_lipschitz :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ i j : Fin (Module.finrank ℝ E),
          |chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α i j (extChartAt I α b) -
            chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α i j (extChartAt I α b)| ≤
              D.rhsLip * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
                (gSeq k₁) (gSeq k₂) α (extChartAt I α b)
  rhs_d1_lipschitz :
    ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α i j)
                (extChartAt I α b) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α i j)
                (extChartAt I α b)| ≤
              D.rhsD1Lip * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
                (gSeq k₁) (gSeq k₂) α (extChartAt I α b)

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_low_regularity_coeff {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gBase B) :
    ∃ D : LowRegularityCoefficientBounds, HasLowRegularityCoefficientBounds (I := I) gBase gSeq D := by
  classical
  obtain ⟨B₀, hB₀⟩ :=
    metricCovDerivNorm_bddOn (I := I) isCompact_univ 0 gBase gBase
  obtain ⟨B₁, hB₁⟩ :=
    metricCovDerivNorm_bddOn (I := I) isCompact_univ 1 gBase gBase
  obtain ⟨B₂, hB₂⟩ :=
    metricCovDerivNorm_bddOn (I := I) isCompact_univ 2 gBase gBase
  obtain ⟨B₃, hB₃⟩ :=
    metricCovDerivNorm_bddOn (I := I) isCompact_univ 3 gBase gBase
  let BBase : ℝ := max (max B₀ B₁) (max B₂ B₃)
  have hbase : ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q gBase gBase BBase := by
    intro q hq x hx
    interval_cases q
    · exact (hB₀ x hx).trans
        ((le_max_left B₀ B₁).trans (le_max_left (max B₀ B₁) (max B₂ B₃)))
    · exact (hB₁ x hx).trans
        ((le_max_right B₀ B₁).trans (le_max_left (max B₀ B₁) (max B₂ B₃)))
    · exact (hB₂ x hx).trans
        ((le_max_left B₂ B₃).trans (le_max_right (max B₀ B₁) (max B₂ B₃)))
    · exact (hB₃ x hx).trans
        ((le_max_right B₂ B₃).trans (le_max_right (max B₀ B₁) (max B₂ B₃)))
  let BAll : ℝ := max B BBase
  let gAll : Option ι → SmoothRiemannianMetric I M := fun k => k.elim gBase gSeq
  have hAllBdd : ∀ k : Option ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gAll k) gBase BAll := by
    intro k q hq
    cases k with
    | none =>
        intro x hx
        exact (hbase q hq x hx).trans (le_max_right B BBase)
    | some k =>
        intro x hx
        exact (hbdd k q hq x hx).trans (le_max_left B BBase)
  obtain ⟨Q₀, hQ₀_nn, hQ₀⟩ :=
    chartGram_pou_bnd (I := I) gBase gAll BAll
      (fun k => hAllBdd k 0 (by omega))
  obtain ⟨Q₁, hQ₁_nn, hQ₁⟩ :=
    chartGram_pou_d1 (I := I) gBase gAll BAll
      (fun k q hq => hAllBdd k q (by omega))
  obtain ⟨Q₂, hQ₂_nn, hQ₂⟩ :=
    chartGram_pou_d2 (I := I) gBase gAll BAll
      (fun k q hq => hAllBdd k q (by omega))
  obtain ⟨Q₃, hQ₃_nn, hQ₃⟩ :=
    chartGram_pou_d3 (I := I) gBase gAll BAll hAllBdd
  have hQ₀Seq : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ i j : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) (gSeq k) α i j (extChartAt I α b)| ≤ Q₀ := by
    intro α hα k b hb i j
    simpa [gAll] using hQ₀ α hα (some k) b hb i j
  have hQ₀Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ i j : Fin (Module.finrank ℝ E),
          |chartGramOnE (I := I) gBase α i j (extChartAt I α b)| ≤ Q₀ := by
    intro α hα b hb i j
    simpa [gAll] using hQ₀ α hα none b hb i j
  have hQ₁Seq : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α i j)
              (extChartAt I α b)| ≤ Q₁ := by
    intro α hα k b hb m i j
    simpa [gAll] using hQ₁ α hα (some k) b hb m i j
  have hQ₁Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) gBase α i j)
              (extChartAt I α b)| ≤ Q₁ := by
    intro α hα b hb m i j
    simpa [gAll] using hQ₁ α hα none b hb m i j
  have hQ₂Seq : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α i j)) (extChartAt I α b)| ≤ Q₂ := by
    intro α hα k b hb c m i j
    simpa [gAll] using hQ₂ α hα (some k) b hb c m i j
  have hQ₂Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) gBase α i j)) (extChartAt I α b)| ≤ Q₂ := by
    intro α hα b hb c m i j
    simpa [gAll] using hQ₂ α hα none b hb c m i j
  have hQ₃Seq : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d c m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gSeq k) α i j))) (extChartAt I α b)| ≤ Q₃ := by
    intro α hα k b hb d c m i j
    simpa [gAll] using hQ₃ α hα (some k) b hb d c m i j
  have hQ₃Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d c m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) gBase α i j))) (extChartAt I α b)| ≤ Q₃ := by
    intro α hα b hb d c m i j
    simpa [gAll] using hQ₃ α hα none b hb d c m i j
  obtain ⟨ellMin, ellMax, hellMin, hellMax, hell⟩ :=
    chartInvGram_pou_eqv (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨Crhs, hCrhs, hRhs⟩ :=
    chartRHS_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₀ hQ₀_nn hQ₀Seq Q₁ hQ₁_nn hQ₁Seq hQ₁Base
      Q₂ hQ₂_nn hQ₂Seq hQ₂Base
  obtain ⟨CrhsBound, hCrhsBound, hRhsBound⟩ :=
    chartRHS_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₀ hQ₀_nn hQ₀Seq hQ₀Base Q₁ hQ₁_nn hQ₁Seq hQ₁Base
      Q₂ hQ₂_nn hQ₂Seq hQ₂Base
  obtain ⟨CrhsD1, hCrhsD1, hRhsD1⟩ :=
    chartRHSD_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₀ hQ₀_nn hQ₀Seq Q₁ hQ₁_nn hQ₁Seq hQ₁Base
      Q₂ hQ₂_nn hQ₂Seq hQ₂Base Q₃ hQ₃_nn hQ₃Seq hQ₃Base
  obtain ⟨CrhsD1Lip, hCrhsD1Lip, hRhsD1Lip⟩ :=
    chartRHSD_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₀ hQ₀_nn hQ₀Seq Q₁ hQ₁_nn hQ₁Seq hQ₁Base
      Q₂ hQ₂_nn hQ₂Seq hQ₂Base Q₃ hQ₃_nn hQ₃Seq hQ₃Base
  let D : LowRegularityCoefficientBounds :=
    { ellMin := ellMin
      ellMax := ellMax
      gram0 := Q₀
      gram1 := Q₁
      gram2 := Q₂
      gram3 := Q₃
      rhsBound := CrhsBound
      rhsD1Bound := CrhsD1
      rhsLip := Crhs
      rhsD1Lip := CrhsD1Lip }
  refine ⟨D, ?_⟩
  exact
    { ellMin_pos := hellMin
      ellMax_pos := hellMax
      gram0_nonneg := hQ₀_nn
      gram1_nonneg := hQ₁_nn
      gram2_nonneg := hQ₂_nn
      gram3_nonneg := hQ₃_nn
      rhsBound_pos := hCrhsBound
      rhsD1Bound_pos := hCrhsD1
      rhsLip_pos := hCrhs
      rhsD1Lip_pos := hCrhsD1Lip
      elliptic := hell
      gram0_bound := hQ₀Seq
      gram1_bound := hQ₁Seq
      gram2_bound := hQ₂Seq
      gram3_bound := hQ₃Seq
      rhs_bound := hRhsBound
      rhs_d1_bound := hRhsD1
      rhs_lipschitz := hRhs
      rhs_d1_lipschitz := hRhsD1Lip }

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Coefficients/Basic.lean ======
