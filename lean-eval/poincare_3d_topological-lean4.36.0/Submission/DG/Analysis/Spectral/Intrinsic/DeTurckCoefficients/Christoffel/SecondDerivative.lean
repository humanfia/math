-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/InverseGram/SecondDerivative.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Christoffel/SecondDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
import Submission.DG.Geometry.Metric.Coordinates.JetDifference
import Submission.DG.Analysis.Calculus.PartialDerivative.Iterated
import Submission.DG.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.PartialDerivWithin
import Submission.DG.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/InverseGram/SecondDerivative.lean ======
section

open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma abs_mul3_le {a b c A B C : ℝ}
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA_nn) hc
    (abs_nonneg _) (mul_nonneg hA_nn hB_nn)

private lemma abs_mul5_le {a b c d e A B C D F : ℝ}
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hC_nn : 0 ≤ C) (hD_nn : 0 ≤ D)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D)
    (he : |e| ≤ F) :
    |a * b * c * d * e| ≤ A * B * C * D * F := by
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have hab := mul_le_mul ha hb (abs_nonneg _) hA_nn
  have habc := mul_le_mul hab hc (abs_nonneg _) (mul_nonneg hA_nn hB_nn)
  have habcd := mul_le_mul habc hd (abs_nonneg _)
    (mul_nonneg (mul_nonneg hA_nn hB_nn) hC_nn)
  exact mul_le_mul habcd he (abs_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg hA_nn hB_nn) hC_nn) hD_nn)

private lemma abs_sum_le_card {J : Type*} [Fintype J]
    (f : J → ℝ) {C : ℝ} (h : ∀ j, |f j| ≤ C) :
    |∑ j, f j| ≤ (Fintype.card J : ℝ) * C := by
  classical
  calc
    |∑ j, f j| ≤ ∑ j, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, C := Finset.sum_le_sum fun j _ => h j
    _ = (Fintype.card J : ℝ) * C := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma abs_sum2_le {J : Type*} [Fintype J]
    (f : J → J → ℝ) {C : ℝ} (h : ∀ i j, |f i j| ≤ C) :
    |∑ i, ∑ j, f i j| ≤ (Fintype.card J : ℝ) ^ 2 * C := by
  have hraw := abs_sum_le_card (fun i => ∑ j, f i j)
    (fun i => abs_sum_le_card (f i) (h i))
  calc
    _ ≤ (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) * C) := hraw
    _ = (Fintype.card J : ℝ) ^ 2 * C := by ring

private lemma abs_sum4_le {J : Type*} [Fintype J]
    (f : J → J → J → J → ℝ) {C : ℝ}
    (h : ∀ i j k l, |f i j k l| ≤ C) :
    |∑ i, ∑ j, ∑ k, ∑ l, f i j k l| ≤ (Fintype.card J : ℝ) ^ 4 * C := by
  have hraw := abs_sum_le_card (fun i => ∑ j, ∑ k, ∑ l, f i j k l)
    (fun i => abs_sum_le_card (fun j => ∑ k, ∑ l, f i j k l)
      (fun j => abs_sum_le_card (fun k => ∑ l, f i j k l)
        (fun k => abs_sum_le_card (f i j k) (h i j k))))
  calc
    _ ≤ (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) *
        ((Fintype.card J : ℝ) * ((Fintype.card J : ℝ) * C))) := hraw
    _ = (Fintype.card J : ℝ) ^ 4 * C := by ring

private lemma abs_prod5_lip
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ M_b Q C J : ℝ}
    (hM : 0 ≤ M_b) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (ha₂ : |a₂| ≤ M_b)
    (hb₁ : |b₁| ≤ M_b) (hb₂ : |b₂| ≤ M_b)
    (hc₁ : |c₁| ≤ M_b) (hc₂ : |c₂| ≤ M_b)
    (hd₁ : |d₁| ≤ Q) (hd₂ : |d₂| ≤ Q)
    (he₁ : |e₁| ≤ Q)
    (ha : |a₁ - a₂| ≤ C * J) (hb : |b₁ - b₂| ≤ C * J)
    (hc : |c₁ - c₂| ≤ C * J) (hd : |d₁ - d₂| ≤ J)
    (he : |e₁ - e₂| ≤ J) :
    |a₁ * b₁ * c₁ * d₁ * e₁ - a₂ * b₂ * c₂ * d₂ * e₂| ≤
      (3 * C * M_b ^ 2 * Q ^ 2 + 2 * M_b ^ 3 * Q) * J := by
  have hsplit :
      a₁ * b₁ * c₁ * d₁ * e₁ - a₂ * b₂ * c₂ * d₂ * e₂ =
        (a₁ - a₂) * b₁ * c₁ * d₁ * e₁ +
          (a₂ * (b₁ - b₂) * c₁ * d₁ * e₁ +
            (a₂ * b₂ * (c₁ - c₂) * d₁ * e₁ +
              (a₂ * b₂ * c₂ * (d₁ - d₂) * e₁ +
                a₂ * b₂ * c₂ * d₂ * (e₁ - e₂)))) := by
    ring
  rw [hsplit]
  calc
    |_ + (_ + (_ + (_ + _)))| ≤
        |_| + (|_| + (|_| + (|_| + |_|))) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      exact abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| * |c₁| * |d₁| * |e₁| +
          (|a₂| * |b₁ - b₂| * |c₁| * |d₁| * |e₁| +
            (|a₂| * |b₂| * |c₁ - c₂| * |d₁| * |e₁| +
              (|a₂| * |b₂| * |c₂| * |d₁ - d₂| * |e₁| +
                |a₂| * |b₂| * |c₂| * |d₂| * |e₁ - e₂|))) := by
      simp only [abs_mul]
    _ ≤ (C * J) * M_b * M_b * Q * Q +
          (M_b * (C * J) * M_b * Q * Q +
            (M_b * M_b * (C * J) * Q * Q +
              (M_b * M_b * M_b * J * Q + M_b * M_b * M_b * Q * J))) := by
      gcongr
    _ = (3 * C * M_b ^ 2 * Q ^ 2 + 2 * M_b ^ 3 * Q) * J := by ring

private lemma abs_prod3_lip
    {a₁ a₂ b₁ b₂ c₁ c₂ M_b Q C J : ℝ}
    (hM : 0 ≤ M_b) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (ha₂ : |a₂| ≤ M_b)
    (hb₁ : |b₁| ≤ M_b) (hb₂ : |b₂| ≤ M_b)
    (hc₁ : |c₁| ≤ Q)
    (ha : |a₁ - a₂| ≤ C * J) (hb : |b₁ - b₂| ≤ C * J)
    (hc : |c₁ - c₂| ≤ J) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤
      (2 * C * M_b * Q + M_b ^ 2) * J := by
  have hsplit : a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
      (a₁ - a₂) * b₁ * c₁ +
        (a₂ * (b₁ - b₂) * c₁ + a₂ * b₂ * (c₁ - c₂)) := by
    ring
  rw [hsplit]
  calc
    |_ + (_ + _)| ≤ |_| + (|_| + |_|) := by
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ = |a₁ - a₂| * |b₁| * |c₁| +
          (|a₂| * |b₁ - b₂| * |c₁| + |a₂| * |b₂| * |c₁ - c₂|) := by
      simp only [abs_mul]
    _ ≤ (C * J) * M_b * Q + (M_b * (C * J) * Q + M_b * M_b * J) := by
      gcongr
    _ = (2 * C * M_b * Q + M_b ^ 2) * J := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramD2_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    {M_b Q₁ Q₂ : ℝ} (hMb_nn : 0 ≤ M_b)
    (hQ₁_nn : 0 ≤ Q₁)
    (hMb : ∀ a c, |chartInvGramOnE (I := I) g α a c y| ≤ M_b)
    (hQ₁ : ∀ m a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (chartGramOnE (I := I) g α a c) y| ≤ Q₁)
    (hQ₂ : ∀ d m a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a c)) y| ≤ Q₂)
    (d m p q : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α p q)) y| ≤
        2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
          (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂) := by
  classical
  let A : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g α p r y * chartInvGramOnE (I := I) g α a s y *
      chartInvGramOnE (I := I) g α c q y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α r s) y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a c) y
  let B : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g α p a y * chartInvGramOnE (I := I) g α c r y *
      chartInvGramOnE (I := I) g α q s y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α r s) y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a c) y
  let C : ℝ := ∑ a, ∑ c,
    chartInvGramOnE (I := I) g α p a y * chartInvGramOnE (I := I) g α c q y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a c)) y
  have hA : |A| ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) := by
    dsimp only [A]
    simpa only [Fintype.card_fin] using
      (abs_sum4_le (J := Fin (Module.finrank ℝ E))
        (C := M_b ^ 3 * Q₁ ^ 2)
        (fun a c r s => chartInvGramOnE (I := I) g α p r y *
          chartInvGramOnE (I := I) g α a s y * chartInvGramOnE (I := I) g α c q y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α r s) y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a c) y) (by
            intro a c r s
            calc
              _ ≤ M_b * M_b * M_b * Q₁ * Q₁ :=
                abs_mul5_le hMb_nn hMb_nn hMb_nn hQ₁_nn
                  (hMb p r) (hMb a s) (hMb c q) (hQ₁ d r s) (hQ₁ m a c)
              _ = M_b ^ 3 * Q₁ ^ 2 := by ring))
  have hB : |B| ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) := by
    dsimp only [B]
    simpa only [Fintype.card_fin] using
      (abs_sum4_le (J := Fin (Module.finrank ℝ E))
        (C := M_b ^ 3 * Q₁ ^ 2)
        (fun a c r s => chartInvGramOnE (I := I) g α p a y *
          chartInvGramOnE (I := I) g α c r y * chartInvGramOnE (I := I) g α q s y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g α r s) y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a c) y) (by
            intro a c r s
            calc
              _ ≤ M_b * M_b * M_b * Q₁ * Q₁ :=
                abs_mul5_le hMb_nn hMb_nn hMb_nn hQ₁_nn
                  (hMb p a) (hMb c r) (hMb q s) (hQ₁ d r s) (hQ₁ m a c)
              _ = M_b ^ 3 * Q₁ ^ 2 := by ring))
  have hC : |C| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂) := by
    dsimp only [C]
    simpa only [Fintype.card_fin] using
      (abs_sum2_le (J := Fin (Module.finrank ℝ E)) (C := M_b ^ 2 * Q₂)
        (fun a c => chartInvGramOnE (I := I) g α p a y *
          chartInvGramOnE (I := I) g α c q y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a c)) y) (by
              intro a c
              calc
                _ ≤ M_b * M_b * Q₂ :=
                  abs_mul3_le hMb_nn hMb_nn (hMb p a) (hMb c q) (hQ₂ d m a c)
                _ = M_b ^ 2 * Q₂ := by ring))
  rw [partialDeriv2_chartInvGramOnE_eq (I := I) g α y d m p q hy]
  change |A + B - C| ≤ _
  calc
    |A + B - C| ≤ (|A| + |B|) + |C| := by
      exact (abs_sub (A + B) C).trans (add_le_add (abs_add_le A B) le_rfl)
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
          (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2)) +
        (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂) :=
      add_le_add (add_le_add hA hB) hC
    _ = 2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
          (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂) := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramD2_sub_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    {Cinv M_b Q₁ Q₂ : ℝ} (hCinv_nn : 0 ≤ Cinv) (hMb_nn : 0 ≤ M_b)
    (hQ₁_nn : 0 ≤ Q₁)
    (hMb1 : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y| ≤ M_b)
    (hMb2 : ∀ a c, |chartInvGramOnE (I := I) g₂ α a c y| ≤ M_b)
    (hQ₁1 : ∀ m a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (chartGramOnE (I := I) g₁ α a c) y| ≤ Q₁)
    (hQ₁2 : ∀ m a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (chartGramOnE (I := I) g₂ α a c) y| ≤ Q₁)
    (hQ₂1 : ∀ d m a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a c)) y| ≤ Q₂)
    (hCinv : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤
        Cinv * DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y))
    (d m p q : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α p q)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α p q)) y| ≤
      (2 * (Module.finrank ℝ E : ℝ) ^ 4 *
          (3 * Cinv * M_b ^ 2 * Q₁ ^ 2 + 2 * M_b ^ 3 * Q₁) +
        (Module.finrank ℝ E : ℝ) ^ 2 *
          (2 * Cinv * M_b * Q₂ + M_b ^ 2)) *
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set J : ℝ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y with hJ_def
  have hJ_nn : 0 ≤ J := DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hgd_le : DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M) g₁ g₂ α
        ((extChartAt I α).symm y) ≤ J :=
    (DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans
      (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
  have hinv : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤ Cinv * J := by
    intro a c
    exact (hCinv a c).trans (mul_le_mul_of_nonneg_left hgd_le hCinv_nn)
  have hD1 : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartGramOnE (I := I) g₁ α a c) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartGramOnE (I := I) g₂ α a c) y| ≤ J := by
    intro e a c
    exact (DifferentialGeometry.Tensor.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
      (I := I) (M := M) g₁ g₂ α y e a c).trans
        ((DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans
          (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y))
  have hD2 : ∀ e f a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) f (chartGramOnE (I := I) g₁ α a c)) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) f (chartGramOnE (I := I) g₂ α a c)) y| ≤ J := by
    intro e f a c
    exact (DifferentialGeometry.Tensor.Coordinates.partialDeriv2_chartGramOnE_sub_abs_le_chartGramPartial2DiffSum
      (I := I) (M := M) g₁ g₂ α y e f a c).trans
        (DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
  let A₁ : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g₁ α p r y * chartInvGramOnE (I := I) g₁ α a s y *
      chartInvGramOnE (I := I) g₁ α c q y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α r s) y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a c) y
  let A₂ : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g₂ α p r y * chartInvGramOnE (I := I) g₂ α a s y *
      chartInvGramOnE (I := I) g₂ α c q y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α r s) y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a c) y
  let B₁ : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g₁ α p a y * chartInvGramOnE (I := I) g₁ α c r y *
      chartInvGramOnE (I := I) g₁ α q s y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α r s) y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a c) y
  let B₂ : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g₂ α p a y * chartInvGramOnE (I := I) g₂ α c r y *
      chartInvGramOnE (I := I) g₂ α q s y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α r s) y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a c) y
  let C₁ : ℝ := ∑ a, ∑ c,
    chartInvGramOnE (I := I) g₁ α p a y * chartInvGramOnE (I := I) g₁ α c q y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a c)) y
  let C₂ : ℝ := ∑ a, ∑ c,
    chartInvGramOnE (I := I) g₂ α p a y * chartInvGramOnE (I := I) g₂ α c q y *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a c)) y
  let K₅ : ℝ := 3 * Cinv * M_b ^ 2 * Q₁ ^ 2 + 2 * M_b ^ 3 * Q₁
  let K₃ : ℝ := 2 * Cinv * M_b * Q₂ + M_b ^ 2
  have hA : |A₁ - A₂| ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (K₅ * J) := by
    dsimp only [A₁, A₂]
    simp_rw [← Finset.sum_sub_distrib]
    simpa only [Fintype.card_fin, K₅] using
      (abs_sum4_le (J := Fin (Module.finrank ℝ E)) (C := K₅ * J)
        (fun a c r s =>
          chartInvGramOnE (I := I) g₁ α p r y * chartInvGramOnE (I := I) g₁ α a s y *
              chartInvGramOnE (I := I) g₁ α c q y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α r s) y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a c) y -
            chartInvGramOnE (I := I) g₂ α p r y * chartInvGramOnE (I := I) g₂ α a s y *
              chartInvGramOnE (I := I) g₂ α c q y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α r s) y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a c) y)
        (fun a c r s => abs_prod5_lip hMb_nn hQ₁_nn hCinv_nn hJ_nn
          (hMb2 p r) (hMb1 a s) (hMb2 a s) (hMb1 c q) (hMb2 c q)
          (hQ₁1 d r s) (hQ₁2 d r s) (hQ₁1 m a c)
          (hinv p r) (hinv a s) (hinv c q) (hD1 d r s) (hD1 m a c)))
  have hB : |B₁ - B₂| ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (K₅ * J) := by
    dsimp only [B₁, B₂]
    simp_rw [← Finset.sum_sub_distrib]
    simpa only [Fintype.card_fin, K₅] using
      (abs_sum4_le (J := Fin (Module.finrank ℝ E)) (C := K₅ * J)
        (fun a c r s =>
          chartInvGramOnE (I := I) g₁ α p a y * chartInvGramOnE (I := I) g₁ α c r y *
              chartInvGramOnE (I := I) g₁ α q s y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α r s) y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a c) y -
            chartInvGramOnE (I := I) g₂ α p a y * chartInvGramOnE (I := I) g₂ α c r y *
              chartInvGramOnE (I := I) g₂ α q s y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α r s) y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a c) y)
        (fun a c r s => abs_prod5_lip hMb_nn hQ₁_nn hCinv_nn hJ_nn
          (hMb2 p a) (hMb1 c r) (hMb2 c r) (hMb1 q s) (hMb2 q s)
          (hQ₁1 d r s) (hQ₁2 d r s) (hQ₁1 m a c)
          (hinv p a) (hinv c r) (hinv q s) (hD1 d r s) (hD1 m a c)))
  have hC : |C₁ - C₂| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (K₃ * J) := by
    dsimp only [C₁, C₂]
    simp_rw [← Finset.sum_sub_distrib]
    simpa only [Fintype.card_fin, K₃] using
      (abs_sum2_le (J := Fin (Module.finrank ℝ E)) (C := K₃ * J)
        (fun a c =>
          chartInvGramOnE (I := I) g₁ α p a y * chartInvGramOnE (I := I) g₁ α c q y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a c)) y -
            chartInvGramOnE (I := I) g₂ α p a y * chartInvGramOnE (I := I) g₂ α c q y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a c)) y)
        (fun a c => abs_prod3_lip hMb_nn hCinv_nn hJ_nn
          (hMb2 p a) (hMb1 c q) (hMb2 c q)
          (hQ₂1 d m a c) (hinv p a) (hinv c q) (hD2 d m a c)))
  rw [partialDeriv2_chartInvGramOnE_eq (I := I) g₁ α y d m p q hy,
    partialDeriv2_chartInvGramOnE_eq (I := I) g₂ α y d m p q hy]
  change |(A₁ + B₁ - C₁) - (A₂ + B₂ - C₂)| ≤ _
  rw [show (A₁ + B₁ - C₁) - (A₂ + B₂ - C₂) =
      (A₁ - A₂) + (B₁ - B₂) - (C₁ - C₂) by ring]
  calc
    |(A₁ - A₂) + (B₁ - B₂) - (C₁ - C₂)| ≤
        (|A₁ - A₂| + |B₁ - B₂|) + |C₁ - C₂| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 4 * (K₅ * J) +
          (Module.finrank ℝ E : ℝ) ^ 4 * (K₅ * J)) +
        (Module.finrank ℝ E : ℝ) ^ 2 * (K₃ * J) :=
      add_le_add (add_le_add hA hB) hC
    _ = (2 * (Module.finrank ℝ E : ℝ) ^ 4 *
          (3 * Cinv * M_b ^ 2 * Q₁ ^ 2 + 2 * M_b ^ 3 * Q₁) +
        (Module.finrank ℝ E : ℝ) ^ 2 *
          (2 * Cinv * M_b * Q₂ + M_b ^ 2)) * J := by
      dsimp [K₅, K₃]
      ring

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramD2_pou_bnd
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m p q : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartInvGramOnE (I := I) (gSeq k) α p q)) (extChartAt I α b)| ≤ C := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  let C : ℝ := 2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
    (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro α hα k b hb d m p q
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMbOnE : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k b hb a c
  exact invGramD2_abs_le (I := I) (M := M) (gSeq k) α hy hM_b.le hQ₁_nn
    hMbOnE (hQ₁ α hα k b hb) (hQ₂ α hα k b hb) d m p q

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramD2_pou_lip
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m p q : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                  (chartInvGramOnE (I := I) (gSeq k₁) α p q)) (extChartAt I α b) -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                  (chartInvGramOnE (I := I) (gSeq k₂) α p q)) (extChartAt I α b)| ≤
              C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
                (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨Cinv, hCinv, hInvLip⟩ :=
    chartInvGram_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  let C₀ : ℝ :=
    2 * (Module.finrank ℝ E : ℝ) ^ 4 *
        (3 * Cinv * M_b ^ 2 * Q₁ ^ 2 + 2 * M_b ^ 3 * Q₁) +
      (Module.finrank ℝ E : ℝ) ^ 2 * (2 * Cinv * M_b * Q₂ + M_b ^ 2)
  let C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by
    dsimp [C, C₀]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k₁ k₂ b hb d m p q
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMb₁ : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₁ b hb a c
  have hMb₂ : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₂ b hb a c
  have hInv : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α ((extChartAt I α).symm (extChartAt I α b)) := by
    intro a c
    rw [chartInvGramOnE_def, chartInvGramOnE_def, hleft]
    exact hInvLip α hα k₁ k₂ b hb a c
  have hpoint := invGramD2_sub_le
    (I := I) (M := M) (gSeq k₁) (gSeq k₂) α hy hCinv.le hM_b.le hQ₁_nn
      hMb₁ hMb₂ (hQ₁ α hα k₁ b hb) (hQ₁ α hα k₂ b hb)
      (hQ₂ α hα k₁ b hb) hInv d m p q
  exact hpoint.trans (mul_le_mul_of_nonneg_right (by dsimp [C, C₀]; linarith)
    (DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_nonneg (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)))

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/InverseGram/SecondDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Christoffel/SecondDerivative.lean ======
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
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracketSecondDeriv_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) (y : E) {Q : ℝ}
    (hQ : ∀ d m c a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c (chartGramOnE (I := I) g α a b))) y| ≤ Q)
    (d m i j l : Fin (Module.finrank ℝ E)) :
    |chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y| ≤ 3 * Q := by
  unfold chartChristoffelBracketSecondDeriv
  calc
    |_ + _ - _| ≤ |_| + |_| + |_| := by
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Q + Q + Q := add_le_add
      (add_le_add (hQ d m i l j) (hQ d m j l i)) (hQ d m l i j)
    _ = 3 * Q := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracketSecondDeriv_sub_abs_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (d m i j l : Fin (Module.finrank ℝ E)) :
    |chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y -
        chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y| ≤
      3 * DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  have h₁ := DifferentialGeometry.Tensor.Coordinates.partialDeriv3_chartGramOnE_sub_abs_le_chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y d m i l j
  have h₂ := DifferentialGeometry.Tensor.Coordinates.partialDeriv3_chartGramOnE_sub_abs_le_chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y d m j l i
  have h₃ := DifferentialGeometry.Tensor.Coordinates.partialDeriv3_chartGramOnE_sub_abs_le_chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y d m l i j
  set e₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₁ α l j))) y -
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₂ α l j))) y with he₁
  set e₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₁ α l i))) y -
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₂ α l i))) y with he₂
  set e₃ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₁ α i j))) y -
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₂ α i j))) y with he₃
  have heq : chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y -
      chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y = e₁ + e₂ - e₃ := by
    simp only [he₁, he₂, he₃, chartChristoffelBracketSecondDeriv]
    ring
  rw [heq]
  calc
    |e₁ + e₂ - e₃| ≤ (|e₁| + |e₂|) + |e₃| := by
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y +
          DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y +
          DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = 3 * DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by ring

private lemma abs_prod_sub_lip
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

omit [NeZero (Module.finrank ℝ E)] in
private lemma invD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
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
private lemma gramD1_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a b)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma gramD2_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a b))) y := by
  have h1 := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
  have h2 := partialDeriv_contDiffOn_of_isOpen isOpen_interior h1 d
  exact (h2.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma bracket_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartChristoffelBracket (I := I) g α i j l) y := by
  exact ((gramD1_diffAt (I := I) g α i l j hy).add
    (gramD1_diffAt (I := I) g α j l i hy)).sub
      (gramD1_diffAt (I := I) g α l i j hy)

omit [NeZero (Module.finrank ℝ E)] in
private lemma bracketD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartChristoffelBracketDeriv (I := I) g α m i j l) y := by
  exact ((gramD2_diffAt (I := I) g α m i l j hy).add
    (gramD2_diffAt (I := I) g α m j l i hy)).sub
      (gramD2_diffAt (I := I) g α m l i j hy)


omit [NeZero (Module.finrank ℝ E)] in
lemma partial_chartChristoffelBracketDeriv
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffelBracketDeriv (I := I) g α m i j l) y =
      chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y := by
  have h1 := gramD2_diffAt (I := I) g α m i l j hy
  have h2 := gramD2_diffAt (I := I) g α m j l i hy
  have h3 := gramD2_diffAt (I := I) g α m l i j hy
  unfold chartChristoffelBracketDeriv chartChristoffelBracketSecondDeriv
  rw [partialDeriv_sub (i := d)
      (fun z => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j)) z +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i)) z)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j)))
      (h1.add h2) h3,
    partialDeriv_add (i := d)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j)))
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i))) h1 h2]

omit [NeZero (Module.finrank ℝ E)] in
theorem partial2_christ_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α i j k)) y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l)) y *
            chartChristoffelBracket (I := I) g α i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α d i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α m i j l y +
          chartInvGramOnE (I := I) g α k l y *
            chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y) := by
  classical
  let s : Set E := interior (extChartAt I α).target
  have hs_open : IsOpen s := isOpen_interior
  have hEqOn : Set.EqOn
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α i j k))
      (fun z => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) z *
            chartChristoffelBracket (I := I) g α i j l z +
          chartInvGramOnE (I := I) g α k l z *
            chartChristoffelBracketDeriv (I := I) g α m i j l z)) s := by
    intro z hz
    exact partialDeriv_chartChristoffel_eq (I := I) g α m i j k hz
  have hCongr := partialDerivWithin_congr_of_eqOn_of_mem
    (E := E) (i := d) hEqOn hy
  rw [partialDerivWithin_eq_partialDeriv_of_isOpen hs_open hy,
    partialDerivWithin_eq_partialDeriv_of_isOpen hs_open hy] at hCongr
  rw [hCongr]
  have hSummand : ∀ l : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) z *
          chartChristoffelBracket (I := I) g α i j l z +
        chartInvGramOnE (I := I) g α k l z *
          chartChristoffelBracketDeriv (I := I) g α m i j l z) y := by
    intro l
    exact ((invD_diffAt (I := I) g α m k l hy).mul
      (bracket_diffAt (I := I) g α i j l hy)).add
        ((inv_diffAt (I := I) g α k l hy).mul
          (bracketD_diffAt (I := I) g α m i j l hy))
  rw [partialDeriv_const_mul (i := d) (1 / 2 : ℝ) _
    (DifferentiableAt.fun_sum fun l _ => hSummand l)]
  congr 1
  rw [partialDeriv_sum (i := d) Finset.univ
    (fun l z => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) z *
        chartChristoffelBracket (I := I) g α i j l z +
      chartInvGramOnE (I := I) g α k l z *
        chartChristoffelBracketDeriv (I := I) g α m i j l z)
    (fun l _ => hSummand l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hInvD := invD_diffAt (I := I) g α m k l hy
  have hBracket := bracket_diffAt (I := I) g α i j l hy
  have hInv := inv_diffAt (I := I) g α k l hy
  have hBracketD := bracketD_diffAt (I := I) g α m i j l hy
  rw [partialDeriv_add (i := d)
      (fun z => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) z *
        chartChristoffelBracket (I := I) g α i j l z)
      (fun z => chartInvGramOnE (I := I) g α k l z *
        chartChristoffelBracketDeriv (I := I) g α m i j l z)
      (hInvD.mul hBracket) (hInv.mul hBracketD),
    partialDeriv_mul (i := d)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l))
      (chartChristoffelBracket (I := I) g α i j l) hInvD hBracket,
    partialDeriv_mul (i := d) (chartInvGramOnE (I := I) g α k l)
      (chartChristoffelBracketDeriv (I := I) g α m i j l) hInv hBracketD,
    partialDeriv_chartChristoffelBracket_eq (I := I) g α d i j l hy,
    partial_chartChristoffelBracketDeriv (I := I) g α d m i j l hy]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_sub_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m i j k : Fin (Module.finrank ℝ E))
    {M_b D T Q₁ Q₂ Q₃ Cinv CD CT : ℝ}
    (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hCinv_nn : 0 ≤ Cinv) (hCD_nn : 0 ≤ CD) (hCT_nn : 0 ≤ CT)
    (hMb₂ : ∀ a c, |chartInvGramOnE (I := I) g₂ α a c y| ≤ M_b)
    (hD₂ : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g₂ α a c) y| ≤ D)
    (hT₂ : ∀ e r a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a c)) y| ≤ T)
    (hQ₁ : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartGramOnE (I := I) g₁ α a c) y| ≤ Q₁)
    (hQ₂ : ∀ e r a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartGramOnE (I := I) g₁ α a c)) y| ≤ Q₂)
    (hQ₃ : ∀ e r s a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) s (chartGramOnE (I := I) g₁ α a c))) y| ≤ Q₃)
    (hInv : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤
        Cinv * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) g₁ α a c) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartInvGramOnE (I := I) g₂ α a c) y| ≤
        CD * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD2 : ∀ e r a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₁ α a c)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a c)) y| ≤
        CT * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α i j k)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α i j k)) y| ≤
      (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
        ((CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
          (Cinv * (3 * Q₃) + 3 * M_b)) *
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set J₃ : ℝ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y with hJ₃_def
  have hJ₃_nn : 0 ≤ J₃ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y
  have hJ₂_le : DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y ≤ J₃ :=
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_le_chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y
  have hP₁_le : DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y ≤ J₃ :=
    ((DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans
      (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)).trans hJ₂_le
  have hP₂_le : DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y ≤ J₃ :=
    (DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y).trans hJ₂_le
  have hP₃_le : DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y ≤ J₃ :=
    DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum_le_chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y
  have hInv₃ : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤ Cinv * J₃ := by
    intro a c
    exact (hInv a c).trans (mul_le_mul_of_nonneg_left hJ₂_le hCinv_nn)
  have hInvD₃ : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) g₁ α a c) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartInvGramOnE (I := I) g₂ α a c) y| ≤ CD * J₃ := by
    intro e a c
    exact (hInvD e a c).trans (mul_le_mul_of_nonneg_left hJ₂_le hCD_nn)
  have hInvD2₃ : ∀ e r a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₁ α a c)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a c)) y| ≤ CT * J₃ := by
    intro e r a c
    exact (hInvD2 e r a c).trans (mul_le_mul_of_nonneg_left hJ₂_le hCT_nn)
  let K : ℝ := (CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
    (Cinv * (3 * Q₃) + 3 * M_b)
  rw [partial2_christ_eq (I := I) g₁ α d m i j k hy,
    partial2_christ_eq (I := I) g₂ α d m i j k hy,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let F : Fin (Module.finrank ℝ E) → ℝ := fun l =>
    ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α k l)) y *
        chartChristoffelBracket (I := I) g₁ α i j l y +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α k l) y *
        chartChristoffelBracketDeriv (I := I) g₁ α d i j l y +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₁ α k l) y *
        chartChristoffelBracketDeriv (I := I) g₁ α m i j l y +
      chartInvGramOnE (I := I) g₁ α k l y *
        chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y) -
     (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l)) y *
        chartChristoffelBracket (I := I) g₂ α i j l y +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l) y *
        chartChristoffelBracketDeriv (I := I) g₂ α d i j l y +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₂ α k l) y *
        chartChristoffelBracketDeriv (I := I) g₂ α m i j l y +
      chartInvGramOnE (I := I) g₂ α k l y *
        chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y))
  change (1 / 2 : ℝ) * abs (∑ l, F l) ≤ _
  rw [show (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
      ((CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
        (Cinv * (3 * Q₃) + 3 * M_b)) * J₃ =
      (1 / 2 : ℝ) * ((Module.finrank ℝ E : ℝ) * K * J₃) by
    dsimp [K]
    ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hAbs : abs (∑ l, F l) ≤ ∑ l, |F l| := Finset.abs_sum_le_sum_abs _ _
  refine hAbs.trans ?_
  calc
    ∑ l, |F l| ≤ ∑ _l : Fin (Module.finrank ℝ E), K * J₃ := by
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only [F]
        let A₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α k l)) y *
          chartChristoffelBracket (I := I) g₁ α i j l y
        let A₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l)) y *
          chartChristoffelBracket (I := I) g₂ α i j l y
        let B₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (chartInvGramOnE (I := I) g₁ α k l) y *
          chartChristoffelBracketDeriv (I := I) g₁ α d i j l y
        let B₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (chartInvGramOnE (I := I) g₂ α k l) y *
          chartChristoffelBracketDeriv (I := I) g₂ α d i j l y
        let C₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (chartInvGramOnE (I := I) g₁ α k l) y *
          chartChristoffelBracketDeriv (I := I) g₁ α m i j l y
        let C₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (chartInvGramOnE (I := I) g₂ α k l) y *
          chartChristoffelBracketDeriv (I := I) g₂ α m i j l y
        let L₁ : ℝ := chartInvGramOnE (I := I) g₁ α k l y *
          chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y
        let L₂ : ℝ := chartInvGramOnE (I := I) g₂ α k l y *
          chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y
        change |(A₁ + B₁ + C₁ + L₁) - (A₂ + B₂ + C₂ + L₂)| ≤ K * J₃
        have hP : |chartChristoffelBracket (I := I) g₁ α i j l y| ≤ 3 * Q₁ :=
          chartChristoffelBracket_abs_le (I := I) (M := M) g₁ α y hQ₁ i j l
        have hRd : |chartChristoffelBracketDeriv (I := I) g₁ α d i j l y| ≤ 3 * Q₂ :=
          chartChristoffelBracketDeriv_abs_le (I := I) (M := M) g₁ α y hQ₂ d i j l
        have hRm : |chartChristoffelBracketDeriv (I := I) g₁ α m i j l y| ≤ 3 * Q₂ :=
          chartChristoffelBracketDeriv_abs_le (I := I) (M := M) g₁ α y hQ₂ m i j l
        have hU : |chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y| ≤ 3 * Q₃ :=
          chartChristoffelBracketSecondDeriv_abs_le (I := I) (M := M) g₁ α y hQ₃ d m i j l
        have hBr : |chartChristoffelBracket (I := I) g₁ α i j l y -
            chartChristoffelBracket (I := I) g₂ α i j l y| ≤ 3 * J₃ := by
          have h₁ := (DifferentialGeometry.Tensor.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
            (I := I) (M := M) g₁ g₂ α y i l j).trans hP₁_le
          have h₂ := (DifferentialGeometry.Tensor.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
            (I := I) (M := M) g₁ g₂ α y j l i).trans hP₁_le
          have h₃ := (DifferentialGeometry.Tensor.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
            (I := I) (M := M) g₁ g₂ α y l i j).trans hP₁_le
          set e₁ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (chartGramOnE (I := I) g₁ α l j) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₂ α l j) y with he₁
          set e₂ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartGramOnE (I := I) g₁ α l i) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₂ α l i) y with he₂
          set e₃ : ℝ := DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
              (chartGramOnE (I := I) g₁ α i j) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₂ α i j) y with he₃
          have heq : chartChristoffelBracket (I := I) g₁ α i j l y -
              chartChristoffelBracket (I := I) g₂ α i j l y = e₁ + e₂ - e₃ := by
            simp only [he₁, he₂, he₃, chartChristoffelBracket]
            ring
          rw [heq]
          calc
            |e₁ + e₂ - e₃| ≤ (|e₁| + |e₂|) + |e₃| := by
              exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ J₃ + J₃ + J₃ := add_le_add (add_le_add h₁ h₂) h₃
            _ = 3 * J₃ := by ring
        have hBrd : |chartChristoffelBracketDeriv (I := I) g₁ α d i j l y -
            chartChristoffelBracketDeriv (I := I) g₂ α d i j l y| ≤ 3 * J₃ :=
          (chartChristoffelBracketDeriv_sub_abs_le (I := I) (M := M) g₁ g₂ α y d i j l).trans
            (mul_le_mul_of_nonneg_left hP₂_le (by norm_num))
        have hBrm : |chartChristoffelBracketDeriv (I := I) g₁ α m i j l y -
            chartChristoffelBracketDeriv (I := I) g₂ α m i j l y| ≤ 3 * J₃ :=
          (chartChristoffelBracketDeriv_sub_abs_le (I := I) (M := M) g₁ g₂ α y m i j l).trans
            (mul_le_mul_of_nonneg_left hP₂_le (by norm_num))
        have hBr2 : |chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y -
            chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y| ≤ 3 * J₃ :=
          (chartChristoffelBracketSecondDeriv_sub_abs_le (I := I) (M := M) g₁ g₂ α y d m i j l).trans
            (mul_le_mul_of_nonneg_left hP₃_le (by norm_num))
        have hA : |A₁ - A₂| ≤ (CT * (3 * Q₁) + T * 3) * J₃ := by
          dsimp only [A₁, A₂]
          exact abs_prod_sub_lip hT_nn hCT_nn hJ₃_nn
            (hT₂ d m k l) hP (hInvD2₃ d m k l) hBr
        have hB : |B₁ - B₂| ≤ (CD * (3 * Q₂) + D * 3) * J₃ := by
          dsimp only [B₁, B₂]
          exact abs_prod_sub_lip hD_nn hCD_nn hJ₃_nn
            (hD₂ m k l) hRd (hInvD₃ m k l) hBrd
        have hC : |C₁ - C₂| ≤ (CD * (3 * Q₂) + D * 3) * J₃ := by
          dsimp only [C₁, C₂]
          exact abs_prod_sub_lip hD_nn hCD_nn hJ₃_nn
            (hD₂ d k l) hRm (hInvD₃ d k l) hBrm
        have hL : |L₁ - L₂| ≤ (Cinv * (3 * Q₃) + M_b * 3) * J₃ := by
          dsimp only [L₁, L₂]
          exact abs_prod_sub_lip hMb_nn hCinv_nn hJ₃_nn
            (hMb₂ k l) hU (hInv₃ k l) hBr2
        rw [show (A₁ + B₁ + C₁ + L₁) - (A₂ + B₂ + C₂ + L₂) =
          (A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂) + (L₁ - L₂) by ring]
        calc
          |(A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂) + (L₁ - L₂)| ≤
              ((|A₁ - A₂| + |B₁ - B₂|) + |C₁ - C₂|) + |L₁ - L₂| := by
            exact (abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans
                (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
          _ ≤ (((CT * (3 * Q₁) + T * 3) * J₃ +
                (CD * (3 * Q₂) + D * 3) * J₃) +
              (CD * (3 * Q₂) + D * 3) * J₃) +
            (Cinv * (3 * Q₃) + M_b * 3) * J₃ :=
              add_le_add (add_le_add (add_le_add hA hB) hC) hL
          _ = K * J₃ := by dsimp [K]; ring
    _ = (Module.finrank ℝ E : ℝ) * (K * J₃) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (Module.finrank ℝ E : ℝ) * K * J₃ := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m i j k : Fin (Module.finrank ℝ E))
    {M_b D T P R U : ℝ} (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hMb : ∀ l, |chartInvGramOnE (I := I) g α k l y| ≤ M_b)
    (hD : ∀ e l, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g α k l) y| ≤ D)
    (hT : ∀ e r l, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g α k l)) y| ≤ T)
    (hP : ∀ l, |chartChristoffelBracket (I := I) g α i j l y| ≤ P)
    (hR : ∀ e l, |chartChristoffelBracketDeriv (I := I) g α e i j l y| ≤ R)
    (hU : ∀ e r l, |chartChristoffelBracketSecondDeriv (I := I) g α e r i j l y| ≤ U) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α i j k)) y| ≤
        (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
          (T * P + 2 * D * R + M_b * U) := by
  classical
  rw [partial2_christ_eq (I := I) g α d m i j k hy, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum :
      |∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l)) y *
            chartChristoffelBracket (I := I) g α i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α d i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α m i j l y +
          chartInvGramOnE (I := I) g α k l y *
            chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y)| ≤
        ∑ _l : Fin (Module.finrank ℝ E), (T * P + 2 * D * R + M_b * U) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun l _ => ?_
    calc
      |_ + _ + _ + _| ≤ ((|_| + |_|) + |_|) + |_| := by
        exact (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ ((T * P + D * R) + D * R) + M_b * U := by
        exact add_le_add
          (add_le_add
            (add_le_add
              (by rw [abs_mul]; exact mul_le_mul (hT d m l) (hP l) (abs_nonneg _) hT_nn)
              (by rw [abs_mul]; exact mul_le_mul (hD m l) (hR d l) (abs_nonneg _) hD_nn))
            (by rw [abs_mul]; exact mul_le_mul (hD d l) (hR m l) (abs_nonneg _) hD_nn))
          (by rw [abs_mul]; exact mul_le_mul (hMb l) (hU d m l) (abs_nonneg _) hMb_nn)
      _ = T * P + 2 * D * R + M_b * U := by ring
  calc
    (1 / 2 : ℝ) * |∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l)) y *
            chartChristoffelBracket (I := I) g α i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α d i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α m i j l y +
          chartInvGramOnE (I := I) g α k l y *
            chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y)|
      ≤ (1 / 2 : ℝ) * ∑ _l : Fin (Module.finrank ℝ E),
          (T * P + 2 * D * R + M_b * U) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
          (T * P + 2 * D * R + M_b * U) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_pou_bnd
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ Q₃ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂) (hQ₃_nn : 0 ≤ Q₃)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂)
    (hQ₃ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gSeq k) α a c))) (extChartAt I α b)| ≤ Q₃) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m i j l : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartChristoffel (I := I) (gSeq k) α i j l)) (extChartAt I α b)| ≤ C := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * M_b ^ 2 * Q₁
  let T : ℝ := 2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
    (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂)
  let P : ℝ := 3 * Q₁
  let R : ℝ := 3 * Q₂
  let U : ℝ := 3 * Q₃
  let C : ℝ := (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
    (T * P + 2 * D * R + M_b * U)
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hT_nn : 0 ≤ T := by dsimp [T]; positivity
  have hC_nn : 0 ≤ C := by dsimp [C, T, D, P, R, U]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro α hα k b hb d m i j l
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMbOnE : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k b hb a c
  have hDOnE : ∀ e a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) (gSeq k) α a c) (extChartAt I α b)| ≤ D := by
    intro e a c
    exact invGramD_abs_le (I := I) (M := M) (gSeq k) α hy hM_b.le hMbOnE
      (hQ₁ α hα k b hb) e a c
  have hTOnE : ∀ e r a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartInvGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ T := by
    intro e r a c
    exact invGramD2_abs_le (I := I) (M := M) (gSeq k) α hy hM_b.le hQ₁_nn
      hMbOnE (hQ₁ α hα k b hb) (hQ₂ α hα k b hb) e r a c
  have hPOnE : ∀ r,
      |chartChristoffelBracket (I := I) (gSeq k) α i j r (extChartAt I α b)| ≤ P := by
    intro r
    exact chartChristoffelBracket_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₁ α hα k b hb) i j r
  have hROnE : ∀ e r,
      |chartChristoffelBracketDeriv (I := I) (gSeq k) α e i j r (extChartAt I α b)| ≤ R := by
    intro e r
    exact chartChristoffelBracketDeriv_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₂ α hα k b hb) e i j r
  have hUOnE : ∀ e r a,
      |chartChristoffelBracketSecondDeriv (I := I) (gSeq k) α e r i j a (extChartAt I α b)| ≤ U := by
    intro e r a
    exact chartChristoffelBracketSecondDeriv_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₃ α hα k b hb) e r i j a
  exact christD2_abs_le (I := I) (M := M) (gSeq k) α hy d m i j l hM_b.le hD_nn hT_nn
    (fun a => hMbOnE l a) (fun e a => hDOnE e l a) (fun e r a => hTOnE e r l a)
    hPOnE hROnE hUOnE

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_pou_lip
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ Q₃ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂) (hQ₃_nn : 0 ≤ Q₃)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂)
    (hQ₃ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gSeq k) α a c))) (extChartAt I α b)| ≤ Q₃) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m i j l : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                  (chartChristoffel (I := I) (gSeq k₁) α i j l)) (extChartAt I α b) -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                  (chartChristoffel (I := I) (gSeq k₂) α i j l)) (extChartAt I α b)| ≤
              C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
                (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨Cinv, hCinv, hInvLip⟩ :=
    chartInvGram_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨CD, hCD, hInvDLip⟩ :=
    invGramD_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv Q₁ hQ₁_nn hQ₁
  obtain ⟨T, hT_nn, hT⟩ :=
    invGramD2_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁ hQ₂
  obtain ⟨CT, hCT, hInvD2Lip⟩ :=
    invGramD2_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁ hQ₂
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * M_b ^ 2 * Q₁
  let C₀ : ℝ := (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
    ((CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
      (Cinv * (3 * Q₃) + 3 * M_b))
  let C : ℝ := C₀ + 1
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hC_pos : 0 < C := by
    dsimp [C, C₀, D]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k₁ k₂ b hb d m i j l
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMb₂ : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₂ b hb a c
  have hD₂ : ∀ e a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤ D := by
    intro e a c
    exact invGramD_abs_le (I := I) (M := M) (gSeq k₂) α hy hM_b.le hMb₂
      (hQ₁ α hα k₂ b hb) e a c
  have hT₂ : ∀ e r a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartInvGramOnE (I := I) (gSeq k₂) α a c)) (extChartAt I α b)| ≤ T := by
    intro e r a c
    exact hT α hα k₂ b hb e r a c
  have hInv : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro a c
    have hpt : |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α b := by
      rw [chartInvGramOnE_def, chartInvGramOnE_def, hleft]
      exact hInvLip α hα k₁ k₂ b hb a c
    have hle := (DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)).trans
        (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b))
    rw [hleft] at hle
    exact hpt.trans (mul_le_mul_of_nonneg_left hle hCinv.le)
  have hInvD : ∀ e a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₁) α a c) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤
          CD * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e a c
    exact (hInvDLip α hα k₁ k₂ b hb e a c).trans
      (mul_le_mul_of_nonneg_left
        (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b)) hCD.le)
  have hpoint := christD2_sub_le
    (I := I) (M := M) (gSeq k₁) (gSeq k₂) α hy d m i j l
      hM_b.le hD_nn hT_nn hCinv.le hCD.le hCT.le hMb₂ hD₂ hT₂
      (hQ₁ α hα k₁ b hb) (hQ₂ α hα k₁ b hb) (hQ₃ α hα k₁ b hb)
      hInv hInvD (hInvD2Lip α hα k₁ k₂ b hb)
  exact hpoint.trans (mul_le_mul_of_nonneg_right (by dsimp [C, C₀]; linarith)
    (DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)))

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Christoffel/SecondDerivative.lean ======
