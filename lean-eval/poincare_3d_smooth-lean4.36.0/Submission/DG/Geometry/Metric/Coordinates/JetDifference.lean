-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Normed/Matrix/Entrywise.lean, DifferentialGeometry/Geometry/Metric/Coordinates/JetDifference.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Tensor.Coordinates.PartialDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Normed/Matrix/Entrywise.lean ======
section


noncomputable section

open scoped BigOperators

namespace Matrix

variable {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]

def entrywiseL1 (A : Matrix ι κ ℝ) : ℝ :=
  ∑ pq : ι × κ, |A pq.1 pq.2|

lemma entrywiseL1_nonneg (A : Matrix ι κ ℝ) : 0 ≤ entrywiseL1 A :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_entry_le_entrywiseL1 (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |A i j| ≤ entrywiseL1 A := by
  classical
  exact Finset.single_le_sum
    (f := fun pq : ι × κ => |A pq.1 pq.2|)
    (fun pq _ => abs_nonneg _) (Finset.mem_univ (i, j))

end Matrix

theorem _root_.Matrix.inv_entry_sub_abs_le_of_entry_bound
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) {M D : ℝ}
    (hMinvA : ∀ p q, |A⁻¹ p q| ≤ M) (hMinvB : ∀ p q, |B⁻¹ p q| ≤ M)
    (hD : ∀ p q, |(B - A) p q| ≤ D) (i j : Fin n) :
    |A⁻¹ i j - B⁻¹ i j| ≤ (n : ℝ) ^ 2 * M ^ 2 * D := by
  classical
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hMinvA i j)
  have hD_nonneg : 0 ≤ D :=
    le_trans (abs_nonneg ((B - A) i j)) (hD i j)
  have hAB : IsUnit A ↔ IsUnit B := ⟨fun _ => hB, fun _ => hA⟩
  have h_id : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := Matrix.inv_sub_inv hAB
  have h_entry : A⁻¹ i j - B⁻¹ i j = (A⁻¹ * (B - A) * B⁻¹) i j := by
    have := congrArg (fun (X : Matrix (Fin n) (Fin n) ℝ) => X i j) h_id
    simpa using this
  have h_expand : (A⁻¹ * (B - A) * B⁻¹) i j =
      ∑ q : Fin n, ∑ p : Fin n,
        A⁻¹ i p * (B - A) p q * B⁻¹ q j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [h_entry, h_expand]
  calc |∑ q : Fin n, ∑ p : Fin n, A⁻¹ i p * (B - A) p q * B⁻¹ q j|
      ≤ ∑ q : Fin n, |∑ p : Fin n, A⁻¹ i p * (B - A) p q * B⁻¹ q j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin n, ∑ p : Fin n, |A⁻¹ i p * (B - A) p q * B⁻¹ q j| := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin n, ∑ p : Fin n, M * D * M := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [abs_mul, abs_mul]
        have h1 : |A⁻¹ i p| ≤ M := hMinvA i p
        have h2 : |(B - A) p q| ≤ D := hD p q
        have h3 : |B⁻¹ q j| ≤ M := hMinvB q j
        have hstep : |A⁻¹ i p| * |(B - A) p q| ≤ M * D :=
          mul_le_mul h1 h2 (abs_nonneg _) hM_nonneg
        calc |A⁻¹ i p| * |(B - A) p q| * |B⁻¹ q j|
            ≤ (M * D) * |B⁻¹ q j| :=
              mul_le_mul_of_nonneg_right hstep (abs_nonneg _)
          _ ≤ (M * D) * M :=
              mul_le_mul_of_nonneg_left h3
                (mul_nonneg hM_nonneg hD_nonneg)
    _ = (n : ℝ) ^ 2 * M ^ 2 * D := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
end
end
-- ====== end DifferentialGeometry/Analysis/Normed/Matrix/Entrywise.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Coordinates/JetDifference.lean ======
section


noncomputable section

open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Geometry.Operator (chartGramOnE)

namespace DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartGramDiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α x : M) : ℝ :=
  Matrix.entrywiseL1 (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₁ α x - DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₂ α x)

lemma chartGramDiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α x : M) :
    0 ≤ chartGramDiffSum (I := I) (M := M) g₁ g₂ α x :=
  Matrix.entrywiseL1_nonneg _

lemma chartGramMatrix_sub_entry_abs_le_chartGramDiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α x : M)
    (p q : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₁ α x p q - DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₂ α x p q| ≤
      chartGramDiffSum (I := I) (M := M) g₁ g₂ α x := by
  have h := Matrix.abs_entry_le_entrywiseL1
    (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₁ α x - DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₂ α x) p q
  rwa [Matrix.sub_apply] at h

section

attribute [local instance] Fintype.ofFinite Classical.propDecidable

def chartGramPartialAbsDiffEntry (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (p : (Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E)) ×
      (Fin (Module.finrank ℝ E))) : ℝ :=
  |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₁ α p.1 p.2.2) y -
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₂ α p.1 p.2.2) y|

def chartGramPartialDiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  ∑ p, chartGramPartialAbsDiffEntry (I := I) (M := M) g₁ g₂ α y p

lemma chartGramPartialDiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (a l b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g₁ α l b) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g₂ α l b) y| ≤
      chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  have h := Finset.single_le_sum
    (f := chartGramPartialAbsDiffEntry (I := I) (M := M) g₁ g₂ α y)
    (fun p _ => abs_nonneg _) (Finset.mem_univ (l, a, b))
  exact h

def chartGramPartial2AbsDiffEntry (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (p : (Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E)) ×
      (Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E))) : ℝ :=
  |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₁ α p.2.2.1 p.2.2.2)) y -
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₂ α p.2.2.1 p.2.2.2)) y|

def chartGramPartial2DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  ∑ p, chartGramPartial2AbsDiffEntry (I := I) (M := M) g₁ g₂ α y p

lemma chartGramPartial2DiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma partialDeriv2_chartGramOnE_sub_abs_le_chartGramPartial2DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (c a l b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g₁ α l b)) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g₂ α l b)) y| ≤
      chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  have h := Finset.single_le_sum
    (f := chartGramPartial2AbsDiffEntry (I := I) (M := M) g₁ g₂ α y)
    (fun p _ => abs_nonneg _) (Finset.mem_univ (c, a, l, b))
  exact h

def chartMetricJet1DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y)
    + chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y

def chartMetricJet2DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y
    + chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y

lemma chartMetricJet1DiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
  add_nonneg (chartGramDiffSum_nonneg _ _ _ _)
    (chartGramPartialDiffSum_nonneg _ _ _ _)

lemma chartMetricJet2DiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  add_nonneg (chartMetricJet1DiffSum_nonneg _ _ _ _)
    (chartGramPartial2DiffSum_nonneg _ _ _ _)

lemma chartGramDiffSum_le_chartMetricJet1DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y) ≤
      chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_right (chartGramPartialDiffSum_nonneg _ _ _ _)

lemma chartGramPartialDiffSum_le_chartMetricJet1DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y ≤
      chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_left (chartGramDiffSum_nonneg _ _ _ _)

lemma chartMetricJet1DiffSum_le_chartMetricJet2DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_right (chartGramPartial2DiffSum_nonneg _ _ _ _)

lemma chartGramPartial2DiffSum_le_chartMetricJet2DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_left (chartMetricJet1DiffSum_nonneg _ _ _ _)

end

section

variable [NeZero (Module.finrank ℝ E)]

local notation "D3Idx" =>
  Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
    Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E)

def chartGramPartial3DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  ∑ p : D3Idx,
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.2.1
            (chartGramOnE (I := I) g₁ α p.2.2.2.1 p.2.2.2.2))) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.2.1
            (chartGramOnE (I := I) g₂ α p.2.2.2.1 p.2.2.2.2))) y|

omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv3_chartGramOnE_sub_abs_le_chartGramPartial3DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (d c m a b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a b))) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a b))) y| ≤
      chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  let p : D3Idx := (d, (c, (m, (a, b))))
  have h := Finset.single_le_sum
    (f := fun q : D3Idx =>
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q.1
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q.2.1
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q.2.2.1
              (chartGramOnE (I := I) g₁ α q.2.2.2.1 q.2.2.2.2))) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q.1
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q.2.1
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q.2.2.1
              (chartGramOnE (I := I) g₂ α q.2.2.2.1 q.2.2.2.2))) y|)
    (fun q _ => abs_nonneg _) (Finset.mem_univ p)
  simpa only [chartGramPartial3DiffSum, p] using h

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramPartial3DiffSum_nonneg
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

def chartMetricJet3DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y +
    chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y

omit [NeZero (Module.finrank ℝ E)] in
theorem chartMetricJet3DiffSum_nonneg
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y :=
  add_nonneg (DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _)
    (chartGramPartial3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartMetricJet2DiffSum_le_chartMetricJet3DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_right (chartGramPartial3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramPartial3DiffSum_le_chartMetricJet3DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_left (DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _)

end

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Coordinates/JetDifference.lean ======
