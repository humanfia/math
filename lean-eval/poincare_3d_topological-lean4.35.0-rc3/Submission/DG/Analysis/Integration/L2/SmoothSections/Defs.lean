-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/L2/Pairing/Algebra.lean, DifferentialGeometry/Analysis/Integration/L2/Pairing/CauchySchwarz.lean, DifferentialGeometry/Analysis/Integration/L2/SmoothSections/Defs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.L2.Pairing.Defs
import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Submission.DG.Analysis.Integration.L2.CompactSupport
import Submission.DG.Tensor.RSTensor.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/L2/Pairing/Algebra.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise tensorInnerPointwise_add_left
  tensorInnerPointwise_add_right tensorInnerPointwise_nonneg tensorInnerPointwise_smul_left
  tensorInnerPointwise_smul_right tensorInnerPointwise_sq_le_mul tensorInnerPointwise_symm
  tensorInnerPointwise_zero_left tensorInnerPointwise_zero_right)


noncomputable section

open Manifold MeasureTheory Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry
namespace Integral
namespace L2

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


theorem tensorL2Inner_symm
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : M → TensorRSModel r s ℝ E) :
    tensorL2Inner (I := I) (M := M) g r s S T =
      tensorL2Inner (I := I) (M := M) g r s T S := by
  unfold tensorL2Inner
  refine MeasureTheory.integral_congr_ae ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  exact tensorInnerPointwise_symm (I := I) (M := M) g r s x (S x) (T x)


theorem tensorL2Inner_add_left
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ T : M → TensorRSModel r s ℝ E)
    (h₁ : MeasureTheory.Integrable (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S₁ x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (h₂ : MeasureTheory.Integrable (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S₂ x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    tensorL2Inner (I := I) (M := M) g r s (S₁ + S₂) T =
      tensorL2Inner (I := I) (M := M) g r s S₁ T +
        tensorL2Inner (I := I) (M := M) g r s S₂ T := by
  unfold tensorL2Inner
  have hcongr : (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x ((S₁ + S₂) x) (T x)) =
    (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S₁ x) (T x) +
        tensorInnerPointwise (I := I) (M := M) g r s x (S₂ x) (T x)) := by
    funext x
    have := tensorInnerPointwise_add_left (I := I) (M := M) g r s x
      (S₁ x) (S₂ x) (T x)
    change tensorInnerPointwise (I := I) (M := M) g r s x (S₁ x + S₂ x) (T x) =
      tensorInnerPointwise (I := I) (M := M) g r s x (S₁ x) (T x) +
        tensorInnerPointwise (I := I) (M := M) g r s x (S₂ x) (T x)
    exact this
  rw [hcongr]
  exact MeasureTheory.integral_add h₁ h₂


theorem tensorL2Inner_add_right
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T₁ T₂ : M → TensorRSModel r s ℝ E)
    (h₁ : MeasureTheory.Integrable (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T₁ x))
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (h₂ : MeasureTheory.Integrable (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T₂ x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    tensorL2Inner (I := I) (M := M) g r s S (T₁ + T₂) =
      tensorL2Inner (I := I) (M := M) g r s S T₁ +
        tensorL2Inner (I := I) (M := M) g r s S T₂ := by
  unfold tensorL2Inner
  have hcongr : (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) ((T₁ + T₂) x)) =
    (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T₁ x) +
        tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T₂ x)) := by
    funext x
    have := tensorInnerPointwise_add_right (I := I) (M := M) g r s x
      (S x) (T₁ x) (T₂ x)
    change tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T₁ x + T₂ x) =
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T₁ x) +
        tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T₂ x)
    exact this
  rw [hcongr]
  exact MeasureTheory.integral_add h₁ h₂


theorem tensorL2Inner_smul_left
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S T : M → TensorRSModel r s ℝ E) :
    tensorL2Inner (I := I) (M := M) g r s (c • S) T =
      c * tensorL2Inner (I := I) (M := M) g r s S T := by
  unfold tensorL2Inner
  have hcongr : (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x ((c • S) x) (T x)) =
    (fun x =>
      c * tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)) := by
    funext x
    have := tensorInnerPointwise_smul_left (I := I) (M := M) g r s x c
      (S x) (T x)
    change tensorInnerPointwise (I := I) (M := M) g r s x (c • S x) (T x) =
      c * tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)
    exact this
  rw [hcongr, MeasureTheory.integral_const_mul]


theorem tensorL2Inner_smul_right
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S T : M → TensorRSModel r s ℝ E) :
    tensorL2Inner (I := I) (M := M) g r s S (c • T) =
      c * tensorL2Inner (I := I) (M := M) g r s S T := by
  unfold tensorL2Inner
  have hcongr : (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) ((c • T) x)) =
    (fun x =>
      c * tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)) := by
    funext x
    have := tensorInnerPointwise_smul_right (I := I) (M := M) g r s x c
      (S x) (T x)
    change tensorInnerPointwise (I := I) (M := M) g r s x (S x) (c • T x) =
      c * tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)
    exact this
  rw [hcongr, MeasureTheory.integral_const_mul]


theorem tensorL2Inner_zero_left
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : M → TensorRSModel r s ℝ E) :
    tensorL2Inner (I := I) (M := M) g r s
      (fun _ : M => (0 : TensorRSModel r s ℝ E)) T = 0 := by
  unfold tensorL2Inner
  have hzero :
      (fun x : M => tensorInnerPointwise (I := I) (M := M) g r s x
          ((fun _ : M => (0 : TensorRSModel r s ℝ E)) x) (T x))
        = (fun _ : M => (0 : ℝ)) := by
    funext x
    exact tensorInnerPointwise_zero_left (I := I) (M := M) g r s x (T x)
  rw [hzero]
  exact MeasureTheory.integral_zero M ℝ


theorem tensorL2Inner_zero_right
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : M → TensorRSModel r s ℝ E) :
    tensorL2Inner (I := I) (M := M) g r s S
      (fun _ : M => (0 : TensorRSModel r s ℝ E)) = 0 := by
  unfold tensorL2Inner
  have hzero :
      (fun x : M => tensorInnerPointwise (I := I) (M := M) g r s x
          (S x) ((fun _ : M => (0 : TensorRSModel r s ℝ E)) x))
        = (fun _ : M => (0 : ℝ)) := by
    funext x
    exact tensorInnerPointwise_zero_right (I := I) (M := M) g r s x (S x)
  rw [hzero]
  exact MeasureTheory.integral_zero M ℝ


theorem tensorL2Inner_nonneg
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : M → TensorRSModel r s ℝ E) :
    0 ≤ tensorL2Inner (I := I) (M := M) g r s S S := by
  unfold tensorL2Inner
  refine MeasureTheory.integral_nonneg ?_
  intro x
  exact tensorInnerPointwise_nonneg (I := I) (M := M) g r s x (S x)


theorem MemL2.integrable_inner_of_aestronglyMeasurable
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {S T : M → TensorRSModel r s ℝ E}
    (hS : MemL2 (I := I) (M := M) g r s S)
    (hT : MemL2 (I := I) (M := M) g r s T)
    (hST_meas : MeasureTheory.AEStronglyMeasurable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  set F : M → ℝ := fun x =>
    tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)
  set G : M → ℝ := fun x =>
    (1 / 2 : ℝ) * (tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
      tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x))
  have hG_integrable : MeasureTheory.Integrable G
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have h_sum : MeasureTheory.Integrable (fun x =>
        tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
          tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x))
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      hS.add hT
    exact h_sum.const_mul (1 / 2 : ℝ)
  have h_bound : ∀ x : M, ‖F x‖ ≤ G x := by
    intro x
    set a := tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x)
    set b := tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)
    set c := tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x)
    have ha : 0 ≤ a := tensorInnerPointwise_nonneg (I := I) (M := M) g r s x (S x)
    have hc : 0 ≤ c := tensorInnerPointwise_nonneg (I := I) (M := M) g r s x (T x)
    have hb_sq : b ^ 2 ≤ a * c :=
      tensorInnerPointwise_sq_le_mul (I := I) (M := M) g r s x (S x) (T x)
    have habs : |b| ≤ Real.sqrt (a * c) := by
      have h1 : |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      rw [h1]
      exact Real.sqrt_le_sqrt hb_sq
    have hAMGM : Real.sqrt (a * c) ≤ (a + c) / 2 := by
      have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
      have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
      have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
      have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
      have hexpand : (Real.sqrt a - Real.sqrt c) ^ 2 =
          a + c - 2 * (Real.sqrt a * Real.sqrt c) := by
        have hpow := sq_nonneg (Real.sqrt a - Real.sqrt c)
        nlinarith [hsq_a, hsq_c]
      have hkey : 0 ≤ a + c - 2 * (Real.sqrt a * Real.sqrt c) := by
        rw [← hexpand]
        exact sq_nonneg _
      have hprod : Real.sqrt a * Real.sqrt c = Real.sqrt (a * c) :=
        (Real.sqrt_mul ha c).symm
      rw [hprod] at hkey
      linarith
    have hF_norm : ‖F x‖ = |b| := by
      change ‖b‖ = |b|
      exact Real.norm_eq_abs b
    rw [hF_norm]
    have hGx : G x = (1 / 2 : ℝ) * (a + c) := rfl
    calc |b| ≤ Real.sqrt (a * c) := habs
      _ ≤ (a + c) / 2 := hAMGM
      _ = (1 / 2 : ℝ) * (a + c) := by ring
      _ = G x := hGx.symm
  refine MeasureTheory.Integrable.mono' hG_integrable hST_meas ?_
  exact Filter.Eventually.of_forall h_bound


theorem MemL2.add
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {S T : M → TensorRSModel r s ℝ E}
    (hS : MemL2 (I := I) (M := M) g r s S)
    (hT : MemL2 (I := I) (M := M) g r s T)
    (hST_meas : MeasureTheory.AEStronglyMeasurable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MemL2 (I := I) (M := M) g r s (S + T) := by
  have hST : MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    MemL2.integrable_inner_of_aestronglyMeasurable
      (I := I) (M := M) hS hT hST_meas
  have hTS : MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (T x) (S x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hsymm :
        (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (T x) (S x)) =
        (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)) := by
      funext x
      exact (tensorInnerPointwise_symm (I := I) (M := M) g r s x (T x) (S x))
    rw [hsymm]
    exact hST
  have hsum : MeasureTheory.Integrable
      (fun x =>
        tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x) +
            tensorInnerPointwise (I := I) (M := M) g r s x (T x) (S x) +
          tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    ((hS.integrable_inner_self.add hST).add hTS).add hT.integrable_inner_self
  have hexpand : ∀ x : M,
      tensorInnerPointwise (I := I) (M := M) g r s x ((S + T) x) ((S + T) x) =
        tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x) +
            tensorInnerPointwise (I := I) (M := M) g r s x (T x) (S x) +
          tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x) := by
    intro x
    change tensorInnerPointwise (I := I) (M := M) g r s x (S x + T x) (S x + T x) =
      _
    rw [tensorInnerPointwise_add_left, tensorInnerPointwise_add_right,
        tensorInnerPointwise_add_right]
    ring
  change MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x ((S + T) x) ((S + T) x))
      (riemannianVolumeMeasure (I := I) (M := M) g)
  have hcongr :
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x ((S + T) x) ((S + T) x)) =
      (fun x =>
        tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x) +
            tensorInnerPointwise (I := I) (M := M) g r s x (T x) (S x) +
          tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x)) :=
    funext (fun x => hexpand x)
  rw [hcongr]
  exact hsum


theorem MemL2.smul
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (c : ℝ) {S : M → TensorRSModel r s ℝ E}
    (hS : MemL2 (I := I) (M := M) g r s S) :
    MemL2 (I := I) (M := M) g r s (c • S) := by
  unfold MemL2
  have hexpand : ∀ x : M,
      tensorInnerPointwise (I := I) (M := M) g r s x ((c • S) x) ((c • S) x) =
        (c * c) *
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) := by
    intro x
    change tensorInnerPointwise (I := I) (M := M) g r s x (c • S x) (c • S x) =
      _
    rw [tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_right]
    ring
  have hcongr :
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x ((c • S) x) ((c • S) x)) =
      (fun x => (c * c) *
        tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x)) := by
    funext x; exact hexpand x
  rw [hcongr]
  exact hS.const_mul (c * c)

end L2
end Integral
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/L2/Pairing/Algebra.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/L2/Pairing/CauchySchwarz.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise tensorInnerPointwise_add_left
  tensorInnerPointwise_add_right tensorInnerPointwise_nonneg tensorInnerPointwise_smul_left
  tensorInnerPointwise_smul_right tensorInnerPointwise_symm)


noncomputable section

open Manifold MeasureTheory Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry
namespace Integral
namespace L2

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


theorem tensorL2Inner_sq_le_mul
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : M → TensorRSModel r s ℝ E)
    (hSS : MemL2 (I := I) (M := M) g r s S)
    (hTT : MemL2 (I := I) (M := M) g r s T)
    (hST : MeasureTheory.Integrable (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (tensorL2Inner (I := I) (M := M) g r s S T) ^ 2 ≤
      tensorL2Inner (I := I) (M := M) g r s S S *
        tensorL2Inner (I := I) (M := M) g r s T T := by
  set a := tensorL2Inner (I := I) (M := M) g r s S S with ha_def
  set b := tensorL2Inner (I := I) (M := M) g r s S T with hb_def
  set c := tensorL2Inner (I := I) (M := M) g r s T T with hc_def
  have ha_nn : 0 ≤ a := tensorL2Inner_nonneg (I := I) (M := M) g r s S
  have hc_nn : 0 ≤ c := tensorL2Inner_nonneg (I := I) (M := M) g r s T
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * (t * b) + t ^ 2 * c := by
    intro t
    have hpoint : ∀ x : M,
        tensorInnerPointwise (I := I) (M := M) g r s x
            ((S + t • T) x) ((S + t • T) x) =
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
            2 * (t *
              tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)) +
            t ^ 2 *
              tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x) := by
      intro x
      have hsymm := tensorInnerPointwise_symm (I := I) (M := M) g r s x (T x) (S x)
      change tensorInnerPointwise (I := I) (M := M) g r s x (S x + t • T x) (S x + t • T x) =
        _
      rw [tensorInnerPointwise_add_left, tensorInnerPointwise_add_right,
          tensorInnerPointwise_add_right, tensorInnerPointwise_smul_left,
          tensorInnerPointwise_smul_right, tensorInnerPointwise_smul_left,
          tensorInnerPointwise_smul_right]
      rw [hsymm]
      ring
    have h_nn_point : ∀ x : M,
        0 ≤ tensorInnerPointwise (I := I) (M := M) g r s x
            ((S + t • T) x) ((S + t • T) x) := fun x =>
      tensorInnerPointwise_nonneg (I := I) (M := M) g r s x ((S + t • T) x)
    have h_cross_const_mul : MeasureTheory.Integrable
        (fun x => 2 * (t *
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)))
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      have : MeasureTheory.Integrable
          (fun x => t *
            tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
          (riemannianVolumeMeasure (I := I) (M := M) g) := hST.const_mul t
      exact this.const_mul 2
    have h_diag_T : MeasureTheory.Integrable
        (fun x => t ^ 2 *
          tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x))
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      hTT.integrable_inner_self.const_mul (t ^ 2)
    have h_int_eq :
        ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x
            ((S + t • T) x) ((S + t • T) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
          a + 2 * (t * b) + t ^ 2 * c := by
      have hcongr :
          (fun x => tensorInnerPointwise (I := I) (M := M) g r s x
              ((S + t • T) x) ((S + t • T) x)) =
            (fun x =>
              tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
                2 * (t *
                  tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)) +
                t ^ 2 *
                  tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x)) :=
        funext hpoint
      rw [hcongr]
      have hadd_outer :=
        MeasureTheory.integral_add
          (μ := riemannianVolumeMeasure (I := I) (M := M) g)
          (f := fun x =>
            tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
              2 * (t * tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)))
          (g := fun x =>
            t ^ 2 * tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x))
          (hSS.integrable_inner_self.add h_cross_const_mul) h_diag_T
      rw [hadd_outer]
      have hadd_mid :=
        MeasureTheory.integral_add
          (μ := riemannianVolumeMeasure (I := I) (M := M) g)
          (f := fun x =>
            tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x))
          (g := fun x =>
            2 * (t * tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)))
          hSS.integrable_inner_self h_cross_const_mul
      rw [hadd_mid]
      have hb_const :
          ∫ x, 2 * (t *
              tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
            2 * (t *
              ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hc_const :
          ∫ x, t ^ 2 *
              tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
            t ^ 2 *
              ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
        MeasureTheory.integral_const_mul (t ^ 2) _
      rw [hb_const, hc_const]
      change _ = tensorL2Inner (I := I) (M := M) g r s S S +
        2 * (t * tensorL2Inner (I := I) (M := M) g r s S T) +
        t ^ 2 * tensorL2Inner (I := I) (M := M) g r s T T
      unfold tensorL2Inner
      rfl
    have h_int_nn :
        0 ≤ ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x
            ((S + t • T) x) ((S + t • T) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
      MeasureTheory.integral_nonneg (fun x => h_nn_point x)
    rw [h_int_eq] at h_int_nn
    exact h_int_nn
  rcases (lt_or_eq_of_le hc_nn) with hc_pos | hc_zero
  · have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have h := hquad (-b / c)
    have hsimp : a + 2 * (-b / c * b) + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp
      ring
    rw [hsimp] at h
    have hmul : 0 * c ≤ (a - b ^ 2 / c) * c :=
      mul_le_mul_of_nonneg_right h (le_of_lt hc_pos)
    rw [zero_mul] at hmul
    have hrhs : (a - b ^ 2 / c) * c = a * c - b ^ 2 := by
      field_simp
    rw [hrhs] at hmul
    linarith
  · have hc_eq : c = 0 := hc_zero.symm
    have hquad' : ∀ t : ℝ, 0 ≤ a + 2 * (t * b) := by
      intro t
      have h := hquad t
      rw [hc_eq, mul_zero, add_zero] at h
      exact h
    have hb_zero : b = 0 := by
      by_contra hbne
      rcases lt_or_gt_of_ne hbne with hb_neg | hb_pos
      · have hneg2b : -(2 * b) > 0 := by linarith
        set t₀ := (a + 1) / (-(2 * b)) with ht₀_def
        have ht₀_eq : 2 * (t₀ * b) = -(a + 1) := by
          rw [ht₀_def]
          field_simp
        have h := hquad' t₀
        rw [ht₀_eq] at h
        linarith
      · have h2b : 2 * b > 0 := by linarith
        set t₀ := -(a + 1) / (2 * b) with ht₀_def
        have ht₀_eq : 2 * (t₀ * b) = -(a + 1) := by
          rw [ht₀_def]
          field_simp
        have h := hquad' t₀
        rw [ht₀_eq] at h
        linarith
    rw [hb_zero, hc_eq, mul_zero]
    simp


theorem abs_tensorL2Inner_le
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : M → TensorRSModel r s ℝ E)
    (hSS : MemL2 (I := I) (M := M) g r s S)
    (hTT : MemL2 (I := I) (M := M) g r s T)
    (hST : MeasureTheory.Integrable (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    |tensorL2Inner (I := I) (M := M) g r s S T| ≤
      tensorL2Norm (I := I) (M := M) g r s S *
        tensorL2Norm (I := I) (M := M) g r s T := by
  unfold tensorL2Norm
  have hSS_nn : 0 ≤ tensorL2Inner (I := I) (M := M) g r s S S :=
    tensorL2Inner_nonneg (I := I) (M := M) g r s S
  have hTT_nn : 0 ≤ tensorL2Inner (I := I) (M := M) g r s T T :=
    tensorL2Inner_nonneg (I := I) (M := M) g r s T
  have hcs := tensorL2Inner_sq_le_mul (I := I) (M := M) g r s S T hSS hTT hST
  have habs_sq :
      |tensorL2Inner (I := I) (M := M) g r s S T| =
        Real.sqrt
          ((tensorL2Inner (I := I) (M := M) g r s S T) ^ 2) :=
    (Real.sqrt_sq_eq_abs _).symm
  rw [habs_sq]
  have h1 : Real.sqrt ((tensorL2Inner (I := I) (M := M) g r s S T) ^ 2) ≤
      Real.sqrt (tensorL2Inner (I := I) (M := M) g r s S S *
        tensorL2Inner (I := I) (M := M) g r s T T) :=
    Real.sqrt_le_sqrt hcs
  have h2 : Real.sqrt (tensorL2Inner (I := I) (M := M) g r s S S *
      tensorL2Inner (I := I) (M := M) g r s T T) =
      Real.sqrt (tensorL2Inner (I := I) (M := M) g r s S S) *
        Real.sqrt (tensorL2Inner (I := I) (M := M) g r s T T) :=
    Real.sqrt_mul hSS_nn _
  rw [h2] at h1
  exact h1


theorem tensorL2Norm_add_le
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : M → TensorRSModel r s ℝ E)
    (hS : MemL2 (I := I) (M := M) g r s S)
    (hT : MemL2 (I := I) (M := M) g r s T)
    (hST : MeasureTheory.Integrable (fun x =>
      tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    tensorL2Norm (I := I) (M := M) g r s (S + T) ≤
      tensorL2Norm (I := I) (M := M) g r s S +
        tensorL2Norm (I := I) (M := M) g r s T := by
  set a := tensorL2Inner (I := I) (M := M) g r s S S with ha_def
  set b := tensorL2Inner (I := I) (M := M) g r s S T with hb_def
  set c := tensorL2Inner (I := I) (M := M) g r s T T with hc_def
  have ha_nn : 0 ≤ a := tensorL2Inner_nonneg (I := I) (M := M) g r s S
  have hc_nn : 0 ≤ c := tensorL2Inner_nonneg (I := I) (M := M) g r s T
  have hA_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hC_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  have h_sumSq :
      tensorL2Inner (I := I) (M := M) g r s (S + T) (S + T) =
        a + 2 * b + c := by
    have hpoint : ∀ x : M,
        tensorInnerPointwise (I := I) (M := M) g r s x
            ((S + T) x) ((S + T) x) =
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
            (tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x) +
              tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)) +
            tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x) := by
      intro x
      have hsymm := tensorInnerPointwise_symm (I := I) (M := M) g r s x (T x) (S x)
      change tensorInnerPointwise (I := I) (M := M) g r s x (S x + T x) (S x + T x) =
        _
      rw [tensorInnerPointwise_add_left, tensorInnerPointwise_add_right,
          tensorInnerPointwise_add_right, hsymm]
      ring
    have h_two_cross : MeasureTheory.Integrable
        (fun x =>
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x) +
            tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      hST.add hST
    unfold tensorL2Inner
    have hcongr :
        (fun x => tensorInnerPointwise (I := I) (M := M) g r s x
            ((S + T) x) ((S + T) x)) =
          (fun x =>
            tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
              (tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x) +
                tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)) +
              tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x)) :=
      funext hpoint
    rw [hcongr]
    have hadd_outer :=
      MeasureTheory.integral_add
        (μ := riemannianVolumeMeasure (I := I) (M := M) g)
        (f := fun x =>
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x) +
            (tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x) +
              tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)))
        (g := fun x =>
          tensorInnerPointwise (I := I) (M := M) g r s x (T x) (T x))
        (hS.integrable_inner_self.add h_two_cross)
        hT.integrable_inner_self
    rw [hadd_outer]
    have hadd_mid :=
      MeasureTheory.integral_add
        (μ := riemannianVolumeMeasure (I := I) (M := M) g)
        (f := fun x =>
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x))
        (g := fun x =>
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x) +
            tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
        hS.integrable_inner_self h_two_cross
    rw [hadd_mid]
    have hadd_inner :=
      MeasureTheory.integral_add
        (μ := riemannianVolumeMeasure (I := I) (M := M) g)
        (f := fun x =>
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
        (g := fun x =>
          tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x))
        hST hST
    rw [hadd_inner]
    change _ = tensorL2Inner (I := I) (M := M) g r s S S +
        2 * tensorL2Inner (I := I) (M := M) g r s S T +
        tensorL2Inner (I := I) (M := M) g r s T T
    unfold tensorL2Inner
    ring
  have h_abs_le : |b| ≤ Real.sqrt a * Real.sqrt c := by
    have habs := abs_tensorL2Inner_le (I := I) (M := M) g r s S T hS hT hST
    have hSnorm : tensorL2Norm (I := I) (M := M) g r s S = Real.sqrt a := rfl
    have hTnorm : tensorL2Norm (I := I) (M := M) g r s T = Real.sqrt c := rfl
    rw [hSnorm, hTnorm] at habs
    exact habs
  have h_b_le : b ≤ Real.sqrt a * Real.sqrt c :=
    le_of_abs_le h_abs_le
  have h_sumSq_le : a + 2 * b + c ≤ (Real.sqrt a + Real.sqrt c) ^ 2 := by
    have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_nn
    have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_nn
    nlinarith [h_b_le, hA_nn, hC_nn, hsq_a, hsq_c]
  unfold tensorL2Norm
  rw [h_sumSq]
  have hAC_nn : 0 ≤ Real.sqrt a + Real.sqrt c := add_nonneg hA_nn hC_nn
  have hSqAC : Real.sqrt ((Real.sqrt a + Real.sqrt c) ^ 2) =
      Real.sqrt a + Real.sqrt c :=
    Real.sqrt_sq hAC_nn
  calc Real.sqrt (a + 2 * b + c)
      ≤ Real.sqrt ((Real.sqrt a + Real.sqrt c) ^ 2) :=
        Real.sqrt_le_sqrt h_sumSq_le
    _ = Real.sqrt a + Real.sqrt c := hSqAC

end L2
end Integral
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/L2/Pairing/CauchySchwarz.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/L2/SmoothSections/Defs.lean ======
section



noncomputable section


open Manifold Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Integral
namespace L2

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def compactlySupportedSmoothTensorSections
    (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (r s : ℕ) :
    Submodule ℝ (Cₛ^∞⟮I; TensorRSModel r s ℝ E,
      (fun x : M => TensorRSSpace r s I x)⟯) where
  carrier :=
    { S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
        (fun x : M => TensorRSSpace r s I x)⟯ |
        HasCompactSupport
          (fun x : M => TensorRSSpace.toModel (S x)) }
  zero_mem' := by
    change HasCompactSupport
      (fun x : M => TensorRSSpace.toModel
        ((0 : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
          (fun x : M => TensorRSSpace r s I x)⟯) x))
    have h : (fun x : M => TensorRSSpace.toModel
        ((0 : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
          (fun x : M => TensorRSSpace r s I x)⟯) x)) =
        (fun _ : M => (0 : TensorRSModel r s ℝ E)) := by
      funext x
      simp [ContMDiffSection.coe_zero,
        TensorRSSpace.toModel_zero]
    rw [h]
    exact HasCompactSupport.zero
  add_mem' := by
    intro S T hS hT
    change HasCompactSupport
      (fun x : M => TensorRSSpace.toModel
        ((S + T : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
          (fun x : M => TensorRSSpace r s I x)⟯) x))
    have h : (fun x : M => TensorRSSpace.toModel
        ((S + T : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
          (fun x : M => TensorRSSpace r s I x)⟯) x)) =
        (fun x : M => TensorRSSpace.toModel (S x)) +
          (fun x : M => TensorRSSpace.toModel (T x)) := by
      funext x
      simp [ContMDiffSection.coe_add, Pi.add_apply,
        TensorRSSpace.toModel_add]
    rw [h]
    exact hS.add hT
  smul_mem' := by
    intro c S hS
    change HasCompactSupport
      (fun x : M => TensorRSSpace.toModel
        ((c • S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
          (fun x : M => TensorRSSpace r s I x)⟯) x))
    have h : (fun x : M => TensorRSSpace.toModel
        ((c • S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
          (fun x : M => TensorRSSpace r s I x)⟯) x)) =
        (fun _ : M => c) •
          (fun x : M => TensorRSSpace.toModel (S x)) := by
      funext x
      simp [ContMDiffSection.coe_smul, Pi.smul_apply,
        TensorRSSpace.toModel_smul]
    rw [h]
    exact hS.smul_left

@[simp]
lemma mem_compactlySupportedSmoothTensorSections {r s : ℕ}
    {S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
      (fun x : M => TensorRSSpace r s I x)⟯} :
    S ∈ compactlySupportedSmoothTensorSections I M r s ↔
      HasCompactSupport
        (fun x : M => TensorRSSpace.toModel (S x)) := Iff.rfl

structure SmoothCcTensor (g : SmoothRiemannianMetric I M) (r s : ℕ) where
  toSection : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
    (fun x : M => TensorRSSpace r s I x)⟯
  hasCompactSupport :
    HasCompactSupport (fun x : M => TensorRSSpace.toModel (toSection x))

namespace SmoothCcTensor


def toFun {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : SmoothCcTensor g r s) : M → TensorRSModel r s ℝ E :=
  fun x => TensorRSSpace.toModel (S.toSection x)

@[simp] lemma toFun_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : SmoothCcTensor g r s) (x : M) :
    S.toFun x = TensorRSSpace.toModel (S.toSection x) := rfl

@[ext] lemma ext
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {S T : SmoothCcTensor g r s} (h : S.toSection = T.toSection) :
    S = T := by
  cases S; cases T; congr

end SmoothCcTensor

section Algebra

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

instance : Zero (SmoothCcTensor g r s) where
  zero :=
    { toSection := 0
      hasCompactSupport := by
        have h : (fun x : M => TensorRSSpace.toModel
            ((0 : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
              (fun x : M => TensorRSSpace r s I x)⟯) x)) =
            (fun _ : M => (0 : TensorRSModel r s ℝ E)) := by
          funext x
          simp [ContMDiffSection.coe_zero,
            TensorRSSpace.toModel_zero]
        rw [h]
        exact HasCompactSupport.zero }

instance : Add (SmoothCcTensor g r s) where
  add S T :=
    { toSection := S.toSection + T.toSection
      hasCompactSupport := by
        have h : (fun x : M => TensorRSSpace.toModel
            ((S.toSection + T.toSection :
              Cₛ^∞⟮I; TensorRSModel r s ℝ E,
              (fun x : M => TensorRSSpace r s I x)⟯) x)) =
            (fun x : M => TensorRSSpace.toModel (S.toSection x)) +
              (fun x : M => TensorRSSpace.toModel (T.toSection x)) := by
          funext x
          simp [ContMDiffSection.coe_add, Pi.add_apply,
            TensorRSSpace.toModel_add]
        rw [h]
        exact S.hasCompactSupport.add T.hasCompactSupport }

instance : Neg (SmoothCcTensor g r s) where
  neg S :=
    { toSection := -S.toSection
      hasCompactSupport := by
        have h : (fun x : M => TensorRSSpace.toModel
            ((-S.toSection : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
              (fun x : M => TensorRSSpace r s I x)⟯) x)) =
            -(fun x : M => TensorRSSpace.toModel (S.toSection x)) := by
          funext x
          simp [ContMDiffSection.coe_neg, Pi.neg_apply,
            TensorRSSpace.toModel_neg]
        rw [h]
        exact S.hasCompactSupport.neg }

instance : Sub (SmoothCcTensor g r s) where
  sub S T :=
    { toSection := S.toSection - T.toSection
      hasCompactSupport := by
        have h : (fun x : M => TensorRSSpace.toModel
            ((S.toSection - T.toSection :
              Cₛ^∞⟮I; TensorRSModel r s ℝ E,
              (fun x : M => TensorRSSpace r s I x)⟯) x)) =
            (fun x : M => TensorRSSpace.toModel (S.toSection x)) -
              (fun x : M => TensorRSSpace.toModel (T.toSection x)) := by
          funext x
          simp [ContMDiffSection.coe_sub, Pi.sub_apply,
            TensorRSSpace.toModel_sub]
        rw [h]
        exact S.hasCompactSupport.sub T.hasCompactSupport }

instance : SMul ℝ (SmoothCcTensor g r s) where
  smul c S :=
    { toSection := c • S.toSection
      hasCompactSupport := by
        have h : (fun x : M => TensorRSSpace.toModel
            ((c • S.toSection :
              Cₛ^∞⟮I; TensorRSModel r s ℝ E,
              (fun x : M => TensorRSSpace r s I x)⟯) x)) =
            (fun _ : M => c) •
              (fun x : M => TensorRSSpace.toModel (S.toSection x)) := by
          funext x
          simp [ContMDiffSection.coe_smul, Pi.smul_apply,
            TensorRSSpace.toModel_smul]
        rw [h]
        exact S.hasCompactSupport.smul_left }


lemma SmoothCcTensor.toSection_injective :
    Function.Injective (fun S : SmoothCcTensor g r s => S.toSection) := by
  intro S T h
  exact SmoothCcTensor.ext h

@[simp] lemma SmoothCcTensor.toSection_zero :
    (0 : SmoothCcTensor g r s).toSection = 0 := rfl

@[simp] lemma SmoothCcTensor.toSection_add (S T : SmoothCcTensor g r s) :
    (S + T).toSection = S.toSection + T.toSection := rfl

@[simp] lemma SmoothCcTensor.toSection_neg (S : SmoothCcTensor g r s) :
    (-S).toSection = -S.toSection := rfl

@[simp] lemma SmoothCcTensor.toSection_sub (S T : SmoothCcTensor g r s) :
    (S - T).toSection = S.toSection - T.toSection := rfl

@[simp] lemma SmoothCcTensor.toSection_smul (c : ℝ) (S : SmoothCcTensor g r s) :
    (c • S).toSection = c • S.toSection := rfl

instance : SMul ℕ (SmoothCcTensor g r s) := ⟨nsmulRec⟩

instance : SMul ℤ (SmoothCcTensor g r s) := ⟨zsmulRec⟩

@[simp] lemma SmoothCcTensor.toSection_nsmul (S : SmoothCcTensor g r s) (n : ℕ) :
    (n • S).toSection = n • S.toSection := by
  induction n with
  | zero =>
    change (nsmulRec 0 S).toSection = (0 : ℕ) • S.toSection
    simp [nsmulRec]
  | succ n ih =>
    change (nsmulRec (n + 1) S).toSection = (n + 1) • S.toSection
    change (nsmulRec n S + S).toSection = (n + 1) • S.toSection
    have hn : (nsmulRec n S).toSection = n • S.toSection := ih
    rw [SmoothCcTensor.toSection_add, hn, succ_nsmul]

@[simp] lemma SmoothCcTensor.toSection_zsmul (S : SmoothCcTensor g r s) (z : ℤ) :
    (z • S).toSection = z • S.toSection := by
  rcases z with n | n
  · change (n • S).toSection = (Int.ofNat n) • S.toSection
    rw [SmoothCcTensor.toSection_nsmul]
    simp
  · change (-((n + 1) • S)).toSection = (Int.negSucc n) • S.toSection
    rw [SmoothCcTensor.toSection_neg, SmoothCcTensor.toSection_nsmul]
    show -((n + 1) • S.toSection) =
      Int.negSucc n • S.toSection
    rw [show (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) from rfl,
      neg_zsmul, natCast_zsmul]

instance : AddCommGroup (SmoothCcTensor g r s) :=
  SmoothCcTensor.toSection_injective.addCommGroup
    (fun S => S.toSection)
    SmoothCcTensor.toSection_zero
    SmoothCcTensor.toSection_add
    SmoothCcTensor.toSection_neg
    SmoothCcTensor.toSection_sub
    SmoothCcTensor.toSection_nsmul
    SmoothCcTensor.toSection_zsmul


def SmoothCcTensor.toSectionAddHom :
    SmoothCcTensor g r s →+ Cₛ^∞⟮I; TensorRSModel r s ℝ E,
      (fun x : M => TensorRSSpace r s I x)⟯ where
  toFun := fun S => S.toSection
  map_zero' := SmoothCcTensor.toSection_zero
  map_add' := SmoothCcTensor.toSection_add

instance : Module ℝ (SmoothCcTensor g r s) :=
  SmoothCcTensor.toSection_injective.module ℝ
    SmoothCcTensor.toSectionAddHom
    SmoothCcTensor.toSection_smul

@[simp] lemma SmoothCcTensor.toFun_zero :
    (0 : SmoothCcTensor g r s).toFun = 0 := by
  funext x
  simp [SmoothCcTensor.toFun, SmoothCcTensor.toSection_zero,
    ContMDiffSection.coe_zero, TensorRSSpace.toModel_zero]

@[simp] lemma SmoothCcTensor.toFun_add (S T : SmoothCcTensor g r s) :
    (S + T).toFun = S.toFun + T.toFun := by
  funext x
  simp [SmoothCcTensor.toFun, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply, TensorRSSpace.toModel_add]

@[simp] lemma SmoothCcTensor.toFun_neg (S : SmoothCcTensor g r s) :
    (-S).toFun = -S.toFun := by
  funext x
  simp [SmoothCcTensor.toFun, SmoothCcTensor.toSection_neg,
    ContMDiffSection.coe_neg, Pi.neg_apply, TensorRSSpace.toModel_neg]

@[simp] lemma SmoothCcTensor.toFun_sub (S T : SmoothCcTensor g r s) :
    (S - T).toFun = S.toFun - T.toFun := by
  funext x
  simp [SmoothCcTensor.toFun, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, TensorRSSpace.toModel_sub]

@[simp] lemma SmoothCcTensor.toFun_smul (c : ℝ) (S : SmoothCcTensor g r s) :
    (c • S).toFun = c • S.toFun := by
  funext x
  simp [SmoothCcTensor.toFun, SmoothCcTensor.toSection_smul,
    ContMDiffSection.coe_smul, Pi.smul_apply, TensorRSSpace.toModel_smul]

end Algebra

namespace SmoothCcTensor


def toFunAddHom {g : SmoothRiemannianMetric I M} {r s : ℕ} :
    SmoothCcTensor g r s →+ (M → TensorRSModel r s ℝ E) where
  toFun := fun S => S.toFun
  map_zero' := SmoothCcTensor.toFun_zero
  map_add' := SmoothCcTensor.toFun_add


lemma toSection_sum {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {ι : Type*} (t : Finset ι) (F : ι → SmoothCcTensor g r s) :
    (∑ i ∈ t, F i).toSection = ∑ i ∈ t, (F i).toSection :=
  map_sum (SmoothCcTensor.toSectionAddHom (I := I) (M := M) (g := g) (r := r) (s := s)) F t


lemma toFun_sum {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {ι : Type*} (t : Finset ι) (F : ι → SmoothCcTensor g r s) :
    (∑ i ∈ t, F i).toFun = ∑ i ∈ t, (F i).toFun :=
  map_sum (SmoothCcTensor.toFunAddHom (I := I) (M := M) (g := g) (r := r) (s := s)) F t


lemma toSection_sum_apply {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {ι : Type*} (t : Finset ι) (F : ι → SmoothCcTensor g r s) (x : M) :
    (∑ i ∈ t, F i).toSection x = ∑ i ∈ t, (F i).toSection x := by
  rw [toSection_sum]
  have hcoe : (⇑(∑ i ∈ t, (F i).toSection) :
        Π x : M, TensorRSSpace r s I x) =
      ∑ i ∈ t, (⇑((F i).toSection) : Π x : M, TensorRSSpace r s I x) :=
    map_sum (ContMDiffSection.coeAddHom I (TensorRSModel r s ℝ E) ∞
      (fun x : M => TensorRSSpace r s I x)) (fun i => (F i).toSection) t
  calc (∑ i ∈ t, (F i).toSection) x
      = (⇑(∑ i ∈ t, (F i).toSection) : Π x : M, TensorRSSpace r s I x) x := rfl
    _ = (∑ i ∈ t, (⇑((F i).toSection) : Π x : M, TensorRSSpace r s I x)) x := by rw [hcoe]
    _ = ∑ i ∈ t, (F i).toSection x := Finset.sum_apply x t _

end SmoothCcTensor

end L2
end Integral
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/L2/SmoothSections/Defs.lean ======
