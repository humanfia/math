-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Estimates/IteratedApproximationError.lean, DifferentialGeometry/Analysis/Estimates/GeometricTail.lean, DifferentialGeometry/Geometry/Metric/Convergence/CovariantDerivative/Addition.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/DirectedSubsequence/RadiusBounds.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/ReverseBounds.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Identity.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/ZeroOrder.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/DirectedSubsequence/Existence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Product
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.ForwardBounds
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension
import Submission.DG.Geometry.Metric.Pullback.CovariantDerivative
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Defs
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Composition
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Monotonicity
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.BallImage
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Metric.Proper
import Submission.DG.Analysis.Calculus.Compactness.DiagonalSubsequence
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Estimates/IteratedApproximationError.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped BigOperators

theorem geomTailBudget : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
    ∑ i ∈ Finset.range (l + 1), (1 / 2 : ℝ) ^ (j + i) ≤ ε := by
  intro ε hε
  obtain ⟨j₀, hj₀⟩ :=
    exists_pow_lt_of_lt_one (show 0 < ε / 2 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨j₀, fun j hj l => ?_⟩
  have hpow : (1 / 2 : ℝ) ^ j ≤ ε / 2 :=
    le_of_lt (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) hj₀)
  calc ∑ i ∈ Finset.range (l + 1), (1 / 2 : ℝ) ^ (j + i)
      = (1 / 2 : ℝ) ^ j * ∑ i ∈ Finset.range (l + 1), (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_add]
    _ ≤ (1 / 2 : ℝ) ^ j * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_hasSum (Finset.range (l + 1)) (fun i _ => by positivity) hasSum_geometric_two
    _ ≤ (ε / 2) * 2 := by exact mul_le_mul_of_nonneg_right hpow (by norm_num)
    _ = ε := by ring

def nextTol (a δ B : ℝ) : ℝ :=
  max (a / (1 - a) + δ * B) (δ / (1 - δ) + a * B)

theorem nextTol_left (a δ B : ℝ) :
    a / (1 - a) + δ * B ≤ nextTol a δ B :=
  le_max_left _ _

theorem nextTol_right (a δ B : ℝ) :
    δ / (1 - δ) + a * B ≤ nextTol a δ B :=
  le_max_right _ _

theorem nextTol_pos {a δ B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ)
    (hB0 : 0 ≤ B) :
    0 < nextTol a δ B := by
  have hden : 0 < 1 - a := by linarith
  have hfrac : 0 < a / (1 - a) := div_pos ha0 hden
  have hδB : 0 ≤ δ * B := mul_nonneg hδ0.le hB0
  exact lt_of_lt_of_le (by linarith) (nextTol_left a δ B)

def sepEnvelope (c0 cov : ℝ) : ℝ :=
  max (c0 / (1 - c0)) cov

def sepNextC0 (c0 cov δ : ℝ) : ℝ :=
  c0 + δ * (1 + sepEnvelope c0 cov)

def sepNextCov (c0 cov δ B : ℝ) : ℝ :=
  sepEnvelope c0 cov + δ * B

theorem sepEnvelope_c0 (c0 cov : ℝ) :
    c0 / (1 - c0) ≤ sepEnvelope c0 cov :=
  le_max_left _ _

theorem sepEnvelope_cov (c0 cov : ℝ) :
    cov ≤ sepEnvelope c0 cov :=
  le_max_right _ _

theorem sepEnvelope_nonneg {c0 cov : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 < 1) :
    0 ≤ sepEnvelope c0 cov := by
  have hden : 0 ≤ 1 - c0 := by linarith
  exact le_trans (div_nonneg hc0 hden) (sepEnvelope_c0 c0 cov)

theorem sepEnvelope_le_one {c0 cov : ℝ} (hc0_half : c0 ≤ 1 / 2) (hcov : cov ≤ 1) :
    sepEnvelope c0 cov ≤ 1 := by
  have hden : 0 < 1 - c0 := by linarith
  have hc0frac : c0 / (1 - c0) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  exact max_le hc0frac hcov

theorem sepNextC0_bound (c0 cov δ : ℝ) :
    c0 + δ * (1 + sepEnvelope c0 cov) ≤ sepNextC0 c0 cov δ :=
  le_rfl

theorem sepNextCov_bound (c0 cov δ B : ℝ) :
    sepEnvelope c0 cov + δ * B ≤ sepNextCov c0 cov δ B :=
  le_rfl

def sepTail (s l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range l, (1 / 2 : ℝ) ^ (s + i + 1)

def sepBeta (B : ℝ) : ℝ :=
  max B 4

theorem sepTail_succ (s l : ℕ) :
    sepTail s (l + 1) = sepTail s l + (1 / 2 : ℝ) ^ (s + l + 1) := by
  simp [sepTail, Finset.sum_range_succ, add_assoc]

theorem sepTail_succ_left (s l : ℕ) :
    sepTail s (l + 1) = (1 / 2 : ℝ) ^ (s + 1) + sepTail (s + 1) l := by
  simp [sepTail, Finset.sum_range_succ', add_assoc, add_comm, add_left_comm]

theorem sepTail_nonneg (s l : ℕ) :
    0 ≤ sepTail s l := by
  dsimp [sepTail]
  positivity

theorem sepBeta_pos (B : ℝ) :
    0 < sepBeta B := by
  have h4 : (4 : ℝ) ≤ sepBeta B := by
    simp [sepBeta]
  linarith

theorem sepBeta_four (B : ℝ) :
    (4 : ℝ) ≤ sepBeta B := by
  simp [sepBeta]

theorem le_sepBeta (B : ℝ) :
    B ≤ sepBeta B := by
  simp [sepBeta]

theorem sepEnvelope_le_beta {B c0 cov T : ℝ} (hT0 : 0 ≤ T) (hc0 : 0 ≤ c0)
    (hc0T : c0 ≤ 2 * T) (hcovT : cov ≤ sepBeta B * T)
    (hTsmall : T ≤ 1 / sepBeta B) :
    sepEnvelope c0 cov ≤ sepBeta B * T := by
  have hβpos : 0 < sepBeta B := sepBeta_pos B
  have hβ4 : (4 : ℝ) ≤ sepBeta B := sepBeta_four B
  have hTβ : T * sepBeta B ≤ 1 := by
    rwa [le_div_iff₀ hβpos] at hTsmall
  have hc0half : c0 ≤ 1 / 2 := by
    nlinarith
  have hden : 0 < 1 - c0 := by
    nlinarith
  have hfrac_two : c0 / (1 - c0) ≤ 2 * c0 := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hc0 (by nlinarith : 0 ≤ 1 - 2 * c0)]
  have hfrac : c0 / (1 - c0) ≤ sepBeta B * T := by
    calc
      c0 / (1 - c0) ≤ 2 * c0 := hfrac_two
      _ ≤ 4 * T := by nlinarith
      _ ≤ sepBeta B * T := by nlinarith
  exact max_le hfrac hcovT

theorem sepNextC0_le {B c0 cov T δ : ℝ} (hT0 : 0 ≤ T) (hδ0 : 0 ≤ δ)
    (hc0 : 0 ≤ c0) (hc0T : c0 ≤ 2 * T) (hcovT : cov ≤ sepBeta B * T)
    (hTsmall : T ≤ 1 / sepBeta B) :
    sepNextC0 c0 cov δ ≤ 2 * (T + δ) := by
  have hβpos : 0 < sepBeta B := sepBeta_pos B
  have hfeed : sepEnvelope c0 cov ≤ sepBeta B * T :=
    sepEnvelope_le_beta hT0 hc0 hc0T hcovT hTsmall
  have hTβ : T * sepBeta B ≤ 1 := by
    rwa [le_div_iff₀ hβpos] at hTsmall
  dsimp [sepNextC0]
  nlinarith

theorem sepNextCov_le {B c0 cov T δ : ℝ} (hT0 : 0 ≤ T) (hδ0 : 0 ≤ δ)
    (hc0 : 0 ≤ c0) (hc0T : c0 ≤ 2 * T) (hcovT : cov ≤ sepBeta B * T)
    (hTsmall : T ≤ 1 / sepBeta B) :
    sepNextCov c0 cov δ B ≤ sepBeta B * (T + δ) := by
  have hfeed : sepEnvelope c0 cov ≤ sepBeta B * T :=
    sepEnvelope_le_beta hT0 hc0 hc0T hcovT hTsmall
  have hBβ : B ≤ sepBeta B := le_sepBeta B
  dsimp [sepNextCov]
  nlinarith

theorem sepTailBudget (B ε : ℝ) (hε : 0 < ε) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
      sepBeta B * sepTail j l ≤ ε := by
  have hβpos : 0 < sepBeta B := sepBeta_pos B
  obtain ⟨j₀, hj₀⟩ := geomTailBudget (ε / sepBeta B) (div_pos hε hβpos)
  refine ⟨j₀, fun j hj l => ?_⟩
  have htail :
      sepTail j l ≤ ∑ i ∈ Finset.range (l + 1), (1 / 2 : ℝ) ^ (j + 1 + i) := by
    dsimp [sepTail]
    calc
      ∑ i ∈ Finset.range l, (1 / 2 : ℝ) ^ (j + i + 1)
          = ∑ i ∈ Finset.range l, (1 / 2 : ℝ) ^ (j + 1 + i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            congr 1
            omega
      _ ≤ ∑ i ∈ Finset.range (l + 1), (1 / 2 : ℝ) ^ (j + 1 + i) := by
            have hsub : Finset.range l ⊆ Finset.range (l + 1) := by
              intro x hx
              exact Finset.mem_range.2
                (Nat.lt_trans (Finset.mem_range.1 hx) (Nat.lt_succ_self l))
            exact Finset.sum_le_sum_of_subset_of_nonneg
              hsub
              (by intro x _ _; positivity)
  have hgeom :
      ∑ i ∈ Finset.range (l + 1), (1 / 2 : ℝ) ^ (j + 1 + i) ≤ ε / sepBeta B :=
    hj₀ (j + 1) (le_trans hj (Nat.le_succ j)) l
  calc
    sepBeta B * sepTail j l
        ≤ sepBeta B * (∑ i ∈ Finset.range (l + 1), (1 / 2 : ℝ) ^ (j + 1 + i)) :=
          mul_le_mul_of_nonneg_left htail hβpos.le
    _ ≤ sepBeta B * (ε / sepBeta B) :=
          mul_le_mul_of_nonneg_left hgeom hβpos.le
    _ = ε := by field_simp [ne_of_gt hβpos]

theorem sepTail_le_half_pow (j l : ℕ) : sepTail j l ≤ (1 / 2 : ℝ) ^ j := by
  have hsum := sum_le_hasSum (Finset.range l) (fun i _ => by positivity) hasSum_geometric_two
  calc
    sepTail j l = (1 / 2 : ℝ) ^ (j + 1) * ∑ i ∈ Finset.range l, (1 / 2 : ℝ) ^ i := by
      simp only [sepTail, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_add]
      congr 1
      omega
    _ ≤ (1 / 2 : ℝ) ^ (j + 1) * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / 2 : ℝ) ^ j := by rw [pow_succ]; ring

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Estimates/IteratedApproximationError.lean ======

-- ====== begin DifferentialGeometry/Analysis/Estimates/GeometricTail.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped BigOperators

theorem exists_half_pow_le_three_quarter_pow (β : ℝ) (hβ : 0 < β) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      β * (1 / 2 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ s / 16 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / (16 * β) by positivity) (show (2 / 3 : ℝ) < 1 by norm_num)
  refine ⟨N, fun s hs => ?_⟩
  have hpow : (2 / 3 : ℝ) ^ s ≤ 1 / (16 * β) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs).trans hN.le
  have hratio : β * (2 / 3 : ℝ) ^ s ≤ 1 / 16 := by
    have h := (le_div_iff₀ (show 0 < 16 * β by positivity)).mp hpow
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hratio
    (show 0 ≤ (3 / 4 : ℝ) ^ s by positivity)
  have hid : (2 / 3 : ℝ) ^ s * (3 / 4 : ℝ) ^ s = (1 / 2 : ℝ) ^ s := by
    rw [← mul_pow]
    norm_num
  nlinarith [hid]

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Analysis/Estimates/GeometricTail.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/CovariantDerivative/Addition.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

universe u

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem exists_iterated_covariant_derivative_add_norm_bound
    [FiniteDimensional Real E]
    {u : Set M} (hu : IsOpen u)
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (δ₀ δ₁ : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ) (eps0 eps1 : Real)
    (heps0_0 : 0 ≤ eps0) (heps0_1 : eps0 ≤ 1) (heps1_0 : 0 ≤ eps1)
    (hequiv : ∀ x ∈ u, ∀ v : TangentSpace I x,
      (1 + eps0)⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ (1 + eps0) * g₁.inner x v v)
    (hgK : ∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + j)
        (iterCov (I := I) g₁ 2 (Tensor0SBundle.metricTensorField (I := I) g₀) j x)) ≤ eps0)
    (hδ₀ : ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r) (iterCov (I := I) g₀ 2 δ₀ r x)) ≤
        eps0)
    (hδ₁ : ∀ x ∈ u, ∀ k, k ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k) (iterCov (I := I) g₁ 2 δ₁ k x)) ≤
        eps1) :
    ∃ Cp : Real, 0 ≤ Cp ∧ ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
        (iterCov (I := I) g₀ 2 (δ₀ + δ₁) r x)) ≤ eps0 + eps1 * Cp := by
  classical
  obtain ⟨Cc, hCc0, hcorII⟩ :=
    exists_iterated_covariant_derivative_norm_comparison_bound (I := I) hu g₀ g₁ δ₁ p eps0 heps0_0 heps0_1 hequiv hgK
  have hCp0 : (0 : Real) ≤ Real.sqrt ((2 : Real) ^ (2 + p)) * (1 + Cc * (p : Real)) :=
    mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  refine ⟨Real.sqrt ((2 : Real) ^ (2 + p)) * (1 + Cc * (p : Real)), hCp0, fun x hx r hr0 hrp => ?_⟩
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g₀ x
  have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g₀ basis hON
  have hsplit : iterCov (I := I) g₀ 2 (δ₀ + δ₁) r x =
      iterCov (I := I) g₀ 2 δ₀ r x + iterCov (I := I) g₀ 2 δ₁ r x := by
    rw [iterCov_add]
    rfl
  rw [hsplit]
  have htri := sqrt_normSq0S_add_le (I := I) g₀ (iterCov (I := I) g₀ 2 δ₀ r x)
    (iterCov (I := I) g₀ 2 δ₁ r x) basis hinv
  have ht0 := hδ₀ x hx r hr0 hrp
  have ht1 := hcorII x hx r hr0 hrp
  have hfac : Real.sqrt ((1 + eps0) ^ (2 + r)) ≤ Real.sqrt ((2 : Real) ^ (2 + p)) := by
    apply Real.sqrt_le_sqrt
    calc (1 + eps0) ^ (2 + r) ≤ (2 : Real) ^ (2 + r) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ (2 : Real) ^ (2 + p) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfac0 : (0 : Real) ≤ Real.sqrt ((1 + eps0) ^ (2 + r)) := Real.sqrt_nonneg _
  have hsq0 : (0 : Real) ≤ Real.sqrt ((2 : Real) ^ (2 + p)) := Real.sqrt_nonneg _
  have hlead : Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + r)
      (iterCov (I := I) g₁ 2 δ₁ r x)) ≤ eps1 := hδ₁ x hx r hrp
  have hsum : (∑ k ∈ Finset.range r,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
        (iterCov (I := I) g₁ 2 δ₁ k x))) ≤ (r : Real) * eps1 := by
    have hb : ∀ k ∈ Finset.range r,
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
          (iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1 :=
      fun k hk => hδ₁ x hx k (le_trans (le_of_lt (Finset.mem_range.mp hk)) hrp)
    have h1 := Finset.sum_le_card_nsmul (Finset.range r) _ eps1 hb
    rwa [Finset.card_range, nsmul_eq_mul] at h1
  have hsum0 : (0 : Real) ≤ ∑ k ∈ Finset.range r,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
        (iterCov (I := I) g₁ 2 δ₁ k x)) :=
    Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
  have hrp' : (r : Real) ≤ (p : Real) := by exact_mod_cast hrp
  have hCcS0 : (0 : Real) ≤ Cc * ∑ k ∈ Finset.range r,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
        (iterCov (I := I) g₁ 2 δ₁ k x)) := mul_nonneg hCc0 hsum0
  have hbracket :
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + r)
        (iterCov (I := I) g₁ 2 δ₁ r x)) +
        eps0 * Cc * ∑ k ∈ Finset.range r,
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
            (iterCov (I := I) g₁ 2 δ₁ k x)) ≤
      eps1 * (1 + Cc * (p : Real)) := by
    nlinarith [hlead, mul_le_mul_of_nonneg_left hsum hCc0,
      mul_nonneg (sub_nonneg.mpr heps0_1) hCcS0,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrp' heps1_0) hCc0]
  have ht1' : Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
      (iterCov (I := I) g₀ 2 δ₁ r x)) ≤
      Real.sqrt ((2 : Real) ^ (2 + p)) * (eps1 * (1 + Cc * (p : Real))) := by
    refine le_trans ht1 ?_
    refine le_trans (mul_le_mul_of_nonneg_left hbracket hfac0) ?_
    exact mul_le_mul_of_nonneg_right hfac (by positivity)
  refine le_trans htri ?_
  calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r) (iterCov (I := I) g₀ 2 δ₀ r x)) +
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r) (iterCov (I := I) g₀ 2 δ₁ r x))
      ≤ eps0 + Real.sqrt ((2 : Real) ^ (2 + p)) * (eps1 * (1 + Cc * (p : Real))) :=
        add_le_add ht0 ht1'
    _ = eps0 + eps1 * (Real.sqrt ((2 : Real) ^ (2 + p)) * (1 + Cc * (p : Real))) := by ring

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
theorem exists_uniform_iterated_covariant_derivative_add_norm_bound
    [FiniteDimensional Real E]
    (p : ℕ) :
    ∃ Cp : Real, 0 ≤ Cp ∧
      ∀ {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
        [T2Space M'] [IsManifold I ∞ M'] [SigmaCompactSpace M']
        [IsManifold I 1 M'] [IsManifold I 2 M']
        [IsManifold I ((∞ : WithTop ℕ∞) + 1) M']
        {u : Set M'} (_ : IsOpen u)
        (g₀ g₁ : SmoothRiemannianMetric I M')
        (δ₀ δ₁ : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2)
        (eps0 eps1 : Real), 0 ≤ eps0 → eps0 ≤ 1 → 0 ≤ eps1 →
        (∀ x ∈ u, ∀ v : TangentSpace I x,
          (1 + eps0)⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
            g₀.inner x v v ≤ (1 + eps0) * g₁.inner x v v) →
        (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + j)
            (iterCov (I := I) g₁ 2
              (Tensor0SBundle.metricTensorField (I := I) g₀) j x)) ≤ eps0) →
        (∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 δ₀ r x)) ≤ eps0) →
        (∀ x ∈ u, ∀ k, k ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
            (iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1) →
        ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 (δ₀ + δ₁) r x)) ≤ eps0 + eps1 * Cp := by
  classical
  obtain ⟨Cc, hCc0, hcorII⟩ := exists_uniform_iterated_covariant_derivative_norm_comparison_bound (E := E) (H := H) (I := I) 2 p
  have hCp0 : (0 : Real) ≤ Real.sqrt ((2 : Real) ^ (2 + p)) * (1 + Cc * (p : Real)) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (by nlinarith [mul_nonneg hCc0 (Nat.cast_nonneg (α := ℝ) p)])
  refine ⟨Real.sqrt ((2 : Real) ^ (2 + p)) * (1 + Cc * (p : Real)), hCp0, ?_⟩
  intro M' _ _ _ _ _ _ _ _ u hu g₀ g₁ δ₀ δ₁ eps0 eps1 heps0_0 heps0_1 heps1_0
    hequiv hgK hδ₀ hδ₁ x hx r hr0 hrp
  have hcorII' := hcorII hu g₀ g₁ δ₁ eps0 heps0_0 heps0_1 hequiv hgK
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g₀ x
  have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g₀ basis hON
  have hsplit : iterCov (I := I) g₀ 2 (δ₀ + δ₁) r x =
      iterCov (I := I) g₀ 2 δ₀ r x + iterCov (I := I) g₀ 2 δ₁ r x := by
    rw [iterCov_add]
    rfl
  rw [hsplit]
  have htri := sqrt_normSq0S_add_le (I := I) g₀ (iterCov (I := I) g₀ 2 δ₀ r x)
    (iterCov (I := I) g₀ 2 δ₁ r x) basis hinv
  have ht0 := hδ₀ x hx r hr0 hrp
  have ht1 := hcorII' x hx r hr0 hrp
  have hfac : Real.sqrt ((1 + eps0) ^ (2 + r)) ≤ Real.sqrt ((2 : Real) ^ (2 + p)) := by
    apply Real.sqrt_le_sqrt
    calc (1 + eps0) ^ (2 + r) ≤ (2 : Real) ^ (2 + r) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ (2 : Real) ^ (2 + p) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfac0 : (0 : Real) ≤ Real.sqrt ((1 + eps0) ^ (2 + r)) := Real.sqrt_nonneg _
  have hsq0 : (0 : Real) ≤ Real.sqrt ((2 : Real) ^ (2 + p)) := Real.sqrt_nonneg _
  have hlead : Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + r)
      (iterCov (I := I) g₁ 2 δ₁ r x)) ≤ eps1 := hδ₁ x hx r hrp
  have hsum : (∑ k ∈ Finset.range r,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
        (iterCov (I := I) g₁ 2 δ₁ k x))) ≤ (r : Real) * eps1 := by
    have hb : ∀ k ∈ Finset.range r,
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
          (iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1 :=
      fun k hk => hδ₁ x hx k (le_trans (le_of_lt (Finset.mem_range.mp hk)) hrp)
    have h1 := Finset.sum_le_card_nsmul (Finset.range r) _ eps1 hb
    rwa [Finset.card_range, nsmul_eq_mul] at h1
  have hsum0 : (0 : Real) ≤ ∑ k ∈ Finset.range r,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
        (iterCov (I := I) g₁ 2 δ₁ k x)) :=
    Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
  have hrp' : (r : Real) ≤ (p : Real) := by exact_mod_cast hrp
  have hCcS0 : (0 : Real) ≤ Cc * ∑ k ∈ Finset.range r,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
        (iterCov (I := I) g₁ 2 δ₁ k x)) := mul_nonneg hCc0 hsum0
  have hbracket :
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + r)
        (iterCov (I := I) g₁ 2 δ₁ r x)) +
        eps0 * Cc * ∑ k ∈ Finset.range r,
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
            (iterCov (I := I) g₁ 2 δ₁ k x)) ≤
      eps1 * (1 + Cc * (p : Real)) := by
    nlinarith [hlead, mul_le_mul_of_nonneg_left hsum hCc0,
      mul_nonneg (sub_nonneg.mpr heps0_1) hCcS0,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrp' heps1_0) hCc0]
  have ht1' : Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
      (iterCov (I := I) g₀ 2 δ₁ r x)) ≤
      Real.sqrt ((2 : Real) ^ (2 + p)) * (eps1 * (1 + Cc * (p : Real))) := by
    refine le_trans ht1 ?_
    refine le_trans (mul_le_mul_of_nonneg_left hbracket hfac0) ?_
    exact mul_le_mul_of_nonneg_right hfac (by positivity)
  refine le_trans htri ?_
  calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r) (iterCov (I := I) g₀ 2 δ₀ r x)) +
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r) (iterCov (I := I) g₀ 2 δ₁ r x))
      ≤ eps0 + Real.sqrt ((2 : Real) ^ (2 + p)) * (eps1 * (1 + Cc * (p : Real))) :=
        add_le_add ht0 ht1'
    _ = eps0 + eps1 * (Real.sqrt ((2 : Real) ^ (2 + p)) * (1 + Cc * (p : Real))) := by ring

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/CovariantDerivative/Addition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/DirectedSubsequence/RadiusBounds.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

section DirectedRadii

def openRadius (j l : ℕ) : ℝ :=
  (2 : ℝ) ^ j * (1 + (1 / 2 : ℝ) ^ (l + 1))

theorem two_pow_lt_openRadius (j l : ℕ) :
    (2 : ℝ) ^ j < openRadius j l := by
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have htail : 0 < (1 / 2 : ℝ) ^ (l + 1) := by positivity
  dsimp [openRadius]
  calc
    (2 : ℝ) ^ j = (2 : ℝ) ^ j * 1 := by ring
    _ < (2 : ℝ) ^ j * (1 + (1 / 2 : ℝ) ^ (l + 1)) :=
      mul_lt_mul_of_pos_left (by linarith) hpow

theorem openRadius_pos (j l : ℕ) :
    0 < openRadius j l := by
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have htail : 0 < (1 / 2 : ℝ) ^ (l + 1) := by positivity
  dsimp [openRadius]
  nlinarith [mul_pos hpow (by linarith : (0 : ℝ) < 1 + (1 / 2 : ℝ) ^ (l + 1))]

theorem openRadius_succ_lt (j l : ℕ) :
    openRadius j (l + 1) < openRadius j l := by
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have htail : 0 < (1 / 2 : ℝ) ^ (l + 1) := by positivity
  have hsplit : (1 / 2 : ℝ) ^ (l + 2) = (1 / 2 : ℝ) ^ (l + 1) * (1 / 2) := by
    rw [show l + 2 = l + 1 + 1 by omega, pow_succ]
  dsimp [openRadius]
  refine mul_lt_mul_of_pos_left ?_ hpow
  rw [hsplit]
  nlinarith

def midRadius (j l : ℕ) : ℝ :=
  (2 : ℝ) ^ j * (1 + (((1 / 2 : ℝ) ^ (l + 1) + (1 / 2 : ℝ) ^ (l + 2)) / 2))

theorem openRadius_succ_lt_midRadius (j l : ℕ) :
    openRadius j (l + 1) < midRadius j l := by
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have htail : 0 < (1 / 2 : ℝ) ^ (l + 1) := by positivity
  have hsplit : (1 / 2 : ℝ) ^ (l + 2) = (1 / 2 : ℝ) ^ (l + 1) * (1 / 2) := by
    rw [show l + 2 = l + 1 + 1 by omega, pow_succ]
  dsimp [openRadius, midRadius]
  refine mul_lt_mul_of_pos_left ?_ hpow
  rw [hsplit]
  nlinarith

theorem midRadius_lt_openRadius (j l : ℕ) :
    midRadius j l < openRadius j l := by
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have htail : 0 < (1 / 2 : ℝ) ^ (l + 1) := by positivity
  have hsplit : (1 / 2 : ℝ) ^ (l + 2) = (1 / 2 : ℝ) ^ (l + 1) * (1 / 2) := by
    rw [show l + 2 = l + 1 + 1 by omega, pow_succ]
  dsimp [openRadius, midRadius]
  refine mul_lt_mul_of_pos_left ?_ hpow
  rw [hsplit]
  nlinarith

theorem midRadius_le_two_pow_succ (j l : ℕ) :
    midRadius j l ≤ (2 : ℝ) ^ (j + 1) := by
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have htail₁ : (1 / 2 : ℝ) ^ (l + 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have htail₂ : (1 / 2 : ℝ) ^ (l + 2) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  calc
    midRadius j l = (2 : ℝ) ^ j *
        (1 + ((1 / 2 : ℝ) ^ (l + 1) + (1 / 2 : ℝ) ^ (l + 2)) / 2) := by
      rfl
    _ ≤ (2 : ℝ) ^ j * (1 + (1 + 1) / 2) := by
      have hinner :
          1 + ((1 / 2 : ℝ) ^ (l + 1) + (1 / 2 : ℝ) ^ (l + 2)) / 2
            ≤ 1 + (1 + 1) / 2 := by
        linarith
      exact mul_le_mul_of_nonneg_left hinner hpow.le
    _ = (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ']
      ring

theorem midRadius_le_zero (j l : ℕ) :
    midRadius j l ≤ midRadius j 0 := by
  have hpow : 0 ≤ (2 : ℝ) ^ j := by positivity
  have htail₁ : (1 / 2 : ℝ) ^ (l + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have htail₂ : (1 / 2 : ℝ) ^ (l + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  dsimp [midRadius]
  refine mul_le_mul_of_nonneg_left ?_ hpow
  nlinarith

theorem half_pow_succ_le_half (j : ℕ) :
    (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
  have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  simpa using hpow

theorem sqrt_one_add_mul_openRadius_succ_lt_two_pow {a : ℝ} (j l : ℕ) (ha0 : 0 < a) (ha2 : a ≤ 1 / 2) :
    Real.sqrt (1 + a) * openRadius j (l + 1) < (2 : ℝ) ^ (j + l + 1) := by
  have harg_nonneg : 0 ≤ 1 + a := by linarith
  have hsqrt_lt : Real.sqrt (1 + a) < 3 / 2 := by
    have hlt : 1 + a < (3 / 2 : ℝ) ^ 2 := by nlinarith
    have hs := Real.sqrt_lt_sqrt harg_nonneg hlt
    have hsqrt_sq : Real.sqrt ((3 / 2 : ℝ) ^ 2) = 3 / 2 := by
      rw [Real.sqrt_sq]
      norm_num
    simpa [hsqrt_sq] using hs
  have htail_le : (1 / 2 : ℝ) ^ (l + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow_pos : 0 < (2 : ℝ) ^ j := by positivity
  have hR_pos : 0 < openRadius j (l + 1) := openRadius_pos j (l + 1)
  have hR_le :
      openRadius j (l + 1) ≤ (5 / 4 : ℝ) * (2 : ℝ) ^ j := by
    dsimp [openRadius]
    nlinarith
  have hpow_mono : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (j + l + 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  calc
    Real.sqrt (1 + a) * openRadius j (l + 1)
        < (3 / 2 : ℝ) * openRadius j (l + 1) :=
          mul_lt_mul_of_pos_right hsqrt_lt hR_pos
    _ ≤ (3 / 2 : ℝ) * ((5 / 4 : ℝ) * (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hR_le (by norm_num)
    _ = (15 / 8 : ℝ) * (2 : ℝ) ^ j := by ring
    _ < 2 * (2 : ℝ) ^ j := by nlinarith
    _ = (2 : ℝ) ^ (j + 1) := by rw [pow_succ']
    _ ≤ (2 : ℝ) ^ (j + l + 1) := hpow_mono

theorem sqrt_one_add_mul_midRadius_lt_two_pow {a : ℝ} (j l : ℕ) (ha0 : 0 < a) (ha2 : a ≤ 1 / 2) :
    Real.sqrt (1 + a) * midRadius j l < (2 : ℝ) ^ (j + l + 1) := by
  have harg_nonneg : 0 ≤ 1 + a := by linarith
  have hsqrt_lt : Real.sqrt (1 + a) < 5 / 4 := by
    have hlt : 1 + a < (5 / 4 : ℝ) ^ 2 := by nlinarith
    have hs := Real.sqrt_lt_sqrt harg_nonneg hlt
    have hsqrt_sq : Real.sqrt ((5 / 4 : ℝ) ^ 2) = 5 / 4 := by
      rw [Real.sqrt_sq]
      norm_num
    simpa [hsqrt_sq] using hs
  have htail₁ : (1 / 2 : ℝ) ^ (l + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have htail₂ : (1 / 2 : ℝ) ^ (l + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hmid_pos : 0 < midRadius j l := by
    dsimp [midRadius]
    positivity
  have hmid_le : midRadius j l ≤ (11 / 8 : ℝ) * (2 : ℝ) ^ j := by
    dsimp [midRadius]
    nlinarith [show 0 ≤ (2 : ℝ) ^ j by positivity]
  have hpow_mono : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (j + l + 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  calc
    Real.sqrt (1 + a) * midRadius j l
        < (5 / 4 : ℝ) * midRadius j l := mul_lt_mul_of_pos_right hsqrt_lt hmid_pos
    _ ≤ (5 / 4 : ℝ) * ((11 / 8 : ℝ) * (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hmid_le (by norm_num)
    _ = (55 / 32 : ℝ) * (2 : ℝ) ^ j := by ring
    _ < 2 * (2 : ℝ) ^ j := by nlinarith [show 0 < (2 : ℝ) ^ j by positivity]
    _ = (2 : ℝ) ^ (j + 1) := by rw [pow_succ']
    _ ≤ (2 : ℝ) ^ (j + l + 1) := hpow_mono

theorem sqrt_one_add_mul_midRadius_lt_next_openRadius {a : ℝ} (j l : ℕ) (ha0 : 0 < a) (ha2 : a ≤ 1 / 2) :
    Real.sqrt (1 + a) * midRadius j l < openRadius (j + 1) l := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 + a) := Real.sqrt_nonneg _
  have hle_mid0 : Real.sqrt (1 + a) * midRadius j l ≤ Real.sqrt (1 + a) * midRadius j 0 :=
    mul_le_mul_of_nonneg_left (midRadius_le_zero j l) hsqrt_nonneg
  have hlt_step : Real.sqrt (1 + a) * midRadius j 0 < (2 : ℝ) ^ (j + 1) := by
    simpa using sqrt_one_add_mul_midRadius_lt_two_pow j 0 ha0 ha2
  exact lt_trans (lt_of_le_of_lt hle_mid0 hlt_step) (two_pow_lt_openRadius (j + 1) l)

end DirectedRadii

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/DirectedSubsequence/RadiusBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/ReverseBounds.lean ======
section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle
open scoped Manifold ContDiff

private theorem add_sub_add_sub_eq_sub_sub {A : Type*} [AddCommGroup A] (a b c d : A) :
    (a - d) + (b - c) = (b - d) - (c - a) := by
  abel

private theorem sub_eq_sub_add_sub {A : Type*} [AddCommGroup A] (a b c : A) :
    a - c = (b - c) + (a - b) := by
  abel

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section Composition

open TopologicalSpace


noncomputable def PartialDiffeomorphMetricApproximationBounds.transReverse
    {P : Type u} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [T2Space N] [hSigmaCompactN : SigmaCompactSpace N]
    [T2Space P] [SigmaCompactSpace P]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [IsManifold I 1 P] [IsManifold I 2 P] [IsManifold I ((∞ : WithTop ℕ∞) + 1) P]
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (Φ' : PartialDiffeomorph I I N P (∞ : WithTop ℕ∞))
    {U₁ : Opens M} (hU₁ : (U₁ : Set M) ⊆ Φ.source)
    {K₂ : Opens N} (hK₂ : (K₂ : Set N) ⊆ Φ'.source)
    (himg : (Φ : M → N) '' (U₁ : Set M) ⊆ (K₂ : Set N))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ (U₁ : Set M))
    {c0 cov c0' cov' q e1 c0'' cov'' : Real} {p : Nat}
    (hc0'_half : c0' ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq_c0 : c0' / (1 - c0') ≤ q) (hq_cov : cov' ≤ q)
    (he1_0 : 0 ≤ e1) (he1_c0 : c0 ≤ e1) (he1_cov : cov ≤ e1)
    (C : Real) (hC0 : 0 ≤ C)
    (hc0_out : c0' + c0 * (1 + q) ≤ c0'')
    (hcov_out : q + e1 * C ≤ cov'')
    (hC : ∀ {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
      [T2Space M'] [IsManifold I ∞ M'] [SigmaCompactSpace M']
      [IsManifold I 1 M'] [IsManifold I 2 M']
      [IsManifold I ((∞ : WithTop ℕ∞) + 1) M']
      {u : Set M'}, IsOpen u →
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M')
        (δ₀ δ₁ : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2)
        (eps0 eps1 : Real), 0 ≤ eps0 → eps0 ≤ 1 → 0 ≤ eps1 →
        (∀ x ∈ u, ∀ v : TangentSpace I x,
          (1 + eps0)⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
            g₀.inner x v v ≤ (1 + eps0) * g₁.inner x v v) →
        (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + j)
            (iterCov (I := I) g₁ 2
              (Tensor0SBundle.metricTensorField (I := I) g₀) j x)) ≤ eps0) →
        (∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 δ₀ r x)) ≤ eps0) →
        (∀ x ∈ u, ∀ k, k ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
            (iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1) →
        ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2
              (δ₀ + δ₁ : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
                (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2) r x)) ≤ eps0 + eps1 * C)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (h' : SmoothRiemannianMetric I P)
    (D₁ : PartialDiffeomorphMetricApproximationBounds (I := I) (U₁ : Set M) c0 cov p Φ g h)
    (D₂ : PartialDiffeomorphMetricApproximationBounds (I := I) (K₂ : Set N) c0' cov' p Φ' h h') :
    MapMetricApproximationBoundsOn (I := I)
      ((_root_.PartialDiffeomorph.trans (I := I) Φ Φ' : M → P) '' K)
      c0'' cov'' p
      ((_root_.PartialDiffeomorph.trans (I := I) Φ Φ').symm : P → M) h' g := by
  let _ := hSigmaCompactN
  classical
  set Ψ := _root_.PartialDiffeomorph.trans (I := I) Φ Φ' with hΨdef
  have hsrcU : (U₁ : Set M) ⊆ Ψ.source := by
    intro y hy
    exact ⟨hU₁ hy, hK₂ (himg (Set.mem_image_of_mem _ hy))⟩
  have hKsrc : K ⊆ Ψ.source := fun y hy => hsrcU (hKU hy)
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let KG : Set M := Classical.choose (exists_compact_between hK U₁.2 hKU)
  have hKGspec := Classical.choose_spec (exists_compact_between hK U₁.2 hKU)
  have hKGcpt : IsCompact KG := hKGspec.1
  have hKKG : K ⊆ interior KG := hKGspec.2.1
  have hKGU : KG ⊆ (U₁ : Set M) := hKGspec.2.2
  set V : Opens M := ⟨interior KG, isOpen_interior⟩ with hVdef
  have hKV : K ⊆ (V : Set M) := hKKG
  have hVKG : (V : Set M) ⊆ KG := interior_subset
  have hΨcont : ContinuousOn (Ψ : M → P) KG :=
    Ψ.contMDiffOn_toFun.continuousOn.mono (fun y hy => hsrcU (hKGU hy))
  have hΨKG_compact : IsCompact ((Ψ : M → P) '' KG) := hKGcpt.image_of_continuousOn hΨcont
  have hΨKG_target : (Ψ : M → P) '' KG ⊆ Ψ.symm.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact Ψ.map_source' (hsrcU (hKGU hy))
  let pullRev := exists_metric_tensor_field_eq_pullback_on_compact (I := I) Ψ.symm hΨKG_compact hΨKG_target g h'
  let Pr := Classical.choose pullRev
  let Gr := Classical.choose (Classical.choose_spec pullRev)
  have hPrspec := Classical.choose_spec (Classical.choose_spec pullRev)
  have hPGr : Pr = Tensor0SBundle.metricTensorField (I := I) Gr := hPrspec.1
  have hGrinner : ∀ y ∈ (Ψ : M → P) '' KG, ∀ v w : TangentSpace I y,
      Gr.inner y v w = g.inner ((Ψ.symm : P → M) y)
        (mfderiv I I (Ψ.symm : P → M) y v) (mfderiv I I (Ψ.symm : P → M) y w) :=
    hPrspec.2.1
  have hPrapply : ∀ y ∈ (Ψ : M → P) '' KG, ∀ v : Fin 2 → TangentSpace I y,
      Pr y v = g.inner ((Ψ.symm : P → M) y)
        (mfderiv I I (Ψ.symm : P → M) y (v 0))
        (mfderiv I I (Ψ.symm : P → M) y (v 1)) :=
    hPrspec.2.2
  have hKimg : (Ψ : M → P) '' K ⊆ (Ψ : M → P) '' KG :=
    Set.image_mono (fun y hy => hVKG (hKV hy))
  have hVsrc : (V : Set M) ⊆ Ψ.source := fun y hy => hsrcU (hKGU (hVKG hy))
  set VP : Opens P := ⟨(Ψ : M → P) '' (V : Set M), image_opens_isOpen (I := I) Ψ hVsrc⟩
    with hVPdef
  have hVPKG : (VP : Set P) ⊆ (Ψ : M → P) '' KG := Set.image_mono hVKG
  have hΨKG_target' : (Ψ : M → P) '' KG ⊆ Φ'.symm.source := by
    rintro _ ⟨y, hy, rfl⟩
    have : (Φ : M → N) y ∈ (K₂ : Set N) := himg (Set.mem_image_of_mem _ (hKGU hy))
    exact Φ'.map_source' (hK₂ this)
  let pullMid := exists_metric_tensor_field_eq_pullback_on_compact (I := I) Φ'.symm hΨKG_compact hΨKG_target' h h'
  let P₂r := Classical.choose pullMid
  let G₂r := Classical.choose (Classical.choose_spec pullMid)
  have hP₂rspec := Classical.choose_spec (Classical.choose_spec pullMid)
  have hPG₂r : P₂r = Tensor0SBundle.metricTensorField (I := I) G₂r := hP₂rspec.1
  have hG₂rinner : ∀ y ∈ (Ψ : M → P) '' KG, ∀ v w : TangentSpace I y,
      G₂r.inner y v w = h.inner ((Φ'.symm : P → N) y)
        (mfderiv I I (Φ'.symm : P → N) y v)
        (mfderiv I I (Φ'.symm : P → N) y w) :=
    hP₂rspec.2.1
  have hP₂rapply : ∀ y ∈ (Ψ : M → P) '' KG, ∀ v : Fin 2 → TangentSpace I y,
      P₂r y v = h.inner ((Φ'.symm : P → N) y)
        (mfderiv I I (Φ'.symm : P → N) y (v 0))
        (mfderiv I I (Φ'.symm : P → N) y (v 1)) :=
    hP₂rspec.2.2
  set δ₀r := D₂.reverse.pullback - Tensor0SBundle.metricTensorField (I := I) h'
    with hδ₀rdef
  set δ₁r := Pr - P₂r with hδ₁rdef
  set δN₁r := D₁.reverse.pullback - Tensor0SBundle.metricTensorField (I := I) h
    with hδN₁rdef
  have hVPimgK₂ : ∀ y ∈ (VP : Set P), (Φ'.symm : P → N) y ∈ (K₂ : Set N) ∧
      (Φ'.symm : P → N) y ∈ (Φ : M → N) '' (U₁ : Set M) ∧ y ∈ Φ'.target := by
    rintro y ⟨m, hm, rfl⟩
    have hmU : m ∈ (U₁ : Set M) := hKGU (hVKG hm)
    have hΦm : (Φ : M → N) m ∈ (K₂ : Set N) := himg (Set.mem_image_of_mem _ hmU)
    have hyt : ((Ψ : M → P) m) ∈ Φ'.target := by
      have : (Ψ : M → P) m = (Φ' : N → P) ((Φ : M → N) m) := rfl
      rw [this]
      exact Φ'.map_source' (hK₂ hΦm)
    have hsymm : (Φ'.symm : P → N) ((Ψ : M → P) m) = (Φ : M → N) m := by
      have : (Ψ : M → P) m = (Φ' : N → P) ((Φ : M → N) m) := rfl
      rw [this]
      exact Φ'.left_inv' (hK₂ hΦm)
    refine ⟨?_, ?_, hyt⟩
    · rw [hsymm]; exact hΦm
    · rw [hsymm]; exact Set.mem_image_of_mem _ hmU
  have hc0Tr : ∀ y ∈ (VP : Set P),
      metricTensorErrorNorm (I := I) P₂r h' y ≤ c0' := by
    intro y hyVP
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyKG : y ∈ (Ψ : M → P) '' KG := hVPKG hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) := by
      refine ⟨(Φ'.symm : P → N) y, hyK₂, ?_⟩
      exact Φ'.right_inv' hyt
    have hval : P₂r y = D₂.reverse.pullback y := by
      apply Tensor0SBundle.tensor0SSpace_ext (I := I) 2 y
      intro w
      change Tensor0SBundle.Tensor0SSpace.eval (P₂r y) w =
        Tensor0SBundle.Tensor0SSpace.eval (D₂.reverse.pullback y) w
      have hp := hP₂rapply y hyKG w
      change Tensor0SBundle.Tensor0SSpace.eval (P₂r y) w = _ at hp
      have hd := D₂.reverse.pullback_apply y hyΦ'K₂ w
      change Tensor0SBundle.Tensor0SSpace.eval (D₂.reverse.pullback y) w = _ at hd
      exact hp.trans hd.symm
    unfold metricTensorErrorNorm
    rw [hval]
    exact D₂.reverse.c0_small y hyΦ'K₂
  have hG₂rc0 : ∀ y ∈ (VP : Set P), metricTensorErrorNorm (I := I)
      (Tensor0SBundle.metricTensorField (I := I) G₂r) h' y ≤ c0' := by
    intro y hy
    rw [← hPG₂r]
    exact hc0Tr y hy
  have hEqG₂r := inner_bounds_of_metricTensorErrorNorm_le (I := I) G₂r h' hG₂rc0
  have hchainr : ∀ y ∈ (VP : Set P), ∀ v : TangentSpace I y,
      mfderiv I I (Ψ.symm : P → M) y v
        = mfderiv I I (Φ.symm : N → M) ((Φ'.symm : P → N) y)
            (mfderiv I I (Φ'.symm : P → N) y v) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hΦ'sd : MDifferentiableAt I I (Φ'.symm : P → N) y :=
      (Φ'.symm.contMDiffOn_toFun.contMDiffAt
        (Φ'.symm.open_source.mem_nhds hyt)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hΦst : (Φ'.symm : P → N) y ∈ Φ.target := by
      obtain ⟨m, hmU, hmeq⟩ := hyU₁image
      rw [← hmeq]
      exact Φ.map_source' (hU₁ hmU)
    have hΦsd : MDifferentiableAt I I (Φ.symm : N → M) ((Φ'.symm : P → N) y) :=
      (Φ.symm.contMDiffOn_toFun.contMDiffAt
        (Φ.symm.open_source.mem_nhds hΦst)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have h := mfderiv_comp y hΦsd hΦ'sd
    have happ := DFunLike.congr_fun h v
    have hfun : (Ψ.symm : P → M) =
        (Φ.symm : N → M) ∘ (Φ'.symm : P → N) := by
      rw [hΨdef]
      rfl
    rw [hfun]
    simpa [ContinuousLinearMap.comp_apply] using happ
  have hδ₁rpt : ∀ y ∈ (VP : Set P), ∀ v : Fin 2 → TangentSpace I y,
      δ₁r y v = δN₁r ((Φ'.symm : P → N) y)
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyKG : y ∈ (Ψ : M → P) '' KG := hVPKG hyVP
    have hL : δ₁r y v = Pr y v - P₂r y v := by
      simp [hδ₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
    have hR : δN₁r ((Φ'.symm : P → N) y)
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))
        = D₁.reverse.pullback ((Φ'.symm : P → N) y)
            (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))
          - Tensor0SBundle.metricTensorField (I := I) h ((Φ'.symm : P → N) y)
              (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
      simp [hδN₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
    rw [hL, hR, hPrapply y hyKG v, hP₂rapply y hyKG v,
      D₁.reverse.pullback_apply ((Φ'.symm : P → N) y) hyU₁image
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)),
      Tensor0SBundle.metricTensorField_apply]
    rw [hchainr y hyVP (v 0), hchainr y hyVP (v 1)]
    rfl
  have hG₂rV : ∀ y ∈ (VP : Set P), ∀ v w : TangentSpace I y,
      G₂r.inner y v w = h.inner ((Φ'.symm : P → N) y)
        (mfderiv I I (Φ'.symm : P → N) y v)
        (mfderiv I I (Φ'.symm : P → N) y w) :=
    fun y hy v w => hG₂rinner y (hVPKG hy) v w
  haveI : SecondCountableTopology H := I.secondCountableTopology
  haveI : LocallyCompactSpace P := Manifold.locallyCompact_of_finiteDimensional I
  haveI := ChartedSpace.secondCountable_of_sigmaCompact H P
  haveI : LocallyCompactSpace (VP : Set P) := VP.2.locallyCompactSpace
  haveI : SigmaCompactSpace (VP : Set P) := inferInstance
  haveI : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  haveI := ChartedSpace.secondCountable_of_sigmaCompact H N
  haveI : LocallyCompactSpace ((Φ'.symm : P → N) '' (VP : Set P) : Set N) :=
    (image_opens_isOpen (I := I) Φ'.symm
      (fun y hy => (hVPimgK₂ y hy).2.2)).locallyCompactSpace
  haveI : SigmaCompactSpace ((Φ'.symm : P → N) '' (VP : Set P) : Set N) := inferInstance
  have hδ₁rtow : ∀ (hNVP : Nonempty VP) (a : ℕ) (y : P) (hy : y ∈ (VP : Set P)),
      tensor02CovDerivNormWith (I := I) a δ₁r G₂r G₂r y
        = tensor02CovDerivNormWith (I := I) a δN₁r h h ((Φ'.symm : P → N) y) := by
    intro hNVP a y hy
    exact tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (I := I) Φ'.symm (V := VP)
      (fun z hz => (hVPimgK₂ z hz).2.2) h δN₁r δ₁r G₂r hδ₁rpt hG₂rV a y hy
  have hgptr : ∀ y ∈ (VP : Set P), ∀ v : Fin 2 → TangentSpace I y,
      Tensor0SBundle.metricTensorField (I := I) h' y v
        = D₂.forward.pullback ((Φ'.symm : P → N) y)
            (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hfg : (Φ' : N → P) ∘ (Φ'.symm : P → N) =ᶠ[nhds y] id := by
      filter_upwards [Φ'.open_target.mem_nhds hyt] with z hz
      exact Φ'.right_inv' hz
    have hΦ'sd : MDifferentiableAt I I (Φ'.symm : P → N) y :=
      (Φ'.symm.contMDiffOn_toFun.contMDiffAt
        (Φ'.symm.open_source.mem_nhds hyt)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hΦ'd : MDifferentiableAt I I (Φ' : N → P) ((Φ'.symm : P → N) y) :=
      (Φ'.contMDiffOn_toFun.contMDiffAt
        (Φ'.open_source.mem_nhds (Φ'.map_target' hyt))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp : (mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)).comp
        (mfderiv I I (Φ'.symm : P → N) y) = ContinuousLinearMap.id ℝ (TangentSpace I y) := by
      rw [← mfderiv_comp y hΦ'd hΦ'sd, hfg.mfderiv_eq]
      exact mfderiv_id
    have happ : ∀ w : TangentSpace I y,
        mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)
          (mfderiv I I (Φ'.symm : P → N) y w) = w := by
      intro w
      have hw := DFunLike.congr_fun hcomp w
      change mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)
          (mfderiv I I (Φ'.symm : P → N) y w) =
        (ContinuousLinearMap.id ℝ (TangentSpace I y)) w
      exact hw
    rw [D₂.forward.pullback_apply ((Φ'.symm : P → N) y) hyK₂
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))]
    rw [Tensor0SBundle.metricTensorField_apply]
    have hr : (Φ' : N → P) ((Φ'.symm : P → N) y) = y := Φ'.right_inv' hyt
    rw [happ (v 0), happ (v 1), hr]
  have hgKrtow : ∀ (hNVP : Nonempty VP) (a : ℕ) (y : P) (hy : y ∈ (VP : Set P)),
      tensor02CovDerivNormWith (I := I) a
          (Tensor0SBundle.metricTensorField (I := I) h') G₂r G₂r y
        = tensor02CovDerivNormWith (I := I) a D₂.forward.pullback h h
            ((Φ'.symm : P → N) y) := by
    intro hNVP a y hy
    exact tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (I := I) Φ'.symm (V := VP)
      (fun z hz => (hVPimgK₂ z hz).2.2) h D₂.forward.pullback
      (Tensor0SBundle.metricTensorField (I := I) h') G₂r hgptr hG₂rV a y hy
  have hc0'_nonneg : 0 ≤ c0' := D₂.forward.c0_nonneg
  have hc0_nonneg : 0 ≤ c0 := D₁.forward.c0_nonneg
  have hequivF5r : ∀ y ∈ (VP : Set P), ∀ v : TangentSpace I y,
      (1 + q)⁻¹ * G₂r.inner y v v ≤ h'.inner y v v ∧
        h'.inner y v v ≤ (1 + q) * G₂r.inner y v v := by
    intro y hy v
    exact metric_equiv_of_div_one_sub_le hc0'_half hq0 hq_c0
      (metric_inner_self_nonneg (I := I) h' y v) (hEqG₂r y hy v)
  have hδ₀rF5 : ∀ y ∈ (VP : Set P), ∀ r : ℕ, 0 < r → r ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y (2 + r)
        (iterCov (I := I) h' 2 δ₀r r y)) ≤ q := by
    intro y hyVP r hr0 hrp
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) :=
      ⟨(Φ'.symm : P → N) y, hyK₂, Φ'.right_inv' hyt⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hsub := iterCov_sub (I := I) h' 2 D₂.reverse.pullback
      (Tensor0SBundle.metricTensorField (I := I) h') (r' + 1)
    rw [hδ₀rdef, hsub, iterCov_metric_zero, sub_zero]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I) D₂.reverse.pullback h' (r' + 1) basis hinv]
    calc tensor02CovDerivNormWith (I := I) (r' + 1) D₂.reverse.pullback h' h' y
        ≤ cov' := D₂.reverse.cov_small (r' + 1) (by omega) hrp y hyΦ'K₂
      _ ≤ q := hq_cov
  have hgKrF5 : ∀ (hNVP : Nonempty VP), ∀ y ∈ (VP : Set P), ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y (2 + j)
        (iterCov (I := I) G₂r 2 (Tensor0SBundle.metricTensorField (I := I) h') j y))
        ≤ q := by
    intro hNVP y hyVP j hj1 hjp
    obtain ⟨hyK₂, _, _⟩ := hVPimgK₂ y hyVP
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) G₂r y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) G₂r basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I)
      (Tensor0SBundle.metricTensorField (I := I) h') G₂r j basis hinv]
    rw [hgKrtow hNVP j y hyVP]
    calc tensor02CovDerivNormWith (I := I) j D₂.forward.pullback h h
          ((Φ'.symm : P → N) y)
        ≤ cov' := D₂.forward.cov_small j hj1 hjp ((Φ'.symm : P → N) y) hyK₂
      _ ≤ q := hq_cov
  have hδ₁rF5 : ∀ (hNVP : Nonempty VP), ∀ y ∈ (VP : Set P), ∀ k : ℕ, k ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y (2 + k)
        (iterCov (I := I) G₂r 2 δ₁r k y)) ≤ e1 := by
    intro hNVP y hyVP k hkp
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) G₂r y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) G₂r basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I) δ₁r G₂r k basis hinv]
    rw [hδ₁rtow hNVP k y hyVP]
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0
      have hc0 := D₁.reverse.c0_small ((Φ'.symm : P → N) y) hyU₁image
      calc tensor02CovDerivNormWith (I := I) 0 δN₁r h h ((Φ'.symm : P → N) y)
          = metricTensorErrorNorm (I := I) D₁.reverse.pullback h
              ((Φ'.symm : P → N) y) := by
            unfold tensor02CovDerivNormWith metricTensorErrorNorm
            congr 1
        _ ≤ c0 := hc0
        _ ≤ e1 := he1_c0
    · calc tensor02CovDerivNormWith (I := I) k δN₁r h h ((Φ'.symm : P → N) y)
          = tensor02CovDerivNormWith (I := I) k D₁.reverse.pullback h h
              ((Φ'.symm : P → N) y) := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hfield : tensor02CovDeriv (I := I) δN₁r h (k' + 1)
                = tensor02CovDeriv (I := I) D₁.reverse.pullback h (k' + 1) := by
              rw [hδN₁rdef, tensor02_cov_deriv_eq_cov_deriv_of_field, tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_sub,
                covDerivOfField_eq_iterCov (I := I) h
                  (Tensor0SBundle.metricTensorField (I := I) h) (k' + 1),
                iterCov_metric_zero]
              simp
            unfold tensor02CovDerivNormWith
            rw [hfield]
        _ ≤ cov := D₁.reverse.cov_small k hk1 hkp ((Φ'.symm : P → N) y) hyU₁image
        _ ≤ e1 := he1_cov
  have hCpr := hC (M' := P) (u := (VP : Set P)) VP.2 h' G₂r
    δ₀r δ₁r q e1 hq0 hq1 he1_0
    hequivF5r
    (fun y hy j hj1 hjp => hgKrF5 ⟨⟨y, hy⟩⟩ y hy j hj1 hjp)
    hδ₀rF5
    (fun y hy k hkp => hδ₁rF5 ⟨⟨y, hy⟩⟩ y hy k hkp)
  have hgermzr : ∀ (a : ℕ) (y : P), y ∈ (VP : Set P) →
      ∀ slots : Fin (a + 2) → TangentSpace I y,
      Tensor0SBundle.Tensor0SSpace.eval
        (covDerivOfField (I := I) h' (P₂r - D₂.reverse.pullback) a y) slots = 0 := by
    intro a y hyVP slots
    have : Nonempty VP := ⟨⟨y, hyVP⟩⟩
    have hA0 : ∀ (q : VP) (w : Fin 2 → TangentSpace I q),
        (0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := VP) (n := (∞ : WithTop ℕ∞)) 2) q w
          = (P₂r - D₂.reverse.pullback) (q : P) w := by
      intro q w
      obtain ⟨hqK₂, _, hqt⟩ := hVPimgK₂ (q : P) q.2
      have hqΦ'K₂ : (q : P) ∈ (Φ' : N → P) '' (K₂ : Set N) :=
        ⟨(Φ'.symm : P → N) q, hqK₂, Φ'.right_inv' hqt⟩
      have hv : P₂r (q : P) w = D₂.reverse.pullback (q : P) w := by
        rw [hP₂rapply _ (hVPKG q.2) w,
          D₂.reverse.pullback_apply _ hqΦ'K₂ w]
      with_unfolding_all
        change 0 = P₂r (q : P) w - D₂.reverse.pullback (q : P) w
        exact (sub_eq_zero.mpr hv).symm
    have hres := covDerivOfField_restrictOpen (I := I) h' VP
      (0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := VP) (n := (∞ : WithTop ℕ∞)) 2)
      (P₂r - D₂.reverse.pullback) hA0 a ⟨y, hyVP⟩ slots
    change Tensor0SBundle.Tensor0SSpace.eval
        (covDerivOfField (I := I) (h'.restrictOpen (I := I) VP)
          (0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
            (I := I) (M := VP) (n := (∞ : WithTop ℕ∞)) 2) a ⟨y, hyVP⟩) slots =
      Tensor0SBundle.Tensor0SSpace.eval
        (covDerivOfField (I := I) h' (P₂r - D₂.reverse.pullback) a y) slots at hres
    rw [← hres, covDerivOfField_zero_tensor]
    exact Tensor0SBundle.Tensor0SSpace.eval_zero slots
  have hcovPr : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ y ∈ (Ψ : M → P) '' K,
      tensor02CovDerivNormWith (I := I) a Pr h' h' y ≤ q + e1 * C := by
    intro a ha1 hap y hyK
    have hyVP : y ∈ (VP : Set P) := by
      obtain ⟨m, hm, rfl⟩ := hyK
      exact ⟨m, hKV hm, rfl⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hgermzrI : ∀ slots : Fin (2 + (a' + 1)) → TangentSpace I y,
        Tensor0SBundle.Tensor0SSpace.eval
          (iterCov (I := I) h' 2 (P₂r - D₂.reverse.pullback) (a' + 1) y) slots = 0 := by
      intro slots
      have hfe := covDerivOfField_eq_iterCov (I := I) h'
        (P₂r - D₂.reverse.pullback) (a' + 1)
      have hx1 := DFunLike.congr_fun hfe y
      have hx2 := DFunLike.congr_fun hx1
        (fun q => slots ((acEquiv (a' + 1)).symm q))
      change _ = (ContinuousMultilinearMap.domDomCongr
        (acEquiv (a' + 1)) _) _ at hx2
      rw [ContinuousMultilinearMap.domDomCongr_apply] at hx2
      have hslots : (fun q => slots ((acEquiv (a' + 1)).symm
          ((acEquiv (a' + 1)) q))) = slots := by
        funext q
        rw [Equiv.symm_apply_apply]
      rw [hslots] at hx2
      exact hx2.symm.trans (hgermzr (a' + 1) y hyVP _)
    have hdecI : iterCov (I := I) h' 2 Pr (a' + 1) y
        = iterCov (I := I) h' 2 (δ₀r + δ₁r) (a' + 1) y := by
      have hsplit : (δ₀r + δ₁r : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E)
          (H := H) (I := I) (M := P) (n := (∞ : WithTop ℕ∞)) 2)
          = (Pr - Tensor0SBundle.metricTensorField (I := I) h')
            - (P₂r - D₂.reverse.pullback) := by
        rw [hδ₀rdef, hδ₁rdef]
        exact add_sub_add_sub_eq_sub_sub _ _ _ _
      apply Tensor0SBundle.tensor0SSpace_ext (I := I) (2 + (a' + 1)) y
      intro slots
      change Tensor0SBundle.Tensor0SSpace.eval
          (iterCov (I := I) h' 2 Pr (a' + 1) y) slots =
        Tensor0SBundle.Tensor0SSpace.eval
          (iterCov (I := I) h' 2 (δ₀r + δ₁r) (a' + 1) y) slots
      rw [hsplit, iterCov_sub, iterCov_sub, iterCov_metric_zero, sub_zero]
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [Tensor0SBundle.Tensor0SSpace.eval_sub, hgermzrI slots, sub_zero]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    rw [tensor02CovDerivNormWith_eq_iterCov (I := I) Pr h' (a' + 1) basis hinv, hdecI]
    exact hCpr y hyVP (a' + 1) (by omega) hap
  have hc0Pr : ∀ y ∈ (Ψ : M → P) '' K,
      metricTensorErrorNorm (I := I) Pr h' y ≤ c0' + c0 * (1 + q) := by
    intro y hyK
    have hyVP : y ∈ (VP : Set P) := by
      obtain ⟨m, hm, rfl⟩ := hyK
      exact ⟨m, hKV hm, rfl⟩
    obtain ⟨hyK₂, _, hyt⟩ := hVPimgK₂ y hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) :=
      ⟨(Φ'.symm : P → N) y, hyK₂, Φ'.right_inv' hyt⟩
    have h3 : P₂r y = D₂.reverse.pullback y := by
      apply Tensor0SBundle.tensor0SSpace_ext (I := I) 2 y
      intro w
      change Tensor0SBundle.Tensor0SSpace.eval (P₂r y) w =
        Tensor0SBundle.Tensor0SSpace.eval (D₂.reverse.pullback y) w
      have hp := hP₂rapply _ (hVPKG hyVP) w
      change Tensor0SBundle.Tensor0SSpace.eval (P₂r y) w = _ at hp
      have hd := D₂.reverse.pullback_apply _ hyΦ'K₂ w
      change Tensor0SBundle.Tensor0SSpace.eval (D₂.reverse.pullback y) w = _ at hd
      exact hp.trans hd.symm
    have hval : Pr y - Tensor0SBundle.metricTensorField (I := I) h' y
        = δ₀r y + δ₁r y := by
      simp only [hδ₀rdef, hδ₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [← h3]
      exact sub_eq_sub_add_sub _ _ _
    unfold metricTensorErrorNorm
    rw [hval]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    have htri := sqrt_normSq0S_add_le (I := I) h' (δ₀r y) (δ₁r y) basis hinv
    have ht0 : Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₀r y)) ≤ c0' := by
      have hc := D₂.reverse.c0_small y hyΦ'K₂
      unfold metricTensorErrorNorm at hc
      have h1 : δ₀r y = D₂.reverse.pullback y
          - Tensor0SBundle.metricTensorField (I := I) h' y := by
        simp [hδ₀rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [h1]
      exact hc
    have ht1 : Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₁r y))
        ≤ (1 + q) * c0 := by
      have hMUE : MetricUniformEquivalentOn (I := I) (VP : Set P) G₂r h' (1 + q) :=
        ⟨by linarith, fun z hz v => hequivF5r z hz v⟩
      have hcompn := MetricUniformEquivalentOn.sqrt_normSq0S_le (I := I) hMUE hyVP (δ₁r y)
      have hG₂δ : Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y 2 (δ₁r y)) ≤ c0 := by
        change tensor02CovDerivNormWith (I := I) 0 δ₁r G₂r G₂r y ≤ c0
        rw [hδ₁rtow ⟨⟨y, hyVP⟩⟩ 0 y hyVP]
        have hc := D₁.reverse.c0_small ((Φ'.symm : P → N) y) (hVPimgK₂ y hyVP).2.1
        calc tensor02CovDerivNormWith (I := I) 0 δN₁r h h ((Φ'.symm : P → N) y)
            = metricTensorErrorNorm (I := I) D₁.reverse.pullback h
                ((Φ'.symm : P → N) y) := by
              unfold tensor02CovDerivNormWith metricTensorErrorNorm
              congr 1
          _ ≤ c0 := hc
      have hsq : Real.sqrt ((1 + q) ^ 2) = 1 + q := by
        rw [Real.sqrt_sq (by linarith)]
      calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₁r y))
          ≤ Real.sqrt ((1 + q) ^ 2)
            * Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y 2 (δ₁r y)) := hcompn
        _ = (1 + q) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y 2 (δ₁r y)) := by
            rw [hsq]
        _ ≤ (1 + q) * c0 := mul_le_mul_of_nonneg_left hG₂δ (by linarith)
    calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₀r y + δ₁r y))
        ≤ Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₀r y))
          + Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₁r y)) := htri
      _ ≤ c0' + (1 + q) * c0 := add_le_add ht0 ht1
      _ = c0' + c0 * (1 + q) := by ring
  have hc0''0 : 0 ≤ c0'' := by
    have hbase : 0 ≤ c0' + c0 * (1 + q) := by
      exact add_nonneg hc0'_nonneg (mul_nonneg hc0_nonneg (by linarith))
    exact le_trans hbase hc0_out
  have hcov''0 : 0 ≤ cov'' := by
    have hbase : 0 ≤ q + e1 * C := add_nonneg hq0 (mul_nonneg he1_0 hC0)
    exact le_trans hbase hcov_out
  exact
    { c0_nonneg := hc0''0
      cov_nonneg := hcov''0
      smoothOn := Ψ.symm.contMDiffOn_toFun.mono
        (fun y hy => hΨKG_target (hKimg hy))
      pullback := Pr
      pullback_apply := fun y hy v => hPrapply y (hKimg hy) v
      c0_small := fun y hy => le_trans (hc0Pr y hy) hc0_out
      cov_small := fun a h1 h2 y hy => le_trans (hcovPr a h1 h2 y hy) hcov_out }

end Composition

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/ReverseBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Identity.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology BigOperators ENNReal
open Bundle Manifold
open DifferentialGeometry.Tensor0SBundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

section ReflData

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem tensor02CovDeriv_metric_eq_zero {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [T2Space M']
    (g : SmoothRiemannianMetric I M') (a : ℕ) :
    tensor02CovDeriv (I := I) (Tensor0SBundle.metricTensorField (I := I) g) g (a + 1) = 0 := by
  rw [tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_eq_iterCov, iterCov_metric_zero,
    Tensor0SField.domDomCongr_zero]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem partial_diffeomorph_metric_approximation_bounds_refl
    {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [T2Space M']
    (K : Set M') (g : SmoothRiemannianMetric I M') (p : ℕ) :
    Nonempty (PartialDiffeomorphMetricApproximationBounds (I := I) K 0 0 p
      (PartialDiffeomorph.refl (I := I) M') g g) := by
  classical
  have hcoe : ∀ x : M', (PartialDiffeomorph.refl (I := I) M' : M' → M') x = x := fun _ => rfl
  have hmfd : ∀ x : M', mfderiv I I (PartialDiffeomorph.refl (I := I) M' : M' → M') x
      = ContinuousLinearMap.id ℝ (TangentSpace I x) := fun x => mfderiv_id
  have hsymmcoe : ∀ x : M', ((PartialDiffeomorph.refl (I := I) M').symm : M' → M') x = x :=
    fun _ => rfl
  have hsymmmfd : ∀ x : M', mfderiv I I ((PartialDiffeomorph.refl (I := I) M').symm : M' → M') x
      = ContinuousLinearMap.id ℝ (TangentSpace I x) := fun x => mfderiv_id
  have hnz : ∀ (s : ℕ) (y : M'),
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y s
        (0 : Tensor0SBundle.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M') s y)) =
          0 := by
    intro s y
    have hz : Tensor0SBundle.inner0S (I := I) g y s
        (0 : Tensor0SBundle.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M') s y) 0 =
          0 := by
      change (Tensor0SBundle.tensor0SMetricData (I := I) g y s).flat 0 0 = 0
      rw [(Tensor0SBundle.tensor0SMetricData (I := I) g y s).flat.map_zero]
      exact LinearMap.zero_apply _
    rw [Tensor0SBundle.normSq0S_eq_inner, hz, Real.sqrt_zero]
  have mkPre : ∀ (K' : Set M') (Φcoe : M' → M')
      (hΦ : ∀ x, Φcoe x = x) (hΦd : ∀ x, mfderiv I I Φcoe x
        = ContinuousLinearMap.id ℝ (TangentSpace I x))
      (hsm : ContMDiffOn I I (∞ : WithTop ℕ∞) Φcoe K'),
      MapMetricApproximationBoundsOn (I := I) K' 0 0 p Φcoe g g := by
    intro K' Φcoe hΦ hΦd hsm
    refine
      { c0_nonneg := le_rfl
        cov_nonneg := le_rfl
        smoothOn := hsm
        pullback := Tensor0SBundle.metricTensorField (I := I) g
        pullback_apply := ?_
        c0_small := ?_
        cov_small := ?_ }
    · intro x _ v
      rw [Tensor0SBundle.metricTensorField_apply, hΦ x, hΦd x]
      simp only [ContinuousLinearMap.id_apply]
    · intro x _
      change Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2
        (Tensor0SBundle.metricTensorField (I := I) g x
          - Tensor0SBundle.metricTensorField (I := I) g x)) ≤ 0
      have hs : (Tensor0SBundle.metricTensorField (I := I) g x
          - Tensor0SBundle.metricTensorField (I := I) g x)
          = (0 : Tensor0SBundle.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M') 2 x) :=
        sub_self _
      rw [hs, hnz]
    · intro a ha1 _ x _
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      change Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x (a' + 1 + 2)
        (tensor02CovDeriv (I := I) (Tensor0SBundle.metricTensorField (I := I) g) g (a' + 1) x))
        ≤ 0
      rw [tensor02CovDeriv_metric_eq_zero]
      change Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x (a' + 1 + 2)
        (0 : Tensor0SBundle.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M')
          (a' + 1 + 2) x)) ≤ 0
      rw [hnz]
  refine ⟨{
    source_sub := fun x _ => Set.mem_univ x
    forward := mkPre K (PartialDiffeomorph.refl (I := I) M' : M' → M') hcoe hmfd
      (contMDiffOn_id (I := I))
    reverse := mkPre ((PartialDiffeomorph.refl (I := I) M' : M' → M') '' K)
      ((PartialDiffeomorph.refl (I := I) M').symm : M' → M') hsymmcoe hsymmmfd
      (contMDiffOn_id (I := I)) }⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem partial_diffeomorph_metric_approximation_refl
    {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [T2Space M']
    (K : Set M') (g : SmoothRiemannianMetric I M') (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (p : ℕ) :
    Nonempty (PartialDiffeomorphMetricApproximation (I := I) K ε p
      (PartialDiffeomorph.refl (I := I) M') g g) := by
  obtain ⟨D⟩ := partial_diffeomorph_metric_approximation_bounds_refl (I := I) K g p
  exact ⟨D.toMetricApproximation hε hε1 hε.le hε.le⟩

end ReflData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Identity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/ZeroOrder.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
  [T2Space N] [IsManifold I ∞ N] [SigmaCompactSpace N]

def MapMetricApproximationBoundsOn.toMetricApproximationZero
    {K : Set M} {c0 cov eps : ℝ} {p : ℕ} {Phi : M → N}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (D : MapMetricApproximationBoundsOn (I := I) K c0 cov p Phi g h)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hc0 : c0 ≤ eps) :
    MapMetricApproximationOn (I := I) K eps 0 Phi g h where
  eps_pos := heps0
  eps_lt_one := heps1
  smoothOn := D.smoothOn
  pullback := D.pullback
  pullback_apply := D.pullback_apply
  c0_small := fun x hx => le_trans (D.c0_small x hx) hc0
  cov_deriv_small := fun a h1 h2 => by omega

def PartialDiffeomorphMetricApproximationBounds.toMetricApproximationZero
    {K : Set M} {c0 cov eps : ℝ} {p : ℕ}
    {Phi : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞)}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (D : PartialDiffeomorphMetricApproximationBounds (I := I) K c0 cov p Phi g h)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hc0 : c0 ≤ eps) :
    PartialDiffeomorphMetricApproximation (I := I) K eps 0 Phi g h where
  source_sub := D.source_sub
  forward := D.forward.toMetricApproximationZero heps0 heps1 hc0
  reverse := D.reverse.toMetricApproximationZero heps0 heps1 hc0

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/ZeroOrder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/DirectedSubsequence/Existence.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology BigOperators ENNReal
open Bundle Manifold Filter
open DifferentialGeometry.Tensor0SBundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

section Endpoint

private lemma sepNextC0_nonneg {c0 cov δ : ℝ} (hc0 : 0 ≤ c0) (hδ : 0 ≤ δ)
    (hfeed : 0 ≤ sepEnvelope c0 cov) : 0 ≤ sepNextC0 c0 cov δ := by
  unfold sepNextC0
  have h : 0 ≤ δ * (1 + sepEnvelope c0 cov) := mul_nonneg hδ (by linarith)
  linarith

private lemma sepNextCov_nonneg {c0 cov δ B : ℝ} (hfeed : 0 ≤ sepEnvelope c0 cov)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) : 0 ≤ sepNextCov c0 cov δ B := by
  unfold sepNextCov
  have h : 0 ≤ δ * B := mul_nonneg hδ hB
  linarith

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem exists_directed_approximations_on_buffered_balls
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (r R eta : ℕ → ℝ) (ro rm : ℕ → ℕ → ℝ)
    (hr : ∀ j, 0 < r j) (hR : ∀ j, 0 < R j)
    (hro : ∀ j l, r j < ro j l)
    (hrm₁ : ∀ j l, ro j (l + 1) < rm j l)
    (hrm₂ : ∀ j l, rm j l < ro j l)
    (hrmR : ∀ j l, rm j l ≤ R j)
    (heta : ∀ j, 0 < eta j ∧ eta j < 1)
    (hbudget : ∀ j l c0, c0 ≤ 1 / 2 → c0 ≤ 2 * sepTail j l → c0 ≤ eta j)
    (himage : ∀ j l, Real.sqrt (1 + eta j) * rm j l < R (j + l))
    (hstepImage : ∀ j l, Real.sqrt (1 + (1 / 2 : ℝ) ^ (j + 1)) * rm j l < ro (j + 1) l)
    (hB : ∀ j : ℕ,
    ∃ k₀ : Nat, ∀ k ℓ : Nat, k₀ ≤ k → k₀ ≤ ℓ →
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (X.obj k).M := (X.obj k).t2
      letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj k).M := (X.obj k).smooth
      letI : TopologicalSpace (X.obj ℓ).M := (X.obj ℓ).topology
      letI : ChartedSpace H (X.obj ℓ).M := (X.obj ℓ).charted
      letI : IsManifold I ∞ (X.obj ℓ).M := (X.obj ℓ).smooth
      letI : T2Space (X.obj ℓ).M := (X.obj ℓ).t2
      letI : SigmaCompactSpace (X.obj ℓ).M := (X.obj ℓ).sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj ℓ).M := (X.obj ℓ).smooth
      letI : MetricSpace (X.obj k).M := (P k).ms
      letI : MetricSpace (X.obj ℓ).M := (P ℓ).ms
      ∃ Phi : PartialDiffeomorph I I (X.obj k).M (X.obj ℓ).M (∞ : WithTop ℕ∞),
        Metric.closedBall (X.obj k).basepoint (R j) ⊆ Phi.source ∧
        Phi (X.obj k).basepoint = (X.obj ℓ).basepoint ∧
        Nonempty (PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (X.obj k).basepoint (R j))
          ((1 / 2 : ℝ) ^ (j + 1)) j Phi (X.obj k).metric (X.obj ℓ).metric)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
       letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
       letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
       letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
       letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
       letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
       ∃ Ψ : ∀ j, PartialDiffeomorph I I (X.obj (σ j)).M (X.obj (σ (j + 1))).M
          (∞ : WithTop ℕ∞),
        (∀ j, (Ψ j : (X.obj (σ j)).M → (X.obj (σ (j + 1))).M) ((X.obj (σ j)).basepoint)
            = (X.obj (σ (j + 1))).basepoint) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
          Nonempty (PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.closedBall ((X.obj (σ j)).basepoint) (r j)) (min ε (eta j)) ε p
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ j l)
            (X.obj (σ j)).metric (X.obj (σ (j + l))).metric)) := by
  classical
  set T : ℕ → ℕ := fun j => (hB j).choose with hT
  obtain ⟨σ, hσmono, hσge⟩ := exists_strictMono_ge T
  refine ⟨σ, hσmono, ?_⟩
  let : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  let : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  let : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  let : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  let : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  let : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
  let : ∀ j, IsManifold I 1 (X.obj (σ j)).M := fun j =>
    IsManifold.of_le (I := I) (M := (X.obj (σ j)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : ∀ j, IsManifold I 2 (X.obj (σ j)).M := fun j =>
    IsManifold.of_le (I := I) (M := (X.obj (σ j)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M; infer_instance
  let hRB : ∀ j, Bundle.RiemannianBundle (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  have hRiem : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j =>
    (P (σ j)).isRiemannianManifold (X.obj (σ j))
  have hProper : ∀ j, ProperSpace (X.obj (σ j)).M := fun j => (P (σ j)).proper
  have hstep : ∀ j : ℕ, T j ≤ σ j ∧ T j ≤ σ (j + 1) := fun j =>
    ⟨hσge j, le_trans (hσge j) (le_of_lt (hσmono (Nat.lt_succ_self j)))⟩
  have hΨex : ∀ j : ℕ,
      ∃ Φ : PartialDiffeomorph I I (X.obj (σ j)).M (X.obj (σ (j + 1))).M (∞ : WithTop ℕ∞),
        Metric.closedBall ((X.obj (σ j)).basepoint) (R j) ⊆ Φ.source ∧
        (Φ : (X.obj (σ j)).M → (X.obj (σ (j + 1))).M) ((X.obj (σ j)).basepoint)
          = (X.obj (σ (j + 1))).basepoint ∧
        Nonempty (PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall ((X.obj (σ j)).basepoint) (R j))
          ((1 / 2 : ℝ) ^ (j + 1)) j Φ (X.obj (σ j)).metric (X.obj (σ (j + 1))).metric) :=
    fun j => (hB j).choose_spec (σ j) (σ (j + 1)) (hstep j).1 (hstep j).2
  choose Ψ hΨsource hΨbase hΨdata using hΨex
  refine ⟨Ψ, hΨbase, ?_⟩
  intro ε hε hε1 p
  let C : ℝ := (exists_uniform_iterated_covariant_derivative_add_norm_bound.{u, uE, uH} (I := I) p).choose
  have hC0 : 0 ≤ C := (exists_uniform_iterated_covariant_derivative_add_norm_bound.{u, uE, uH} (I := I) p).choose_spec.1
  let B : ℝ := max C 2
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right C 2)
  obtain ⟨jε, hjε⟩ := sepTailBudget B ε hε
  obtain ⟨jβ, hjβ⟩ := sepTailBudget B (1 / 2) (by norm_num)
  refine ⟨max (max jε jβ) p, fun j hj => ?_⟩
  have hjεj : jε ≤ j := le_trans (Nat.le_trans (Nat.le_max_left jε jβ)
    (Nat.le_max_left (max jε jβ) p)) hj
  have hjβj : jβ ≤ j := le_trans (Nat.le_trans (Nat.le_max_right jε jβ)
    (Nat.le_max_left (max jε jβ) p)) hj
  have hpj : p ≤ j := le_trans (Nat.le_max_right (max jε jβ) p) hj
  suffices hacc : ∀ (l s : ℕ), j ≤ s → ∃ c0 cov : ℝ,
      0 ≤ c0 ∧ 0 ≤ cov ∧ c0 ≤ ε ∧ cov ≤ ε ∧ c0 ≤ 1 / 2 ∧ cov ≤ 1 / 2 ∧
      c0 ≤ 2 * sepTail s l ∧ cov ≤ sepBeta B * sepTail s l ∧
      Nonempty (PartialDiffeomorphMetricApproximationBounds (I := I)
        (Metric.ball ((X.obj (σ s)).basepoint) (ro s l)) c0 cov p
        (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l)
        (X.obj (σ s)).metric (X.obj (σ (s + l))).metric) ∧
      (∀ m (hm : s + l = m), Nonempty (PartialDiffeomorphMetricApproximationBounds (I := I)
        (Metric.ball ((X.obj (σ s)).basepoint) (ro s l)) c0 cov p
        (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l s m hm)
        (X.obj (σ s)).metric (X.obj (σ m)).metric)) by
    intro l
    obtain ⟨c0, cov, _hc0non, _hcovnon, hc0e, hcove, hc0half, _, hc0budget, _, ⟨⟨D⟩, _⟩⟩ :=
      hacc l j le_rfl
    exact ⟨D.mono (Metric.closedBall_subset_ball (hro j l))
      (le_min hc0e (hbudget j l c0 hc0half hc0budget)) hcove⟩
  intro l
  induction l with
  | zero =>
      intro s _hs
      refine ⟨0, 0, le_rfl, le_rfl, le_of_lt hε, le_of_lt hε, by norm_num, by norm_num,
        ?_, ?_, ?_⟩
      · simp [sepTail]
      · simp [sepTail]
      · exact ⟨
          partial_diffeomorph_metric_approximation_bounds_refl (I := I)
            (Metric.ball ((X.obj (σ s)).basepoint) (ro s 0))
            (X.obj (σ s)).metric p,
          fun m hm => by
            cases hm
            exact partial_diffeomorph_metric_approximation_bounds_refl (I := I)
              (Metric.ball ((X.obj (σ s)).basepoint) (ro s 0))
              (X.obj (σ s)).metric p⟩
  | succ l ih =>
      intro s hs
      obtain ⟨c0F, covF, hc0F0, hcovF0, _hc0Fe, _hcovFe, hc0F2, hcovF2,
        hc0Fbudget, hcovFbudget, ⟨⟨DforAcc⟩, DrevAtSAll⟩⟩ := ih s hs
      obtain ⟨DrevAtS⟩ := DrevAtSAll (s + l) rfl
      obtain ⟨c0R, covR, hc0R0, hcovR0, _hc0Re, _hcovRe, hc0R2, hcovR2,
        hc0Rbudget, hcovRbudget, ⟨⟨DforTail⟩, DrevTailAll⟩⟩ :=
        ih (s + 1) (le_trans hs (Nat.le_succ s))
      have htail_index : s + 1 + l = s + (l + 1) := by omega
      obtain ⟨DrevTail⟩ := DrevTailAll (s + (l + 1)) htail_index
      let δF : ℝ := (1 / 2 : ℝ) ^ (s + l + 1)
      let δR : ℝ := (1 / 2 : ℝ) ^ (s + 1)
      have hδF0 : 0 ≤ δF := by positivity
      have hδR0 : 0 ≤ δR := by positivity
      let c0NF : ℝ := sepNextC0 c0F covF δF
      let covNF : ℝ := sepNextCov c0F covF δF B
      let c0NR : ℝ := sepNextC0 c0R covR δR
      let covNR : ℝ := sepNextCov c0R covR δR B
      let c0Next : ℝ := max c0NF c0NR
      let covNext : ℝ := max covNF covNR
      have hβpos : 0 < sepBeta B := sepBeta_pos B
      have hβ4 : (4 : ℝ) ≤ sepBeta B := sepBeta_four B
      have hTF0 : 0 ≤ sepTail s l := sepTail_nonneg s l
      have hTR0 : 0 ≤ sepTail (s + 1) l := sepTail_nonneg (s + 1) l
      have hTFsmall : sepTail s l ≤ 1 / sepBeta B := by
        have hsmall : sepBeta B * sepTail s l ≤ 1 :=
          le_trans (hjβ s (le_trans hjβj hs) l) (by norm_num)
        rw [le_div_iff₀ hβpos]
        nlinarith
      have hTRsmall : sepTail (s + 1) l ≤ 1 / sepBeta B := by
        have hs1 : j ≤ s + 1 := le_trans hs (Nat.le_succ s)
        have hsmall : sepBeta B * sepTail (s + 1) l ≤ 1 :=
          le_trans (hjβ (s + 1) (le_trans hjβj hs1) l) (by norm_num)
        rw [le_div_iff₀ hβpos]
        nlinarith
      have hc0NFbudget : c0NF ≤ 2 * sepTail s (l + 1) := by
        dsimp [c0NF]
        calc
          sepNextC0 c0F covF δF ≤ 2 * (sepTail s l + δF) :=
            sepNextC0_le hTF0 hδF0 hc0F0 hc0Fbudget hcovFbudget hTFsmall
          _ = 2 * sepTail s (l + 1) := by
            dsimp [δF]
            rw [sepTail_succ]
      have hcovNFbudget : covNF ≤ sepBeta B * sepTail s (l + 1) := by
        dsimp [covNF]
        calc
          sepNextCov c0F covF δF B ≤ sepBeta B * (sepTail s l + δF) :=
            sepNextCov_le hTF0 hδF0 hc0F0 hc0Fbudget hcovFbudget hTFsmall
          _ = sepBeta B * sepTail s (l + 1) := by
            dsimp [δF]
            rw [sepTail_succ]
      have hc0NRbudget : c0NR ≤ 2 * sepTail s (l + 1) := by
        dsimp [c0NR]
        calc
          sepNextC0 c0R covR δR ≤ 2 * (sepTail (s + 1) l + δR) :=
            sepNextC0_le hTR0 hδR0 hc0R0 hc0Rbudget hcovRbudget hTRsmall
          _ = 2 * sepTail s (l + 1) := by
            dsimp [δR]
            rw [sepTail_succ_left]
            ring
      have hcovNRbudget : covNR ≤ sepBeta B * sepTail s (l + 1) := by
        dsimp [covNR]
        calc
          sepNextCov c0R covR δR B ≤ sepBeta B * (sepTail (s + 1) l + δR) :=
            sepNextCov_le hTR0 hδR0 hc0R0 hc0Rbudget hcovRbudget hTRsmall
          _ = sepBeta B * sepTail s (l + 1) := by
            dsimp [δR]
            rw [sepTail_succ_left]
            ring
      have hc0NextBudget : c0Next ≤ 2 * sepTail s (l + 1) := by
        dsimp [c0Next]
        exact max_le hc0NFbudget hc0NRbudget
      have hcovNextBudget : covNext ≤ sepBeta B * sepTail s (l + 1) := by
        dsimp [covNext]
        exact max_le hcovNFbudget hcovNRbudget
      have hfeedF0 : 0 ≤ sepEnvelope c0F covF :=
        sepEnvelope_nonneg hc0F0 (lt_of_le_of_lt hc0F2 (by norm_num))
      have hfeedR0 : 0 ≤ sepEnvelope c0R covR :=
        sepEnvelope_nonneg hc0R0 (lt_of_le_of_lt hc0R2 (by norm_num))
      have hc0NF0 : 0 ≤ c0NF := sepNextC0_nonneg hc0F0 hδF0 hfeedF0
      have hcovNF0 : 0 ≤ covNF := sepNextCov_nonneg hfeedF0 hδF0 hBpos.le
      have hc0NR0 : 0 ≤ c0NR := sepNextC0_nonneg hc0R0 hδR0 hfeedR0
      have hcovNR0 : 0 ≤ covNR := sepNextCov_nonneg hfeedR0 hδR0 hBpos.le
      have hc0Next0 : 0 ≤ c0Next := by
        dsimp [c0Next]
        exact le_max_of_le_left hc0NF0
      have hcovNext0 : 0 ≤ covNext := by
        dsimp [covNext]
        exact le_max_of_le_left hcovNF0
      have htailNext0 : 0 ≤ sepTail s (l + 1) := sepTail_nonneg s (l + 1)
      have htailNextε : sepBeta B * sepTail s (l + 1) ≤ ε :=
        hjε s (le_trans hjεj hs) (l + 1)
      have htailNextHalf : sepBeta B * sepTail s (l + 1) ≤ 1 / 2 :=
        hjβ s (le_trans hjβj hs) (l + 1)
      have htwoTail_le_betaTail :
          2 * sepTail s (l + 1) ≤ sepBeta B * sepTail s (l + 1) := by
        have h2β : (2 : ℝ) ≤ sepBeta B := le_trans (by norm_num) hβ4
        exact mul_le_mul_of_nonneg_right h2β htailNext0
      have hc0Nextε : c0Next ≤ ε := by
        exact le_trans hc0NextBudget (le_trans htwoTail_le_betaTail htailNextε)
      have hcovNextε : covNext ≤ ε := by
        exact le_trans hcovNextBudget htailNextε
      have hc0NextHalf : c0Next ≤ 1 / 2 := by
        exact le_trans hc0NextBudget (le_trans htwoTail_le_betaTail htailNextHalf)
      have hcovNextHalf : covNext ≤ 1 / 2 := by
        exact le_trans hcovNextBudget htailNextHalf
      let Rcur : ℝ := ro s l
      let Rnext : ℝ := ro s (l + 1)
      let Rmid : ℝ := rm s l
      have hRnext_pos : 0 < Rnext := by
        exact (hr s).trans (hro s (l + 1))
      have hRmid_pos : 0 < Rmid := by
        exact ((hr s).trans (hro s (l + 1))).trans (hrm₁ s l)
      have hRnext_lt_Rmid : Rnext < Rmid := by
        simpa [Rnext, Rmid] using hrm₁ s l
      have hRmid_lt_Rcur : Rmid < Rcur := by
        simpa [Rmid, Rcur] using hrm₂ s l
      let U₁ : TopologicalSpace.Opens (X.obj (σ s)).M :=
        ⟨Metric.ball ((X.obj (σ s)).basepoint) Rmid, by
          have hb :
              @IsOpen (X.obj (σ s)).M
                (P (σ s)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
                (Metric.ball ((X.obj (σ s)).basepoint) Rmid) := by
            let : MetricSpace (X.obj (σ s)).M := (P (σ s)).ms
            exact Metric.isOpen_ball
          rwa [ProperMetricOn.top_eq (X.obj (σ s)) (P (σ s))] at hb⟩
      let K₂ : TopologicalSpace.Opens (X.obj (σ (s + l))).M :=
        ⟨Metric.ball ((X.obj (σ (s + l))).basepoint) (R (s + l)),
          by
            have hb :
                @IsOpen (X.obj (σ (s + l))).M
                  (P (σ (s + l))).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
                  (Metric.ball ((X.obj (σ (s + l))).basepoint) (R (s + l))) := by
              let : MetricSpace (X.obj (σ (s + l))).M := (P (σ (s + l))).ms
              exact Metric.isOpen_ball
            rwa [ProperMetricOn.top_eq (X.obj (σ (s + l))) (P (σ (s + l)))] at hb⟩
      have hU₁_nonempty : Nonempty U₁ :=
        ⟨⟨(X.obj (σ s)).basepoint, Metric.mem_ball_self hRmid_pos⟩⟩
      have hK₂_nonempty : Nonempty K₂ :=
        ⟨⟨(X.obj (σ (s + l))).basepoint,
          Metric.mem_ball_self (hR (s + l))⟩⟩
      have hU₁_source : (U₁ : Set (X.obj (σ s)).M) ⊆
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l).source := by
        intro x hx
        exact DforAcc.source_sub (Metric.ball_subset_ball hRmid_lt_Rcur.le hx)
      have hK₂_source : (K₂ : Set (X.obj (σ (s + l))).M) ⊆ (Ψ (s + l)).source := by
        intro y hy
        exact hΨsource (s + l) (Metric.ball_subset_closedBall hy)
      have D₁mid : PartialDiffeomorphMetricApproximationBounds (I := I) (U₁ : Set (X.obj (σ s)).M) c0F covF p
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l)
          (X.obj (σ s)).metric (X.obj (σ (s + l))).metric :=
        DforAcc.mono (Metric.ball_subset_ball hRmid_lt_Rcur.le) le_rfl le_rfl
      obtain ⟨DstepF⟩ := hΨdata (s + l)
      have hp_stepF : p ≤ s + l :=
        le_trans hpj (le_trans hs (Nat.le_add_right s l))
      have D₂openF : PartialDiffeomorphMetricApproximationBounds (I := I) (K₂ : Set (X.obj (σ (s + l))).M)
          δF δF p (Ψ (s + l))
          (X.obj (σ (s + l))).metric (X.obj (σ (s + l + 1))).metric := by
        dsimp [δF]
        exact ((DstepF.monoOrder hp_stepF).mono Metric.ball_subset_closedBall le_rfl
          DstepF.forward.eps_lt_one).toSeparateBounds
      have hclosed_mid_sub :
          Metric.closedEBall ((X.obj (σ s)).basepoint) (ENNReal.ofReal Rmid) ⊆
            Metric.ball ((X.obj (σ s)).basepoint) Rcur := by
        rw [Metric.closedEBall_ofReal hRmid_pos.le]
        exact Metric.closedBall_subset_ball hRmid_lt_Rcur
      have hdata_mid : MapMetricApproximationOn (I := I)
          (Metric.closedEBall ((X.obj (σ s)).basepoint) (ENNReal.ofReal Rmid)) (eta s) 0
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
            (X.obj (σ s)).M → (X.obj (σ (s + l))).M)
          (X.obj (σ s)).metric (X.obj (σ (s + l))).metric :=
        (DforAcc.forward.mono hclosed_mid_sub le_rfl le_rfl).toMetricApproximationZero
          (heta s).1 (heta s).2 (hbudget s l c0F hc0F2 hc0Fbudget)
      have hsrc_mid :
          Metric.closedEBall ((X.obj (σ s)).basepoint) (ENNReal.ofReal Rmid) ⊆
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l).source :=
        fun x hx => DforAcc.source_sub (hclosed_mid_sub hx)
      have hcenter :
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
              (X.obj (σ s)).M → (X.obj (σ (s + l))).M)
              ((X.obj (σ s)).basepoint)
            = (X.obj (σ (s + l))).basepoint :=
        chainComp_base (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ
          (fun i => (X.obj (σ i)).basepoint) hΨbase s l
      have himg_mid :
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
              (X.obj (σ s)).M → (X.obj (σ (s + l))).M) ''
              Metric.ball ((X.obj (σ s)).basepoint) Rmid ⊆
            Metric.ball ((X.obj (σ (s + l))).basepoint) (R (s + l)) := by
        have htmp :
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
                (X.obj (σ s)).M → (X.obj (σ (s + l))).M) ''
                Metric.ball ((X.obj (σ s)).basepoint) Rmid ⊆
              Metric.ball
                ((chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
                    (X.obj (σ s)).M → (X.obj (σ (s + l))).M)
                  ((X.obj (σ s)).basepoint))
                (R (s + l)) :=
          MapMetricApproximationOn.image_metric_ball_subset (I := I)
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l)
            (by
              intro x v
              exact (Geometry.Riemannian.isMetricNorm_of_riemannianBundle
                (I := I) (X.obj (σ s)).metric) x v)
            (by
              intro x v
              exact (Geometry.Riemannian.isMetricNorm_of_riemannianBundle
                (I := I) (X.obj (σ (s + l))).metric) x v)
            hRmid_pos le_rfl (heta s).1.le
            (himage s l)
            hdata_mid hsrc_mid
        intro y hy
        simpa [hcenter] using htmp hy
      have hKcompactF : IsCompact
          (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) := by
        have hcompact :
            @IsCompact (X.obj (σ s)).M
              (P (σ s)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
              (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) := by
          let : MetricSpace (X.obj (σ s)).M := (P (σ s)).ms
          have : ProperSpace (X.obj (σ s)).M := (P (σ s)).proper
          simpa using (isCompact_closedBall ((X.obj (σ s)).basepoint) Rnext)
        rw [ProperMetricOn.top_eq (X.obj (σ s)) (P (σ s))] at hcompact
        exact hcompact
      have hKU₁F : Metric.closedBall ((X.obj (σ s)).basepoint) Rnext ⊆
          (U₁ : Set (X.obj (σ s)).M) :=
        Metric.closedBall_subset_ball hRnext_lt_Rmid
      have hqF1 : sepEnvelope c0F covF ≤ 1 :=
        sepEnvelope_le_one hc0F2 (le_trans hcovF2 (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have hC_le_B : C ≤ B := by
        dsimp [B]
        exact le_max_left C 2
      have hcovF_out : sepEnvelope c0F covF + δF * C ≤ covNext := by
        calc
          sepEnvelope c0F covF + δF * C = δF * C + sepEnvelope c0F covF := by ring
          _ ≤ δF * B + sepEnvelope c0F covF := by
            exact add_le_add_left (mul_le_mul_of_nonneg_left hC_le_B hδF0) _
          _ = sepEnvelope c0F covF + δF * B := by ring
          _ = covNF := by rfl
          _ ≤ covNext := by
            dsimp [covNext]
            exact le_max_left _ _
      have hFclosedSep : MapMetricApproximationBoundsOn (I := I)
          (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          (_root_.PartialDiffeomorph.trans (I := I)
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l) (Ψ (s + l)) :
              (X.obj (σ s)).M → (X.obj (σ (s + l + 1))).M)
          (X.obj (σ s)).metric (X.obj (σ (s + l + 1))).metric :=
        PartialDiffeomorphMetricApproximationBounds.transForward (I := I)
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l) (Ψ (s + l))
          hU₁_source hK₂_source himg_mid hKcompactF hKU₁F hc0F2
          hfeedF0 hqF1 (sepEnvelope_c0 c0F covF) (sepEnvelope_cov c0F covF)
          hδF0 le_rfl le_rfl C hC0
          (by
            dsimp [c0Next, c0NF, sepNextC0]
            exact le_max_left _ _)
          hcovF_out
          ((exists_uniform_iterated_covariant_derivative_add_norm_bound.{u, uE, uH} (I := I) p).choose_spec.2)
          (X.obj (σ s)).metric (X.obj (σ (s + l))).metric (X.obj (σ (s + l + 1))).metric
          D₁mid D₂openF
      obtain ⟨DstepR⟩ := hΨdata s
      have hp_stepR : p ≤ s := le_trans hpj hs
      have DstepR_p := DstepR.monoOrder hp_stepR
      have hRmid_le_step : Rmid ≤ R s := hrmR s l
      have hU₁_sub_step :
          (U₁ : Set (X.obj (σ s)).M) ⊆
            Metric.closedBall ((X.obj (σ s)).basepoint) (R s) := by
        intro x hx
        exact Metric.closedBall_subset_closedBall hRmid_le_step (Metric.ball_subset_closedBall hx)
      have DstepRopen : PartialDiffeomorphMetricApproximationBounds (I := I) (U₁ : Set (X.obj (σ s)).M)
          δR δR p (Ψ s)
          (X.obj (σ s)).metric (X.obj (σ (s + 1))).metric := by
        dsimp [δR]
        exact (DstepR_p.mono hU₁_sub_step le_rfl DstepR.forward.eps_lt_one).toSeparateBounds
      let Ktail : TopologicalSpace.Opens (X.obj (σ (s + 1))).M :=
        ⟨Metric.ball ((X.obj (σ (s + 1))).basepoint)
            (ro (s + 1) l),
          (P (σ (s + 1))).isOpen_ball (X.obj (σ (s + 1)))
            ((X.obj (σ (s + 1))).basepoint)
            (ro (s + 1) l)⟩
      have hKtail_nonempty : Nonempty Ktail := by
        dsimp [Ktail]
        exact (P (σ (s + 1))).ball_nonempty (X.obj (σ (s + 1)))
          ((X.obj (σ (s + 1))).basepoint) ((hr (s + 1)).trans (hro (s + 1) l))
      have DtailR_Ktail : PartialDiffeomorphMetricApproximationBounds (I := I) (Ktail : Set (X.obj (σ (s + 1))).M)
          c0R covR p
          (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
            htail_index)
          (X.obj (σ (s + 1))).metric (X.obj (σ (s + (l + 1)))).metric := by
        exact DrevTail
      have hKtail_source : (Ktail : Set (X.obj (σ (s + 1))).M) ⊆
          (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
            htail_index).source :=
        DtailR_Ktail.source_sub
      let KmidE : Set (X.obj (σ s)).M :=
        Metric.closedEBall ((X.obj (σ s)).basepoint) (ENNReal.ofReal Rmid)
      have hclosed_mid_step : KmidE ⊆
            Metric.closedBall ((X.obj (σ s)).basepoint) (R s) := by
        dsimp [KmidE]
        rw [Metric.closedEBall_ofReal hRmid_pos.le]
        exact Metric.closedBall_subset_closedBall hRmid_le_step
      have hsrc_step_mid : KmidE ⊆ (Ψ s).source :=
        fun x hx => hΨsource s (hclosed_mid_step hx)
      have hstep_image_radius :
          Real.sqrt (1 + δR) * Rmid < ro (s + 1) l := hstepImage s l
      have himg_step_mid :
          (Ψ s : (X.obj (σ s)).M → (X.obj (σ (s + 1))).M) '' (U₁ : Set (X.obj (σ s)).M) ⊆
            (Ktail : Set (X.obj (σ (s + 1))).M) := by
        have htmp :
            (Ψ s : (X.obj (σ s)).M → (X.obj (σ (s + 1))).M) ''
                Metric.ball ((X.obj (σ s)).basepoint) Rmid ⊆
              Metric.ball ((Ψ s : (X.obj (σ s)).M → (X.obj (σ (s + 1))).M)
                  ((X.obj (σ s)).basepoint))
                (ro (s + 1) l) :=
          MapMetricApproximationOn.image_metric_ball_subset_of_closedEBall_subset (I := I) (Ψ s)
            (by
              intro x v
              exact (Geometry.Riemannian.isMetricNorm_of_riemannianBundle
                (I := I) (X.obj (σ s)).metric) x v)
            (by
              intro x v
              exact (Geometry.Riemannian.isMetricNorm_of_riemannianBundle
                (I := I) (X.obj (σ (s + 1))).metric) x v)
            hRmid_pos le_rfl hδR0 hstep_image_radius hclosed_mid_step DstepR_p.forward
            hsrc_step_mid
        intro y hy
        simpa [Ktail, hΨbase s] using htmp hy
      have hqR1 : sepEnvelope c0R covR ≤ 1 :=
        sepEnvelope_le_one hc0R2 (le_trans hcovR2 (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have hcovR_out : sepEnvelope c0R covR + δR * C ≤ covNext := by
        calc
          sepEnvelope c0R covR + δR * C = δR * C + sepEnvelope c0R covR := by ring
          _ ≤ δR * B + sepEnvelope c0R covR := by
            exact add_le_add_left (mul_le_mul_of_nonneg_left hC_le_B hδR0) _
          _ = sepEnvelope c0R covR + δR * B := by ring
          _ = covNR := by rfl
          _ ≤ covNext := by
            dsimp [covNext]
            exact le_max_right _ _
      have hRclosedSep : MapMetricApproximationBoundsOn (I := I)
          ((_root_.PartialDiffeomorph.trans (I := I) (Ψ s)
              (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
                htail_index) :
                (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
            Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          ((_root_.PartialDiffeomorph.trans (I := I) (Ψ s)
              (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
                htail_index)).symm :
                (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
          (X.obj (σ (s + (l + 1)))).metric (X.obj (σ s)).metric :=
        PartialDiffeomorphMetricApproximationBounds.transReverse (I := I)
          (Ψ s) (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
            htail_index)
          DstepRopen.source_sub hKtail_source himg_step_mid hKcompactF hKU₁F hc0R2
          hfeedR0 hqR1 (sepEnvelope_c0 c0R covR) (sepEnvelope_cov c0R covR)
          hδR0 le_rfl le_rfl C hC0
          (by
            dsimp [c0Next, c0NR, sepNextC0]
            exact le_max_right _ _)
          hcovR_out
          ((exists_uniform_iterated_covariant_derivative_add_norm_bound.{u, uE, uH} (I := I) p).choose_spec.2)
          (X.obj (σ s)).metric (X.obj (σ (s + 1))).metric (X.obj (σ (s + (l + 1)))).metric
          DstepRopen DtailR_Ktail
      refine ⟨c0Next, covNext, hc0Next0, hcovNext0, hc0Nextε, hcovNextε,
        hc0NextHalf, hcovNextHalf, hc0NextBudget, hcovNextBudget, ?_⟩
      have hfoldF_eq :
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
            =
          (_root_.PartialDiffeomorph.trans (I := I)
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l) (Ψ (s + l)) :
              (X.obj (σ s)).M → (X.obj (σ (s + l + 1))).M) := by
        funext x
        rw [chainComp_apply_succ]
        rfl
      have hfoldR_eq :
          (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
            =
          (_root_.PartialDiffeomorph.trans (I := I) (Ψ s)
            (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l
              (s + 1) (s + (l + 1)) htail_index) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) := by
        funext x
        rw [chainCompOfAddEq_apply_succ]
        rfl
      have hsrcFchain : Metric.closedBall ((X.obj (σ s)).basepoint) Rnext ⊆
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1)).source := by
        intro x hx
        exact ⟨hU₁_source (hKU₁F hx), hK₂_source (himg_mid (Set.mem_image_of_mem _ (hKU₁F hx)))⟩
      have hsrcRchain : Metric.closedBall ((X.obj (σ s)).basepoint) Rnext ⊆
          (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl).source := by
        intro x hx
        exact ⟨DstepRopen.source_sub (hKU₁F hx),
          hKtail_source (himg_step_mid (Set.mem_image_of_mem _ (hKU₁F hx)))⟩
      have hfoldR_symm_eq :
          ((chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl).symm :
              (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
            =
          ((_root_.PartialDiffeomorph.trans (I := I) (Ψ s)
            (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l
              (s + 1) (s + (l + 1)) htail_index)).symm :
              (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M) := by
        rfl
      have hFclosed : MapMetricApproximationBoundsOn (I := I)
          (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
            (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
          (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        hFclosedSep.congrEq hfoldF_eq
      have hRclosed : MapMetricApproximationBoundsOn (I := I)
          ((chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
            Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          ((chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl).symm :
            (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
          (X.obj (σ (s + (l + 1)))).metric (X.obj (σ s)).metric := by
        simpa [hfoldR_eq] using
          hRclosedSep.congrEq hfoldR_symm_eq
      have hLR_eq :
          (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
            =
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) :=
        (chainComp_eq_right (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s).symm
      have hRightForward : MapMetricApproximationBoundsOn (I := I)
          (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl :
            (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
          (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        hFclosed.congrEq hLR_eq
      have hRightClosed :
          PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
            (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl)
            (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        PartialDiffeomorphMetricApproximationBounds.ofParts hsrcRchain hRightForward hRclosed
      have hU₁_sourceRchain : (U₁ : Set (X.obj (σ s)).M) ⊆
          (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl).source := by
        intro x hx
        exact ⟨DstepRopen.source_sub hx,
          hKtail_source (himg_step_mid (Set.mem_image_of_mem _ hx))⟩
      have hU₁_sourceFchain : (U₁ : Set (X.obj (σ s)).M) ⊆
          (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1)).source := by
        intro x hx
        exact ⟨hU₁_source hx, hK₂_source (himg_mid (Set.mem_image_of_mem _ hx))⟩
      have hNonempty_source_s : Nonempty (X.obj (σ s)).M := ⟨(X.obj (σ s)).basepoint⟩
      have hrev_germ_final :
          ∀ y ∈ (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
                (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
                Metric.closedBall ((X.obj (σ s)).basepoint) Rnext,
            ((chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
                (s + (l + 1)) rfl).symm :
                (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
              =ᶠ[nhds y]
            ((chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1)).symm :
                (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M) := by
        have hgermU :=
          PartialDiffeomorph.symm_eventuallyEq_on_image_of_eq (I := I)
            (Φ := chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1))
            (Ψ := chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl)
            hU₁_sourceFchain hU₁_sourceRchain hLR_eq
        intro y hy
        exact hgermU y (Set.image_mono hKU₁F hy)
      have hR_on_left_zone : MapMetricApproximationBoundsOn (I := I)
          ((chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
            Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          ((chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl).symm :
            (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
          (X.obj (σ (s + (l + 1)))).metric (X.obj (σ s)).metric := by
        simpa [hLR_eq] using hRclosed
      have hLeftReverse : MapMetricApproximationBoundsOn (I := I)
          ((chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
            Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          ((chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1)).symm :
            (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
          (X.obj (σ (s + (l + 1)))).metric (X.obj (σ s)).metric :=
        hR_on_left_zone.congr (fun y hy => (hrev_germ_final y hy).symm)
      have hLeftClosed :
          PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1))
            (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        PartialDiffeomorphMetricApproximationBounds.ofParts hsrcFchain hFclosed hLeftReverse
      have hLeftOpen :
          PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.ball ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1))
            (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        hLeftClosed.mono Metric.ball_subset_closedBall le_rfl le_rfl
      have hRightOpen :
          PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.ball ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
            (chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl)
            (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        hRightClosed.mono Metric.ball_subset_closedBall le_rfl le_rfl
      exact ⟨⟨by simpa [Rnext] using hLeftOpen⟩, fun m hm => by
        cases hm
        exact ⟨by simpa [Rnext] using hRightOpen⟩⟩


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_directed_approximate_isometry_subsequence (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (B : HasPairwiseApproximateIsometries (X := X) P) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
       letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
       letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
       letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
       letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
       letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
       ∃ Ψ : ∀ j, PartialDiffeomorph I I (X.obj (σ j)).M (X.obj (σ (j + 1))).M
          (∞ : WithTop ℕ∞),
        (∀ j, (Ψ j : (X.obj (σ j)).M → (X.obj (σ (j + 1))).M) ((X.obj (σ j)).basepoint)
            = (X.obj (σ (j + 1))).basepoint) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
          Nonempty (PartialDiffeomorphMetricApproximation (I := I)
            (Metric.closedBall ((X.obj (σ j)).basepoint) ((2 : ℝ) ^ j)) ε p
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ j l)
            (X.obj (σ j)).metric (X.obj (σ (j + l))).metric)) := by
  obtain ⟨σ, hσ, hout⟩ := exists_directed_approximations_on_buffered_balls P
    (fun j => (2 : ℝ) ^ j) (fun j => (2 : ℝ) ^ (j + 1)) (fun _ => 1 / 2)
    openRadius midRadius (fun _ => by positivity) (fun _ => by positivity)
    two_pow_lt_openRadius openRadius_succ_lt_midRadius midRadius_lt_openRadius
    midRadius_le_two_pow_succ (fun _ => by norm_num)
    (fun _ _ _ h _ => h)
    (fun j l => sqrt_one_add_mul_midRadius_lt_two_pow j l (by norm_num) (by norm_num))
    (fun j l => sqrt_one_add_mul_midRadius_lt_next_openRadius j l (by positivity)
      (half_pow_succ_le_half j)) (fun j =>
      HasPairwiseApproximateIsometries.exists_partial_approximate_isometry P B
        ((2 : ℝ) ^ (j + 1)) (by positivity) ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) j)
  refine ⟨σ, hσ, ?_⟩
  let : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  let : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  let : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  let : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  let : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  let : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
  obtain ⟨Ψ, hbase, happrox⟩ := hout
  refine ⟨Ψ, hbase, fun ε hε hε1 p => ?_⟩
  obtain ⟨j₀, hj₀⟩ := happrox ε hε hε1 p
  refine ⟨j₀, fun j hj l => ?_⟩
  obtain ⟨D⟩ := hj₀ j hj l
  exact ⟨D.toMetricApproximation hε hε1 (min_le_left _ _) le_rfl⟩

private def finiteRadius (rho : ℝ) (j : ℕ) : ℝ := rho * Real.exp (-4 * (1 / 2 : ℝ) ^ j)
private def finiteOpenRadius (rho : ℝ) (j l : ℕ) : ℝ :=
  rho * Real.exp ((-4 + (1 / 2 : ℝ) ^ (l + 1)) * (1 / 2 : ℝ) ^ j)
private def finiteMidRadius (rho : ℝ) (j l : ℕ) : ℝ :=
  rho * Real.exp ((-4 + ((1 / 2 : ℝ) ^ (l + 1) + (1 / 2 : ℝ) ^ (l + 2)) / 2) *
    (1 / 2 : ℝ) ^ j)
private def finiteRadiusError (j : ℕ) : ℝ := min (1 / 2) (2 * (1 / 2 : ℝ) ^ j)

private theorem finiteRadius_pos {rho : ℝ} (hrho : 0 < rho) (j : ℕ) : 0 < finiteRadius rho j := by
  unfold finiteRadius
  positivity

private theorem finiteRadius_lt {rho : ℝ} (hrho : 0 < rho) (j : ℕ) : finiteRadius rho j < rho := by
  unfold finiteRadius
  exact mul_lt_of_lt_one_right hrho (Real.exp_lt_one_iff.mpr (by nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ j by positivity]))

private theorem finiteRadius_lt_open {rho : ℝ} (hrho : 0 < rho) (j l : ℕ) :
    finiteRadius rho j < finiteOpenRadius rho j l := by
  apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr _) hrho
  have := mul_pos (show (0 : ℝ) < (1 / 2 : ℝ) ^ (l + 1) by positivity)
    (show (0 : ℝ) < (1 / 2 : ℝ) ^ j by positivity)
  nlinarith

private theorem finiteOpenRadius_lt_mid {rho : ℝ} (hrho : 0 < rho) (j l : ℕ) :
    finiteOpenRadius rho j (l + 1) < finiteMidRadius rho j l := by
  apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr _) hrho
  have hx : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hy : (0 : ℝ) < (1 / 2 : ℝ) ^ (l + 1) := by positivity
  simp only [pow_succ] at *
  nlinarith [mul_pos hx hy]

private theorem finiteMidRadius_lt_open {rho : ℝ} (hrho : 0 < rho) (j l : ℕ) :
    finiteMidRadius rho j l < finiteOpenRadius rho j l := by
  apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr _) hrho
  have hx : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hy : (0 : ℝ) < (1 / 2 : ℝ) ^ (l + 1) := by positivity
  simp only [pow_succ] at *
  nlinarith [mul_pos hx hy]

private theorem finiteMidRadius_le_next {rho : ℝ} (hrho : 0 < rho) (j l : ℕ) :
    finiteMidRadius rho j l ≤ finiteRadius rho (j + 1) := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hrho.le
  have hx : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hy := half_pow_succ_le_half l
  have hp := mul_le_mul_of_nonneg_left hy hx.le
  simp only [pow_succ] at *
  nlinarith

private theorem finiteRadiusError_pos (j : ℕ) : 0 < finiteRadiusError j := by
  unfold finiteRadiusError
  positivity

private theorem finiteRadiusError_lt_one (j : ℕ) : finiteRadiusError j < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

private theorem finiteRadiusError_budget (j l : ℕ) {c0 : ℝ}
    (hh : c0 ≤ 1 / 2) (ht : c0 ≤ 2 * sepTail j l) : c0 ≤ finiteRadiusError j :=
  le_min hh (ht.trans (mul_le_mul_of_nonneg_left (sepTail_le_half_pow j l) (by norm_num)))

private theorem sqrt_mul_exp_le {rho : ℝ} (hrho : 0 ≤ rho) (a b : ℝ) :
    Real.sqrt (1 + a) * (rho * Real.exp b) ≤ rho * Real.exp (a / 2 + b) := by
  have hs : Real.sqrt (1 + a) ≤ Real.exp (a / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp a])
  calc
    _ ≤ Real.exp (a / 2) * (rho * Real.exp b) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = rho * Real.exp (a / 2 + b) := by rw [Real.exp_add]; ring

private theorem finiteMidRadius_image {rho : ℝ} (hrho : 0 < rho) (j l : ℕ) :
    Real.sqrt (1 + finiteRadiusError j) * finiteMidRadius rho j l <
      finiteRadius rho (j + l + 1) := by
  refine (sqrt_mul_exp_le hrho.le _ _).trans_lt ?_
  apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr _) hrho
  have hx : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hz : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp := mul_le_mul_of_nonneg_left hz hx.le
  have he : finiteRadiusError j ≤ 2 * (1 / 2 : ℝ) ^ j := min_le_right _ _
  simp only [pow_add, pow_succ] at *
  nlinarith

private theorem finiteMidRadius_step_image {rho : ℝ} (hrho : 0 < rho) (j l : ℕ) :
    Real.sqrt (1 + (1 / 2 : ℝ) ^ (j + 1)) * finiteMidRadius rho j l <
      finiteOpenRadius rho (j + 1) l := by
  refine (sqrt_mul_exp_le hrho.le _ _).trans_lt ?_
  apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr _) hrho
  have hx : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hy : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (l + 1) := by positivity
  have hy' := half_pow_succ_le_half l
  have hp := mul_le_mul_of_nonneg_left hy' hx.le
  have hp0 := mul_nonneg hy hx.le
  simp only [pow_succ] at *
  nlinarith

private theorem finiteRadius_image {rho : ℝ} (hrho : 0 < rho) (j : ℕ) :
    Real.sqrt (1 + finiteRadiusError j) * finiteRadius rho j < finiteRadius rho (j + 1) := by
  refine (sqrt_mul_exp_le hrho.le _ _).trans_lt ?_
  apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr _) hrho
  have hx : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have he : finiteRadiusError j ≤ 2 * (1 / 2 : ℝ) ^ j := min_le_right _ _
  rw [pow_succ]
  linarith

private theorem finiteRadius_tendsto (rho : ℝ) : Tendsto (finiteRadius rho) atTop (nhds rho) := by
  have hp : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold finiteRadius
  simpa only [Function.comp_apply, mul_zero, Real.exp_zero, mul_one] using
    (((Real.continuous_exp.tendsto (-4 * 0)).comp (hp.const_mul (-4))).const_mul rho)

private theorem finiteRadiusError_tendsto : Tendsto finiteRadiusError atTop (nhds 0) := by
  have hp : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold finiteRadiusError
  simpa only [mul_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (nhds (1 / 2))).min
      (hp.const_mul 2)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_directed_approximate_isometry_subsequence_within_radius
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k)) {rho : ℝ} (hrho : 0 < rho)
    (hB : ∀ r : ℝ, 0 < r → r < rho → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ,
    ∃ k₀ : Nat, ∀ k ℓ : Nat, k₀ ≤ k → k₀ ≤ ℓ →
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (X.obj k).M := (X.obj k).t2
      letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj k).M := (X.obj k).smooth
      letI : TopologicalSpace (X.obj ℓ).M := (X.obj ℓ).topology
      letI : ChartedSpace H (X.obj ℓ).M := (X.obj ℓ).charted
      letI : IsManifold I ∞ (X.obj ℓ).M := (X.obj ℓ).smooth
      letI : T2Space (X.obj ℓ).M := (X.obj ℓ).t2
      letI : SigmaCompactSpace (X.obj ℓ).M := (X.obj ℓ).sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj ℓ).M := (X.obj ℓ).smooth
      letI : MetricSpace (X.obj k).M := (P k).ms
      letI : MetricSpace (X.obj ℓ).M := (P ℓ).ms
      ∃ Phi : PartialDiffeomorph I I (X.obj k).M (X.obj ℓ).M (∞ : WithTop ℕ∞),
        Phi (X.obj k).basepoint = (X.obj ℓ).basepoint ∧
        Nonempty (PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (X.obj k).basepoint r)
          ε p Phi (X.obj k).metric (X.obj ℓ).metric)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ r eta : ℕ → ℝ,
      (∀ j, 0 < r j ∧ r j < rho ∧ 0 < eta j ∧ eta j < 1 ∧
        Real.sqrt (1 + eta j) * r j < r (j + 1)) ∧
      Tendsto r atTop (nhds rho) ∧ Tendsto eta atTop (nhds 0) ∧
      (letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
       letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
       letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
       letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
       letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
       letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
       ∃ Ψ : ∀ j, PartialDiffeomorph I I (X.obj (σ j)).M (X.obj (σ (j + 1))).M
          (∞ : WithTop ℕ∞),
        (∀ j, (Ψ j : (X.obj (σ j)).M → (X.obj (σ (j + 1))).M) ((X.obj (σ j)).basepoint)
            = (X.obj (σ (j + 1))).basepoint) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
          Nonempty (PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.closedBall ((X.obj (σ j)).basepoint) (r j)) (min ε (eta j)) ε p
            (chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ j l)
            (X.obj (σ j)).metric (X.obj (σ (j + l))).metric)) := by
  obtain ⟨σ, hσ, hout⟩ := exists_directed_approximations_on_buffered_balls P
    (finiteRadius rho) (fun j => finiteRadius rho (j + 1)) finiteRadiusError
    (finiteOpenRadius rho) (finiteMidRadius rho)
    (finiteRadius_pos hrho) (fun j => finiteRadius_pos hrho (j + 1))
    (finiteRadius_lt_open hrho) (finiteOpenRadius_lt_mid hrho) (finiteMidRadius_lt_open hrho)
    (finiteMidRadius_le_next hrho)
    (fun j => ⟨finiteRadiusError_pos j, finiteRadiusError_lt_one j⟩)
    (fun j l _ hh ht => finiteRadiusError_budget j l hh ht)
    (finiteMidRadius_image hrho) (finiteMidRadius_step_image hrho) (by
      intro j
      obtain ⟨N, hN⟩ := hB (finiteRadius rho (j + 1)) (finiteRadius_pos hrho _)
        (finiteRadius_lt hrho _) ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) j
      refine ⟨N, fun k l hk hl => ?_⟩
      let : TopologicalSpace (X.obj k).M := (X.obj k).topology
      let : ChartedSpace H (X.obj k).M := (X.obj k).charted
      let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      let : T2Space (X.obj k).M := (X.obj k).t2
      let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
      let : MetricSpace (X.obj k).M := (P k).ms
      let : TopologicalSpace (X.obj l).M := (X.obj l).topology
      let : ChartedSpace H (X.obj l).M := (X.obj l).charted
      let : IsManifold I ∞ (X.obj l).M := (X.obj l).smooth
      let : T2Space (X.obj l).M := (X.obj l).t2
      let : SigmaCompactSpace (X.obj l).M := (X.obj l).sigmaCompact
      let : MetricSpace (X.obj l).M := (P l).ms
      obtain ⟨Ψ, hbase, ⟨D⟩⟩ := hN k l hk hl
      exact ⟨Ψ, D.source_sub, hbase, ⟨D⟩⟩)
  exact ⟨σ, hσ, finiteRadius rho, finiteRadiusError,
    fun j => ⟨finiteRadius_pos hrho j, finiteRadius_lt hrho j, finiteRadiusError_pos j,
      finiteRadiusError_lt_one j, finiteRadius_image hrho j⟩,
    finiteRadius_tendsto rho, finiteRadiusError_tendsto, hout⟩

end Endpoint

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/DirectedSubsequence/Existence.lean ======
