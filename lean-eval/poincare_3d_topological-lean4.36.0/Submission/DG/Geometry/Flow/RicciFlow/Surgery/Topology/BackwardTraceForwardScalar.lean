-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HamiltonIveyCurvatureBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/IncomingForwardScalar.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BackwardTraceForwardScalar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.HamiltonIveyRegion
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import Submission.DG.Geometry.Curvature.TraceNormalizedOperator
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarTime
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBackwardScalar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HamiltonIveyCurvatureBound.lean ======
section


set_option autoImplicit false

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

theorem sqrt_normSq0S_le_of_fixedHamiltonIveyRegion
    (g : SmoothRiemannianMetric ThreeModel M) (x : M)
    {a₀ a B : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hfixed : InFixedHamiltonIveyRegion g a x) (hscalar : metricScalarAt g x ≤ B) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (max B 0 / 2 + max B (Real.exp 4 / a₀)) := by
  obtain ⟨e, he⟩ := exists_orthonormalBasisAt g x (by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace])
  let T := metricAlgebraicCurvatureTensorAt g x
  have hneg : -(2 * leastCurvatureOperatorEigenvalueAt g x T) ≤
      max B (Real.exp 4 / a₀) :=
    neg_le_max_of_mem_fixedHamiltonIveyRegion ha₀ ha
      ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion g a x).mp hfixed) hscalar
  rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin g x e he T] at hneg
  have htrace : metricScalarAt g x = 2 * ∑ i : Fin 3, orderedSectionalCurvaturesAt x e T i := by
    have h := trace_traceNormalizedCurvatureOperatorMatrixAt g x e he
    rw [DifferentialGeometry.Geometry.Curvature.traceNormalizedCurvatureOperatorMatrixAt,
      Matrix.trace_smul,
      curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt] at h
    exact h.symm
  rw [Fin.sum_univ_three] at htrace
  have hanti := orderedSectionalCurvaturesAt_antitone x e T
  have hzero : 0 ≤ max B (Real.exp 4 / a₀) :=
    (div_pos (Real.exp_pos 4) ha₀).le.trans (le_max_right _ _)
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hlower (i : Fin 3) :
      -max B (Real.exp 4 / a₀) / 2 ≤ orderedSectionalCurvaturesAt x e T i := by
    have hi := hanti (show i ≤ 2 by omega)
    linarith
  have hnorm : ∀ i : Fin 3, |orderedSectionalCurvaturesAt x e T i| ≤
      max B 0 / 2 + max B (Real.exp 4 / a₀) := by
    intro i
    have hi := hanti (Fin.zero_le i)
    have h1 := hlower 1
    have h2 := hlower 2
    have hi0 := hlower i
    have hSB := hscalar.trans (le_max_left B 0)
    rw [abs_le]
    constructor <;> linarith
  exact sqrt_normSq0S_le_of_abs_orderedSectionalCurvaturesAt_le g x e he T hnorm

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HamiltonIveyCurvatureBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/IncomingForwardScalar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem scalar_le_two_mul_initial_of_time_sub_le
    {q A : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A)
    (x : P.Carrier)
    (hbound : ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hinit : G.flow.scalar a x ≤ A) {t : ℝ} (ht : t ∈ Ico a s)
    (htime : 2 * C * A * (t - a) ≤ 1) : G.flow.scalar t x ≤ 2 * A := by
  have hlip := G.lipschitzOnWith_inv_max_scalar_at hA x
    (fun r hr hAr => hbound r hr (hqA.trans_lt hAr))
  have hh := hlip.dist_le_mul t ht a ⟨le_rfl,G.lt⟩
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1), max_eq_left hinit] at hh
  have hhalf : C * (t - a) ≤ (2 * A)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have htwo : A⁻¹ = 2 * (2 * A)⁻¹ := by field_simp
  have hlow : (2 * A)⁻¹ ≤ (max A (G.flow.scalar t x))⁻¹ := by
    have hab := (abs_le.mp hh).1
    rw [htwo] at hab
    linarith
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ (by positivity) (hA.trans_le (le_max_left _ _))).mp hlow)

theorem TerminalLimitMetric.scalar_le_two_mul_initial_of_time_sub_le
    (L : G.TerminalLimitMetric) {q A : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A)
    (x : G.terminalRegularOpen)
    (hbound : ∀ t ∈ Ioo a s, q < G.flow.scalar t x.val →
      |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤ C * G.flow.scalar t x.val ^ 2)
    (hinit : G.flow.scalar a x.val ≤ A)
    (htime : 2 * C * A * (s - a) ≤ 1) : metricScalarAt L.metric x ≤ 2 * A := by
  apply le_of_tendsto (L.tendsto_metricScalarAt x)
  filter_upwards [Ioo_mem_nhdsLT G.lt] with t ht
  apply G.scalar_le_two_mul_initial_of_time_sub_le hA hqA x.val hbound hinit ⟨ht.1.le,ht.2⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) (by positivity)).trans htime


theorem curvature_bound_of_initial_scalar_bound
    {q A a₀ : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A) (ha₀ : 0 < a₀)
    (K : Set P.Carrier)
    (hbound : ∀ x ∈ K, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hinit : ∀ x ∈ K, G.flow.scalar a x ≤ A)
    (hpinch : ∀ t ∈ Ico a s, ∀ x ∈ K,
      InFixedHamiltonIveyRegion (G.flow.base.metric t) a₀ x)
    {b : ℝ} (hbs : b < s)
    (htime : 2 * C * A * (b - a) ≤ 1) :
    ∀ t ∈ Icc a b, ∀ x ∈ K,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (G.flow.base.metric t) x 4
        (metricRm04 (G.flow.base.metric t) x)) ≤
        2 * Real.sqrt 3 * (A + max (2 * A) (Real.exp 4 / a₀)) := by
  intro t ht x hx
  have htc : t ∈ Ico a s := ⟨ht.1, ht.2.trans_lt hbs⟩
  have hscalar : G.flow.scalar t x ≤ 2 * A :=
    G.scalar_le_two_mul_initial_of_time_sub_le hA hqA x (hbound x hx) (hinit x hx) htc
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity)).trans htime)
  have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion (G.flow.base.metric t) x ha₀ le_rfl
    (hpinch t htc x hx) hscalar
  have hA2 : max (2 * A) 0 = 2 * A := max_eq_left (by positivity)
  have heq : (2 * A) / 2 = A := by ring
  rw [hA2, heq] at hr
  exact hr

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

theorem exists_uniform_curvature_bound_of_normalized_initial_scalar_bound
    (B P : ℝ) (hB : 0 < B) (hP : 0 < P) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : OrientedThreeStage.{u}} {a s : ℝ} (G : X.IncomingSlab a s)
        (Ω : Set X.Carrier) (Q q τ : ℝ) (C : ℝ≥0) (h : ℝ → ℝ),
        0 < Q → q ≤ B * Q →
        (∀ x ∈ Ω, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
          |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
        (∀ x ∈ Ω, G.flow.scalar a x ≤ B * Q) →
        (∀ t ∈ Ico a s, ∀ x ∈ Ω,
          InFixedHamiltonIveyRegion (G.flow.base.metric t) (h t) x) →
        (∀ t ∈ Ico a s, P ≤ h t * Q) →
        2 * C * B * τ ≤ 1 →
        ∀ b : ℝ, b < s → b - a ≤ τ / Q →
          ∀ t ∈ Icc a b, ∀ x ∈ Ω,
            Real.sqrt (normSq0S (G.flow.base.metric t) x 4
              (metricRm04 (G.flow.base.metric t) x)) ≤ K * Q := by
  let K := 2 * Real.sqrt 3 * (B + max (2 * B) (Real.exp 4 / P))
  have hK : 0 < K := by
    have hm : 0 < max (2 * B) (Real.exp 4 / P) :=
      (div_pos (Real.exp_pos _) hP).trans_le (le_max_right _ _)
    dsimp [K]
    positivity
  refine ⟨K, hK, ?_⟩
  intro X a s G Ω Q q τ C h hQ hq hbound hinit hpinch hparameter hbudget b hbs htime t ht x hx
  have htc : t ∈ Ico a s := ⟨ht.1, ht.2.trans_lt hbs⟩
  have htime' : 2 * C * (B * Q) * (t - a) ≤ 1 := by
    have hta : t - a ≤ τ / Q := (sub_le_sub_right ht.2 a).trans htime
    have hmul := mul_le_mul_of_nonneg_left hta
      (show 0 ≤ 2 * (C : ℝ) * (B * Q) by positivity)
    have he : 2 * (C : ℝ) * (B * Q) * (τ / Q) = 2 * C * B * τ := by
      field_simp
    exact (hmul.trans_eq he).trans hbudget
  have hscalar := G.scalar_le_two_mul_initial_of_time_sub_le (mul_pos hB hQ) hq x
    (hbound x hx) (hinit x hx) htc htime'
  have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion (G.flow.base.metric t) x
    (div_pos hP hQ) ((div_le_iff₀ hQ).mpr (hparameter t htc))
    (hpinch t htc x hx) hscalar
  have hm : max (2 * (B * Q)) 0 = 2 * (B * Q) := max_eq_left (by positivity)
  have he : Real.exp 4 / (P / Q) = (Real.exp 4 / P) * Q := by field_simp
  rw [hm, he, show 2 * (B * Q) = (2 * B) * Q by ring,
    ← max_mul_of_nonneg _ _ hQ.le] at hr
  change Real.sqrt (normSq0S (G.flow.base.metric t) x 4
    (metricRm04At (G.flow.base.metric t) x)) ≤ K * Q
  exact hr.trans_eq (by dsimp only [K]; ring)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem exists_curvature_bound_of_initial_scalar_bound
    {q A : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A)
    (K : Set P.Carrier)
    (hbound : ∀ x ∈ K, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hinit : ∀ x ∈ K, G.flow.scalar a x ≤ A)
    (htime : 2 * C * A * (s - a) ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ t ∈ Ico a s, G.riemannNorm t x ≤ B := by
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [ThreeSpace])
  obtain ⟨C3, hC3, hbridge⟩ := exists_rmNormLeOfCurvatureOperatorBounds.{u} ThreeModel
  refine ⟨2 * C3 * (A + Phi (4 * A) + Phi 0), ?_, ?_⟩
  · have := hPhi.pos (4 * A)
    have := hPhi.pos 0
    positivity
  · intro x hx t ht
    have hscalar := G.scalar_le_two_mul_initial_of_time_sub_le hA hqA x
      (hbound x hx) (hinit x hx) ht
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) (by positivity)).trans htime)
    exact sqrt_rmNormSq_le_of_scalar_le hC3 (hbridge P.Carrier G.flow)
      hPhi hpinch (by simp [ThreeSpace]) ht x hA (by linarith)

theorem subset_terminalRegularRegion_of_initial_scalar_bound
    {q A : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A)
    {U : Set P.Carrier} (hU : IsOpen U)
    (hbound : ∀ x ∈ U, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hinit : ∀ x ∈ U, G.flow.scalar a x ≤ A)
    (htime : 2 * C * A * (s - a) ≤ 1) :
    U ⊆ G.terminalRegularRegion := by
  obtain ⟨B, hB, hcurv⟩ :=
    G.exists_curvature_bound_of_initial_scalar_bound hA hqA U hbound hinit htime
  intro x hx
  exact ⟨U, hU, hx, a, ⟨le_rfl, G.lt⟩, B, hB, hcurv⟩

theorem mem_terminalRegularRegion_of_initial_scalar_bound
    {q A : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A)
    {U : Set P.Carrier} (hU : IsOpen U)
    (hbound : ∀ y ∈ U, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    {x : P.Carrier} (hx : x ∈ U) (hinit : G.flow.scalar a x ≤ A)
    (htime : 4 * C * A * (s - a) ≤ 1) :
    x ∈ G.terminalRegularRegion := by
  let V : Set P.Carrier := U ∩ {y | G.flow.scalar a y < 2 * A}
  have hV : IsOpen V :=
    hU.inter (isOpen_lt (scalarSmoothOfSolution G.flow a).continuous continuous_const)
  apply G.subset_terminalRegularRegion_of_initial_scalar_bound
    (A := 2 * A) (by positivity) (by linarith : q ≤ 2 * A) hV
    (fun y hy => hbound y hy.1) (fun y hy => hy.2.le)
    (by nlinarith) ⟨hx, by change G.flow.scalar a x < 2 * A; linarith⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem curvature_bound_of_initial_scalar_bound_of_initial_fixedHamiltonIveyRegion
    {q A a₀ : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A) (ha₀ : 0 < a₀)
    (K : Set P.Carrier)
    (hbound : ∀ x ∈ K, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hinit : ∀ x ∈ K, G.flow.scalar a x ≤ A)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (G.flow.base.metric a) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ G.flow.scalar a x)
    (htime : 2 * C * A * (s - a) ≤ 1) :
    ∀ t ∈ Ico a s, ∀ x ∈ K, G.riemannNorm t x ≤
      2 * Real.sqrt 3 * (A + max (2 * A) (Real.exp 4 / a₀)) := by
  have hpinch := G.fixedHamiltonIveyRegion_and_scalar_lower ha₀ hfixed hlower
  intro t ht x hx
  have hscalar := G.scalar_le_two_mul_initial_of_time_sub_le hA hqA x
    (hbound x hx) (hinit x hx) ht
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) (by positivity)).trans htime)
  have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion (G.flow.base.metric t) x ha₀
    (by linarith [ht.1] : a₀ ≤ a₀ + t - a) (hpinch t ht x).1 hscalar
  have hA2 : max (2 * A) 0 = 2 * A := max_eq_left (by positivity)
  have heq : (2 * A) / 2 = A := by ring
  rw [hA2, heq] at hr
  exact hr

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem exists_curvature_bound_of_scalar_bound_at_time
    {q A τ : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A)
    (K : Set P.Carrier)
    (hbound : ∀ x ∈ K, ∀ t ∈ Ioo τ s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hτ : τ ∈ Ico a s) (hscalar : ∀ x ∈ K, G.flow.scalar τ x ≤ A)
    (htime : 2 * C * A * (s - τ) ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ t ∈ Ico τ s, G.riemannNorm t x ≤ B := by
  let J : P.IncomingSlab τ s :=
    { lt := hτ.2
      flow := G.flow.timeRestrict _
      equation := isSolutionOn_timeRestrict G.equation
        (fun _ ht => ⟨hτ.1.trans ht.1, ht.2⟩)
        (fun _ ht => ⟨hτ.1.trans_lt ht.1, ht.2⟩)
      smoothUpTo := by
        intro x t ht
        obtain ⟨U, hU, hx, hsub, V, hV, htV, F, hF, heq⟩ :=
          G.smoothUpTo x t ⟨hτ.1.trans ht.1, ht.2⟩
        exact ⟨U, hU, hx, hsub, V, hV, htV, F, hF,
          fun v hv y hy i j => heq v ⟨hv.1, hτ.1.trans hv.2.1, hv.2.2⟩ y hy i j⟩ }
  exact J.exists_curvature_bound_of_initial_scalar_bound hA hqA K hbound hscalar htime

theorem subset_terminalRegularRegion_of_scalar_bound_at_time
    {q A τ : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A)
    {U : Set P.Carrier} (hU : IsOpen U)
    (hbound : ∀ x ∈ U, ∀ t ∈ Ioo τ s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hτ : τ ∈ Ico a s) (hscalar : ∀ x ∈ U, G.flow.scalar τ x ≤ A)
    (htime : 2 * C * A * (s - τ) ≤ 1) :
    U ⊆ G.terminalRegularRegion := by
  obtain ⟨B, hB, hcurv⟩ :=
    G.exists_curvature_bound_of_scalar_bound_at_time hA hqA U hbound hτ hscalar htime
  intro x hx
  exact ⟨U, hU, hx, τ, hτ, B, hB, hcurv⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal Topology
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
universe u

theorem TerminalLimitMetric.riemannNorm_extendedMetric_le_of_scalar_bound_at_time
    {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    (L : G.TerminalLimitMetric) (x : G.terminalRegularOpen)
    {q Q a₀ τ : ℝ} {C : ℝ≥0} (hQ : 0 < Q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (hτ : τ ∈ Ico a s)
    (hbound : ∀ t ∈ Ioo τ s, q < G.flow.scalar t x.val →
      |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤
        C * G.flow.scalar t x.val ^ 2)
    (hscalar : G.flow.scalar τ x.val ≤ Q)
    (hpinch : ∀ t ∈ Ico τ s,
      InFixedHamiltonIveyRegion (G.flow.base.metric t) a₀ x.val)
    (htime : 2 * C * (s - τ) * Q ≤ 1) :
    ∀ t ∈ Icc τ s,
      Real.sqrt (normSq0S (L.extendedMetric t) x 4
        (metricRm04At (L.extendedMetric t) x)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  let J : P.IncomingSlab τ s :=
    { lt := hτ.2
      flow := G.flow.timeRestrict _
      equation := isSolutionOn_timeRestrict G.equation
        (fun _ ht => ⟨hτ.1.trans ht.1, ht.2⟩)
        (fun _ ht => ⟨hτ.1.trans_lt ht.1, ht.2⟩)
      smoothUpTo := by
        intro y t ht
        obtain ⟨U, hU, hy, hsub, V, hV, htV, F, hF, heq⟩ :=
          G.smoothUpTo y t ⟨hτ.1.trans ht.1, ht.2⟩
        exact ⟨U, hU, hy, hsub, V, hV, htV, F, hF,
          fun v hv z hz i j => heq v ⟨hv.1, hτ.1.trans hv.2.1, hv.2.2⟩ z hz i j⟩ }
  have hpast (t : ℝ) (ht : t ∈ Ico τ s) :
      G.riemannNorm t x.val ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
    have htime' : 2 * C * Q * (t - τ) ≤ 1 := by
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le τ)
          (by positivity : 0 ≤ 2 * (C : ℝ))) hQ.le
      nlinarith [hb]
    have hs : G.flow.scalar t x.val ≤ 2 * Q :=
      J.scalar_le_two_mul_initial_of_time_sub_le hQ hqQ x.val hbound hscalar ht htime'
    have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion (G.flow.base.metric t) x.val
      ha₀ le_rfl (hpinch t ht) hs
    rw [max_eq_left (by positivity : 0 ≤ 2 * Q), show 2 * Q / 2 = Q by ring] at hr
    exact hr
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hts | rfl
  · rw [L.extendedMetric_before hts, rmNormSq_restrictOpen]
    exact hpast t ⟨ht.1, hts⟩
  · rw [L.extendedMetric_terminal]
    apply le_of_tendsto (L.tendsto_riemannNorm x)
    filter_upwards [Ioo_mem_nhdsLT hτ.2] with t ht
    exact hpast t ⟨ht.1.le, ht.2⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/IncomingForwardScalar.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BackwardTraceForwardScalar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace
universe u
variable {H : ObservedHistory.{u}}

theorem scalar_le_two_mul_initial_of_time_sub_le
    (last first : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (endpoint : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle endpoint)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ i : Fin H.eventCount, ∀ hf : first ≤ i.castSucc, ∀ hl : i.succ ≤ last,
      ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ),
      q < (H.event i).incoming.flow.scalar t
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event i).incoming.flow.scalar v
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event i).incoming.flow.scalar t
          (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (htime : 2 * C * (H.time last - H.time first) * Q ≤ 1) :
    metricScalarAt (H.initialMetric last) endpoint ≤ 2 * Q := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hrec := inv_max_scalar_sub_endpoint_le last first hle endpoint A hq hbound
  have hinv : Q⁻¹ ≤ (max q (metricScalarAt (H.initialMetric first)
      (A.point first le_rfl hle)))⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le hqQ hscalar)
  have hhalf : C * (H.time last - H.time first) ≤ (2 * Q)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q)).mpr
    nlinarith
  have htwo : Q⁻¹ = 2 * (2 * Q)⁻¹ := by field_simp
  have hlow : (2 * Q)⁻¹ ≤ (max q (metricScalarAt (H.initialMetric last) endpoint))⁻¹ := by
    have hab := (abs_le.mp hrec).2
    rw [htwo] at hinv
    linarith
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ (by positivity) (hq.trans_le (le_max_left _ _))).mp hlow)

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}

theorem scalar_incoming_terminal_le_two_mul_initial_of_time_sub_le
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : G.terminalRegularOpen) (A : BackwardPointTrace H first last hle x.val)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x.val →
      |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤
        C * G.flow.scalar t x.val ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (htime : 2 * C * (s - H.time first) * Q ≤ 1) :
    metricScalarAt L.metric x ≤ 2 * Q := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hrec := A.inv_max_scalar_initial_sub_incoming_terminal_le G L hinit x hq hderiv hfinal
  have hinv : Q⁻¹ ≤ (max q (metricScalarAt (H.initialMetric first)
      (A.point first le_rfl hle)))⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le hqQ hscalar)
  have hhalf : C * (s - H.time first) ≤ (2 * Q)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q)).mpr
    nlinarith
  have htwo : Q⁻¹ = 2 * (2 * Q)⁻¹ := by field_simp
  have hlow : (2 * Q)⁻¹ ≤ (max q (metricScalarAt L.metric x))⁻¹ := by
    have hab := (abs_le.mp hrec).2
    rw [htwo] at hinv
    linarith
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ (by positivity) (hq.trans_le (le_max_left _ _))).mp hlow)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace

end

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u
variable {H : ObservedHistory.{u}}
variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}

theorem scalar_incoming_le_two_mul_initial_of_time_sub_le
    (G : (H.stage last).IncomingSlab (H.time last) s)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle x)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    {t : ℝ} (ht : t ∈ Ico (H.time last) s)
    (htime : 2 * C * (t - H.time first) * Q ≤ 1) :
    G.flow.scalar t x ≤ 2 * Q := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hpast := A.inv_max_scalar_sub_endpoint_le last first hle x hq hderiv
  have htail := (G.lipschitzOnWith_inv_max_scalar_at hq x hfinal).dist_le_mul
    (H.time last) ⟨le_rfl, G.lt⟩ t ht
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (H.time last) t,
    abs_of_nonneg (sub_nonneg.mpr ht.1)] at htail
  change |(max q (metricScalarAt (G.flow.base.metric (H.time last)) x))⁻¹ -
    (max q (G.flow.scalar t x))⁻¹| ≤ _ at htail
  rw [hinit] at htail
  have htri := abs_sub_le
    ((max q (metricScalarAt (H.initialMetric first) (A.point first le_rfl hle)))⁻¹)
    ((max q (metricScalarAt (H.initialMetric last) x))⁻¹)
    ((max q (G.flow.scalar t x))⁻¹)
  have hrec : |(max q (metricScalarAt (H.initialMetric first)
      (A.point first le_rfl hle)))⁻¹ - (max q (G.flow.scalar t x))⁻¹| ≤
      C * (t - H.time first) := by linarith
  have hinv : Q⁻¹ ≤ (max q (metricScalarAt (H.initialMetric first)
      (A.point first le_rfl hle)))⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le hqQ hscalar)
  have hhalf : C * (t - H.time first) ≤ (2 * Q)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q)).mpr
    nlinarith
  have htwo : Q⁻¹ = 2 * (2 * Q)⁻¹ := by field_simp
  have hlow : (2 * Q)⁻¹ ≤ (max q (G.flow.scalar t x))⁻¹ := by
    have hab := (abs_le.mp hrec).2
    rw [htwo] at hinv
    linarith
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ (by positivity) (hq.trans_le (le_max_left _ _))).mp hlow)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace

end

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u
variable {H : ObservedHistory.{u}}
variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}

theorem mem_incoming_terminalRegularRegion_of_initial_scalar_bound
    (G : (H.stage last).IncomingSlab (H.time last) s)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle x)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    {U : Set (H.stage last).Carrier} (hU : IsOpen U) (hx : x ∈ U)
    (hfinal : ∀ y ∈ U, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (htime : 8 * C * (s - H.time first) * Q ≤ 1) :
    x ∈ G.terminalRegularRegion := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hpast : H.time first ≤ H.time last := H.time_strictMono.monotone hle
  have hlength : 0 ≤ s - H.time first := by linarith [G.lt]
  have hstep : 2 * C * (H.time last - H.time first) * Q ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [G.lt] :
        H.time last - H.time first ≤ s - H.time first) (by positivity : 0 ≤ 2 * (C : ℝ))) hQ.le
    nlinarith [mul_nonneg C.coe_nonneg (mul_nonneg hlength hQ.le)]
  have hstart := A.scalar_le_two_mul_initial_of_time_sub_le last first hle x hq hqQ
    hderiv hscalar hstep
  have hstartG : G.flow.scalar (H.time last) x ≤ 2 * Q := by
    change metricScalarAt (G.flow.base.metric (H.time last)) x ≤ 2 * Q
    rw [hinit]
    exact hstart
  apply G.mem_terminalRegularRegion_of_initial_scalar_bound
    (A := 2 * Q) (by positivity) (by linarith : q ≤ 2 * Q) hU hfinal hx hstartG
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hpast s) (by positivity : 0 ≤ 8 * (C : ℝ))) hQ.le
  nlinarith

section

open Filter

variable {endpoint : (H.stage last).Carrier}

theorem scalar_le_two_mul_initial_at_time
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    {t : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (htime : 2 * C * (t - H.time first) * Q ≤ 1) :
    (H.event j).incoming.flow.scalar t
      (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ≤ 2 * Q := by
  let B := A.restrictLast hf (j.castSucc_lt_succ.le.trans hl)
  exact B.scalar_incoming_le_two_mul_initial_of_time_sub_le
    (H.event j).incoming (H.event_initial j) _ hq hqQ
    (fun k hk hkj => hbound k hk (hkj.trans (j.castSucc_lt_succ.le.trans hl)))
    (hbound j hf hl) hscalar ht htime

theorem extended_riemannNorm_le_of_earlier_scalar_bound_at_time
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q a₀ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (j k : Fin H.eventCount) (hj : first ≤ j.castSucc) (hjk : j ≤ k)
    (hk : k.castSucc ≤ last)
    (hbound : ∀ l : Fin H.eventCount, ∀ hf : j.castSucc ≤ l.castSucc,
      ∀ hl : l.castSucc ≤ k.castSucc, ∀ t ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (hj.trans hf) (hl.trans hk))) (Iic t) t| ≤
        C * (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) ^ 2)
    {τ : ℝ} (hτ : τ ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (hscalar : (H.event j).incoming.flow.scalar τ
      (A.point j.castSucc hj (Fin.castSucc_le_castSucc_iff.mpr hjk |>.trans hk)) ≤ Q)
    (y : (H.event k).incoming.terminalRegularOpen)
    (hy : y.val = A.point k.castSucc (hj.trans (Fin.castSucc_le_castSucc_iff.mpr hjk)) hk)
    (hpinch : ∀ t ∈ Ico (H.time k.castSucc) (H.time k.succ), τ ≤ t →
      InFixedHamiltonIveyRegion ((H.event k).incoming.flow.base.metric t) a₀ y.val)
    (htime : 2 * C * (H.time k.succ - τ) * Q ≤ 1) :
    ∀ t ∈ Icc (H.time k.castSucc) (H.time k.succ), τ ≤ t →
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S
        ((H.event k).terminal.extendedMetric t) y 4
        (metricRm04At ((H.event k).terminal.extendedMetric t) y)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hpast (t : ℝ) (ht : t ∈ Ico (H.time k.castSucc) (H.time k.succ)) (hτt : τ ≤ t) :
      (H.event k).incoming.riemannNorm t y.val ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
    have hs := A.scalar_le_two_mul_of_earlier_scalar_le_at_time hq j k hj hjk hk
      hbound hτ ht hτt hqQ hscalar
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) (by positivity)) hQ.le).trans htime)
    rw [← hy] at hs
    have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion
      ((H.event k).incoming.flow.base.metric t) y.val ha₀ le_rfl (hpinch t ht hτt) hs
    rw [max_eq_left (by positivity : 0 ≤ 2 * Q), show 2 * Q / 2 = Q by ring] at hr
    exact hr
  intro t ht hτt
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [(H.event k).terminal.extendedMetric_before hlt,
      DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.rmNormSq_restrictOpen]
    exact hpast t ⟨ht.1, hlt⟩ hτt
  · rw [OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
    apply le_of_tendsto ((H.event k).terminal.tendsto_riemannNorm y)
    have hτk : τ < H.time k.succ := hτ.2.trans_le
      (H.time_strictMono.monotone (Fin.succ_le_succ_iff.mpr hjk))
    filter_upwards [Ioo_mem_nhdsLT (H.event k).incoming.lt, Ioo_mem_nhdsLT hτk] with t ht htτ
    exact hpast t ⟨ht.1.le, ht.2⟩ htτ.1.le

theorem extended_riemannNorm_le_of_initial_scalar_bound
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q a₀ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (y : (H.event j).incoming.terminalRegularOpen)
    (hy : y.val = A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))
    (hpinch : ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ),
      InFixedHamiltonIveyRegion ((H.event j).incoming.flow.base.metric t) a₀ y.val)
    (htime : 2 * C * (H.time j.succ - H.time first) * Q ≤ 1) :
    ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S
        ((H.event j).terminal.extendedMetric t) y 4
        (metricRm04At ((H.event j).terminal.extendedMetric t) y)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  let j₀ : Fin H.eventCount := ⟨first.val, lt_of_le_of_lt (show first.val ≤ j.val from hf) j.isLt⟩
  have he : j₀.castSucc = first := Fin.ext rfl
  have hj₀ : j₀ ≤ j := by change first.val ≤ j.val; exact hf
  have hbound₀ : ∀ l : Fin H.eventCount, ∀ hf' : j₀.castSucc ≤ l.castSucc,
      ∀ hl' : l.castSucc ≤ j.castSucc, ∀ t ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar t
        (A.point l.castSucc (he.symm.le.trans hf') (hl'.trans (j.castSucc_lt_succ.le.trans hl))) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (he.symm.le.trans hf') (hl'.trans (j.castSucc_lt_succ.le.trans hl)))) (Iic t) t| ≤
        C * (H.event l).incoming.flow.scalar t
          (A.point l.castSucc (he.symm.le.trans hf') (hl'.trans (j.castSucc_lt_succ.le.trans hl))) ^ 2 := by
    intro l hf' hl'
    exact hbound l (he.symm.le.trans hf') ((Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mp hl')).trans hl)
  have hτ : H.time first ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ) := by
    rw [← he]
    exact ⟨le_rfl, H.time_strictMono j₀.castSucc_lt_succ⟩
  have hscalar₀ : (H.event j₀).incoming.flow.scalar (H.time first)
      (A.point j₀.castSucc he.symm.le (Fin.castSucc_le_castSucc_iff.mpr hj₀ |>.trans
        (j.castSucc_lt_succ.le.trans hl))) ≤ Q := by
    change metricScalarAt ((H.event j₀).incoming.flow.base.metric (H.time first)) _ ≤ Q
    rw [← congrArg H.time he, H.event_initial]
    exact hscalar
  intro t ht
  exact A.extended_riemannNorm_le_of_earlier_scalar_bound_at_time hq hqQ ha₀
    j₀ j he.symm.le hj₀ (j.castSucc_lt_succ.le.trans hl) hbound₀ hτ hscalar₀ y hy
    (fun s hs _ => hpinch s hs) htime t ht ((H.time_strictMono.monotone hf).trans ht.1)


end

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace


set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u
variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)}
  {hle : first ≤ last} {s : ℝ}

private theorem half_le_of_inv_max_sub_inv_le
    {q R Q d : ℝ} (hq : 0 < q) (hQ : 2 * q < Q)
    (hrec : |(max q R)⁻¹ - Q⁻¹| ≤ d) (hbudget : d * Q ≤ 1) : Q / 2 ≤ R := by
  have hQpos : 0 < Q := by linarith
  have hd : d ≤ Q⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hQpos).mpr hbudget
  have hinv : (max q R)⁻¹ ≤ (Q / 2)⁻¹ := by
    have h := (abs_le.mp hrec).2
    have heq : (Q / 2)⁻¹ = 2 * Q⁻¹ := by field_simp
    rw [heq]
    linarith
  have hmax : Q / 2 ≤ max q R :=
    (inv_le_inv₀ (hq.trans_le (le_max_left _ _)) (by positivity)).mp hinv
  rcases le_total q R with hqR | hRq
  · rwa [max_eq_right hqR] at hmax
  · rw [max_eq_left hRq] at hmax
    linarith

variable (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
  (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
  (x : G.terminalRegularOpen) (A : BackwardPointTrace H first last hle x.val)
  {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
  (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
    ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
    q < (H.event j).incoming.flow.scalar t
      (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
    |derivWithin (fun v => (H.event j).incoming.flow.scalar v
      (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
      C * (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
  (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x.val →
    |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤ C * G.flow.scalar t x.val ^ 2)

include hinit hq hderiv hfinal in
theorem half_terminal_scalar_le_initial_of_time_sub_le
    (hthreshold : 2 * q < metricScalarAt L.metric x)
    (htime : C * (s - H.time first) * metricScalarAt L.metric x ≤ 1) :
    metricScalarAt L.metric x / 2 ≤
      metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) := by
  have hrec := A.inv_max_scalar_initial_sub_incoming_terminal_le G L hinit x hq hderiv hfinal
  rw [max_eq_right (by linarith : q ≤ metricScalarAt L.metric x)] at hrec
  exact half_le_of_inv_max_sub_inv_le hq hthreshold hrec htime

include hinit hq hderiv hfinal in
theorem terminal_scalar_div_le_birth_scale_of_time_sub_le
    {C₀ qcap : ℝ} (hC₀ : 0 < C₀)
    (hbirth : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ C₀ * qcap)
    (hthreshold : 2 * q < metricScalarAt L.metric x)
    (htime : C * (s - H.time first) * metricScalarAt L.metric x ≤ 1) :
    metricScalarAt L.metric x / (2 * C₀) ≤ qcap ∧ q < C₀ * qcap := by
  have hhalf := A.half_terminal_scalar_le_initial_of_time_sub_le G L hinit x hq
    hderiv hfinal hthreshold htime
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * C₀)).mpr
    nlinarith
  · linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace
universe u
variable {H : ObservedHistory.{u}}

theorem scalar_incoming_le_two_mul_of_scalar_bound_at_time
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}
    (G : (H.stage last).IncomingSlab (H.time last) s)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle x)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.succ ≤ last)
    {q Q τ : ℝ} {C : ℝ≥0} (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C*G.flow.scalar t x ^ 2)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hscalar : (H.event j₀).incoming.flow.scalar τ
      (A.point j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀)) ≤ Q)
    {t : ℝ} (ht : t ∈ Ico (H.time last) s) (htime : 2*C*(t-τ)*Q ≤ 1) :
    G.flow.scalar t x ≤ 2*Q := by
  let B := A.restrictFirst hfirst (j₀.castSucc_lt_succ.le.trans hj₀)
  have hpast := B.inv_max_scalar_sub_endpoint_le_at_time hQ
    (fun j hf hl t ht hR => hbound j hf hl t ht (hqQ.trans_lt hR)) j₀ le_rfl hj₀ hτ
  have htail := (G.lipschitzOnWith_inv_max_scalar_at hQ x (fun t ht hR => hfinal t ht (hqQ.trans_lt hR))).dist_le_mul
    (H.time last) ⟨le_rfl,G.lt⟩ t ht
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (H.time last) t,
    abs_of_nonneg (sub_nonneg.mpr ht.1)] at htail
  change |(max Q (metricScalarAt (G.flow.base.metric (H.time last)) x))⁻¹-
    (max Q (G.flow.scalar t x))⁻¹| ≤ _ at htail
  rw [hinit] at htail
  have htri := abs_sub_le
    ((max Q ((H.event j₀).incoming.flow.scalar τ
      (A.point j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀))))⁻¹)
    ((max Q (metricScalarAt (H.initialMetric last) x))⁻¹)
    ((max Q (G.flow.scalar t x))⁻¹)
  have hrec : |(max Q ((H.event j₀).incoming.flow.scalar τ
      (A.point j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀))))⁻¹-
      (max Q (G.flow.scalar t x))⁻¹| ≤ C*(t-τ) := by
    dsimp only [B, BackwardPointTrace.restrictFirst] at hpast
    linarith
  have hinv : Q⁻¹ ≤ (max Q ((H.event j₀).incoming.flow.scalar τ
      (A.point j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀))))⁻¹ :=
    inv_anti₀ (hQ.trans_le (le_max_left _ _)) (max_le le_rfl hscalar)
  have hhalf : C*(t-τ) ≤ (2*Q)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*Q)).mpr
    nlinarith
  have htwo : Q⁻¹ = 2*(2*Q)⁻¹ := by field_simp
  have hlow : (2*Q)⁻¹ ≤ (max Q (G.flow.scalar t x))⁻¹ := by
    have hab := (abs_le.mp hrec).2
    rw [htwo] at hinv
    linarith
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ (by positivity) (hQ.trans_le (le_max_left _ _))).mp hlow)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BackwardTraceForwardScalar.lean ======
