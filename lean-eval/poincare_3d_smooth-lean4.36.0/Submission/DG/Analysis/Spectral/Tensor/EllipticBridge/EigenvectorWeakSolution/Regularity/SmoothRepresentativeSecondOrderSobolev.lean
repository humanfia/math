-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Tensor/Defs.lean, DifferentialGeometry/Analysis/Sobolev/Tensor/Basic.lean, DifferentialGeometry/Analysis/Sobolev/Tensor/Chart/Locality.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SmoothRepresentativeSecondOrderSobolev.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Tensor.Chart.Components
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.Basic
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.ArbitraryOrderChartSobolev

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tensor/Defs.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def MemWtwokTwo
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) : Prop :=
  ∀ (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)),
    MemWkp (d := Module.finrank ℝ E) (2 * k) 2
      (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem MemWtwokTwo_def
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    MemWtwokTwo (I := I) (M := M) g k T ↔
      ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        MemWkp (d := Module.finrank ℝ E) (2 * k) 2
          (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α) := Iff.rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem MemWtwokTwo_iff
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    MemWtwokTwo (I := I) (M := M) g k T ↔
      ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        MemWkp (d := Module.finrank ℝ E) (2 * k) 2
          (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α) := Iff.rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem MemWtwokTwo_zero
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) :
    MemWtwokTwo (I := I) (M := M) g 0 T := by
  intro α Idx Jdx
  have hmul : (2 * 0 : ℕ) = 0 := by norm_num
  rw [hmul, MemWkp_zero]
  have hcont : Continuous
      (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx) :=
    tensorChartComp_continuous (I := I) (M := M) g r s T α Idx Jdx
  have hcs : HasCompactSupport
      (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx) :=
    tensorChartComp_hasCompactSupport (I := I) (M := M) g r s T α Idx Jdx
  exact (hcont.memLp_of_hasCompactSupport (μ := volume.restrict
    (chartTargetEuclid (I := I) (M := M) α)) hcs)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem MemWtwokTwo_zero_section
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (k : ℕ) :
    MemWtwokTwo (I := I) (M := M) g k (0 : SmoothCcTensor g r s) := by
  intro α Idx Jdx
  rw [tensorChartComp_zero (I := I) (M := M) g r s α Idx Jdx]
  exact MemWkp_zero_fun (d := Module.finrank ℝ E) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem MemWtwokTwo_add
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T₁ T₂ : SmoothCcTensor g r s}
    (h₁ : MemWtwokTwo (I := I) (M := M) g k T₁)
    (h₂ : MemWtwokTwo (I := I) (M := M) g k T₂) :
    MemWtwokTwo (I := I) (M := M) g k (T₁ + T₂) := by
  intro α Idx Jdx
  rw [tensorChartComp_add (I := I) (M := M) g r s T₁ T₂ α Idx Jdx]
  have hfun :
      (tensorChartComp (I := I) (M := M) g r s T₁ α Idx Jdx +
        tensorChartComp (I := I) (M := M) g r s T₂ α Idx Jdx) =
      (fun y => tensorChartComp (I := I) (M := M) g r s T₁ α Idx Jdx y +
        tensorChartComp (I := I) (M := M) g r s T₂ α Idx Jdx y) := rfl
  rw [hfun]
  exact MemWkp.add (d := Module.finrank ℝ E) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (h₁ α Idx Jdx) (h₂ α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem MemWtwokTwo_smul
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    (c : ℝ) {T : SmoothCcTensor g r s}
    (h : MemWtwokTwo (I := I) (M := M) g k T) :
    MemWtwokTwo (I := I) (M := M) g k (c • T) := by
  intro α Idx Jdx
  rw [tensorChartComp_smul (I := I) (M := M) g r s c T α Idx Jdx]
  have hfun :
      (c • tensorChartComp (I := I) (M := M) g r s T α Idx Jdx) =
      (fun y => c * tensorChartComp (I := I) (M := M) g r s T α Idx Jdx y) := by
    funext y
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact MemWkp.const_smul (d := Module.finrank ℝ E) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (h α Idx Jdx) c

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem MemWtwokTwo_neg
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (h : MemWtwokTwo (I := I) (M := M) g k T) :
    MemWtwokTwo (I := I) (M := M) g k (-T) := by
  have hsmul := MemWtwokTwo_smul (I := I) (M := M) g (-1 : ℝ) h
  rwa [neg_one_smul] at hsmul

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem MemWtwokTwo_sub
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T₁ T₂ : SmoothCcTensor g r s}
    (h₁ : MemWtwokTwo (I := I) (M := M) g k T₁)
    (h₂ : MemWtwokTwo (I := I) (M := M) g k T₂) :
    MemWtwokTwo (I := I) (M := M) g k (T₁ - T₂) := by
  rw [sub_eq_add_neg]
  exact MemWtwokTwo_add (I := I) (M := M) g h₁ (MemWtwokTwo_neg (I := I) (M := M) g h₂)

def wtwokTwoSubmodule
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) :
    Submodule ℝ (SmoothCcTensor g r s) where
  carrier := { T | MemWtwokTwo (I := I) (M := M) g k T }
  zero_mem' := MemWtwokTwo_zero_section (I := I) (M := M) g k
  add_mem' := fun h₁ h₂ => MemWtwokTwo_add (I := I) (M := M) g h₁ h₂
  smul_mem' := fun c _ h => MemWtwokTwo_smul (I := I) (M := M) g c h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] lemma mem_wtwokTwoSubmodule
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (k : ℕ)
    (T : SmoothCcTensor g r s) :
    T ∈ wtwokTwoSubmodule (I := I) (M := M) g r s k ↔
      MemWtwokTwo (I := I) (M := M) g k T := Iff.rfl

def WtwokTwo
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) : Type _ :=
  ↥(wtwokTwoSubmodule (I := I) (M := M) g r s k)

instance
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) :
    AddCommGroup (WtwokTwo (I := I) (M := M) g r s k) :=
  inferInstanceAs (AddCommGroup ↥(wtwokTwoSubmodule (I := I) (M := M) g r s k))

instance
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) :
    Module ℝ (WtwokTwo (I := I) (M := M) g r s k) :=
  inferInstanceAs (Module ℝ ↥(wtwokTwoSubmodule (I := I) (M := M) g r s k))

def wtwokTwoNorm
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) : ℝ≥0∞ :=
  ∑' α : M,
    ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
          (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem wtwokTwoNorm_eq_tsum
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    wtwokTwoNorm (I := I) (M := M) g k T =
      ∑' α : M,
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
              (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem wtwokTwoNorm_nonneg
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    0 ≤ wtwokTwoNorm (I := I) (M := M) g k T :=
  zero_le

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem wtwokTwoNorm_zero_section
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (k : ℕ) :
    wtwokTwoNorm (I := I) (M := M) g k (0 : SmoothCcTensor g r s) = 0 := by
  unfold wtwokTwoNorm
  have hpt : ∀ α : M,
      (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
            (tensorChartComp (I := I) (M := M) g r s
              (0 : SmoothCcTensor g r s) α Idx Jdx)
            (chartTargetEuclid (I := I) (M := M) α)) = 0 := by
    intro α
    refine Finset.sum_eq_zero ?_
    intro Idx _
    refine Finset.sum_eq_zero ?_
    intro Jdx _
    rw [tensorChartComp_zero (I := I) (M := M) g r s α Idx Jdx]
    exact wkpNorm_zero_fun_zero (d := Module.finrank ℝ E) (by norm_num)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
  rw [tsum_congr hpt]
  exact tsum_zero

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem wtwokTwoNorm_add_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T₁ T₂ : SmoothCcTensor g r s}
    (h₁ : MemWtwokTwo (I := I) (M := M) g k T₁)
    (h₂ : MemWtwokTwo (I := I) (M := M) g k T₂) :
    wtwokTwoNorm (I := I) (M := M) g k (T₁ + T₂) ≤
      wtwokTwoNorm (I := I) (M := M) g k T₁ +
        wtwokTwoNorm (I := I) (M := M) g k T₂ := by
  unfold wtwokTwoNorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum ?_
  intro α
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro Idx _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro Jdx _
  rw [tensorChartComp_add (I := I) (M := M) g r s T₁ T₂ α Idx Jdx]
  have hfun :
      (tensorChartComp (I := I) (M := M) g r s T₁ α Idx Jdx +
        tensorChartComp (I := I) (M := M) g r s T₂ α Idx Jdx) =
      (fun y => tensorChartComp (I := I) (M := M) g r s T₁ α Idx Jdx y +
        tensorChartComp (I := I) (M := M) g r s T₂ α Idx Jdx y) := rfl
  rw [hfun]
  exact wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (h₁ α Idx Jdx) (h₂ α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem wtwokTwoNorm_smul
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    (c : ℝ) {T : SmoothCcTensor g r s}
    (h : MemWtwokTwo (I := I) (M := M) g k T) :
    wtwokTwoNorm (I := I) (M := M) g k (c • T) =
      ‖c‖ₑ * wtwokTwoNorm (I := I) (M := M) g k T := by
  unfold wtwokTwoNorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr ?_
  intro α
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro Idx _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro Jdx _
  rw [tensorChartComp_smul (I := I) (M := M) g r s c T α Idx Jdx]
  have hfun :
      (c • tensorChartComp (I := I) (M := M) g r s T α Idx Jdx) =
      (fun y => c * tensorChartComp (I := I) (M := M) g r s T α Idx Jdx y) := by
    funext y
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact wkpNorm_const_smul (d := Module.finrank ℝ E) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (h α Idx Jdx) c

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem MemWtwokTwo.le_succ
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (h : MemWtwokTwo (I := I) (M := M) g (k + 1) T) :
    MemWtwokTwo (I := I) (M := M) g k T := by
  intro α Idx Jdx
  have hle : 2 * k ≤ 2 * (k + 1) := by omega
  exact MemWkp.le_of_le (d := Module.finrank ℝ E) hle (h α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem MemWtwokTwo.le_of_le
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k k' : ℕ}
    {T : SmoothCcTensor g r s}
    (hk : k ≤ k') (h : MemWtwokTwo (I := I) (M := M) g k' T) :
    MemWtwokTwo (I := I) (M := M) g k T := by
  intro α Idx Jdx
  have hle : 2 * k ≤ 2 * k' := by omega
  exact MemWkp.le_of_le (d := Module.finrank ℝ E) hle (h α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem wtwokTwoSubmodule_le_succ
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) :
    wtwokTwoSubmodule (I := I) (M := M) g r s (k + 1) ≤
      wtwokTwoSubmodule (I := I) (M := M) g r s k := by
  intro T hT
  exact MemWtwokTwo.le_succ (I := I) (M := M) hT

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tensor/Defs.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tensor/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNorm_lt_top
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T) :
    wtwokTwoNorm (I := I) (M := M) g k T < ⊤ := by
  classical
  unfold wtwokTwoNorm
  set f : M → ℝ≥0∞ := fun α =>
    ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
          (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α) with hf_def
  have hPOU_localFin : LocallyFinite
      (fun α : M => Function.support (chartAtlasPOU I M α : M → ℝ)) :=
    (chartAtlasPOU I M).locallyFinite
  have hSupport_finite :
      {α : M | (Function.support (chartAtlasPOU I M α : M → ℝ)).Nonempty}.Finite :=
    hPOU_localFin.finite_nonempty_of_compact
  set S : Set M :=
    {α : M | (Function.support (chartAtlasPOU I M α : M → ℝ)).Nonempty} with hS_def
  have hS_finite : S.Finite := hSupport_finite
  have hf_zero_off : ∀ α : M,
      (Function.support (chartAtlasPOU I M α : M → ℝ)) = ∅ → f α = 0 := by
    intro α hα
    have hρ_zero : ∀ x : M, (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x = 0 := by
      intro x
      have hx : x ∉ Function.support (chartAtlasPOU I M α : M → ℝ) := by
        rw [hα]; exact Set.notMem_empty x
      simpa [Function.mem_support] using hx
    rw [hf_def]
    refine Finset.sum_eq_zero ?_
    intro Idx _
    refine Finset.sum_eq_zero ?_
    intro Jdx _
    have hcomp_zero :
        tensorChartComp (I := I) (M := M) g r s T α Idx Jdx = (fun _ => (0 : ℝ)) := by
      funext y
      by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
      · rw [tensorChartComp_apply_of_mem (I := I) (M := M) g r s T α Idx Jdx hy]
        unfold tensorChartComponentPou
        rw [hρ_zero]
        ring
      · exact tensorChartComp_apply_of_notMem (I := I) (M := M) g r s T α Idx Jdx hy
    rw [hcomp_zero]
    exact wkpNorm_zero_fun_zero (d := Module.finrank ℝ E) (by norm_num)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
  have htsum_eq : ∑' α : M, f α = ∑ α ∈ hS_finite.toFinset, f α := by
    rw [tsum_eq_sum]
    intro α hα
    have hαS : α ∉ S := fun hαS => hα ((Set.Finite.mem_toFinset _).mpr hαS)
    have hempty : (Function.support (chartAtlasPOU I M α : M → ℝ)) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun hne => hαS hne)
    exact hf_zero_off α hempty
  rw [htsum_eq]
  refine ENNReal.sum_lt_top.mpr ?_
  intro α _
  rw [hf_def]
  refine ENNReal.sum_lt_top.mpr ?_
  intro Idx _
  refine ENNReal.sum_lt_top.mpr ?_
  intro Jdx _
  exact wkpNorm_lt_top_of_memWkp (d := Module.finrank ℝ E) (hT α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNorm_ne_top
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T) :
    wtwokTwoNorm (I := I) (M := M) g k T ≠ ⊤ :=
  (wtwokTwoNorm_lt_top (I := I) (M := M) g hT).ne

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComp_eqOn_zero_of_wtwokTwoNorm_zero
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hnorm : wtwokTwoNorm (I := I) (M := M) g k T = 0)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Set.EqOn (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
      (fun _ => (0 : ℝ)) (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hchart_zero :
      ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
            (tensorChartComp (I := I) (M := M) g r s T α Idx' Jdx')
            (chartTargetEuclid (I := I) (M := M) α) = 0 := by
    have hsumm : Summable
        (fun β : M =>
          ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
                (tensorChartComp (I := I) (M := M) g r s T β Idx' Jdx')
                (chartTargetEuclid (I := I) (M := M) β)) := ENNReal.summable
    have htsum0 :
        (∑' β : M,
          ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
                (tensorChartComp (I := I) (M := M) g r s T β Idx' Jdx')
                (chartTargetEuclid (I := I) (M := M) β)) = 0 := by
      rw [← wtwokTwoNorm_eq_tsum (I := I) (M := M) g k T]; exact hnorm
    exact (ENNReal.tsum_eq_zero.mp htsum0) α
  have hwkp_zero :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
        (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α) = 0 := by
    have hJ :
        ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
            (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx')
            (chartTargetEuclid (I := I) (M := M) α) = 0 :=
      (Finset.sum_eq_zero_iff.mp hchart_zero) Idx (Finset.mem_univ Idx)
    exact (Finset.sum_eq_zero_iff.mp hJ) Jdx (Finset.mem_univ Jdx)
  set u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    tensorChartComp (I := I) (M := M) g r s T α Idx Jdx with hu_def
  set Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hu_cont : Continuous u :=
    tensorChartComp_continuous (I := I) (M := M) g r s T α Idx Jdx
  have heLp_zero : eLpNorm u 2 (volume.restrict Ω) = 0 := by
    have hsum :
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2 u Ω =
          ∑ j ∈ Finset.range (2 * k + 1),
            ∑ a : Fin j → Fin (Module.finrank ℝ E),
              eLpNorm (iterWeakPartial (d := Module.finrank ℝ E) 2 j a u Ω) 2
                (volume.restrict Ω) :=
      wkpNorm_eq_sum (d := Module.finrank ℝ E) (2 * k) 2 u Ω
    have hj0 :
        ∑ a : Fin 0 → Fin (Module.finrank ℝ E),
          eLpNorm (iterWeakPartial (d := Module.finrank ℝ E) 2 0 a u Ω) 2
            (volume.restrict Ω) = 0 := by
      have hzero := hwkp_zero
      rw [hsum] at hzero
      have h0mem : (0 : ℕ) ∈ Finset.range (2 * k + 1) := by
        rw [Finset.mem_range]; omega
      exact (Finset.sum_eq_zero_iff.mp hzero) 0 h0mem
    have hUniq : ∀ a : Fin 0 → Fin (Module.finrank ℝ E),
        a = (fun i : Fin 0 => i.elim0) := fun a => by funext i; exact i.elim0
    have : Unique (Fin 0 → Fin (Module.finrank ℝ E)) :=
      { default := fun i : Fin 0 => i.elim0
        uniq := fun a => (hUniq a).symm ▸ rfl }
    rw [Fintype.sum_unique
        (f := fun a : Fin 0 → Fin (Module.finrank ℝ E) =>
          eLpNorm (iterWeakPartial (d := Module.finrank ℝ E) 2 0 a u Ω) 2
            (volume.restrict Ω))] at hj0
    rwa [iterWeakPartial_zero] at hj0
  have hu_ae : u =ᵐ[volume.restrict Ω] (fun _ => (0 : ℝ)) := by
    have := (eLpNorm_eq_zero_iff (by norm_num)).mp heLp_zero
    simpa [Pi.zero_def] using this
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hu_ae hΩ_open
    hu_cont.continuousOn continuousOn_const

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorRS_baseSet_eq_chart_source
    (α : M) (r s : ℕ) :
    (trivializationAt (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x) α).baseSet =
      (chartAt H α).source := by
  change ((trivializationAt (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E)
        (fun x : M => Tensor0SSpace s I x) α).baseSet) =
        (chartAt H α).source
  change (trivializationAt E (TangentSpace I) α).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source
  rw [Set.inter_self]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma toSection_eq_zero_of_tensorTrivProj_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source)
    (hzero : tensorTrivProj (I := I) (M := M) g r s S α x = 0) :
    S.toSection x = 0 := by
  set e := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α with he_def
  have hx_base : x ∈ e.baseSet := by
    rw [he_def, tensorRS_baseSet_eq_chart_source (I := I) (M := M) α r s]
    exact hx
  have hproj : e.continuousLinearMapAt ℝ x (S.toSection x) = 0 := by
    rw [← hzero]; rfl
  have hrecover : e.symmL ℝ x (e.continuousLinearMapAt ℝ x (S.toSection x)) =
      S.toSection x :=
    Bundle.Trivialization.symmL_continuousLinearMapAt e hx_base (S.toSection x)
  rw [hproj, ContinuousLinearMap.map_zero] at hrecover
  exact hrecover.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem eq_zero_of_wtwokTwoNorm_zero
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hnorm : wtwokTwoNorm (I := I) (M := M) g k T = 0) :
    T = 0 := by
  classical
  refine SmoothCcTensor.ext ?_
  refine ContMDiffSection.ext (fun x => ?_)
  obtain ⟨α, hα_pos⟩ :=
    (chartAtlasPOU I M).exists_pos_of_mem (Set.mem_univ x)
  have hx_support : x ∈ Function.support (chartAtlasPOU I M α : M → ℝ) := by
    rw [Function.mem_support]; exact ne_of_gt hα_pos
  have hx_chart : x ∈ (chartAt H α).source :=
    tsupport_subset_chartAt_source (chartAtlasPOU I M)
      (chartAtlasPOU_isSubordinate I M) α (subset_tsupport _ hx_support)
  have hx_ext : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx_chart
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (E := E) ((extChartAt I α) x) with hy_def
  have hy_mem : y ∈ chartTargetEuclid (I := I) (M := M) α := by
    refine ⟨(extChartAt I α) x, ?_, rfl⟩
    exact (extChartAt I α).map_source hx_ext
  have hround : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = x := by
    rw [hy_def]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I α).left_inv hx_ext
  have hcomp_zero :
      ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        tensorChartComp (I := I) (M := M) g r s T α Idx Jdx y = 0 := by
    intro Idx Jdx
    have := tensorChartComp_eqOn_zero_of_wtwokTwoNorm_zero
      (I := I) (M := M) g hnorm α Idx Jdx hy_mem
    simpa using this
  have hpushed_zero :
      tensorChartPushed (I := I) (M := M) g r s T α y = 0 := by
    rw [tensorChartPushed_eq_sum_tensorChartComp (I := I) (M := M) g r s T α y]
    refine Finset.sum_eq_zero ?_
    intro Idx _
    refine Finset.sum_eq_zero ?_
    intro Jdx _
    rw [hcomp_zero Idx Jdx, zero_smul]
  have hpushed_eq :
      tensorChartPushed (I := I) (M := M) g r s T α y =
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x •
          tensorTrivProj (I := I) (M := M) g r s T α x := by
    rw [tensorChartPushed_def (I := I) (M := M) g r s T α y]
    rw [tensorChartPushedRawModel_apply_of_mem (I := I) (M := M) g r s T α hy_mem]
    rw [hround]
  have hweighted_zero :
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x •
        tensorTrivProj (I := I) (M := M) g r s T α x = 0 := by
    rw [← hpushed_eq]; exact hpushed_zero
  have hproj_zero : tensorTrivProj (I := I) (M := M) g r s T α x = 0 := by
    have hρ_ne : (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x ≠ 0 := ne_of_gt hα_pos
    exact (smul_eq_zero.mp hweighted_zero).resolve_left hρ_ne
  have hsection : T.toSection x = 0 :=
    toSection_eq_zero_of_tensorTrivProj_eq_zero
      (I := I) (M := M) g r s T α hx_chart hproj_zero
  rw [SmoothCcTensor.toSection_zero, hsection]
  rw [ContMDiffSection.coe_zero]
  rfl

def wtwokTwoNormReal
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) : ℝ :=
  (wtwokTwoNorm (I := I) (M := M) g k T).toReal

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma wtwokTwoNormReal_def
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    wtwokTwoNormReal (I := I) (M := M) g k T =
      (wtwokTwoNorm (I := I) (M := M) g k T).toReal := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem wtwokTwoNormReal_nonneg
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    0 ≤ wtwokTwoNormReal (I := I) (M := M) g k T :=
  ENNReal.toReal_nonneg

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem wtwokTwoNormReal_zero_section
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (k : ℕ) :
    wtwokTwoNormReal (I := I) (M := M) g k (0 : SmoothCcTensor g r s) = 0 := by
  unfold wtwokTwoNormReal
  rw [wtwokTwoNorm_zero_section (I := I) (M := M) g k]
  simp

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNormReal_add_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T₁ T₂ : SmoothCcTensor g r s}
    (h₁ : MemWtwokTwo (I := I) (M := M) g k T₁)
    (h₂ : MemWtwokTwo (I := I) (M := M) g k T₂) :
    wtwokTwoNormReal (I := I) (M := M) g k (T₁ + T₂) ≤
      wtwokTwoNormReal (I := I) (M := M) g k T₁ +
        wtwokTwoNormReal (I := I) (M := M) g k T₂ := by
  unfold wtwokTwoNormReal
  have h₁_ne : wtwokTwoNorm (I := I) (M := M) g k T₁ ≠ ⊤ :=
    wtwokTwoNorm_ne_top (I := I) (M := M) g h₁
  have h₂_ne : wtwokTwoNorm (I := I) (M := M) g k T₂ ≠ ⊤ :=
    wtwokTwoNorm_ne_top (I := I) (M := M) g h₂
  have hsum_le := wtwokTwoNorm_add_le (I := I) (M := M) g h₁ h₂
  have hRHS_ne : wtwokTwoNorm (I := I) (M := M) g k T₁ +
      wtwokTwoNorm (I := I) (M := M) g k T₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h₁_ne, h₂_ne⟩
  have hToReal := ENNReal.toReal_mono hRHS_ne hsum_le
  rwa [ENNReal.toReal_add h₁_ne h₂_ne] at hToReal

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem wtwokTwoNormReal_smul
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    (c : ℝ) {T : SmoothCcTensor g r s}
    (h : MemWtwokTwo (I := I) (M := M) g k T) :
    wtwokTwoNormReal (I := I) (M := M) g k (c • T) =
      ‖c‖ * wtwokTwoNormReal (I := I) (M := M) g k T := by
  unfold wtwokTwoNormReal
  rw [wtwokTwoNorm_smul (I := I) (M := M) g c h]
  rw [ENNReal.toReal_mul, toReal_enorm]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma wtwokTwoNorm_le_succ_aux
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (k : ℕ)
    (T : SmoothCcTensor g r s) :
    wtwokTwoNorm (I := I) (M := M) g k T ≤
      wtwokTwoNorm (I := I) (M := M) g (k + 1) T := by
  unfold wtwokTwoNorm
  refine ENNReal.tsum_le_tsum ?_
  intro α
  refine Finset.sum_le_sum ?_
  intro Idx _
  refine Finset.sum_le_sum ?_
  intro Jdx _
  have hle : 2 * k ≤ 2 * (k + 1) := by omega
  exact wkpNorm_mono_order (d := Module.finrank ℝ E) hle
    (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
    (chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem wtwokTwoNorm_le_succ
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (k : ℕ)
    (T : SmoothCcTensor g r s) :
    wtwokTwoNorm (I := I) (M := M) g k T ≤
      wtwokTwoNorm (I := I) (M := M) g (k + 1) T :=
  wtwokTwoNorm_le_succ_aux (I := I) (M := M) g k T

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNormReal_le_succ
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g (k + 1) T) :
    wtwokTwoNormReal (I := I) (M := M) g k T ≤
      wtwokTwoNormReal (I := I) (M := M) g (k + 1) T := by
  unfold wtwokTwoNormReal
  have hk_ne : wtwokTwoNorm (I := I) (M := M) g (k + 1) T ≠ ⊤ :=
    wtwokTwoNorm_ne_top (I := I) (M := M) g hT
  exact ENNReal.toReal_mono hk_ne (wtwokTwoNorm_le_succ (I := I) (M := M) g k T)

def wtwokTwoFun
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    (T : WtwokTwo (I := I) (M := M) g r s k) : SmoothCcTensor g r s :=
  Subtype.val (α := SmoothCcTensor g r s)
    (p := fun T => T ∈ wtwokTwoSubmodule (I := I) (M := M) g r s k) T

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma wtwokTwoFun_memWtwokTwo
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    (T : WtwokTwo (I := I) (M := M) g r s k) :
    MemWtwokTwo (I := I) (M := M) g k (wtwokTwoFun T) :=
  Subtype.property
    (α := SmoothCcTensor g r s)
    (p := fun T => T ∈ wtwokTwoSubmodule (I := I) (M := M) g r s k) T

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] lemma wtwokTwoFun_zero
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ} :
    wtwokTwoFun (0 : WtwokTwo (I := I) (M := M) g r s k) =
      (0 : SmoothCcTensor g r s) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] lemma wtwokTwoFun_add
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    (T₁ T₂ : WtwokTwo (I := I) (M := M) g r s k) :
    wtwokTwoFun (T₁ + T₂) = wtwokTwoFun T₁ + wtwokTwoFun T₂ := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] lemma wtwokTwoFun_smul
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    (c : ℝ) (T : WtwokTwo (I := I) (M := M) g r s k) :
    wtwokTwoFun (c • T) = c • wtwokTwoFun T := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma wtwokTwoFun_injective
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ} :
    Function.Injective
      (wtwokTwoFun (I := I) (M := M) (g := g) (r := r) (s := s) (k := k)) := by
  intro T₁ T₂ h
  exact Subtype.ext h

instance instNormWtwokTwo
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) :
    Norm (WtwokTwo (I := I) (M := M) g r s k) where
  norm T := wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun T)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] lemma norm_wtwokTwo_def
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    (T : WtwokTwo (I := I) (M := M) g r s k) :
    ‖T‖ = wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun T) := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma wtwokTwo_normedSpace_core
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) :
    NormedSpace.Core ℝ (WtwokTwo (I := I) (M := M) g r s k) where
  norm_nonneg T := ENNReal.toReal_nonneg
  norm_smul c T := by
    have hmem := wtwokTwoFun_memWtwokTwo T
    change wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun (c • T)) =
      ‖c‖ * wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun T)
    rw [wtwokTwoFun_smul]
    rw [wtwokTwoNormReal_smul (I := I) (M := M) g c hmem]
  norm_triangle T₁ T₂ := by
    have h₁ := wtwokTwoFun_memWtwokTwo T₁
    have h₂ := wtwokTwoFun_memWtwokTwo T₂
    change wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun (T₁ + T₂)) ≤
      wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun T₁) +
        wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun T₂)
    rw [wtwokTwoFun_add]
    exact wtwokTwoNormReal_add_le (I := I) (M := M) g h₁ h₂
  norm_eq_zero_iff := by
    intro T
    constructor
    · intro hT
      have hmem := wtwokTwoFun_memWtwokTwo T
      have hne : wtwokTwoNorm (I := I) (M := M) g k (wtwokTwoFun T) ≠ ⊤ :=
        wtwokTwoNorm_ne_top (I := I) (M := M) g hmem
      have hreal : wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun T) = 0 :=
        hT
      have hnorm0 : wtwokTwoNorm (I := I) (M := M) g k (wtwokTwoFun T) = 0 := by
        have hzero := hreal
        unfold wtwokTwoNormReal at hzero
        exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hne
      have hfun0 : wtwokTwoFun T = (0 : SmoothCcTensor g r s) :=
        eq_zero_of_wtwokTwoNorm_zero (I := I) (M := M) g hnorm0
      apply wtwokTwoFun_injective (I := I) (M := M)
      rw [hfun0, wtwokTwoFun_zero]
    · intro hT
      rw [hT, norm_wtwokTwo_def, wtwokTwoFun_zero]
      exact wtwokTwoNormReal_zero_section (I := I) (M := M) g k

instance instNormedAddCommGroupWtwokTwo
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) :
    NormedAddCommGroup (WtwokTwo (I := I) (M := M) g r s k) :=
  NormedAddCommGroup.ofCore (wtwokTwo_normedSpace_core (I := I) (M := M) g r s k)

instance instNormedSpaceRealWtwokTwo
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ) :
    NormedSpace ℝ (WtwokTwo (I := I) (M := M) g r s k) :=
  NormedSpace.ofCore (wtwokTwo_normedSpace_core (I := I) (M := M) g r s k)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem norm_wtwokTwo_eq
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    (T : WtwokTwo (I := I) (M := M) g r s k) :
    ‖T‖ = wtwokTwoNormReal (I := I) (M := M) g k (wtwokTwoFun T) := rfl

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tensor/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tensor/Chart/Locality.lean ======
section



noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComp_eq_zero_of_notMem_finset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) {α : M}
    (hα : α ∉ chartAtlasPOUFinset (I := I) (M := M))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComp (I := I) (M := M) g r s T α Idx Jdx = (fun _ => (0 : ℝ)) := by
  have hρ_zero : ∀ x : M, (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x = 0 :=
    fun x => chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hα x
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [tensorChartComp_apply_of_mem (I := I) (M := M) g r s T α Idx Jdx hy]
    unfold tensorChartComponentPou
    rw [hρ_zero]
    ring
  · exact tensorChartComp_apply_of_notMem (I := I) (M := M) g r s T α Idx Jdx hy

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNorm_chartTerm_eq_zero_of_notMem_finset
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (k : ℕ)
    (T : SmoothCcTensor g r s) {α : M}
    (hα : α ∉ chartAtlasPOUFinset (I := I) (M := M)) :
    (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
          (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α)) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro Idx _
  refine Finset.sum_eq_zero ?_
  intro Jdx _
  rw [tensorChartComp_eq_zero_of_notMem_finset (I := I) (M := M) g r s T hα Idx Jdx]
  exact wkpNorm_zero_fun_zero (d := Module.finrank ℝ E) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
theorem memWkp_tensorChartComp_of_notMem_finset
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (k : ℕ)
    (T : SmoothCcTensor g r s) {α : M}
    (hα : α ∉ chartAtlasPOUFinset (I := I) (M := M))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) (2 * k) 2
      (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  rw [tensorChartComp_eq_zero_of_notMem_finset (I := I) (M := M) g r s T hα Idx Jdx]
  exact MemWkp_zero_fun (d := Module.finrank ℝ E) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
theorem MemWtwokTwo_iff_forall_finset
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    MemWtwokTwo (I := I) (M := M) g k T ↔
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          MemWkp (d := Module.finrank ℝ E) (2 * k) 2
            (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
            (chartTargetEuclid (I := I) (M := M) α) := by
  constructor
  · intro hT α _ Idx Jdx
    exact hT α Idx Jdx
  · intro hT α Idx Jdx
    by_cases hα : α ∈ chartAtlasPOUFinset (I := I) (M := M)
    · exact hT α hα Idx Jdx
    · exact memWkp_tensorChartComp_of_notMem_finset
        (I := I) (M := M) g k T hα Idx Jdx

omit [NeZero (Module.finrank ℝ E)] in
theorem MemWtwokTwo_of_forall_finset_memWkp
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s)
    (hT : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        MemWkp (d := Module.finrank ℝ E) (2 * k) 2
          (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α)) :
    MemWtwokTwo (I := I) (M := M) g k T :=
  (MemWtwokTwo_iff_forall_finset (I := I) (M := M) g k T).mpr hT

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [CompactSpace M] in
theorem MemWtwokTwo.memWkp_chartComp_finset
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T)
    {α : M} (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) (2 * k) 2
      (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) :=
  hT α Idx Jdx

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem MemWtwokTwo.memWkp_chartComp
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) (2 * k) 2
      (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) :=
  hT α Idx Jdx

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNorm_eq_finset_sum
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    wtwokTwoNorm (I := I) (M := M) g k T =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
              (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α) := by
  unfold wtwokTwoNorm
  rw [tsum_eq_sum]
  intro α hα
  exact wtwokTwoNorm_chartTerm_eq_zero_of_notMem_finset
    (I := I) (M := M) g k T hα

def wtwokTwoChartTerm
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) (α : M) : ℝ≥0∞ :=
  ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
    ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
        (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma wtwokTwoChartTerm_def
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) (α : M) :
    wtwokTwoChartTerm (I := I) (M := M) g k T α =
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
            (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
            (chartTargetEuclid (I := I) (M := M) α) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem wtwokTwoChartTerm_lt_top
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T) (α : M) :
    wtwokTwoChartTerm (I := I) (M := M) g k T α < ⊤ := by
  rw [wtwokTwoChartTerm_def]
  refine ENNReal.sum_lt_top.mpr ?_
  intro Idx _
  refine ENNReal.sum_lt_top.mpr ?_
  intro Jdx _
  exact wkpNorm_lt_top_of_memWkp (d := Module.finrank ℝ E) (hT α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem wtwokTwoChartTerm_ne_top
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T) (α : M) :
    wtwokTwoChartTerm (I := I) (M := M) g k T α ≠ ⊤ :=
  (wtwokTwoChartTerm_lt_top (I := I) (M := M) g hT α).ne

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNorm_eq_finset_sum_chartTerm
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    wtwokTwoNorm (I := I) (M := M) g k T =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        wtwokTwoChartTerm (I := I) (M := M) g k T α := by
  rw [wtwokTwoNorm_eq_finset_sum (I := I) (M := M) g k T]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoChartTerm_le_wtwokTwoNorm
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) {α : M}
    (hα : α ∈ chartAtlasPOUFinset (I := I) (M := M)) :
    wtwokTwoChartTerm (I := I) (M := M) g k T α ≤
      wtwokTwoNorm (I := I) (M := M) g k T := by
  rw [wtwokTwoNorm_eq_finset_sum_chartTerm (I := I) (M := M) g k T]
  exact Finset.single_le_sum
    (f := fun α => wtwokTwoChartTerm (I := I) (M := M) g k T α)
    (fun α _ => zero_le) hα

omit [NeZero (Module.finrank ℝ E)] in
theorem wkpNorm_tensorChartComp_le_wtwokTwoNorm
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) {α : M}
    (hα : α ∈ chartAtlasPOUFinset (I := I) (M := M))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
        (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α) ≤
      wtwokTwoNorm (I := I) (M := M) g k T := by
  refine le_trans ?_ (wtwokTwoChartTerm_le_wtwokTwoNorm (I := I) (M := M) g k T hα)
  rw [wtwokTwoChartTerm_def]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun Idx => ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
        (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α))
    (fun Idx _ => zero_le) (Finset.mem_univ Idx))
  exact Finset.single_le_sum
    (f := fun Jdx => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
      (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α))
    (fun Jdx _ => zero_le) (Finset.mem_univ Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComp_reconstruct
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    tensorChartPushed (I := I) (M := M) g r s T α y =
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          tensorChartComp (I := I) (M := M) g r s T α Idx Jdx y •
            tensorChartBasisElement (E := E) r s Idx Jdx :=
  tensorChartPushed_eq_sum_tensorChartComp (I := I) (M := M) g r s T α y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartPushed_eqOn_zero_of_tensorChartComp_eqOn_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (h : ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
      Set.EqOn (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
        (fun _ => (0 : ℝ)) (chartTargetEuclid (I := I) (M := M) α)) :
    Set.EqOn (tensorChartPushed (I := I) (M := M) g r s T α)
      (fun _ => (0 : TensorRSModel r s ℝ E))
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [tensorChartComp_reconstruct (I := I) (M := M) g r s T α y]
  refine Finset.sum_eq_zero ?_
  intro Idx _
  refine Finset.sum_eq_zero ?_
  intro Jdx _
  rw [h Idx Jdx hy, zero_smul]

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNormReal_eq_finset_sum_toReal
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    wtwokTwoNormReal (I := I) (M := M) g k T =
      (∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        wtwokTwoChartTerm (I := I) (M := M) g k T α).toReal := by
  unfold wtwokTwoNormReal
  rw [wtwokTwoNorm_eq_finset_sum_chartTerm (I := I) (M := M) g k T]

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNormReal_le_finset_sum
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T) :
    wtwokTwoNormReal (I := I) (M := M) g k T ≤
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (wtwokTwoChartTerm (I := I) (M := M) g k T α).toReal := by
  rw [wtwokTwoNormReal_eq_finset_sum_toReal (I := I) (M := M) g k T]
  rw [ENNReal.toReal_sum]
  intro α _
  exact wtwokTwoChartTerm_ne_top (I := I) (M := M) g hT α

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNormReal_ge_finset_sum
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T) :
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (wtwokTwoChartTerm (I := I) (M := M) g k T α).toReal ≤
      wtwokTwoNormReal (I := I) (M := M) g k T := by
  rw [wtwokTwoNormReal_eq_finset_sum_toReal (I := I) (M := M) g k T]
  rw [ENNReal.toReal_sum]
  intro α _
  exact wtwokTwoChartTerm_ne_top (I := I) (M := M) g hT α

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNormReal_eq_finset_sum
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T) :
    wtwokTwoNormReal (I := I) (M := M) g k T =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (wtwokTwoChartTerm (I := I) (M := M) g k T α).toReal :=
  le_antisymm
    (wtwokTwoNormReal_le_finset_sum (I := I) (M := M) g hT)
    (wtwokTwoNormReal_ge_finset_sum (I := I) (M := M) g hT)

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoChartTerm_toReal_le_wtwokTwoNormReal
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T) {α : M}
    (hα : α ∈ chartAtlasPOUFinset (I := I) (M := M)) :
    (wtwokTwoChartTerm (I := I) (M := M) g k T α).toReal ≤
      wtwokTwoNormReal (I := I) (M := M) g k T := by
  unfold wtwokTwoNormReal
  refine ENNReal.toReal_le_toReal
    (wtwokTwoChartTerm_ne_top (I := I) (M := M) g hT α)
    (wtwokTwoNorm_ne_top (I := I) (M := M) g hT) |>.mpr ?_
  exact wtwokTwoChartTerm_le_wtwokTwoNorm (I := I) (M := M) g k T hα

omit [NeZero (Module.finrank ℝ E)] in
theorem wtwokTwoNormReal_le_card_mul
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {k : ℕ}
    {T : SmoothCcTensor g r s}
    (hT : MemWtwokTwo (I := I) (M := M) g k T)
    {C : ℝ}
    (hbound : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      (wtwokTwoChartTerm (I := I) (M := M) g k T α).toReal ≤ C) :
    wtwokTwoNormReal (I := I) (M := M) g k T ≤
      (chartAtlasPOUFinset (I := I) (M := M)).card * C := by
  rw [wtwokTwoNormReal_eq_finset_sum (I := I) (M := M) g hT]
  refine le_trans (Finset.sum_le_sum hbound) ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tensor/Chart/Locality.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SmoothRepresentativeSecondOrderSobolev.lean ======
section


open DifferentialGeometry.Analysis.Spectral
noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorSmooth_tensorChartComp_aeEq_chartComponentFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComp (I := I) (M := M) g r s
        (eigenvectorSmooth (I := I) (M := M) g r s i) α Idx Jdx
      =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      eigenvectorChartComponentFun (I := I) (M := M) g r s i α
        (Idx, Jdx) := by
  have h_smooth_ae :
      ((tensorL2ChartComponent (I := I) (M := M) g r s
          ((eigenvectorSmooth (I := I) (M := M) g r s i :
            TensorL2 r s g)) α (Idx, Jdx) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      tensorChartComponent (I := I) (M := M) g r s
        (eigenvectorSmooth (I := I) (M := M) g r s i) α
        (Idx, Jdx).1 (Idx, Jdx).2 :=
    tensorL2ChartComponent_smoothToTensorL2_coeFn (I := I) (M := M) g r s
      (eigenvectorSmooth (I := I) (M := M) g r s i) α (Idx, Jdx)
  have h_toL2 :
      (eigenvectorSmooth (I := I) (M := M) g r s i :
          TensorL2 r s g) =
        tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i :=
    eigenvectorSmooth_toL2 (I := I) (M := M) g r s i
  have h_fun_def :
      eigenvectorChartComponentFun (I := I) (M := M) g r s i α
          (Idx, Jdx) =
        ((tensorL2ChartComponent (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α
            (Idx, Jdx) :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) := rfl
  have h_oriented :
      tensorChartComponent (I := I) (M := M) g r s
          (eigenvectorSmooth (I := I) (M := M) g r s i) α
          (Idx, Jdx).1 (Idx, Jdx).2
        =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
      eigenvectorChartComponentFun (I := I) (M := M) g r s i α
        (Idx, Jdx) := by
    rw [h_fun_def, ← h_toL2]
    exact h_smooth_ae.symm
  exact h_oriented

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem tensorEigenvector_memWtwokTwo
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (k : ℕ) :
    MemWtwokTwo (I := I) (M := M) g k
      (eigenvectorSmooth (I := I) (M := M) g r s i) := by
  refine MemWtwokTwo_of_forall_finset_memWkp (I := I) (M := M) g k
    (eigenvectorSmooth (I := I) (M := M) g r s i)
    (fun α _hα Idx Jdx => ?_)
  have h_fun_memWkp :
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (eigenvectorChartComponentFun (I := I) (M := M) g r s i α
          (Idx, Jdx))
        (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
      g r s i (2 * k) α (Idx, Jdx)
  have h_ae :
      tensorChartComp (I := I) (M := M) g r s
          (eigenvectorSmooth (I := I) (M := M) g r s i) α Idx Jdx
        =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
      eigenvectorChartComponentFun (I := I) (M := M) g r s i α
        (Idx, Jdx) :=
    eigenvectorSmooth_tensorChartComp_aeEq_chartComponentFun
      (I := I) (M := M) g r s i α Idx Jdx
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae).mpr h_fun_memWkp

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SmoothRepresentativeSecondOrderSobolev.lean ======
