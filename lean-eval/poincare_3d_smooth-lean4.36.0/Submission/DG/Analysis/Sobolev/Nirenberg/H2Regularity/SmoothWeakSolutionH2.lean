-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotient/WeakLimit.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/SmoothWeakSolutionH2.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Submission.DG.Analysis.Sobolev.Tools.DifferenceQuotient
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Distribution
import Submission.DG.Analysis.Calculus.Cutoff.Compact
import Submission.DG.Analysis.Sobolev.Nirenberg.MasterInequality.CrossBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotient/WeakLimit.lean ======
section



noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma smoothCompactlySupported_zero_mem :
    ContDiff ℝ (⊤ : ℕ∞) (0 : E → ℝ) ∧ HasCompactSupport (0 : E → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

omit [NeZero d] in
private lemma smoothCompactlySupported_add_mem
    {φ ψ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (φ + ψ) ∧ HasCompactSupport (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

omit [NeZero d] in
private lemma smoothCompactlySupported_smul_mem
    (c : ℝ) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (c • φ) ∧ HasCompactSupport (c • φ) :=
  ⟨contDiff_const.smul hφ.1, hφ.2.smul_left⟩

private def smoothCompactlySupportedSubmodule : Submodule ℝ (E → ℝ) where
  carrier := {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ}
  add_mem' := fun hφ hψ => smoothCompactlySupported_add_mem hφ hψ
  zero_mem' := smoothCompactlySupported_zero_mem
  smul_mem' := fun c _ hφ => smoothCompactlySupported_smul_mem c hφ

omit [NeZero d] in
@[simp] private lemma mem_smoothCompactlySupportedSubmodule {φ : E → ℝ} :
    φ ∈ (smoothCompactlySupportedSubmodule (d := d)) ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ := Iff.rfl

omit [NeZero d] in
private lemma smoothCompactlySupportedSubmodule_add_coe
    (φ ψ : (smoothCompactlySupportedSubmodule (d := d))) :
    ((φ + ψ : (smoothCompactlySupportedSubmodule (d := d))) : E → ℝ) = φ.1 + ψ.1 := rfl

omit [NeZero d] in
private lemma smoothCompactlySupportedSubmodule_smul_coe
    (c : ℝ) (φ : (smoothCompactlySupportedSubmodule (d := d))) :
    ((c • φ : (smoothCompactlySupportedSubmodule (d := d))) : E → ℝ) = c • φ.1 := rfl

omit [NeZero d] in
private lemma memLp_two_of_smoothCompactlySupported
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_support : HasCompactSupport φ) :
    MemLp φ 2 (volume : Measure E) :=
  hφ.continuous.memLp_of_hasCompactSupport hφ_support

private def smoothCompactlySupportedToLp :
    smoothCompactlySupportedSubmodule (d := d) →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun φ :=
    (memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1
  map_add' φ ψ := by
    refine Lp.ext ?_
    have h1 : ⇑((memLp_two_of_smoothCompactlySupported (d := d)
        (φ + ψ).2.1 (φ + ψ).2.2).toLp ((φ + ψ).1)) =ᵐ[(volume : Measure E)]
          (φ + ψ).1 :=
      MemLp.coeFn_toLp _
    have h2 : ⇑((memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1 +
        (memLp_two_of_smoothCompactlySupported (d := d) ψ.2.1 ψ.2.2).toLp ψ.1) =ᵐ[
          (volume : Measure E)]
          ⇑((memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1) +
            ⇑((memLp_two_of_smoothCompactlySupported (d := d) ψ.2.1 ψ.2.2).toLp ψ.1) :=
      Lp.coeFn_add _ _
    have h3 : ⇑((memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1) =ᵐ[
          (volume : Measure E)] φ.1 :=
      MemLp.coeFn_toLp _
    have h4 : ⇑((memLp_two_of_smoothCompactlySupported (d := d) ψ.2.1 ψ.2.2).toLp ψ.1) =ᵐ[
          (volume : Measure E)] ψ.1 :=
      MemLp.coeFn_toLp _
    have h_add_coe : ((φ + ψ : (smoothCompactlySupportedSubmodule (d := d))).1 : E → ℝ) =
        φ.1 + ψ.1 := rfl
    refine h1.trans ?_
    refine (h2.trans ?_).symm
    rw [h_add_coe]
    filter_upwards [h3, h4] with x hx3 hx4
    simp only [Pi.add_apply]
    rw [hx3, hx4]
  map_smul' c φ := by
    refine Lp.ext ?_
    have h1 : ⇑((memLp_two_of_smoothCompactlySupported (d := d) (c • φ).2.1 (c • φ).2.2).toLp
          ((c • φ).1)) =ᵐ[(volume : Measure E)] (c • φ).1 :=
      MemLp.coeFn_toLp _
    have h2 : ⇑(c • (memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1)
        =ᵐ[(volume : Measure E)]
          c • ⇑((memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1) :=
      Lp.coeFn_smul c _
    have h3 : ⇑((memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1) =ᵐ[
          (volume : Measure E)] φ.1 :=
      MemLp.coeFn_toLp _
    have h_smul_coe : ((c • φ : (smoothCompactlySupportedSubmodule (d := d))).1 : E → ℝ) =
        c • φ.1 := rfl
    refine h1.trans ?_
    rw [h_smul_coe]
    have h_id_eq :
        (RingHom.id ℝ) c • (memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1
          = c • (memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1 := rfl
    rw [show ⇑((RingHom.id ℝ) c •
        (memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1) =
        ⇑(c • (memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1) from by
      rw [h_id_eq]]
    filter_upwards [h2, h3] with x hx2 hx3
    rw [hx2, Pi.smul_apply, Pi.smul_apply, hx3]

omit [NeZero d] in
@[simp] private lemma smoothCompactlySupportedToLp_apply (φ : smoothCompactlySupportedSubmodule (d := d)) :
    smoothCompactlySupportedToLp (d := d) φ =
      (memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1 := rfl

omit [NeZero d] in
private lemma denseRange_smoothCompactlySupportedToLp :
    DenseRange (smoothCompactlySupportedToLp (d := d)) := by
  intro f
  have h_dense :
      Dense {f : Lp ℝ 2 (volume : Measure E) | ∃ (g : E → ℝ),
        f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g} := by
    have h0 := Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure E))
      (F := ℝ) (p := 2) (by norm_num)
    convert h0 using 1
  rw [Metric.mem_closure_iff]
  intro ε hε
  rw [Metric.dense_iff] at h_dense
  obtain ⟨h, hh_mem, ⟨g, hgeq, hg_cs, hg_smooth⟩⟩ := h_dense f ε hε
  refine ⟨smoothCompactlySupportedToLp (d := d) ⟨g, hg_smooth, hg_cs⟩, ?_, ?_⟩
  · exact ⟨⟨g, hg_smooth, hg_cs⟩, rfl⟩
  · have h_eq_h :
        smoothCompactlySupportedToLp (d := d) ⟨g, hg_smooth, hg_cs⟩ = h := by
      simp only [smoothCompactlySupportedToLp_apply]
      apply Lp.ext
      have h1 := MemLp.coeFn_toLp
        (memLp_two_of_smoothCompactlySupported (d := d) hg_smooth hg_cs)
      exact h1.trans hgeq.symm
    rw [h_eq_h]
    rw [dist_comm]
    exact mem_ball.mp hh_mem

private def smoothTestFunctional
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E)) (k : Fin d) :
    smoothCompactlySupportedSubmodule (d := d) →ₗ[ℝ] ℝ where
  toFun φ :=
    -∫ x, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
  map_add' φ ψ := by
    change -∫ x, w x * (fderiv ℝ ((φ + ψ : smoothCompactlySupportedSubmodule (d := d)).1) x)
            (EuclideanSpace.single k 1)
        = (-∫ x, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)) +
          (-∫ x, w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1))
    have hφ_diff : Differentiable ℝ φ.1 := φ.2.1.differentiable (by simp)
    have hψ_diff : Differentiable ℝ ψ.1 := ψ.2.1.differentiable (by simp)
    have h_fderiv_sum : ∀ x : E,
        (fderiv ℝ ((φ + ψ : smoothCompactlySupportedSubmodule (d := d)).1) x)
            (EuclideanSpace.single k 1) =
          (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) +
            (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1) := by
      intro x
      rw [smoothCompactlySupportedSubmodule_add_coe (d := d) φ ψ]
      rw [show (φ.1 + ψ.1 : E → ℝ) = fun y => φ.1 y + ψ.1 y from rfl]
      rw [fderiv_fun_add (hφ_diff.differentiableAt) (hψ_diff.differentiableAt)]
      simp
    have hint_sum : ∀ x : E,
        w x * (fderiv ℝ ((φ + ψ : smoothCompactlySupportedSubmodule (d := d)).1) x)
              (EuclideanSpace.single k 1) =
          w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) +
            w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1) := by
      intro x; rw [h_fderiv_sum x]; ring
    have hφ_int : Integrable
        (fun x => w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1))
        (volume : Measure E) := by
      simpa using Euclidean.integrable_mul_fderiv_apply_of_memLp
        (Ω := Set.univ) (by simpa using hw_l2) φ.2.1 φ.2.2 k
    have hψ_int : Integrable
        (fun x => w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1))
        (volume : Measure E) := by
      simpa using Euclidean.integrable_mul_fderiv_apply_of_memLp
        (Ω := Set.univ) (by simpa using hw_l2) ψ.2.1 ψ.2.2 k
    have h_int_eq :
        ∫ x, w x * (fderiv ℝ ((φ + ψ : smoothCompactlySupportedSubmodule (d := d)).1) x)
                (EuclideanSpace.single k 1) =
          (∫ x, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)) +
            ∫ x, w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1) := by
      rw [show (fun x => w x *
          (fderiv ℝ ((φ + ψ : smoothCompactlySupportedSubmodule (d := d)).1) x)
            (EuclideanSpace.single k 1)) =
        (fun x =>
            w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) +
              w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1)) from by
          ext x; exact hint_sum x]
      exact integral_add hφ_int hψ_int
    rw [h_int_eq]; ring
  map_smul' c φ := by
    change -∫ x, w x *
            (fderiv ℝ ((c • φ : smoothCompactlySupportedSubmodule (d := d)).1) x)
              (EuclideanSpace.single k 1) =
          c • (-∫ x, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1))
    have hφ_diff : Differentiable ℝ φ.1 := φ.2.1.differentiable (by simp)
    have h_fderiv_smul : ∀ x : E,
        (fderiv ℝ ((c • φ : smoothCompactlySupportedSubmodule (d := d)).1) x)
            (EuclideanSpace.single k 1) =
          c * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) := by
      intro x
      rw [smoothCompactlySupportedSubmodule_smul_coe (d := d) c φ]
      have heq2 : (c • φ.1 : E → ℝ) = fun y => c * φ.1 y := by ext y; rfl
      rw [heq2]
      rw [fderiv_const_mul (hφ_diff.differentiableAt) c]
      simp
    have hint_smul : ∀ x : E,
        w x * (fderiv ℝ ((c • φ : smoothCompactlySupportedSubmodule (d := d)).1) x)
              (EuclideanSpace.single k 1) =
          c * (w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)) := by
      intro x; rw [h_fderiv_smul x]; ring
    have h_int_eq :
        ∫ x, w x * (fderiv ℝ ((c • φ : smoothCompactlySupportedSubmodule (d := d)).1) x)
              (EuclideanSpace.single k 1) =
          c * ∫ x, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) := by
      rw [show (fun x => w x *
          (fderiv ℝ ((c • φ : smoothCompactlySupportedSubmodule (d := d)).1) x)
            (EuclideanSpace.single k 1)) =
        (fun x => c * (w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)))
          from by ext x; exact hint_smul x]
      exact integral_const_mul _ _
    rw [h_int_eq]
    rw [smul_eq_mul]; ring

omit [NeZero d] in
@[simp] private lemma smoothTestFunctional_apply
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E)) (k : Fin d)
    (φ : smoothCompactlySupportedSubmodule (d := d)) :
    smoothTestFunctional (d := d) hw_l2 k φ =
      -∫ x, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) := rfl


omit [NeZero d] in
private lemma diffQuot_eq_zero_of_notMem_cthickening
    {φ : E → ℝ} (_hφ_support : HasCompactSupport φ)
    (k : Fin d) {h₀ : ℝ} (_hh₀ : 0 ≤ h₀) {h : ℝ} (hh_bd : |h| ≤ h₀) :
    ∀ x : E, x ∉ Metric.cthickening h₀ (tsupport φ) →
      diffQuot k h φ x = 0 := by
  intro x hx
  have hxnot : x ∉ tsupport φ := fun h => hx (Metric.self_subset_cthickening _ h)
  have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hxnot
  have hxhe : x + h • EuclideanSpace.single k 1 ∉ tsupport φ := by
    intro hin
    apply hx
    have hnorm :
        dist x (x + h • EuclideanSpace.single k 1) = |h| := by
      rw [dist_eq_norm]
      have heq : x - (x + h • EuclideanSpace.single k 1) =
          -(h • EuclideanSpace.single k 1) := by abel
      rw [heq, norm_neg, norm_smul]
      rw [show ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 by simp]
      rw [Real.norm_eq_abs, mul_one]
    have h_dist_le : dist x (x + h • EuclideanSpace.single k 1) ≤ h₀ := by
      rw [hnorm]; exact hh_bd
    exact Metric.mem_cthickening_of_dist_le x
      (x + h • EuclideanSpace.single k 1) h₀ (tsupport φ) hin h_dist_le
  have hφxhe : φ (x + h • EuclideanSpace.single k 1) = 0 :=
    image_eq_zero_of_notMem_tsupport hxhe
  by_cases hh : h = 0
  · rw [hh]; simp [diffQuot]
  · rw [diffQuot_apply_of_ne (d := d) k hh φ x]
    rw [hφx, hφxhe]
    simp

omit [NeZero d] in
private lemma abs_diffQuot_le_lipschitz_bound
    {φ : E → ℝ} (hφ_C1 : ContDiff ℝ 1 φ) (hφ_support : HasCompactSupport φ)
    (k : Fin d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h : ℝ, ∀ x : E, |diffQuot k h φ x| ≤ L := by
  obtain ⟨L, hL_nn, hLip⟩ :=
    lipschitz_of_contDiff_compactSupport (d := d) hφ_C1 hφ_support
  refine ⟨L, hL_nn, fun h x => ?_⟩
  by_cases hh : h = 0
  · rw [hh, diffQuot_zero_h]; simpa using hL_nn
  · rw [diffQuot_apply_of_ne (d := d) k hh φ x]
    have hLip_apply :
        ‖φ (x + h • EuclideanSpace.single k 1) - φ x‖ ≤
          L * ‖x + h • EuclideanSpace.single k 1 - x‖ := hLip _ _
    have hsimp : x + h • EuclideanSpace.single k 1 - x =
        h • EuclideanSpace.single k 1 := by
      rw [add_sub_cancel_left]
    rw [hsimp] at hLip_apply
    have hsing_norm :
        ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 := by simp
    have hnorm_smul :
        ‖h • EuclideanSpace.single k (1 : ℝ)‖ = |h| := by
      rw [norm_smul, hsing_norm, mul_one, Real.norm_eq_abs]
    rw [hnorm_smul] at hLip_apply
    rw [abs_div]
    have habs_h : 0 < |h| := abs_pos.mpr hh
    rw [div_le_iff₀ habs_h]
    have h_lhs_norm :
        |φ (x + h • EuclideanSpace.single k 1) - φ x| =
          ‖φ (x + h • EuclideanSpace.single k 1) - φ x‖ :=
      (Real.norm_eq_abs _).symm
    rw [h_lhs_norm]
    exact hLip_apply

omit [NeZero d] in
private lemma abs_partialDeriv_le_lipschitz_bound
    {φ : E → ℝ} (hφ_C1 : ContDiff ℝ 1 φ) (hφ_support : HasCompactSupport φ)
    (k : Fin d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : E,
      |(fderiv ℝ φ x) (EuclideanSpace.single k 1)| ≤ L := by
  have hfderiv_cont : Continuous (fderiv ℝ φ) :=
    hφ_C1.continuous_fderiv (by simp)
  have hfderiv_compact : HasCompactSupport (fderiv ℝ φ) :=
    hφ_support.fderiv ℝ
  obtain ⟨C, hC⟩ := hfderiv_cont.bounded_above_of_compact_support hfderiv_compact
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hbnd : ‖fderiv ℝ φ x‖ ≤ max C 0 := (hC x).trans (le_max_left _ _)
  have happ : ‖(fderiv ℝ φ x) (EuclideanSpace.single k 1)‖ ≤
      ‖fderiv ℝ φ x‖ * ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h_unit : ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 := by simp
  rw [h_unit, mul_one] at happ
  have h_app_le : ‖(fderiv ℝ φ x) (EuclideanSpace.single k 1)‖ ≤ max C 0 :=
    happ.trans hbnd
  rwa [Real.norm_eq_abs] at h_app_le

omit [NeZero d] in
private lemma abs_integral_mul_le_eLpNorm_two
    {μ : Measure E} {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ENNReal.ofReal |∫ x, f x * g x ∂μ| ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h_abs_le_lintegral :
      ENNReal.ofReal |∫ x, f x * g x ∂μ| ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := by
    rw [← Real.norm_eq_abs]
    have hint : ‖∫ x, f x * g x ∂μ‖ₑ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ :=
      enorm_integral_le_lintegral_enorm _
    have hofreal : ENNReal.ofReal ‖∫ x, f x * g x ∂μ‖ = ‖∫ x, f x * g x ∂μ‖ₑ :=
      ofReal_norm _
    rw [hofreal]; exact hint
  have h_lintegral_eq :
      ∫⁻ x, ‖f x * g x‖ₑ ∂μ = eLpNorm (fun x => g x * f x) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm
      (show AEStronglyMeasurable (fun x => g x * f x) μ from
        hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)]
    refine lintegral_congr (fun x => ?_)
    simp [enorm_mul, mul_comm]
  have : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 := by
    constructor
    rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
    rw [ENNReal.inv_two_add_inv_two]
  have h_smul_bound :
      eLpNorm (fun x => g x * f x) 1 μ ≤ eLpNorm g 2 μ * eLpNorm f 2 μ := by
    have h_mul_eq :
        (fun x => g x * f x) = (g : E → ℝ) • (f : E → ℝ) := by
      funext x; simp [smul_eq_mul]
    rw [h_mul_eq]
    have : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 := inferInstance
    exact eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hf.aestronglyMeasurable
  calc
    ENNReal.ofReal |∫ x, f x * g x ∂μ|
        ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := h_abs_le_lintegral
    _ = eLpNorm (fun x => g x * f x) 1 μ := h_lintegral_eq
    _ ≤ eLpNorm g 2 μ * eLpNorm f 2 μ := h_smul_bound
    _ = eLpNorm f 2 μ * eLpNorm g 2 μ := mul_comm _ _

omit [NeZero d] in
private lemma abs_integral_mul_le_norm_lp_mul_norm_lp
    {f g : E → ℝ} (hf : MemLp f 2 (volume : Measure E))
    (hg : MemLp g 2 (volume : Measure E)) :
    |∫ x, f x * g x ∂(volume : Measure E)| ≤
      (eLpNorm f 2 (volume : Measure E)).toReal *
        (eLpNorm g 2 (volume : Measure E)).toReal := by
  have h_ennreal := abs_integral_mul_le_eLpNorm_two
    (μ := (volume : Measure E)) hf hg
  have h_finite_f : eLpNorm f 2 (volume : Measure E) ≠ ∞ := hf.eLpNorm_lt_top.ne
  have h_finite_g : eLpNorm g 2 (volume : Measure E) ≠ ∞ := hg.eLpNorm_lt_top.ne
  have h_finite : eLpNorm f 2 (volume : Measure E) *
      eLpNorm g 2 (volume : Measure E) ≠ ∞ :=
    ENNReal.mul_ne_top h_finite_f h_finite_g
  have h_toReal := ENNReal.toReal_mono h_finite h_ennreal
  have hnn : 0 ≤ |∫ x, f x * g x ∂(volume : Measure E)| := abs_nonneg _
  rw [ENNReal.toReal_ofReal hnn] at h_toReal
  rw [ENNReal.toReal_mul] at h_toReal
  exact h_toReal

omit [NeZero d] in
private lemma volume_cthickening_lt_top
    {K : Set E} (hK : IsCompact K) (r : ℝ) :
    (volume : Measure E) (Metric.cthickening r K) < ∞ := by
  have hK_thick : IsCompact (Metric.cthickening r K) := hK.cthickening
  exact hK_thick.measure_lt_top


omit [NeZero d] in
private lemma tendsto_integral_w_diffQuot_phi
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E))
    {φ : E → ℝ} (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_support : HasCompactSupport φ) (k : Fin d)
    {hₙ : ℕ → ℝ} (hₙ_ne : ∀ n, hₙ n ≠ 0)
    (hₙ_tendsto : Tendsto hₙ atTop (𝓝 0)) :
    Tendsto (fun n =>
        ∫ x, w x * diffQuot k (-(hₙ n)) φ x ∂(volume : Measure E))
      atTop
      (𝓝 (∫ x, w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
        ∂(volume : Measure E))) := by
  have hφ_C1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by norm_cast)
  obtain ⟨L, _hL_nn, hLip⟩ :=
    abs_diffQuot_le_lipschitz_bound (d := d) hφ_C1 hφ_support k
  set h₀ : ℝ := 1 with h₀_def
  have hh₀_nn : (0 : ℝ) ≤ h₀ := by simp [h₀_def]
  have hN : ∀ᶠ n in atTop, |hₙ n| ≤ h₀ := by
    have hAbs : Tendsto (fun n => |hₙ n|) atTop (𝓝 0) := by
      have := hₙ_tendsto.abs; simpa using this
    have h_ev :
        ∀ᶠ n in atTop, dist (|hₙ n|) 0 < 1 :=
      hAbs.eventually (Metric.ball_mem_nhds 0 (by norm_num))
    filter_upwards [h_ev] with n hn
    have h_dist : dist (|hₙ n|) 0 = |hₙ n| := by
      rw [Real.dist_eq, sub_zero, abs_abs]
    rw [h_dist] at hn
    exact hn.le
  set K_thick : Set E := Metric.cthickening h₀ (tsupport φ) with hKt_def
  have hK_compact : IsCompact (tsupport φ) := hφ_support
  have hK_thick_compact : IsCompact K_thick := hK_compact.cthickening
  have hK_thick_meas : MeasurableSet K_thick :=
    hK_thick_compact.measurableSet
  set bound : E → ℝ := fun x => K_thick.indicator (fun y => L * |w y|) x
  have hw_meas : AEStronglyMeasurable w (volume : Measure E) :=
    hw_l2.aestronglyMeasurable
  have h_indicator_memLp_2 :
      MemLp (fun x : E => K_thick.indicator (fun _ => (1 : ℝ)) x) 2
        (volume : Measure E) := by
    have h_finite : (volume : Measure E) K_thick ≠ ∞ :=
      hK_thick_compact.measure_lt_top.ne
    refine memLp_indicator_const _ hK_thick_meas.nullMeasurableSet (1 : ℝ) (Or.inr h_finite)
  have h_abs_eq_norm : (fun x => |w x|) = fun x => ‖w x‖ := by
    funext x; rw [Real.norm_eq_abs]
  have h_abs_w_memLp : MemLp (fun x => |w x|) 2 (volume : Measure E) := by
    rw [h_abs_eq_norm]
    exact hw_l2.norm
  have h_Labsw_memLp :
      MemLp (fun x => L * |w x|) 2 (volume : Measure E) :=
    h_abs_w_memLp.const_mul L
  have h_bound_eq :
      bound = (fun x => (L * |w x|) *
        K_thick.indicator (fun _ => (1 : ℝ)) x) := by
    funext x
    simp only [bound]
    by_cases hx : x ∈ K_thick
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have h_bound_int : Integrable bound (volume : Measure E) := by
    rw [h_bound_eq]
    exact MemLp.integrable_mul h_Labsw_memLp h_indicator_memLp_2
  have h_pointwise_bound :
      ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure E),
        ‖w x * diffQuot k (-(hₙ n)) φ x‖ ≤ bound x := by
    filter_upwards [hN] with n hn
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K_thick
    · simp only [bound, Set.indicator_of_mem hx]
      rw [Real.norm_eq_abs, abs_mul]
      have hL_dq : |diffQuot k (-(hₙ n)) φ x| ≤ L := hLip _ x
      have h_abs_w_nn : 0 ≤ |w x| := abs_nonneg _
      have h_LL : |w x| * |diffQuot k (-(hₙ n)) φ x| ≤ |w x| * L :=
        mul_le_mul_of_nonneg_left hL_dq h_abs_w_nn
      linarith
    · have h_neg_h_bd : |-(hₙ n)| ≤ h₀ := by rw [abs_neg]; exact hn
      have hdq_zero : diffQuot k (-(hₙ n)) φ x = 0 :=
        diffQuot_eq_zero_of_notMem_cthickening (d := d) hφ_support k hh₀_nn
          h_neg_h_bd x hx
      rw [hdq_zero, mul_zero, norm_zero]
      simp [bound, Set.indicator_of_notMem hx]
  have h_pointwise_convergence :
      ∀ᵐ x ∂(volume : Measure E),
        Tendsto (fun n => w x * diffQuot k (-(hₙ n)) φ x) atTop
          (𝓝 (w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1))) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h_minus_tendsto : Tendsto (fun n => -(hₙ n)) atTop (𝓝 0) := by
      have := hₙ_tendsto.neg; simpa using this
    have h_minus_ne : ∀ n, -(hₙ n) ≠ 0 := fun n hn =>
      hₙ_ne n (neg_eq_zero.mp hn)
    have h_dq_nhdsWithin :
        Tendsto (fun h : ℝ => diffQuot k h φ x) (𝓝[≠] 0)
          (𝓝 ((fderiv ℝ φ x) (EuclideanSpace.single k 1))) :=
      tendsto_diffQuot_of_contDiff (d := d) hφ_C1 k x
    have h_tendsto_within :
        Tendsto (fun n => -(hₙ n)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h_minus_tendsto, ?_⟩
      exact Filter.Eventually.of_forall fun n => h_minus_ne n
    have h_dq_tendsto :
        Tendsto (fun n => diffQuot k (-(hₙ n)) φ x) atTop
          (𝓝 ((fderiv ℝ φ x) (EuclideanSpace.single k 1))) :=
      h_dq_nhdsWithin.comp h_tendsto_within
    exact h_dq_tendsto.const_mul (w x)
  have h_aesm_seq : ∀ n, AEStronglyMeasurable
      (fun x => w x * diffQuot k (-(hₙ n)) φ x) (volume : Measure E) := by
    intro n
    have hdq_meas : AEStronglyMeasurable (diffQuot k (-(hₙ n)) φ) (volume : Measure E) :=
      aestronglyMeasurable_diffQuot (d := d) k _ hφ_smooth.continuous.aestronglyMeasurable
    exact hw_meas.mul hdq_meas
  exact tendsto_integral_filter_of_dominated_convergence
    bound (Filter.Eventually.of_forall h_aesm_seq)
    h_pointwise_bound h_bound_int h_pointwise_convergence


omit [NeZero d] in
private lemma abs_smoothTestFunctional_le
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d) {M : ℝ} (hM_nn : 0 ≤ M) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (diffQuot k h w) 2 (volume : Measure E) ≤ ENNReal.ofReal M)
    (φ : smoothCompactlySupportedSubmodule (d := d)) :
    |smoothTestFunctional (d := d) hw_l2 k φ| ≤
      M * (eLpNorm φ.1 2 (volume : Measure E)).toReal := by
  rw [smoothTestFunctional_apply]
  rw [abs_neg]
  set hₙ : ℕ → ℝ := fun n => h₀ / (n + 1)
  have hₙ_pos : ∀ n, 0 < hₙ n := fun n => by
    apply div_pos hh₀
    have : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.zero_lt_succ n
    exact this
  have hₙ_ne : ∀ n, hₙ n ≠ 0 := fun n => (hₙ_pos n).ne'
  have hₙ_bd : ∀ n, |hₙ n| ≤ h₀ := fun n => by
    rw [abs_of_pos (hₙ_pos n)]
    have h1 : (1 : ℝ) ≤ n + 1 := by
      have h0 : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le (n := n)
      linarith
    rw [div_le_iff₀ (by exact_mod_cast Nat.zero_lt_succ n : (0 : ℝ) < n + 1)]
    have : h₀ ≤ h₀ * (n + 1) := by nlinarith [hh₀.le]
    linarith
  have hₙ_pos_abs : ∀ n, 0 < |hₙ n| := fun n => by
    rw [abs_of_pos (hₙ_pos n)]; exact hₙ_pos n
  have hₙ_tendsto : Tendsto hₙ atTop (𝓝 0) := by
    have hh0 : Tendsto (fun n : ℕ => (1 : ℝ) / (↑n + 1)) atTop (𝓝 (0 : ℝ)) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact this
    have h_eq : ∀ n, hₙ n = h₀ * (1 / ((n : ℝ) + 1)) := fun n => by
      simp only [hₙ]; ring
    rw [show hₙ = fun n : ℕ => h₀ * (1 / ((↑n : ℝ) + 1)) from funext h_eq]
    have hmul := hh0.const_mul h₀
    simpa using hmul
  have hφ_memLp : MemLp φ.1 2 (volume : Measure E) :=
    memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2
  have h_convergence : Tendsto (fun n =>
      ∫ x, w x * diffQuot k (-(hₙ n)) φ.1 x ∂(volume : Measure E)) atTop
      (𝓝 (∫ x, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
        ∂(volume : Measure E))) :=
    tendsto_integral_w_diffQuot_phi (d := d) hw_l2 φ.2.1 φ.2.2 k hₙ_ne hₙ_tendsto
  have h_dq_l2_bound : ∀ n,
      eLpNorm (diffQuot k (hₙ n) w) 2 (volume : Measure E) ≤
        ENNReal.ofReal M := fun n =>
    h_bdd (hₙ n) (hₙ_pos_abs n) (hₙ_bd n)
  have h_dq_memLp : ∀ n, MemLp (diffQuot k (hₙ n) w) 2 (volume : Measure E) := by
    intro n
    calc eLpNorm (diffQuot k (hₙ n) w) 2 (volume : Measure E)
        ≤ ENNReal.ofReal M := h_dq_l2_bound n
      _ < ∞ := ENNReal.ofReal_lt_top
  have h_IBP : ∀ n,
      ∫ x, diffQuot k (hₙ n) w x * φ.1 x ∂(volume : Measure E) =
        -∫ x, w x * diffQuot k (-(hₙ n)) φ.1 x ∂(volume : Measure E) := by
    intro n
    exact integral_diffQuot_mul_eq_neg_integral_mul_diffQuot
      (d := d) k (hₙ_ne n) hw_l2 hφ_memLp
  have h_lhs_bound : ∀ n,
      |∫ x, diffQuot k (hₙ n) w x * φ.1 x ∂(volume : Measure E)| ≤
        M * (eLpNorm φ.1 2 (volume : Measure E)).toReal := by
    intro n
    have h_cs := abs_integral_mul_le_norm_lp_mul_norm_lp
      (d := d) (h_dq_memLp n) hφ_memLp
    have h_dq_bound :
        (eLpNorm (diffQuot k (hₙ n) w) 2 (volume : Measure E)).toReal ≤ M := by
      have hMto : (ENNReal.ofReal M).toReal = M := ENNReal.toReal_ofReal hM_nn
      calc (eLpNorm (diffQuot k (hₙ n) w) 2 (volume : Measure E)).toReal
          ≤ (ENNReal.ofReal M).toReal := by
            refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
            exact h_dq_l2_bound n
        _ = M := hMto
    have h_phi_nn : 0 ≤ (eLpNorm φ.1 2 (volume : Measure E)).toReal :=
      ENNReal.toReal_nonneg
    have hMul :
        (eLpNorm (diffQuot k (hₙ n) w) 2 (volume : Measure E)).toReal *
            (eLpNorm φ.1 2 (volume : Measure E)).toReal ≤
          M * (eLpNorm φ.1 2 (volume : Measure E)).toReal :=
      mul_le_mul_of_nonneg_right h_dq_bound h_phi_nn
    linarith
  have h_lhs_eq : ∀ n,
      |∫ x, diffQuot k (hₙ n) w x * φ.1 x ∂(volume : Measure E)| =
        |∫ x, w x * diffQuot k (-(hₙ n)) φ.1 x ∂(volume : Measure E)| := by
    intro n
    rw [h_IBP n]; rw [abs_neg]
  have h_dual_bound : ∀ n,
      |∫ x, w x * diffQuot k (-(hₙ n)) φ.1 x ∂(volume : Measure E)| ≤
        M * (eLpNorm φ.1 2 (volume : Measure E)).toReal := by
    intro n; rw [← h_lhs_eq n]; exact h_lhs_bound n
  have h_abs_convergence :
      Tendsto (fun n =>
          |∫ x, w x * diffQuot k (-(hₙ n)) φ.1 x ∂(volume : Measure E)|)
        atTop
        (𝓝 |∫ x, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
          ∂(volume : Measure E)|) := by
    have := h_convergence.abs
    simpa using this
  have h_lim_le := le_of_tendsto_of_tendsto'
    h_abs_convergence tendsto_const_nhds (fun n => h_dual_bound n)
  exact h_lim_le


omit [NeZero d] in
private lemma abs_smoothTestFunctional_le_lpNorm
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d) {M : ℝ} (hM_nn : 0 ≤ M) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (diffQuot k h w) 2 (volume : Measure E) ≤ ENNReal.ofReal M)
    (φ : smoothCompactlySupportedSubmodule (d := d)) :
    |smoothTestFunctional (d := d) hw_l2 k φ| ≤
      M * ‖smoothCompactlySupportedToLp (d := d) φ‖ := by
  have h := abs_smoothTestFunctional_le (d := d) hw_l2 k hM_nn hh₀ h_bdd φ
  have h_norm_eq :
      ‖smoothCompactlySupportedToLp (d := d) φ‖ =
        (eLpNorm φ.1 2 (volume : Measure E)).toReal := by
    rw [show (smoothCompactlySupportedToLp (d := d) φ : Lp ℝ 2 (volume : Measure E)) =
      (memLp_two_of_smoothCompactlySupported (d := d) φ.2.1 φ.2.2).toLp φ.1 from rfl]
    exact Lp.norm_toLp _ _
  rw [h_norm_eq]
  exact h

private def smoothTestFunctionalExt
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E)) (k : Fin d) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] ℝ :=
  (smoothTestFunctional (d := d) hw_l2 k).extendOfNorm
    (smoothCompactlySupportedToLp (d := d))

omit [NeZero d] in
private lemma opNorm_smoothTestFunctional_ext_le
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d) {M : ℝ} (hM_nn : 0 ≤ M) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (diffQuot k h w) 2 (volume : Measure E) ≤ ENNReal.ofReal M) :
    ‖smoothTestFunctionalExt (d := d) hw_l2 k‖ ≤ M := by
  unfold smoothTestFunctionalExt
  refine LinearMap.opNorm_extendOfNorm_le (denseRange_smoothCompactlySupportedToLp (d := d))
    hM_nn ?_
  intro φ
  exact abs_smoothTestFunctional_le_lpNorm (d := d) hw_l2 k hM_nn hh₀ h_bdd φ

omit [NeZero d] in
private lemma smoothTestFunctional_ext_apply
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d) {M : ℝ} (hM_nn : 0 ≤ M) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (diffQuot k h w) 2 (volume : Measure E) ≤ ENNReal.ofReal M)
    (φ : smoothCompactlySupportedSubmodule (d := d)) :
    smoothTestFunctionalExt (d := d) hw_l2 k
        (smoothCompactlySupportedToLp (d := d) φ) =
      smoothTestFunctional (d := d) hw_l2 k φ := by
  unfold smoothTestFunctionalExt
  refine LinearMap.extendOfNorm_eq (denseRange_smoothCompactlySupportedToLp (d := d))
    ⟨M, ?_⟩ φ
  intro ψ
  exact abs_smoothTestFunctional_le_lpNorm (d := d) hw_l2 k hM_nn hh₀ h_bdd ψ

private def smoothTestFunctionalRiesz
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d) :
    Lp ℝ 2 (volume : Measure E) :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E))).symm
    (smoothTestFunctionalExt (d := d) hw_l2 k)

omit [NeZero d] in
private lemma norm_smoothTestFunctional_riesz
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d) :
    ‖smoothTestFunctionalRiesz (d := d) hw_l2 k‖ =
      ‖smoothTestFunctionalExt (d := d) hw_l2 k‖ := by
  unfold smoothTestFunctionalRiesz
  exact (InnerProductSpace.toDual ℝ
    (Lp ℝ 2 (volume : Measure E))).symm.norm_map _

omit [NeZero d] in
private lemma smoothTestFunctional_ext_eq_inner
    {w : E → ℝ} (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d)
    (f : Lp ℝ 2 (volume : Measure E)) :
    smoothTestFunctionalExt (d := d) hw_l2 k f =
      ⟪smoothTestFunctionalRiesz (d := d) hw_l2 k, f⟫_ℝ := by
  unfold smoothTestFunctionalRiesz
  rw [InnerProductSpace.toDual_symm_apply]

omit [NeZero d] in
theorem hasWeakPartialDeriv_of_diffQuot_uniform_bound_univ
    {w : E → ℝ}
    (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d) {M : ℝ} (hM_nn : 0 ≤ M) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (diffQuot k h w) 2 (volume : Measure E) ≤ ENNReal.ofReal M) :
    ∃ g : E → ℝ,
      MemLp g 2 (volume : Measure E) ∧
      DeGiorgi.HasWeakPartialDeriv (d := d) k g w (Set.univ) ∧
      eLpNorm g 2 (volume : Measure E) ≤ ENNReal.ofReal M := by
  set g_lp : Lp ℝ 2 (volume : Measure E) :=
    smoothTestFunctionalRiesz (d := d) hw_l2 k with hg_lp_def
  refine ⟨⇑g_lp, ?_, ?_, ?_⟩
  · exact Lp.memLp g_lp
  · intro φ hφ_smooth hφ_support _
    rw [setIntegral_univ, setIntegral_univ]
    set φ_cs : smoothCompactlySupportedSubmodule (d := d) := ⟨φ, hφ_smooth, hφ_support⟩
    have h_ext_apply :=
      smoothTestFunctional_ext_apply (d := d) hw_l2 k hM_nn hh₀ h_bdd φ_cs
    have h_ext_inner :=
      smoothTestFunctional_ext_eq_inner (d := d) hw_l2 k
        (smoothCompactlySupportedToLp (d := d) φ_cs)
    have h_func_val :
        smoothTestFunctional (d := d) hw_l2 k φ_cs =
          -∫ x, w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
            ∂(volume : Measure E) := by
      rw [smoothTestFunctional_apply]
    have h_inner_def := L2.inner_def (𝕜 := ℝ) g_lp (smoothCompactlySupportedToLp (d := d) φ_cs)
    have h_coeFn_phi :
        ⇑(smoothCompactlySupportedToLp (d := d) φ_cs) =ᵐ[(volume : Measure E)] φ := by
      simp only [smoothCompactlySupportedToLp_apply]
      exact MemLp.coeFn_toLp _
    have h_int_eq :
        ∫ x, ⟪g_lp x, (smoothCompactlySupportedToLp (d := d) φ_cs) x⟫_ℝ ∂(volume : Measure E) =
          ∫ x, g_lp x * φ x ∂(volume : Measure E) := by
      refine integral_congr_ae ?_
      filter_upwards [h_coeFn_phi] with x hx
      have h_inner_eq :
          ⟪(g_lp x : ℝ), (smoothCompactlySupportedToLp (d := d) φ_cs) x⟫_ℝ =
            (smoothCompactlySupportedToLp (d := d) φ_cs) x * (g_lp x : ℝ) :=
        RCLike.inner_apply (𝕜 := ℝ) (g_lp x) ((smoothCompactlySupportedToLp (d := d) φ_cs) x)
      rw [h_inner_eq, hx]; ring
    have h_chain :
        smoothTestFunctional (d := d) hw_l2 k φ_cs =
          ∫ x, g_lp x * φ x ∂(volume : Measure E) := by
      rw [← h_ext_apply, h_ext_inner, h_inner_def, h_int_eq]
    rw [h_func_val] at h_chain
    linarith [h_chain]
  · have h_norm_eq := norm_smoothTestFunctional_riesz (d := d) hw_l2 k
    have h_op_le := opNorm_smoothTestFunctional_ext_le (d := d)
      hw_l2 k hM_nn hh₀ h_bdd
    have h_g_lp_le : ‖g_lp‖ ≤ M := by
      rw [hg_lp_def]
      rw [h_norm_eq]
      exact h_op_le
    have h_g_lp_nn : 0 ≤ ‖g_lp‖ := norm_nonneg _
    have h_enorm_le : (‖g_lp‖ₑ : ℝ≥0∞) ≤ ENNReal.ofReal M := by
      have hofreal : (‖g_lp‖ₑ : ℝ≥0∞) = ENNReal.ofReal ‖g_lp‖ :=
        (ofReal_norm _).symm
      rw [hofreal]
      exact ENNReal.ofReal_le_ofReal h_g_lp_le
    have h_enorm_eq : ‖g_lp‖ₑ = eLpNorm (⇑g_lp) 2 (volume : Measure E) :=
      Lp.enorm_def g_lp
    rw [← h_enorm_eq]
    exact h_enorm_le

end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotient/WeakLimit.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/SmoothWeakSolutionH2.lean ======
section


noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem uniform_nirenberg_estimate
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u f : E → ℝ}, B.IsSmoothWeakSolution u f →
        (∀ {Ω' : Set E}, IsCompact (closure Ω') →
          MemLp f 2 (volume.restrict Ω')) →
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (η x)^2 *
          ∑ i : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x ^ 2
        ∂(volume : Measure E) ≤
        C * (∫ x in Ω',
              ∑ i : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single i 1)) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    nirenberg_master_inequality_after_young (d := d) B
      hη hη_support hη_range hN h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact
      hh_support_in_Ω' k
  set C : ℝ := (2 / B.lam) * C₀ with hC_def
  have ellipticity_pos : 0 < B.lam := B.ellipticity_pos
  have hC_nn : 0 ≤ C := by
    rw [hC_def]; exact mul_nonneg (by positivity) hC₀_nn
  refine ⟨C, hC_nn, ?_⟩
  intro u f h_weak hf_l2_local h hh hh_le
  set I : ℝ := ∫ x, (η x)^2 *
      ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x ^ 2
    ∂(volume : Measure E) with hI_def
  set R : ℝ := ∫ x in Ω',
      ∑ i : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single i 1)) ^ 2
    ∂(volume : Measure E) +
    ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
    ∫ x in Ω', (f x)^2 ∂(volume : Measure E) with hR_def
  have hY : B.lam * I ≤ (B.lam / 2) * I + C₀ * R := hC₀ h_weak hf_l2_local hh hh_le
  have h_step1 : (B.lam / 2) * I ≤ C₀ * R := by linarith
  have h_two_lam : (0 : ℝ) ≤ 2 / B.lam := by positivity
  have h_mul : (2 / B.lam) * ((B.lam / 2) * I) ≤ (2 / B.lam) * (C₀ * R) :=
    mul_le_mul_of_nonneg_left h_step1 h_two_lam
  have h_simp : (2 / B.lam) * ((B.lam / 2) * I) = I := by field_simp
  rw [h_simp] at h_mul
  have h_assoc : (2 / B.lam) * (C₀ * R) = (2 / B.lam) * C₀ * R := by ring
  rw [h_assoc] at h_mul
  rw [← hC_def] at h_mul
  exact h_mul

omit [NeZero d] in
private lemma contDiff_secondPartialDeriv
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i k : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ
        (fun z : E => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
        (EuclideanSpace.single k 1)) := by
  have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
    hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h_apply_i_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).contDiff
  have h_partial_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    h_apply_i_smooth.comp h_fderiv_smooth
  have h_fderiv_smooth_partial : ContDiff ℝ (⊤ : ℕ∞)
      (fderiv ℝ
        (fun z : E => (fderiv ℝ u z) (EuclideanSpace.single i 1))) :=
    h_partial_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h_apply_k_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single k 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single k (1 : ℝ))).contDiff
  exact h_apply_k_smooth.comp h_fderiv_smooth_partial

omit [NeZero d] in
private lemma hasWeakPartialDeriv_partialDeriv_of_contDiff
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {Ω : Set E} (hΩ : IsOpen Ω)
    (i k : Fin d) :
    DeGiorgi.HasWeakPartialDeriv (d := d) k
      (fun y : E =>
        (fderiv ℝ
          (fun z : E => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
          (EuclideanSpace.single k 1))
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1))
      Ω := by
  have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
    hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h_apply_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).contDiff
  have h_partial_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    h_apply_smooth.comp h_fderiv_smooth
  have h_partial_C1 : ContDiff ℝ 1
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    h_partial_smooth.of_le (by norm_cast)
  exact DeGiorgi.HasWeakPartialDeriv.of_contDiff (d := d) hΩ
    (i := k) (f := fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1))
    h_partial_C1

omit [NeZero d] in
private lemma memLp_two_continuous_compact_closure
    {f : E → ℝ} (hf : Continuous f)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_compact : IsCompact (closure Ω)) :
    MemLp f 2 (volume.restrict Ω) := by
  have h_volume_closure_lt_top : volume (closure Ω) < ⊤ :=
    hΩ_compact.measure_lt_top
  have h_volume_lt_top : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) h_volume_closure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact h_volume_lt_top
  obtain ⟨M, hM⟩ := hΩ_compact.bddAbove_image hf.abs.continuousOn
  have h_aestrong : AEStronglyMeasurable f (volume.restrict Ω) :=
    hf.aestronglyMeasurable
  refine MemLp.of_bound h_aestrong (max M 0) ?_
  rw [ae_restrict_iff' hΩ_open.measurableSet]
  refine Filter.Eventually.of_forall ?_
  intro x hx
  have h_in_closure : x ∈ closure Ω := subset_closure hx
  have h := hM (Set.mem_image_of_mem _ h_in_closure)
  rw [Real.norm_eq_abs]
  exact h.trans (le_max_left _ _)

theorem local_smooth_solution
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {Ω'' : Set E} (hΩ'' : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω''))
    (h_room : Metric.cthickening 2 (closure Ω'') ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u f : E → ℝ}, B.IsSmoothWeakSolution u f →
        (∀ {Ω' : Set E}, IsCompact (closure Ω') →
          MemLp f 2 (volume.restrict Ω')) →
      ∀ i k : Fin d, ∃ g : E → ℝ,
      MemLp g 2 (volume.restrict Ω'') ∧
      DeGiorgi.HasWeakPartialDeriv (d := d) k g
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) Ω'' ∧
      ∃ Ω' : Set E, IsOpen Ω' ∧ closure Ω'' ⊆ Ω' ∧ closure Ω' ⊆ Ω ∧
        IsCompact (closure Ω') ∧
          ∫ x in Ω'', g x ^ 2 ∂(volume : Measure E) ≤
            C * (∫ x in Ω',
                  ∑ j : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single j 1))^2
                ∂(volume : Measure E) +
              ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
              ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  set K : Set E := closure Ω'' with hK_def
  have hK_compact : IsCompact K := hΩ''_compact_closure
  have h_K_in_thick34 : K ⊆ Metric.thickening (3/4) K :=
    Metric.self_subset_thickening (by norm_num) K
  have h_thick34_open : IsOpen (Metric.thickening (3/4 : ℝ) K) :=
    Metric.isOpen_thickening
  obtain ⟨η, hη_smooth, hη_compact, hη_one_nhds, hη_tsupport_in, hη_range,
      N, hN_nn, h_fderiv_eta⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact_with_fderiv_bound
      (K := K) (U := Metric.thickening (3/4) K)
      hK_compact h_thick34_open h_K_in_thick34
  have hη_one_on_K : ∀ x ∈ K, η x = 1 := fun _ hx =>
    hη_one_nhds.self_of_nhdsSet hx
  set Ω' : Set E := Metric.thickening 2 K with hΩ'_def
  have hΩ'_open : IsOpen Ω' := Metric.isOpen_thickening
  have hΩ'_K_subset : K ⊆ Ω' := by
    rw [hΩ'_def]
    exact Metric.self_subset_thickening (by norm_num) K
  have hΩ'_closure_in_cthickening : closure Ω' ⊆ Metric.cthickening 2 K := by
    rw [hΩ'_def]
    exact Metric.closure_thickening_subset_cthickening _ K
  have hΩ'_closure_in_Ω : closure Ω' ⊆ Ω :=
    hΩ'_closure_in_cthickening.trans h_room
  have hΩ'_closure_compact : IsCompact (closure Ω') :=
    hK_compact.cthickening (r := 2) |>.of_isClosed_subset isClosed_closure
      hΩ'_closure_in_cthickening
  have hη_tsupport_in_thick34 : tsupport η ⊆ Metric.cthickening (3/4) K :=
    hη_tsupport_in.trans (Metric.thickening_subset_cthickening _ _)
  have hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ (1 : ℝ) →
      Metric.cthickening |h| (tsupport η) ⊆ Ω' := by
    intro h hh_le
    refine subset_trans (Metric.cthickening_mono hh_le _) ?_
    refine subset_trans (Metric.cthickening_subset_of_subset 1 hη_tsupport_in_thick34) ?_
    refine subset_trans (Metric.cthickening_cthickening_subset (by norm_num) (by norm_num) K) ?_
    rw [hΩ'_def]
    exact Metric.cthickening_subset_thickening' (by norm_num) (by norm_num) K
  have h_uniform : ∀ k' : Fin d, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u f : E → ℝ}, B.IsSmoothWeakSolution u f →
        (∀ {Ω' : Set E}, IsCompact (closure Ω') →
          MemLp f 2 (volume.restrict Ω')) →
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ (1 : ℝ) →
        ∫ x, (η x)^2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k' h
                (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x ^ 2
          ∂(volume : Measure E) ≤
          C * (∫ x in Ω',
                ∑ i : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single i 1)) ^ 2
              ∂(volume : Measure E) +
            ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
            ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) :=
    fun k' => uniform_nirenberg_estimate (d := d) B hη_smooth hη_compact
      hη_range hN_nn h_fderiv_eta hΩ'_open hΩ'_closure_in_Ω hΩ'_closure_compact
      (R₀ := 1) hh_support_in_Ω' k'
  choose Cfun hCfun_nn hCfun using h_uniform
  set C : ℝ := ∑ k' : Fin d, Cfun k' with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    exact Finset.sum_nonneg (fun k' _ => hCfun_nn k')
  have hCfun_le_C : ∀ k' : Fin d, Cfun k' ≤ C := by
    intro k'
    rw [hC_def]
    exact Finset.single_le_sum (f := fun k' => Cfun k')
      (fun k' _ => hCfun_nn k') (Finset.mem_univ k')
  refine ⟨C, hC_nn, ?_⟩
  intro u f h_weak hf_l2_local i k
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := h_weak.1
  set g : E → ℝ := fun y =>
    (fderiv ℝ
      (fun z : E => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
      (EuclideanSpace.single k 1) with hg_def
  have h_weak_partial :
      DeGiorgi.HasWeakPartialDeriv (d := d) k g
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) Ω'' :=
    hasWeakPartialDeriv_partialDeriv_of_contDiff (d := d) hu hΩ'' i k
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_secondPartialDeriv (d := d) hu i k
  have hg_cont : Continuous g := hg_smooth.continuous
  have hg_memLp : MemLp g 2 (volume.restrict Ω'') :=
    memLp_two_continuous_compact_closure (d := d) hg_cont hΩ''
      hΩ''_compact_closure
  set C₀ : ℝ := Cfun k with hC₀_def
  have hC₀_nn : 0 ≤ C₀ := hCfun_nn k
  have hC₀_le_C : C₀ ≤ C := hCfun_le_C k
  refine ⟨g, hg_memLp, h_weak_partial, Ω', hΩ'_open, ?_, hΩ'_closure_in_Ω,
    hΩ'_closure_compact, ?_⟩
  · exact hΩ'_K_subset
  have h_seq : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≠ 0 := by
    intro n
    refine div_ne_zero one_ne_zero ?_
    exact_mod_cast (n + 1).succ_ne_zero
  have h_seq_pos : ∀ n : ℕ, 0 < (1 : ℝ) / (n + 1) := fun n => by positivity
  have h_seq_le_one : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := by
    intro n
    rw [div_le_one (by positivity)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h_seq_abs_le_one : ∀ n : ℕ, |(1 : ℝ) / (n + 1)| ≤ 1 := by
    intro n
    rw [abs_of_pos (h_seq_pos n)]
    exact h_seq_le_one n
  have h_seq_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h_partial_C1 : ∀ j : Fin d, ContDiff ℝ 1
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) := by
    intro j
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
      hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have h_apply_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).contDiff
    exact (h_apply_smooth.comp h_fderiv_smooth).of_le (by norm_cast)
  have h_diffQuot_tendsto : ∀ (j : Fin d) (x : E),
      Tendsto (fun n : ℕ =>
          DifferentialGeometry.Analysis.Sobolev.diffQuot k
            ((1 : ℝ) / (n + 1))
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x)
        atTop
        (𝓝 ((fderiv ℝ
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x)
          (EuclideanSpace.single k 1))) := by
    intro j x
    have h_tendsto_h0 := DifferentialGeometry.Analysis.Sobolev.tendsto_diffQuot_of_contDiff
      (d := d) (h_partial_C1 j) k x
    have h_seq_in_punctured :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h_seq_tendsto, ?_⟩
      refine Filter.Eventually.of_forall ?_
      intro n
      exact h_seq n
    exact h_tendsto_h0.comp h_seq_in_punctured
  have h_pointwise_converges : ∀ x : E,
      Tendsto (fun n : ℕ => ∑ j : Fin d,
          DifferentialGeometry.Analysis.Sobolev.diffQuot k ((1 : ℝ) / (n + 1))
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2)
        atTop
        (𝓝 (∑ j : Fin d, ((fderiv ℝ
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x)
          (EuclideanSpace.single k 1))^2)) := by
    intro x
    refine tendsto_finsetSum Finset.univ ?_
    intro j _
    have h := h_diffQuot_tendsto j x
    exact h.pow 2
  set RHS_real : ℝ := ∫ x in Ω',
      ∑ j : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single j 1))^2
    ∂(volume : Measure E) +
    ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
    ∫ x in Ω', (f x)^2 ∂(volume : Measure E) with hRHS_real_def
  have hRHS_real_nn : 0 ≤ RHS_real := by
    rw [hRHS_real_def]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact integral_nonneg (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · exact integral_nonneg (fun x => sq_nonneg _)
    · exact integral_nonneg (fun x => sq_nonneg _)
  have hC₀_n : ∀ n : ℕ, ∫ x, (η x)^2 *
      ∑ j : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k
        ((1 : ℝ) / (n + 1))
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2
    ∂(volume : Measure E) ≤ C₀ * RHS_real := by
    intro n
    rw [hRHS_real_def]
    exact hCfun k h_weak hf_l2_local (h_seq n) (h_seq_abs_le_one n)
  have h_indicator_le_eta_sq : ∀ x : E,
      (Ω''.indicator (fun _ => (1 : ℝ)) x) ≤ (η x)^2 := by
    intro x
    by_cases hx : x ∈ Ω''
    · have hx_in_K : x ∈ K := by
        rw [hK_def]; exact subset_closure hx
      have hηx : η x = 1 := hη_one_on_K x hx_in_K
      rw [Set.indicator_of_mem hx, hηx]
      norm_num
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  have h_int_Ω''_le_int_eta_sq : ∀ n : ℕ,
      ∫ x in Ω'',
        ∑ j : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k
          ((1 : ℝ) / (n + 1))
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2
        ∂(volume : Measure E) ≤
      ∫ x, (η x)^2 *
        ∑ j : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k
          ((1 : ℝ) / (n + 1))
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2
        ∂(volume : Measure E) := by
    intro n
    have h_q_nn : ∀ x : E, 0 ≤ ∑ j : Fin d,
        DifferentialGeometry.Analysis.Sobolev.diffQuot k
          ((1 : ℝ) / (n + 1))
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2 :=
      fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [show (∫ x in Ω'',
        ∑ j : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k
          ((1 : ℝ) / (n + 1))
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2
        ∂(volume : Measure E)) =
      ∫ x, Ω''.indicator (fun y =>
          ∑ j : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k
            ((1 : ℝ) / (n + 1))
            (fun z : E => (fderiv ℝ u z) (EuclideanSpace.single j 1)) y ^ 2)
        x ∂(volume : Measure E) from
        (integral_indicator hΩ''.measurableSet).symm]
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · refine Filter.Eventually.of_forall ?_
      intro x
      by_cases hx : x ∈ Ω''
      · rw [Set.indicator_of_mem hx]
        exact h_q_nn x
      · rw [Set.indicator_of_notMem hx]
        exact le_refl 0
    · have h_eta_sq_cont : Continuous (fun x : E => (η x)^2) :=
        hη_smooth.continuous.pow 2
      have h_q_n_cont : Continuous (fun x : E => ∑ j : Fin d,
          DifferentialGeometry.Analysis.Sobolev.diffQuot k
            ((1 : ℝ) / (n + 1))
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2) := by
        refine continuous_finsetSum Finset.univ ?_
        intro j _
        have h_partial_smooth_j : ContDiff ℝ (⊤ : ℕ∞)
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) := by
          have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
            hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          have h_apply_smooth : ContDiff ℝ (⊤ : ℕ∞)
              (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single j 1)) :=
            (ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single j (1 : ℝ))).contDiff
          exact h_apply_smooth.comp h_fderiv_smooth
        have h_diffQuot_cont : Continuous
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k
              ((1 : ℝ) / (n + 1))
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1))) :=
          DifferentialGeometry.Analysis.Sobolev.continuous_diffQuot_of_continuous
            (d := d) k _ h_partial_smooth_j.continuous
        exact h_diffQuot_cont.pow 2
      have h_prod_cont : Continuous (fun x : E => (η x)^2 *
          ∑ j : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k
            ((1 : ℝ) / (n + 1))
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2) :=
        h_eta_sq_cont.mul h_q_n_cont
      have h_prod_support : HasCompactSupport (fun x : E => (η x)^2 *
          ∑ j : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k
            ((1 : ℝ) / (n + 1))
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2) := by
        have h_eta_sq_support : HasCompactSupport (fun x : E => (η x)^2) := by
          have heq : (fun x : E => η x ^ 2) = (fun x : E => η x * η x) := by
            funext x; ring
          rw [heq]
          exact hη_compact.mul_right
        exact h_eta_sq_support.mul_right
      exact h_prod_cont.integrable_of_hasCompactSupport h_prod_support
    · refine Filter.Eventually.of_forall ?_
      intro x
      by_cases hx : x ∈ Ω''
      · have hx_in_K : x ∈ K := subset_closure hx
        have hηx : η x = 1 := hη_one_on_K x hx_in_K
        rw [Set.indicator_of_mem hx]
        have h1 : (η x) ^ 2 * (∑ j : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k ((1 : ℝ) / (n + 1))
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2) =
            ∑ j : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k ((1 : ℝ) / (n + 1))
                (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2 := by
          rw [hηx]; ring
        linarith [h1, h_q_nn x]
      · rw [Set.indicator_of_notMem hx]
        refine mul_nonneg (sq_nonneg _) (h_q_nn x)
  have h_int_Ω''_q_n_bound : ∀ n : ℕ,
      ∫ x in Ω'',
        ∑ j : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k
          ((1 : ℝ) / (n + 1))
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2
        ∂(volume : Measure E) ≤ C₀ * RHS_real :=
    fun n => (h_int_Ω''_le_int_eta_sq n).trans (hC₀_n n)
  set q : E → ℝ := fun x => ∑ j : Fin d, ((fderiv ℝ
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x)
      (EuclideanSpace.single k 1))^2 with hq_def
  set q_n : ℕ → E → ℝ := fun n x => ∑ j : Fin d,
      DifferentialGeometry.Analysis.Sobolev.diffQuot k
        ((1 : ℝ) / (n + 1))
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x ^ 2
    with hq_n_def
  have hq_nn : ∀ x : E, 0 ≤ q x :=
    fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hq_n_nn : ∀ n x, 0 ≤ q_n n x :=
    fun n x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h_q_n_tendsto_q : ∀ x : E, Tendsto (fun n => q_n n x) atTop (𝓝 (q x)) := by
    intro x
    have h := h_pointwise_converges x
    rw [hq_n_def, hq_def]
    exact h
  have h_lint_q_n_bound : ∀ n : ℕ,
      ∫⁻ x in Ω'', ENNReal.ofReal (q_n n x) ∂(volume : Measure E) ≤
        ENNReal.ofReal (C₀ * RHS_real) := by
    intro n
    have h_int_le : ∫ x in Ω'', q_n n x ∂(volume : Measure E) ≤ C₀ * RHS_real :=
      h_int_Ω''_q_n_bound n
    have h_q_n_nn_ae : 0 ≤ᵐ[volume.restrict Ω''] q_n n :=
      Filter.Eventually.of_forall (hq_n_nn n)
    have h_q_n_int : Integrable (q_n n) (volume.restrict Ω'') := by
      have hq_n_cont : Continuous (q_n n) := by
        rw [hq_n_def]
        refine continuous_finsetSum Finset.univ ?_
        intro j _
        have h_partial_smooth_j : ContDiff ℝ (⊤ : ℕ∞)
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) := by
          have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
            hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          have h_apply_smooth : ContDiff ℝ (⊤ : ℕ∞)
              (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single j 1)) :=
            (ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single j (1 : ℝ))).contDiff
          exact h_apply_smooth.comp h_fderiv_smooth
        have h_dq_cont : Continuous
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k
              ((1 : ℝ) / (n + 1))
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1))) :=
          DifferentialGeometry.Analysis.Sobolev.continuous_diffQuot_of_continuous
            (d := d) k _ h_partial_smooth_j.continuous
        exact h_dq_cont.pow 2
      have h_volume_lt_top : volume Ω'' < ⊤ :=
        lt_of_le_of_lt (measure_mono subset_closure)
          hΩ''_compact_closure.measure_lt_top
      have : IsFiniteMeasure (volume.restrict Ω'') := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact h_volume_lt_top
      obtain ⟨M, hM⟩ := hΩ''_compact_closure.bddAbove_image hq_n_cont.abs.continuousOn
      have h_q_n_bound : ∀ x ∈ closure Ω'', |q_n n x| ≤ max M 0 := by
        intro x hx
        have h := hM (Set.mem_image_of_mem _ hx)
        exact h.trans (le_max_left _ _)
      refine MemLp.integrable (le_refl 1) ?_
      refine MemLp.of_bound hq_n_cont.aestronglyMeasurable (max M 0) ?_
      rw [ae_restrict_iff' hΩ''.measurableSet]
      refine Filter.Eventually.of_forall ?_
      intro x hx
      have h_in_closure : x ∈ closure Ω'' := subset_closure hx
      rw [Real.norm_eq_abs]
      exact h_q_n_bound x h_in_closure
    have h_int_eq :
        ∫⁻ x in Ω'', ENNReal.ofReal (q_n n x) ∂(volume : Measure E) =
          ENNReal.ofReal (∫ x in Ω'', q_n n x ∂(volume : Measure E)) :=
      ofReal_integral_eq_lintegral_ofReal h_q_n_int h_q_n_nn_ae |>.symm
    rw [h_int_eq]
    exact ENNReal.ofReal_le_ofReal h_int_le
  have hq_n_meas : ∀ n : ℕ, Measurable (fun x : E => ENNReal.ofReal (q_n n x)) := by
    intro n
    have hq_n_cont : Continuous (q_n n) := by
      rw [hq_n_def]
      refine continuous_finsetSum Finset.univ ?_
      intro j _
      have h_partial_smooth_j : ContDiff ℝ (⊤ : ℕ∞)
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) := by
        have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
          hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        have h_apply_smooth : ContDiff ℝ (⊤ : ℕ∞)
            (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single j 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single j (1 : ℝ))).contDiff
        exact h_apply_smooth.comp h_fderiv_smooth
      have h_dq_cont : Continuous
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k
            ((1 : ℝ) / (n + 1))
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1))) :=
        DifferentialGeometry.Analysis.Sobolev.continuous_diffQuot_of_continuous
          (d := d) k _ h_partial_smooth_j.continuous
      exact h_dq_cont.pow 2
    exact ENNReal.measurable_ofReal.comp hq_n_cont.measurable
  have h_ofReal_tendsto : ∀ x : E, Tendsto (fun n => ENNReal.ofReal (q_n n x))
      atTop (𝓝 (ENNReal.ofReal (q x))) := by
    intro x
    exact ENNReal.tendsto_ofReal (h_q_n_tendsto_q x)
  have h_liminf_eq : ∀ x : E,
      liminf (fun n => ENNReal.ofReal (q_n n x)) atTop = ENNReal.ofReal (q x) := by
    intro x
    exact (h_ofReal_tendsto x).liminf_eq
  have h_lint_q_eq_liminf :
      ∫⁻ x in Ω'', ENNReal.ofReal (q x) ∂(volume : Measure E) =
        ∫⁻ x in Ω'', liminf (fun n => ENNReal.ofReal (q_n n x)) atTop
          ∂(volume : Measure E) := by
    refine lintegral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    exact (h_liminf_eq x).symm
  have h_fatou : ∫⁻ x in Ω'', liminf (fun n => ENNReal.ofReal (q_n n x)) atTop
        ∂(volume : Measure E) ≤
      liminf (fun n => ∫⁻ x in Ω'', ENNReal.ofReal (q_n n x)
          ∂(volume : Measure E)) atTop :=
    lintegral_liminf_le (fun n => hq_n_meas n)
  have h_liminf_bound :
      liminf (fun n => ∫⁻ x in Ω'', ENNReal.ofReal (q_n n x)
          ∂(volume : Measure E)) atTop ≤ ENNReal.ofReal (C₀ * RHS_real) := by
    refine liminf_le_of_frequently_le' ?_
    exact Filter.Eventually.frequently
      (Filter.Eventually.of_forall h_lint_q_n_bound)
  have h_lint_q_bound : ∫⁻ x in Ω'', ENNReal.ofReal (q x)
        ∂(volume : Measure E) ≤ ENNReal.ofReal (C₀ * RHS_real) := by
    rw [h_lint_q_eq_liminf]
    exact h_fatou.trans h_liminf_bound
  have h_g_sq_le_q : ∀ x : E, g x ^ 2 ≤ q x := by
    intro x
    rw [hq_def, hg_def]
    refine Finset.single_le_sum (f := fun j : Fin d =>
        ((fderiv ℝ
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x)
        (EuclideanSpace.single k 1))^2) ?_ (Finset.mem_univ i)
    intro j _
    exact sq_nonneg _
  have h_lint_g_sq_le : ∫⁻ x in Ω'', ENNReal.ofReal (g x ^ 2)
        ∂(volume : Measure E) ≤ ENNReal.ofReal (C₀ * RHS_real) := by
    refine le_trans ?_ h_lint_q_bound
    have hq_cont : Continuous q := by
      rw [hq_def]
      refine continuous_finsetSum Finset.univ ?_
      intro j _
      exact (contDiff_secondPartialDeriv (d := d) hu j k).continuous.pow 2
    have hq_meas : Measurable (fun x : E => ENNReal.ofReal (q x)) :=
      ENNReal.measurable_ofReal.comp hq_cont.measurable
    refine setLIntegral_mono_ae hq_meas.aemeasurable ?_
    refine Filter.Eventually.of_forall ?_
    intro x _
    exact ENNReal.ofReal_le_ofReal (h_g_sq_le_q x)
  have hg_sq_nn : ∀ x : E, 0 ≤ g x ^ 2 := fun x => sq_nonneg _
  have hg_sq_int : Integrable (fun x => g x ^ 2) (volume.restrict Ω'') := by
    have h_g_sq_cont : Continuous (fun x : E => g x ^ 2) := hg_cont.pow 2
    have h_volume_lt_top : volume Ω'' < ⊤ :=
      lt_of_le_of_lt (measure_mono subset_closure)
        hΩ''_compact_closure.measure_lt_top
    have : IsFiniteMeasure (volume.restrict Ω'') := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact h_volume_lt_top
    obtain ⟨M, hM⟩ := hΩ''_compact_closure.bddAbove_image h_g_sq_cont.abs.continuousOn
    have h_bound : ∀ x ∈ closure Ω'', |g x ^ 2| ≤ max M 0 := by
      intro x hx
      have h := hM (Set.mem_image_of_mem _ hx)
      exact h.trans (le_max_left _ _)
    refine MemLp.integrable (le_refl 1) ?_
    refine MemLp.of_bound h_g_sq_cont.aestronglyMeasurable (max M 0) ?_
    rw [ae_restrict_iff' hΩ''.measurableSet]
    refine Filter.Eventually.of_forall ?_
    intro x hx
    have h_in_closure : x ∈ closure Ω'' := subset_closure hx
    rw [Real.norm_eq_abs]
    exact h_bound x h_in_closure
  have hg_sq_nn_ae : 0 ≤ᵐ[volume.restrict Ω''] (fun x => g x ^ 2) :=
    Filter.Eventually.of_forall hg_sq_nn
  have h_int_eq : ∫⁻ x in Ω'', ENNReal.ofReal (g x ^ 2)
        ∂(volume : Measure E) =
      ENNReal.ofReal (∫ x in Ω'', g x ^ 2 ∂(volume : Measure E)) :=
    ofReal_integral_eq_lintegral_ofReal hg_sq_int hg_sq_nn_ae |>.symm
  rw [h_int_eq] at h_lint_g_sq_le
  have hC₀_RHS_nn : 0 ≤ C₀ * RHS_real := mul_nonneg hC₀_nn hRHS_real_nn
  have h_int_le_C₀ : ∫ x in Ω'', g x ^ 2 ∂(volume : Measure E) ≤ C₀ * RHS_real :=
    (ENNReal.ofReal_le_ofReal_iff hC₀_RHS_nn).mp h_lint_g_sq_le
  exact h_int_le_C₀.trans (mul_le_mul_of_nonneg_right hC₀_le_C hRHS_real_nn)

end DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/SmoothWeakSolutionH2.lean ======
