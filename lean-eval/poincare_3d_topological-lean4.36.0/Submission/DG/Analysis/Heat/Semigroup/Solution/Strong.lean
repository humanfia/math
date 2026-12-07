-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/HilbertBasis.lean, DifferentialGeometry/Analysis/Heat/Smoothing/Regularity/ClosedManifold.lean, DifferentialGeometry/Analysis/Heat/Semigroup/Solution/Duhamel.lean, DifferentialGeometry/Analysis/Heat/Semigroup/Solution/MildEquation.lean, DifferentialGeometry/Analysis/Heat/Semigroup/Solution/Strong.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Submission.DG.Analysis.Heat.Smoothing.Regularity.SmoothRepresentative
import Submission.DG.Analysis.Heat.Smoothing.Spectral.IteratedDomain
import Submission.DG.Analysis.Heat.Semigroup.Generator
import Submission.DG.Analysis.Elliptic.Regularity.LaplacianDomain.Powers.Regularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.Heat.Semigroup.SpectralBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/HilbertBasis.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X]

theorem hasDerivAt_of_inner_hilbertBasis
    (b : HilbertBasis ι ℝ X)
    {u v : ℝ → X} {J : Set ℝ}
    (hJ : IsOpen J) (hv : ContinuousOn v J)
    (hinner : ∀ t ∈ J, ∀ i : ι,
      HasDerivAt (fun s : ℝ => ⟪b i, u s⟫_ℝ) ⟪b i, v t⟫_ℝ t)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt u (v t) t := by
  obtain ⟨a, c, htac, hac_mem, hac⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (hJ.mem_nhds ht)
  have hat : a ≤ t := htac.1
  let primitive : ℝ → X := fun s => u a + ∫ r in a..s, v r
  have hv_at : ContinuousAt v t := hv.continuousAt (hJ.mem_nhds ht)
  have hv_int : IntervalIntegrable v volume a t := by
    exact (hv.mono (fun r hr => hac (by
      rw [uIcc_of_le hat] at hr
      exact ⟨hr.1, hr.2.trans htac.2⟩))).intervalIntegrable
  have hprimitive : HasDerivAt primitive (v t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right hv_int
      (ContinuousOn.stronglyMeasurableAtFilter hJ hv t ht) hv_at).const_add (u a)
  have heq : u =ᶠ[nhds t] primitive := by
    filter_upwards [hac_mem] with s hs
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    change ⟪b i, u s⟫_ℝ = ⟪b i, u a + ∫ r in a..s, v r⟫_ℝ
    rw [inner_add_right]
    let ℓ : X →L[ℝ] ℝ := innerSL (𝕜 := ℝ) (E := X) (b i)
    have hvs : ContinuousOn v (uIcc a s) := by
      exact hv.mono (fun r hr => hac (by
        have hs' : s ∈ Icc a c := hs
        rw [uIcc_of_le hs'.1] at hr
        exact ⟨hr.1, hr.2.trans hs'.2⟩))
    have hv_inner : ContinuousOn (fun r : ℝ => ⟪b i, v r⟫_ℝ) (uIcc a s) := by
      exact ℓ.continuous.comp_continuousOn hvs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hinner r (hac (by
        have hs' : s ∈ Icc a c := hs
        rw [uIcc_of_le hs'.1] at hr
        exact ⟨hr.1, hr.2.trans hs'.2⟩)) i)
      hv_inner.intervalIntegrable
    have hcomm : ⟪b i, ∫ r in a..s, v r⟫_ℝ =
        ∫ r in a..s, ⟪b i, v r⟫_ℝ := by
      exact (ℓ.intervalIntegral_comp_comm hvs.intervalIntegrable).symm
    rw [hcomm, hftc]
    abel
  exact hprimitive.congr_of_eventuallyEq heq

end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/HilbertBasis.lean ======

-- ====== begin DifferentialGeometry/Analysis/Heat/Smoothing/Regularity/ClosedManifold.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem heatSemigroup_memWkpChart
    (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (k : ℕ) :
    MemWkpChart (I := I) (M := M) k 2
      (((heatSemigroup (I := I) (M := M) g t u_0 :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ)) := by
  obtain ⟨u_h, hu_h_mem, hu_h_eq⟩ :=
    heatSemigroup_mem_laplacianDomainPow_all
      (I := I) (M := M) g ht u_0 k
  have h_regularity :=
    memWkpChart_two_k_of_laplacianDomainPow
      (I := I) (M := M) g k hu_h_mem
  have h_coe : ((H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =
      ((heatSemigroup (I := I) (M := M) g t u_0 :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
    rw [hu_h_eq]
  rw [h_coe] at h_regularity
  intro α
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.le_of_le
    (by omega : k ≤ 2 * k) (h_regularity α)

theorem heatSemigroup_smooth_representative_of_closed
    (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∃ u_smooth : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ u_smooth ∧
      ((heatSemigroup (I := I) (M := M) g t u_0 :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g] u_smooth := by
  apply heatSemigroup_smooth_representative
    (I := I) (M := M) g u_0
  intro k
  exact heatSemigroup_memWkpChart
    (I := I) (M := M) (k := 2 * k) g ht u_0

theorem heatPower_smooth_representative_of_closed
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∃ u_smooth : SmoothScalar g,
      ((heatPower (I := I) (M := M) g k t u_0 :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g] u_smooth.toFun := by
  have hhalf : 0 < t / 2 := half_pos ht
  obtain ⟨u_smooth, hu_smooth, hu_ae⟩ :=
    heatSemigroup_smooth_representative_of_closed
      (I := I) (M := M) g hhalf
      (heatPower (I := I) (M := M) g k (t / 2) u_0)
  refine ⟨⟨u_smooth, hu_smooth⟩, ?_⟩
  have hfactor :
      heatSemigroup (I := I) (M := M) g (t / 2)
          (heatPower (I := I) (M := M) g k (t / 2) u_0) =
        heatPower (I := I) (M := M) g k t u_0 := by
    have hcomp := heatSemigroup_comp_heatPower
      (I := I) (M := M) g k (t := t / 2) hhalf (s := t / 2) hhalf.le
    have happ := congrArg (fun A :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) => A u_0) hcomp
    simpa [ContinuousLinearMap.comp_apply] using happ
  rw [← hfactor]
  exact hu_ae

theorem heatSemigroup_has_smooth_generator_representative_of_closed
    (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∃ u_smooth du_smooth : SmoothScalar g,
      smoothToLp (I := I) (M := M) g u_smooth =
        heatSemigroup (I := I) (M := M) g t u_0 ∧
      smoothToLp (I := I) (M := M) g du_smooth =
        -(heatPower (I := I) (M := M) g 1 t u_0) ∧
      HasDerivAt (fun s : ℝ => heatSemigroup (I := I) (M := M) g s u_0)
        (smoothToLp (I := I) (M := M) g du_smooth) t ∧
      u_smooth.laplacian = du_smooth := by
  obtain ⟨u_fun, hu_smooth, hu_ae⟩ :=
    heatSemigroup_smooth_representative_of_closed
      (I := I) (M := M) g ht u_0
  let u_smooth : SmoothScalar g := ⟨u_fun, hu_smooth⟩
  have hu_lp : smoothToLp (I := I) (M := M) g u_smooth =
      heatSemigroup (I := I) (M := M) g t u_0 := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp u_smooth.memLp_two).trans hu_ae.symm
  obtain ⟨w_smooth, hw_ae⟩ :=
    heatPower_smooth_representative_of_closed
      (I := I) (M := M) g 1 ht u_0
  have hw_lp : smoothToLp (I := I) (M := M) g w_smooth =
      heatPower (I := I) (M := M) g 1 t u_0 := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp w_smooth.memLp_two).trans hw_ae.symm
  let du_smooth : SmoothScalar g := -w_smooth
  have hdu_lp : smoothToLp (I := I) (M := M) g du_smooth =
      -(heatPower (I := I) (M := M) g 1 t u_0) := by
    rw [show du_smooth = -w_smooth from rfl,
      map_neg, hw_lp]
  let u_dom : laplacianDomain (I := I) (M := M) g :=
    ⟨smoothToH1Compl (I := I) (M := M) g u_smooth,
      smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u_smooth⟩
  let heat_dom : laplacianDomain (I := I) (M := M) g :=
    ⟨heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0,
      heatSemigroupExplicitLift_zero_mem_laplacianDomain
        (I := I) (M := M) g t u_0⟩
  have hu_dom_lp : H1ComplToLp (I := I) (M := M) g (u_dom : H1Compl g) =
      heatSemigroup (I := I) (M := M) g t u_0 := by
    change H1ComplToLp (I := I) (M := M) g
      (smoothToH1Compl (I := I) (M := M) g u_smooth) = _
    rw [H1ComplToLp_smoothToH1Compl, hu_lp]
  have hheat_dom_lp : H1ComplToLp (I := I) (M := M) g (heat_dom : H1Compl g) =
      heatSemigroup (I := I) (M := M) g t u_0 := by
    exact H1ComplToLp_heatSemigroupExplicitLift
      (I := I) (M := M) g 0 ht u_0
  have hdom : u_dom = heat_dom := by
    apply Subtype.ext
    exact H1ComplToLp_injective_on_laplacianDomain
      (I := I) (M := M) g (hu_dom_lp.trans hheat_dom_lp.symm)
  have hu_laplacian :
      laplacianOp (I := I) (M := M) g u_dom =
        -(heatPower (I := I) (M := M) g 1 t u_0) := by
    rw [hdom]
    exact laplacianOp_heatSemigroupExplicitLift_zero_eq_neg_heatPower_one
      (I := I) (M := M) g ht u_0
  have hlaplacian_lp :
      smoothToLp (I := I) (M := M) g u_smooth.laplacian =
        smoothToLp (I := I) (M := M) g du_smooth := by
    rw [hdu_lp, ← hu_laplacian]
    exact (laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian
      (I := I) (M := M) u_smooth).symm
  have hlaplacian : u_smooth.laplacian = du_smooth :=
    smoothToLp_injective (I := I) (M := M) g hlaplacian_lp
  have hderiv := hasDerivAt_heatSemigroup_eq_laplacianOp
    (I := I) (M := M) g ht u_0
  rw [laplacianOp_heatSemigroupExplicitLift_zero_eq_neg_heatPower_one
    (I := I) (M := M) g ht u_0, ← hdu_lp] at hderiv
  exact ⟨u_smooth, du_smooth, hu_lp, hdu_lp, hderiv, hlaplacian⟩

theorem heatSemigroup_smooth_in_space_and_time
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (∀ t : ℝ, 0 < t →
      ∃ u_smooth_t : M → ℝ,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ u_smooth_t ∧
        ((heatSemigroup (I := I) (M := M) g t u_0 :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
            riemannianVolumeMeasure (I := I) (M := M) g] u_smooth_t) ∧
    ContDiffOn ℝ ∞
      (fun t : ℝ =>
        (heatSemigroup (I := I) (M := M) g t u_0 :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)))
      (Set.Ioi (0 : ℝ)) := by
  apply heatSemigroup_smooth_in_space_and_time_of_iterated_regularity
    (I := I) (M := M) g u_0
  intro t ht k
  exact heatSemigroup_memWkpChart
    (I := I) (M := M) (k := 2 * k) g ht u_0

end HeatEquation
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Heat/Smoothing/Regularity/ClosedManifold.lean ======

-- ====== begin DifferentialGeometry/Analysis/Heat/Semigroup/Solution/Duhamel.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private lemma norm_heatSemigroup_sub_le_heatSemigroup_diff
    (g : SmoothRiemannianMetric I M)
    {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀)
    (v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ‖heatSemigroup (I := I) (M := M) g t v -
        heatSemigroup (I := I) (M := M) g t₀ v‖ ≤
      ‖heatSemigroup (I := I) (M := M) g |t - t₀| v - v‖ := by
  rcases le_or_gt t₀ t with h | h
  · have h_diff_nn : 0 ≤ t - t₀ := sub_nonneg.mpr h
    have h_abs : |t - t₀| = t - t₀ := abs_of_nonneg h_diff_nn
    have h_law :
        heatSemigroup (I := I) (M := M) g t =
          (heatSemigroup (I := I) (M := M) g t₀).comp
            (heatSemigroup (I := I) (M := M) g (t - t₀)) := by
      have h_add := heatSemigroup_add (I := I) (M := M) g ht₀ h_diff_nn
      have h_eq : t₀ + (t - t₀) = t := by ring
      rw [h_eq] at h_add
      exact h_add
    have h_apply :
        heatSemigroup (I := I) (M := M) g t v =
          heatSemigroup (I := I) (M := M) g t₀
            (heatSemigroup (I := I) (M := M) g (t - t₀) v) := by
      rw [h_law]; rfl
    rw [h_apply]
    have h_sub_eq :
        heatSemigroup (I := I) (M := M) g t₀
            (heatSemigroup (I := I) (M := M) g (t - t₀) v) -
          heatSemigroup (I := I) (M := M) g t₀ v =
        heatSemigroup (I := I) (M := M) g t₀
          (heatSemigroup (I := I) (M := M) g (t - t₀) v - v) := by
      rw [← (heatSemigroup (I := I) (M := M) g t₀).map_sub]
    rw [h_sub_eq]
    have h_norm_le :
        ‖heatSemigroup (I := I) (M := M) g t₀
            (heatSemigroup (I := I) (M := M) g (t - t₀) v - v)‖ ≤
          ‖heatSemigroup (I := I) (M := M) g t₀‖ *
            ‖heatSemigroup (I := I) (M := M) g (t - t₀) v - v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h_op_le_one :
        ‖heatSemigroup (I := I) (M := M) g t₀‖ ≤ 1 :=
      heatSemigroup_opNorm_le_one (I := I) (M := M) g ht₀
    have h_norm_nn :
        0 ≤ ‖heatSemigroup (I := I) (M := M) g (t - t₀) v - v‖ := norm_nonneg _
    calc ‖heatSemigroup (I := I) (M := M) g t₀
              (heatSemigroup (I := I) (M := M) g (t - t₀) v - v)‖
        ≤ ‖heatSemigroup (I := I) (M := M) g t₀‖ *
            ‖heatSemigroup (I := I) (M := M) g (t - t₀) v - v‖ := h_norm_le
      _ ≤ 1 * ‖heatSemigroup (I := I) (M := M) g (t - t₀) v - v‖ := by
            exact mul_le_mul_of_nonneg_right h_op_le_one h_norm_nn
      _ = ‖heatSemigroup (I := I) (M := M) g (t - t₀) v - v‖ := one_mul _
      _ = ‖heatSemigroup (I := I) (M := M) g |t - t₀| v - v‖ := by rw [h_abs]
  · have h_diff_nn : 0 ≤ t₀ - t := sub_nonneg.mpr h.le
    have h_abs : |t - t₀| = t₀ - t := by
      rw [abs_sub_comm, abs_of_nonneg h_diff_nn]
    have h_law :
        heatSemigroup (I := I) (M := M) g t₀ =
          (heatSemigroup (I := I) (M := M) g t).comp
            (heatSemigroup (I := I) (M := M) g (t₀ - t)) := by
      have h_add := heatSemigroup_add (I := I) (M := M) g ht h_diff_nn
      have h_eq : t + (t₀ - t) = t₀ := by ring
      rw [h_eq] at h_add
      exact h_add
    have h_apply :
        heatSemigroup (I := I) (M := M) g t₀ v =
          heatSemigroup (I := I) (M := M) g t
            (heatSemigroup (I := I) (M := M) g (t₀ - t) v) := by
      rw [h_law]; rfl
    rw [h_apply]
    have h_sub_eq :
        heatSemigroup (I := I) (M := M) g t v -
          heatSemigroup (I := I) (M := M) g t
            (heatSemigroup (I := I) (M := M) g (t₀ - t) v) =
        heatSemigroup (I := I) (M := M) g t
          (v - heatSemigroup (I := I) (M := M) g (t₀ - t) v) := by
      rw [← (heatSemigroup (I := I) (M := M) g t).map_sub]
    rw [h_sub_eq]
    have h_norm_le :
        ‖heatSemigroup (I := I) (M := M) g t
            (v - heatSemigroup (I := I) (M := M) g (t₀ - t) v)‖ ≤
          ‖heatSemigroup (I := I) (M := M) g t‖ *
            ‖v - heatSemigroup (I := I) (M := M) g (t₀ - t) v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h_op_le_one :
        ‖heatSemigroup (I := I) (M := M) g t‖ ≤ 1 :=
      heatSemigroup_opNorm_le_one (I := I) (M := M) g ht
    have h_norm_nn :
        0 ≤ ‖v - heatSemigroup (I := I) (M := M) g (t₀ - t) v‖ := norm_nonneg _
    have h_norm_swap :
        ‖v - heatSemigroup (I := I) (M := M) g (t₀ - t) v‖ =
          ‖heatSemigroup (I := I) (M := M) g (t₀ - t) v - v‖ := by
      rw [norm_sub_rev]
    calc ‖heatSemigroup (I := I) (M := M) g t
              (v - heatSemigroup (I := I) (M := M) g (t₀ - t) v)‖
        ≤ ‖heatSemigroup (I := I) (M := M) g t‖ *
            ‖v - heatSemigroup (I := I) (M := M) g (t₀ - t) v‖ := h_norm_le
      _ ≤ 1 * ‖v - heatSemigroup (I := I) (M := M) g (t₀ - t) v‖ := by
            exact mul_le_mul_of_nonneg_right h_op_le_one h_norm_nn
      _ = ‖heatSemigroup (I := I) (M := M) g (t₀ - t) v - v‖ := by
            rw [one_mul, h_norm_swap]
      _ = ‖heatSemigroup (I := I) (M := M) g |t - t₀| v - v‖ := by rw [h_abs]

theorem heatSemigroup_continuous_at_pos
    (g : SmoothRiemannianMetric I M) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Filter.Tendsto (fun t : ℝ => heatSemigroup (I := I) (M := M) g t v)
        (𝓝 t₀) (𝓝 (heatSemigroup (I := I) (M := M) g t₀ v)) := by
  rw [show (𝓝 (heatSemigroup (I := I) (M := M) g t₀ v)) =
      𝓝 (0 + heatSemigroup (I := I) (M := M) g t₀ v) by rw [zero_add]]
  have h_diff_to_zero :
      Tendsto (fun t : ℝ =>
          heatSemigroup (I := I) (M := M) g t v -
            heatSemigroup (I := I) (M := M) g t₀ v) (𝓝 t₀) (𝓝 0) := by
    have h_pos_nhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t₀ := Ioi_mem_nhds ht₀
    have h_bound_event : ∀ᶠ t : ℝ in 𝓝 t₀,
        ‖heatSemigroup (I := I) (M := M) g t v -
            heatSemigroup (I := I) (M := M) g t₀ v‖ ≤
          ‖heatSemigroup (I := I) (M := M) g |t - t₀| v - v‖ := by
      filter_upwards [h_pos_nhds] with t ht_pos
      exact norm_heatSemigroup_sub_le_heatSemigroup_diff
        (I := I) (M := M) g (le_of_lt ht_pos) ht₀.le v
    have h_abs_to_zero : Tendsto (fun t : ℝ => |t - t₀|) (𝓝 t₀) (𝓝 0) := by
      have h_sub : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 (0 : ℝ)) := by
        have : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 (t₀ - t₀)) :=
          Filter.Tendsto.sub tendsto_id tendsto_const_nhds
        simpa using this
      have := h_sub.abs
      simpa using this
    have h_abs_to_zero_within :
        Tendsto (fun t : ℝ => |t - t₀|) (𝓝 t₀) (𝓝[≥] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h_abs_to_zero, ?_⟩
      exact Eventually.of_forall (fun t => Set.mem_Ici.mpr (abs_nonneg _))
    have h_strong :=
      heatSemigroup_continuous_at_zero (I := I) (M := M) g v
    have h_compose :
        Tendsto (fun t : ℝ =>
            heatSemigroup (I := I) (M := M) g |t - t₀| v) (𝓝 t₀) (𝓝 v) :=
      h_strong.comp h_abs_to_zero_within
    have h_diff_to_zero' :
        Tendsto (fun t : ℝ =>
            heatSemigroup (I := I) (M := M) g |t - t₀| v - v)
            (𝓝 t₀) (𝓝 0) := by
      have := h_compose.sub (tendsto_const_nhds (x := v))
      simpa using this
    have h_norm_to_zero :
        Tendsto (fun t : ℝ =>
            ‖heatSemigroup (I := I) (M := M) g |t - t₀| v - v‖)
            (𝓝 t₀) (𝓝 0) := by
      have := h_diff_to_zero'.norm
      simpa using this
    exact squeeze_zero_norm' h_bound_event h_norm_to_zero
  have h_added := h_diff_to_zero.add (tendsto_const_nhds
    (x := heatSemigroup (I := I) (M := M) g t₀ v))
  simpa using h_added

theorem heatSemigroup_continuous_on_nonneg
    (g : SmoothRiemannianMetric I M)
    (v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ContinuousOn (fun t : ℝ => heatSemigroup (I := I) (M := M) g t v)
        (Set.Ici (0 : ℝ)) := by
  intro t₀ ht₀
  rcases lt_or_eq_of_le (Set.mem_Ici.mp ht₀) with ht_pos | ht_eq
  · have h := heatSemigroup_continuous_at_pos (I := I) (M := M) g ht_pos v
    exact h.mono_left nhdsWithin_le_nhds
  · subst ht_eq
    have h := heatSemigroup_continuous_at_zero (I := I) (M := M) g v
    rw [ContinuousWithinAt]
    have h_zero : heatSemigroup (I := I) (M := M) g 0 v = v := by
      rw [heatSemigroup_zero (I := I) (M := M) g]
      rfl
    rw [h_zero]
    exact h

theorem heatSemigroup_apply_f_continuous
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) (t : ℝ) :
    ContinuousOn
      (fun s : ℝ => heatSemigroup (I := I) (M := M) g (t - s) (f s))
      (Set.Icc 0 t) := by
  intro s₀ hs₀
  have hs₀_le : s₀ ≤ t := hs₀.2
  have h_diff_nn : 0 ≤ t - s₀ := sub_nonneg.mpr hs₀_le
  rw [ContinuousWithinAt]
  rw [show (𝓝 (heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀))) =
      𝓝 (0 + heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)) by rw [zero_add]]
  have h_diff_to_zero :
      Tendsto
        (fun s : ℝ =>
          heatSemigroup (I := I) (M := M) g (t - s) (f s) -
            heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀))
        (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
    have h_termA :
        Tendsto
          (fun s : ℝ =>
            heatSemigroup (I := I) (M := M) g (t - s) (f s) -
              heatSemigroup (I := I) (M := M) g (t - s) (f s₀))
          (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
      have h_diff_eq : ∀ s,
          heatSemigroup (I := I) (M := M) g (t - s) (f s) -
            heatSemigroup (I := I) (M := M) g (t - s) (f s₀) =
          heatSemigroup (I := I) (M := M) g (t - s) (f s - f s₀) := by
        intro s
        rw [← (heatSemigroup (I := I) (M := M) g (t - s)).map_sub]
      have h_norm_le_event :
          ∀ᶠ s in 𝓝[Set.Icc 0 t] s₀,
            ‖heatSemigroup (I := I) (M := M) g (t - s) (f s) -
              heatSemigroup (I := I) (M := M) g (t - s) (f s₀)‖ ≤
            ‖f s - f s₀‖ := by
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Set.Icc 0 t, self_mem_nhdsWithin, ?_⟩
        intro s hs
        rw [h_diff_eq]
        have h_t_minus_s_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have h_op_le :=
          heatSemigroup_opNorm_le_one (I := I) (M := M) g h_t_minus_s_nn
        have h_le := ContinuousLinearMap.le_opNorm
          (heatSemigroup (I := I) (M := M) g (t - s)) (f s - f s₀)
        have h_nn : 0 ≤ ‖f s - f s₀‖ := norm_nonneg _
        calc ‖heatSemigroup (I := I) (M := M) g (t - s) (f s - f s₀)‖
            ≤ ‖heatSemigroup (I := I) (M := M) g (t - s)‖ * ‖f s - f s₀‖ := h_le
          _ ≤ 1 * ‖f s - f s₀‖ := mul_le_mul_of_nonneg_right h_op_le h_nn
          _ = ‖f s - f s₀‖ := one_mul _
      have h_f_to_f₀ : Tendsto f (𝓝[Set.Icc 0 t] s₀) (𝓝 (f s₀)) :=
        (hf.continuousAt.continuousWithinAt : ContinuousWithinAt f (Set.Icc 0 t) s₀)
      have h_f_diff_to_zero :
          Tendsto (fun s : ℝ => f s - f s₀) (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
        have := h_f_to_f₀.sub (tendsto_const_nhds (x := f s₀))
        simpa using this
      have h_norm_to_zero :
          Tendsto (fun s : ℝ => ‖f s - f s₀‖) (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
        have := h_f_diff_to_zero.norm
        simpa using this
      exact squeeze_zero_norm' h_norm_le_event h_norm_to_zero
    have h_termB :
        Tendsto
          (fun s : ℝ =>
            heatSemigroup (I := I) (M := M) g (t - s) (f s₀) -
              heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀))
          (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
      have h_norm_le_event :
          ∀ᶠ s in 𝓝[Set.Icc 0 t] s₀,
            ‖heatSemigroup (I := I) (M := M) g (t - s) (f s₀) -
              heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)‖ ≤
            ‖heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀) - f s₀‖ := by
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Set.Icc 0 t, self_mem_nhdsWithin, ?_⟩
        intro s hs
        have h_t_minus_s_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have h := norm_heatSemigroup_sub_le_heatSemigroup_diff
          (I := I) (M := M) g h_t_minus_s_nn h_diff_nn (f s₀)
        have h_abs_eq : |(t - s) - (t - s₀)| = |s₀ - s| := by
          have : (t - s) - (t - s₀) = s₀ - s := by ring
          rw [this]
        rw [h_abs_eq] at h
        exact h
      have h_abs_to_zero :
          Tendsto (fun s : ℝ => |s₀ - s|) (𝓝 s₀) (𝓝 0) := by
        have h_sub : Tendsto (fun s : ℝ => s₀ - s) (𝓝 s₀) (𝓝 (0 : ℝ)) := by
          have : Tendsto (fun s : ℝ => s₀ - s) (𝓝 s₀) (𝓝 (s₀ - s₀)) :=
            Filter.Tendsto.sub tendsto_const_nhds tendsto_id
          simpa using this
        have := h_sub.abs
        simpa using this
      have h_abs_to_zero_within :
          Tendsto (fun s : ℝ => |s₀ - s|) (𝓝 s₀) (𝓝[≥] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨h_abs_to_zero, ?_⟩
        exact Eventually.of_forall (fun _ => Set.mem_Ici.mpr (abs_nonneg _))
      have h_strong :=
        heatSemigroup_continuous_at_zero (I := I) (M := M) g (f s₀)
      have h_compose :
          Tendsto (fun s : ℝ =>
              heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀))
            (𝓝 s₀) (𝓝 (f s₀)) :=
        h_strong.comp h_abs_to_zero_within
      have h_compose_diff :
          Tendsto (fun s : ℝ =>
              heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀) - f s₀)
            (𝓝 s₀) (𝓝 0) := by
        have := h_compose.sub (tendsto_const_nhds (x := f s₀))
        simpa using this
      have h_norm_to_zero :
          Tendsto (fun s : ℝ =>
              ‖heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀) - f s₀‖)
            (𝓝 s₀) (𝓝 0) := by
        have := h_compose_diff.norm
        simpa using this
      have h_norm_to_zero_within :
          Tendsto (fun s : ℝ =>
              ‖heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀) - f s₀‖)
            (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := h_norm_to_zero.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' h_norm_le_event h_norm_to_zero_within
    have h_sum := h_termA.add h_termB
    have h_total_eq : ∀ s,
        heatSemigroup (I := I) (M := M) g (t - s) (f s) -
          heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀) =
        (heatSemigroup (I := I) (M := M) g (t - s) (f s) -
            heatSemigroup (I := I) (M := M) g (t - s) (f s₀)) +
        (heatSemigroup (I := I) (M := M) g (t - s) (f s₀) -
            heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)) := by
      intro s; abel
    have h_eq_fun :
        (fun s : ℝ =>
          heatSemigroup (I := I) (M := M) g (t - s) (f s) -
            heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)) =
        (fun s : ℝ =>
          (heatSemigroup (I := I) (M := M) g (t - s) (f s) -
              heatSemigroup (I := I) (M := M) g (t - s) (f s₀)) +
          (heatSemigroup (I := I) (M := M) g (t - s) (f s₀) -
              heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀))) := by
      funext s; exact h_total_eq s
    rw [h_eq_fun]
    have := h_sum
    simpa using this
  have h_added := h_diff_to_zero.add (tendsto_const_nhds
    (x := heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)))
  simpa using h_added

theorem heatSemigroup_apply_f_continuousOn
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {U : Set ℝ} (hf : ContinuousOn f U) {t : ℝ} (hU : Set.Icc 0 t ⊆ U) :
    ContinuousOn
      (fun s : ℝ => heatSemigroup (I := I) (M := M) g (t - s) (f s))
      (Set.Icc 0 t) := by
  intro s₀ hs₀
  have hs₀_le : s₀ ≤ t := hs₀.2
  have h_diff_nn : 0 ≤ t - s₀ := sub_nonneg.mpr hs₀_le
  rw [ContinuousWithinAt]
  rw [show (𝓝 (heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀))) =
      𝓝 (0 + heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)) by rw [zero_add]]
  have h_diff_to_zero :
      Tendsto
        (fun s : ℝ =>
          heatSemigroup (I := I) (M := M) g (t - s) (f s) -
            heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀))
        (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
    have h_termA :
        Tendsto
          (fun s : ℝ =>
            heatSemigroup (I := I) (M := M) g (t - s) (f s) -
              heatSemigroup (I := I) (M := M) g (t - s) (f s₀))
          (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
      have h_diff_eq : ∀ s,
          heatSemigroup (I := I) (M := M) g (t - s) (f s) -
            heatSemigroup (I := I) (M := M) g (t - s) (f s₀) =
          heatSemigroup (I := I) (M := M) g (t - s) (f s - f s₀) := by
        intro s
        rw [← (heatSemigroup (I := I) (M := M) g (t - s)).map_sub]
      have h_norm_le_event :
          ∀ᶠ s in 𝓝[Set.Icc 0 t] s₀,
            ‖heatSemigroup (I := I) (M := M) g (t - s) (f s) -
              heatSemigroup (I := I) (M := M) g (t - s) (f s₀)‖ ≤
            ‖f s - f s₀‖ := by
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Set.Icc 0 t, self_mem_nhdsWithin, ?_⟩
        intro s hs
        rw [h_diff_eq]
        have h_t_minus_s_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have h_op_le :=
          heatSemigroup_opNorm_le_one (I := I) (M := M) g h_t_minus_s_nn
        have h_le := ContinuousLinearMap.le_opNorm
          (heatSemigroup (I := I) (M := M) g (t - s)) (f s - f s₀)
        have h_nn : 0 ≤ ‖f s - f s₀‖ := norm_nonneg _
        calc ‖heatSemigroup (I := I) (M := M) g (t - s) (f s - f s₀)‖
            ≤ ‖heatSemigroup (I := I) (M := M) g (t - s)‖ * ‖f s - f s₀‖ := h_le
          _ ≤ 1 * ‖f s - f s₀‖ := mul_le_mul_of_nonneg_right h_op_le h_nn
          _ = ‖f s - f s₀‖ := one_mul _
      have h_f_to_f₀ : Tendsto f (𝓝[Set.Icc 0 t] s₀) (𝓝 (f s₀)) :=
        (hf.continuousWithinAt (hU hs₀)).mono_left (nhdsWithin_mono _ hU)
      have h_f_diff_to_zero :
          Tendsto (fun s : ℝ => f s - f s₀) (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
        have := h_f_to_f₀.sub (tendsto_const_nhds (x := f s₀))
        simpa using this
      have h_norm_to_zero :
          Tendsto (fun s : ℝ => ‖f s - f s₀‖) (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
        have := h_f_diff_to_zero.norm
        simpa using this
      exact squeeze_zero_norm' h_norm_le_event h_norm_to_zero
    have h_termB :
        Tendsto
          (fun s : ℝ =>
            heatSemigroup (I := I) (M := M) g (t - s) (f s₀) -
              heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀))
          (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
      have h_norm_le_event :
          ∀ᶠ s in 𝓝[Set.Icc 0 t] s₀,
            ‖heatSemigroup (I := I) (M := M) g (t - s) (f s₀) -
              heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)‖ ≤
            ‖heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀) - f s₀‖ := by
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Set.Icc 0 t, self_mem_nhdsWithin, ?_⟩
        intro s hs
        have h_t_minus_s_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have h := norm_heatSemigroup_sub_le_heatSemigroup_diff
          (I := I) (M := M) g h_t_minus_s_nn h_diff_nn (f s₀)
        have h_abs_eq : |(t - s) - (t - s₀)| = |s₀ - s| := by
          have : (t - s) - (t - s₀) = s₀ - s := by ring
          rw [this]
        rw [h_abs_eq] at h
        exact h
      have h_abs_to_zero :
          Tendsto (fun s : ℝ => |s₀ - s|) (𝓝 s₀) (𝓝 0) := by
        have h_sub : Tendsto (fun s : ℝ => s₀ - s) (𝓝 s₀) (𝓝 (0 : ℝ)) := by
          have : Tendsto (fun s : ℝ => s₀ - s) (𝓝 s₀) (𝓝 (s₀ - s₀)) :=
            Filter.Tendsto.sub tendsto_const_nhds tendsto_id
          simpa using this
        have := h_sub.abs
        simpa using this
      have h_abs_to_zero_within :
          Tendsto (fun s : ℝ => |s₀ - s|) (𝓝 s₀) (𝓝[≥] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨h_abs_to_zero, ?_⟩
        exact Eventually.of_forall (fun _ => Set.mem_Ici.mpr (abs_nonneg _))
      have h_strong :=
        heatSemigroup_continuous_at_zero (I := I) (M := M) g (f s₀)
      have h_compose :
          Tendsto (fun s : ℝ =>
              heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀))
            (𝓝 s₀) (𝓝 (f s₀)) :=
        h_strong.comp h_abs_to_zero_within
      have h_compose_diff :
          Tendsto (fun s : ℝ =>
              heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀) - f s₀)
            (𝓝 s₀) (𝓝 0) := by
        have := h_compose.sub (tendsto_const_nhds (x := f s₀))
        simpa using this
      have h_norm_to_zero :
          Tendsto (fun s : ℝ =>
              ‖heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀) - f s₀‖)
            (𝓝 s₀) (𝓝 0) := by
        have := h_compose_diff.norm
        simpa using this
      have h_norm_to_zero_within :
          Tendsto (fun s : ℝ =>
              ‖heatSemigroup (I := I) (M := M) g |s₀ - s| (f s₀) - f s₀‖)
            (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := h_norm_to_zero.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' h_norm_le_event h_norm_to_zero_within
    have h_sum := h_termA.add h_termB
    have h_total_eq : ∀ s,
        heatSemigroup (I := I) (M := M) g (t - s) (f s) -
          heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀) =
        (heatSemigroup (I := I) (M := M) g (t - s) (f s) -
            heatSemigroup (I := I) (M := M) g (t - s) (f s₀)) +
        (heatSemigroup (I := I) (M := M) g (t - s) (f s₀) -
            heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)) := by
      intro s; abel
    have h_eq_fun :
        (fun s : ℝ =>
          heatSemigroup (I := I) (M := M) g (t - s) (f s) -
            heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)) =
        (fun s : ℝ =>
          (heatSemigroup (I := I) (M := M) g (t - s) (f s) -
              heatSemigroup (I := I) (M := M) g (t - s) (f s₀)) +
          (heatSemigroup (I := I) (M := M) g (t - s) (f s₀) -
              heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀))) := by
      funext s; exact h_total_eq s
    rw [h_eq_fun]
    have := h_sum
    simpa using this
  have h_added := h_diff_to_zero.add (tendsto_const_nhds
    (x := heatSemigroup (I := I) (M := M) g (t - s₀) (f s₀)))
  simpa using h_added

noncomputable def mildSolution
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  heatSemigroup (I := I) (M := M) g t u_0 +
    ∫ s in (0 : ℝ)..t, heatSemigroup (I := I) (M := M) g (t - s) (f s)

@[simp]
theorem mildSolution_zero
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    mildSolution (I := I) (M := M) g u_0 f 0 = u_0 := by
  unfold mildSolution
  rw [intervalIntegral.integral_same, add_zero]
  rw [heatSemigroup_zero (I := I) (M := M) g]
  rfl

private lemma integrable_heatSemigroup_apply_f
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s : ℝ => heatSemigroup (I := I) (M := M) g (t - s) (f s))
      MeasureTheory.volume 0 t := by
  have h_cont := heatSemigroup_apply_f_continuous (I := I) (M := M) g hf t
  have h_uIcc : Set.uIcc (0 : ℝ) t = Set.Icc 0 t := Set.uIcc_of_le ht
  rw [← h_uIcc] at h_cont
  exact h_cont.intervalIntegrable

theorem mildSolution_add_initial
    (g : SmoothRiemannianMetric I M)
    (u_0 v_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) :
    mildSolution (I := I) (M := M) g (u_0 + v_0) f t =
      mildSolution (I := I) (M := M) g u_0 f t +
        mildSolution (I := I) (M := M) g v_0 (fun _ => 0) t := by
  unfold mildSolution
  have h_zero_int :
      ∫ s in (0 : ℝ)..t, heatSemigroup (I := I) (M := M) g (t - s) (0 :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =
      (0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
    have h_eq : (fun s : ℝ =>
        heatSemigroup (I := I) (M := M) g (t - s) (0 :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))) =
        (fun _ : ℝ => (0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))) := by
      funext s
      rw [(heatSemigroup (I := I) (M := M) g (t - s)).map_zero]
    rw [h_eq, intervalIntegral.integral_zero]
  rw [h_zero_int, add_zero]
  have h_add : heatSemigroup (I := I) (M := M) g t (u_0 + v_0) =
      heatSemigroup (I := I) (M := M) g t u_0 +
        heatSemigroup (I := I) (M := M) g t v_0 := by
    rw [(heatSemigroup (I := I) (M := M) g t).map_add]
  rw [h_add]
  abel

theorem mildSolution_smul_initial
    (g : SmoothRiemannianMetric I M)
    (c : ℝ) (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) :
    mildSolution (I := I) (M := M) g (c • u_0) f t =
      c • mildSolution (I := I) (M := M) g u_0 (fun _ => 0) t +
        mildSolution (I := I) (M := M) g 0 f t := by
  unfold mildSolution
  have h_zero_int :
      ∫ s in (0 : ℝ)..t, heatSemigroup (I := I) (M := M) g (t - s) (0 :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =
      (0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
    have h_eq : (fun s : ℝ =>
        heatSemigroup (I := I) (M := M) g (t - s) (0 :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))) =
        (fun _ : ℝ => (0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))) := by
      funext s
      rw [(heatSemigroup (I := I) (M := M) g (t - s)).map_zero]
    rw [h_eq, intervalIntegral.integral_zero]
  have h_heat_zero : heatSemigroup (I := I) (M := M) g t (0 :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
    rw [(heatSemigroup (I := I) (M := M) g t).map_zero]
  rw [h_zero_int, add_zero, h_heat_zero, zero_add]
  rw [(heatSemigroup (I := I) (M := M) g t).map_smul]

theorem mildSolution_add_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f h : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (hf : Continuous f) (hh : Continuous h)
    {t : ℝ} (ht : 0 ≤ t) :
    mildSolution (I := I) (M := M) g u_0 (fun s => f s + h s) t =
      mildSolution (I := I) (M := M) g u_0 f t +
        mildSolution (I := I) (M := M) g 0 h t := by
  unfold mildSolution
  have h_heat_zero : heatSemigroup (I := I) (M := M) g t (0 :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
    rw [(heatSemigroup (I := I) (M := M) g t).map_zero]
  rw [h_heat_zero, zero_add]
  have h_split : ∀ s,
      heatSemigroup (I := I) (M := M) g (t - s) (f s + h s) =
        heatSemigroup (I := I) (M := M) g (t - s) (f s) +
          heatSemigroup (I := I) (M := M) g (t - s) (h s) := by
    intro s
    rw [(heatSemigroup (I := I) (M := M) g (t - s)).map_add]
  have h_eq_fun :
      (fun s : ℝ => heatSemigroup (I := I) (M := M) g (t - s) (f s + h s)) =
      (fun s : ℝ =>
        heatSemigroup (I := I) (M := M) g (t - s) (f s) +
          heatSemigroup (I := I) (M := M) g (t - s) (h s)) := by
    funext s; exact h_split s
  rw [h_eq_fun]
  rw [intervalIntegral.integral_add
    (integrable_heatSemigroup_apply_f (I := I) (M := M) g hf ht)
    (integrable_heatSemigroup_apply_f (I := I) (M := M) g hh ht)]
  abel

private noncomputable def clippedKernel
    (g : SmoothRiemannianMetric I M)
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t s : ℝ) : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  heatSemigroup (I := I) (M := M) g (max 0 (t - s)) (f s)

private lemma continuous_clippedKernel
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) :
    Continuous
      (Function.uncurry (clippedKernel (I := I) (M := M) g f)) := by
  refine continuous_iff_continuousAt.mpr (fun ⟨t₀, s₀⟩ => ?_)
  set τ₀ : ℝ := max 0 (t₀ - s₀) with hτ₀_def
  have hτ₀_nn : 0 ≤ τ₀ := le_max_left _ _
  set K : ℝ × ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    Function.uncurry (clippedKernel (I := I) (M := M) g f) with hK_def
  have h_bound : ∀ p : ℝ × ℝ,
      ‖K p - K (t₀, s₀)‖ ≤
        ‖f p.2 - f s₀‖ +
        ‖heatSemigroup (I := I) (M := M) g (max 0 (p.1 - p.2)) (f s₀) -
          heatSemigroup (I := I) (M := M) g τ₀ (f s₀)‖ := by
    rintro ⟨t, s⟩
    have hτ_nn : 0 ≤ max 0 (t - s) := le_max_left _ _
    have h_decomp : K (t, s) - K (t₀, s₀) =
        heatSemigroup (I := I) (M := M) g (max 0 (t - s)) (f s - f s₀) +
        (heatSemigroup (I := I) (M := M) g (max 0 (t - s)) (f s₀) -
          heatSemigroup (I := I) (M := M) g τ₀ (f s₀)) := by
      change heatSemigroup (I := I) (M := M) g (max 0 (t - s)) (f s) -
            heatSemigroup (I := I) (M := M) g τ₀ (f s₀) = _
      rw [(heatSemigroup (I := I) (M := M) g (max 0 (t - s))).map_sub]
      abel
    rw [h_decomp]
    have h_norm_sum :=
      norm_add_le
        (heatSemigroup (I := I) (M := M) g (max 0 (t - s)) (f s - f s₀))
        (heatSemigroup (I := I) (M := M) g (max 0 (t - s)) (f s₀) -
          heatSemigroup (I := I) (M := M) g τ₀ (f s₀))
    have h_first_bound :
        ‖heatSemigroup (I := I) (M := M) g (max 0 (t - s)) (f s - f s₀)‖ ≤
          ‖f s - f s₀‖ := by
      have h_op := heatSemigroup_opNorm_le_one (I := I) (M := M) g hτ_nn
      have h_le := ContinuousLinearMap.le_opNorm
        (heatSemigroup (I := I) (M := M) g (max 0 (t - s))) (f s - f s₀)
      have h_nn : 0 ≤ ‖f s - f s₀‖ := norm_nonneg _
      calc ‖heatSemigroup (I := I) (M := M) g (max 0 (t - s)) (f s - f s₀)‖
          ≤ ‖heatSemigroup (I := I) (M := M) g (max 0 (t - s))‖ *
              ‖f s - f s₀‖ := h_le
        _ ≤ 1 * ‖f s - f s₀‖ := mul_le_mul_of_nonneg_right h_op h_nn
        _ = ‖f s - f s₀‖ := one_mul _
    linarith [h_norm_sum]
  have h_rhs_to_zero :
      Tendsto (fun p : ℝ × ℝ =>
          ‖f p.2 - f s₀‖ +
          ‖heatSemigroup (I := I) (M := M) g (max 0 (p.1 - p.2)) (f s₀) -
            heatSemigroup (I := I) (M := M) g τ₀ (f s₀)‖)
        (𝓝 (t₀, s₀)) (𝓝 0) := by
    have h_f_compose :
        Tendsto (fun p : ℝ × ℝ => f p.2) (𝓝 (t₀, s₀)) (𝓝 (f s₀)) :=
      hf.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto
    have h_term1 :
        Tendsto (fun p : ℝ × ℝ => ‖f p.2 - f s₀‖) (𝓝 (t₀, s₀)) (𝓝 0) := by
      have h_diff : Tendsto (fun p : ℝ × ℝ => f p.2 - f s₀)
          (𝓝 (t₀, s₀)) (𝓝 0) := by
        have := h_f_compose.sub (tendsto_const_nhds (x := f s₀))
        simpa using this
      have := h_diff.norm
      simpa using this
    have h_max_cont : Continuous (fun p : ℝ × ℝ => max 0 (p.1 - p.2)) := by
      have h_sub : Continuous (fun p : ℝ × ℝ => p.1 - p.2) :=
        continuous_fst.sub continuous_snd
      exact continuous_const.max h_sub
    have h_max_to_τ₀ :
        Tendsto (fun p : ℝ × ℝ => max 0 (p.1 - p.2)) (𝓝 (t₀, s₀)) (𝓝 τ₀) :=
      h_max_cont.continuousAt
    have h_max_into_Ici :
        ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, s₀), max 0 (p.1 - p.2) ∈ Set.Ici (0 : ℝ) :=
      Eventually.of_forall (fun _ => Set.mem_Ici.mpr (le_max_left _ _))
    have h_max_to_τ₀_within :
        Tendsto (fun p : ℝ × ℝ => max 0 (p.1 - p.2))
          (𝓝 (t₀, s₀)) (𝓝[Set.Ici (0 : ℝ)] τ₀) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨h_max_to_τ₀, h_max_into_Ici⟩
    have h_strong :=
      heatSemigroup_continuous_on_nonneg (I := I) (M := M) g (f s₀) τ₀
        (Set.mem_Ici.mpr hτ₀_nn)
    have h_compose :
        Tendsto (fun p : ℝ × ℝ =>
            heatSemigroup (I := I) (M := M) g (max 0 (p.1 - p.2)) (f s₀))
          (𝓝 (t₀, s₀))
          (𝓝 (heatSemigroup (I := I) (M := M) g τ₀ (f s₀))) :=
      h_strong.tendsto.comp h_max_to_τ₀_within
    have h_term2 :
        Tendsto (fun p : ℝ × ℝ =>
            ‖heatSemigroup (I := I) (M := M) g (max 0 (p.1 - p.2)) (f s₀) -
              heatSemigroup (I := I) (M := M) g τ₀ (f s₀)‖)
          (𝓝 (t₀, s₀)) (𝓝 0) := by
      have h_diff : Tendsto (fun p : ℝ × ℝ =>
          heatSemigroup (I := I) (M := M) g (max 0 (p.1 - p.2)) (f s₀) -
            heatSemigroup (I := I) (M := M) g τ₀ (f s₀))
          (𝓝 (t₀, s₀)) (𝓝 0) := by
        have := h_compose.sub
          (tendsto_const_nhds (x := heatSemigroup (I := I) (M := M) g τ₀ (f s₀)))
        simpa using this
      have := h_diff.norm
      simpa using this
    have := h_term1.add h_term2
    simpa using this
  have h_diff_to_zero :
      Tendsto (fun p : ℝ × ℝ => K p - K (t₀, s₀)) (𝓝 (t₀, s₀)) (𝓝 0) :=
    squeeze_zero_norm h_bound h_rhs_to_zero
  have h_target :
      Tendsto K (𝓝 (t₀, s₀)) (𝓝 (K (t₀, s₀))) := by
    have h_added := h_diff_to_zero.add (tendsto_const_nhds (x := K (t₀, s₀)))
    simpa using h_added
  exact h_target

theorem mildSolution_continuous
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) :
    ContinuousOn (mildSolution (I := I) (M := M) g u_0 f) (Set.Ici (0 : ℝ)) := by
  have h_first_cont :=
    heatSemigroup_continuous_on_nonneg (I := I) (M := M) g u_0
  have h_clip_eq : ∀ t : ℝ, 0 ≤ t →
      mildSolution (I := I) (M := M) g u_0 f t =
        heatSemigroup (I := I) (M := M) g t u_0 +
          ∫ s in (0 : ℝ)..t, clippedKernel (I := I) (M := M) g f t s := by
    intro t ht
    unfold mildSolution
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have h_t_minus_s_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
    change heatSemigroup (I := I) (M := M) g (t - s) (f s) =
      clippedKernel (I := I) (M := M) g f t s
    unfold clippedKernel
    rw [max_eq_right h_t_minus_s_nn]
  have h_kernel_cont := continuous_clippedKernel (I := I) (M := M) g hf
  have h_int_cont :
      Continuous (fun t : ℝ =>
        ∫ s in (0 : ℝ)..t, clippedKernel (I := I) (M := M) g f t s) := by
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := (0 : ℝ))
      (f := clippedKernel (I := I) (M := M) g f) h_kernel_cont
      (s := id) (continuous_id)
    exact h
  intro t₀ ht₀
  have h_t₀_nn : 0 ≤ t₀ := Set.mem_Ici.mp ht₀
  have h_clipped_cont : ContinuousWithinAt
      (fun t : ℝ =>
        heatSemigroup (I := I) (M := M) g t u_0 +
          ∫ s in (0 : ℝ)..t, clippedKernel (I := I) (M := M) g f t s)
      (Set.Ici (0 : ℝ)) t₀ := by
    have h1 := h_first_cont t₀ ht₀
    have h2 : ContinuousWithinAt (fun t : ℝ =>
        ∫ s in (0 : ℝ)..t, clippedKernel (I := I) (M := M) g f t s)
        (Set.Ici (0 : ℝ)) t₀ := h_int_cont.continuousWithinAt
    exact h1.add h2
  apply h_clipped_cont.congr_of_eventuallyEq
  · rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici (0 : ℝ), self_mem_nhdsWithin, ?_⟩
    intro t ht
    exact h_clip_eq t (Set.mem_Ici.mp ht)
  · exact h_clip_eq t₀ h_t₀_nn

theorem mildSolution_zero_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) :
    mildSolution (I := I) (M := M) g u_0 (fun _ => 0) t =
      heatSemigroup (I := I) (M := M) g t u_0 := by
  unfold mildSolution
  have h_zero_int :
      ∫ s in (0 : ℝ)..t, heatSemigroup (I := I) (M := M) g (t - s) (0 :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =
      (0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
    have h_eq : (fun s : ℝ =>
        heatSemigroup (I := I) (M := M) g (t - s) (0 :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))) =
        (fun _ : ℝ => (0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))) := by
      funext s
      rw [(heatSemigroup (I := I) (M := M) g (t - s)).map_zero]
    rw [h_eq, intervalIntegral.integral_zero]
  rw [h_zero_int, add_zero]

end HeatEquation
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Heat/Semigroup/Solution/Duhamel.lean ======

-- ====== begin DifferentialGeometry/Analysis/Heat/Semigroup/Solution/MildEquation.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private lemma continuous_inner_basis_apply
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) (i : EigenIdx (I := I) (M := M) g) :
    Continuous (fun s : ℝ =>
      ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ) := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_innerCLM := (innerSL (𝕜 := ℝ)
      (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (b i)).continuous
  have h_eq : (fun s : ℝ => ⟪b i, f s⟫_ℝ) =
      (fun s : ℝ => (innerSL (𝕜 := ℝ)
        (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (b i)) (f s)) := by
    funext s; rw [innerSL_apply_apply]
  rw [h_eq]
  exact h_innerCLM.comp hf

private lemma intervalIntegrable_inner_basis_apply
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) (i : EigenIdx (I := I) (M := M) g)
    (a b' : ℝ) :
    IntervalIntegrable
      (fun s : ℝ =>
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ)
      MeasureTheory.volume a b' :=
  (continuous_inner_basis_apply (I := I) (M := M) g hf i).intervalIntegrable a b'

theorem mildSolution_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t)
    (i : EigenIdx (I := I) (M := M) g) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
      mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ =
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u_0⟫_ℝ +
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * (t - s)) *
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  set lam_i : ℝ := EigenIdx.lambda (I := I) (M := M) i with hlam_def
  unfold mildSolution
  rw [inner_add_right]
  congr 1
  · have h_self := heatSemigroup_isSelfAdjoint (I := I) (M := M) g ht
    have h_sym : (heatSemigroup (I := I) (M := M) g t :
        (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) →ₗ[ℝ] _).IsSymmetric :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric
        (A := heatSemigroup (I := I) (M := M) g t)).mp h_self)
    have h_swap : ⟪b i, heatSemigroup (I := I) (M := M) g t u_0⟫_ℝ =
        ⟪heatSemigroup (I := I) (M := M) g t (b i), u_0⟫_ℝ := by
      have h := h_sym.apply_clm (b i) u_0
      exact h.symm
    rw [h_swap]
    have h_basis_apply :
        heatSemigroup (I := I) (M := M) g t (b i) =
          Real.exp (-lam_i * t) • b i := by
      have h_eq : resolventEigenbasisSigma (I := I) (M := M) g i = b i := by
        rw [show b i = resolventHilbertEigenbasisSigma (I := I) (M := M) g i from rfl,
          (resolventEigenbasisSigma_eq_resolventEigenbasisVec (I := I) (M := M) g i),
          ← resolventHilbertEigenbasisSigma_apply (I := I) (M := M) g i]
      have h := heatSemigroup_apply_basis (I := I) (M := M) g ht i
      rw [h_eq] at h
      exact h
    rw [h_basis_apply]
    rw [real_inner_smul_left]
  · set φ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ :=
      innerSL (𝕜 := ℝ)
        (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (b i) with hφ_def
    have h_int := heatSemigroup_apply_f_continuous (I := I) (M := M) g hf t
    have h_uIcc : Set.uIcc (0 : ℝ) t = Set.Icc 0 t := Set.uIcc_of_le ht
    rw [← h_uIcc] at h_int
    have h_intInt : IntervalIntegrable
        (fun s : ℝ => heatSemigroup (I := I) (M := M) g (t - s) (f s))
        MeasureTheory.volume 0 t := h_int.intervalIntegrable
    have h_comm := ContinuousLinearMap.intervalIntegral_comp_comm
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := t)
      φ h_intInt
    have h_phi_apply : ∀ s,
        φ (heatSemigroup (I := I) (M := M) g (t - s) (f s)) =
          ⟪b i, heatSemigroup (I := I) (M := M) g (t - s) (f s)⟫_ℝ := by
      intro s; rfl
    change ⟪b i, ∫ s in (0 : ℝ)..t,
        heatSemigroup (I := I) (M := M) g (t - s) (f s)⟫_ℝ = _
    rw [show ⟪b i, ∫ s in (0 : ℝ)..t,
            heatSemigroup (I := I) (M := M) g (t - s) (f s)⟫_ℝ =
          φ (∫ s in (0 : ℝ)..t,
            heatSemigroup (I := I) (M := M) g (t - s) (f s)) from rfl]
    rw [← h_comm]
    have h_pointwise : ∀ s ∈ Set.Icc (0 : ℝ) t,
        φ (heatSemigroup (I := I) (M := M) g (t - s) (f s)) =
          Real.exp (-lam_i * (t - s)) * ⟪b i, f s⟫_ℝ := by
      intro s hs
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
      rw [h_phi_apply]
      have h_self := heatSemigroup_isSelfAdjoint (I := I) (M := M) g hts_nn
      have h_sym : (heatSemigroup (I := I) (M := M) g (t - s) :
          (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) →ₗ[ℝ] _).IsSymmetric :=
        ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric
          (A := heatSemigroup (I := I) (M := M) g (t - s))).mp h_self)
      have h_swap : ⟪b i, heatSemigroup (I := I) (M := M) g (t - s) (f s)⟫_ℝ =
          ⟪heatSemigroup (I := I) (M := M) g (t - s) (b i), f s⟫_ℝ :=
        (h_sym.apply_clm (b i) (f s)).symm
      rw [h_swap]
      have h_basis_apply :
          heatSemigroup (I := I) (M := M) g (t - s) (b i) =
            Real.exp (-lam_i * (t - s)) • b i := by
        have h_eq : resolventEigenbasisSigma (I := I) (M := M) g i = b i := by
          rw [show b i = resolventHilbertEigenbasisSigma (I := I) (M := M) g i from rfl,
            (resolventEigenbasisSigma_eq_resolventEigenbasisVec (I := I) (M := M) g i),
            ← resolventHilbertEigenbasisSigma_apply (I := I) (M := M) g i]
        have h := heatSemigroup_apply_basis (I := I) (M := M) g hts_nn i
        rw [h_eq] at h
        exact h
      rw [h_basis_apply, real_inner_smul_left]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact h_pointwise s hs

private lemma exp_factor (lam : ℝ) (t s : ℝ) :
    Real.exp (-lam * (t - s)) = Real.exp (-lam * t) * Real.exp (lam * s) := by
  rw [← Real.exp_add]
  congr 1; ring

private lemma duhamel_inner_factor
    (lam : ℝ) {t : ℝ} (h : ℝ → ℝ)
    (_h_int : IntervalIntegrable (fun s => Real.exp (lam * s) * h s)
      MeasureTheory.volume 0 t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * h s =
      Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * h s := by
  have h_eq : (fun s : ℝ => Real.exp (-lam * (t - s)) * h s) =
      (fun s : ℝ => Real.exp (-lam * t) * (Real.exp (lam * s) * h s)) := by
    funext s
    rw [exp_factor lam t s]; ring
  rw [h_eq]
  rw [intervalIntegral.integral_const_mul]

theorem hasDerivAt_mildSolution_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (i : EigenIdx (I := I) (M := M) g) :
    HasDerivAt
      (fun s : ℝ =>
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          mildSolution (I := I) (M := M) g u_0 f s⟫_ℝ)
      (-(EigenIdx.lambda (I := I) (M := M) i) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ +
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f t⟫_ℝ)
      t := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g with hb_def
  set lam_i : ℝ := EigenIdx.lambda (I := I) (M := M) i with hlam_def
  set c_u : ℝ := ⟪b i, u_0⟫_ℝ with hcu_def
  set hf_scalar : ℝ → ℝ := fun s => ⟪b i, f s⟫_ℝ with hhf_def
  have hf_scalar_cont : Continuous hf_scalar :=
    continuous_inner_basis_apply (I := I) (M := M) g hf i
  set c1 : ℝ → ℝ := fun s => Real.exp (-lam_i * s) * c_u with hc1_def
  set G : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, Real.exp (lam_i * r) * hf_scalar r with hG_def
  set c2 : ℝ → ℝ := fun s => Real.exp (-lam_i * s) * G s with hc2_def
  have h_split : ∀ s, 0 ≤ s →
      ⟪b i, mildSolution (I := I) (M := M) g u_0 f s⟫_ℝ = c1 s + c2 s := by
    intro s hs
    have h_form := mildSolution_inner_basis (I := I) (M := M) g u_0 hf hs i
    rw [h_form]
    have h_int_factor : IntervalIntegrable
        (fun r => Real.exp (lam_i * r) * hf_scalar r)
        MeasureTheory.volume 0 s := by
      have h_cont_factor : Continuous
          (fun r : ℝ => Real.exp (lam_i * r) * hf_scalar r) :=
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).mul hf_scalar_cont)
      exact h_cont_factor.intervalIntegrable _ _
    have h_factored := duhamel_inner_factor (t := s) lam_i hf_scalar h_int_factor
    change Real.exp (-lam_i * s) * c_u +
      ∫ r in (0 : ℝ)..s, Real.exp (-lam_i * (s - r)) * hf_scalar r =
      c1 s + c2 s
    rw [h_factored]
  have h_c1_deriv : HasDerivAt c1 (-lam_i * Real.exp (-lam_i * t) * c_u) t := by
    have h_lin : HasDerivAt (fun s : ℝ => -lam_i * s) (-lam_i) t := by
      have := (hasDerivAt_id (𝕜 := ℝ) t).const_mul (-lam_i)
      simpa using this
    have h_exp : HasDerivAt (fun s : ℝ => Real.exp (-lam_i * s))
        (Real.exp (-lam_i * t) * (-lam_i)) t := h_lin.exp
    have h_mul := h_exp.mul_const c_u
    have h_eq : Real.exp (-lam_i * t) * (-lam_i) * c_u = -lam_i * Real.exp (-lam_i * t) * c_u := by
      ring
    rw [h_eq] at h_mul
    exact h_mul
  have h_G_deriv : HasDerivAt G (Real.exp (lam_i * t) * hf_scalar t) t := by
    have h_cont_integrand : Continuous
        (fun r : ℝ => Real.exp (lam_i * r) * hf_scalar r) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).mul hf_scalar_cont)
    have h_intInt :
        IntervalIntegrable (fun r : ℝ => Real.exp (lam_i * r) * hf_scalar r)
          MeasureTheory.volume 0 t :=
      h_cont_integrand.intervalIntegrable 0 t
    have h_meas : StronglyMeasurableAtFilter
        (fun r : ℝ => Real.exp (lam_i * r) * hf_scalar r)
        (𝓝 t) MeasureTheory.volume :=
      h_cont_integrand.aestronglyMeasurable.stronglyMeasurableAtFilter
    have h_at_t := h_cont_integrand.continuousAt (x := t)
    exact intervalIntegral.integral_hasDerivAt_right h_intInt h_meas h_at_t
  have h_exp_neg_deriv : HasDerivAt (fun s : ℝ => Real.exp (-lam_i * s))
      (-lam_i * Real.exp (-lam_i * t)) t := by
    have h_lin : HasDerivAt (fun s : ℝ => -lam_i * s) (-lam_i) t := by
      have := (hasDerivAt_id (𝕜 := ℝ) t).const_mul (-lam_i)
      simpa using this
    have h_exp : HasDerivAt (fun s : ℝ => Real.exp (-lam_i * s))
        (Real.exp (-lam_i * t) * (-lam_i)) t := h_lin.exp
    have h_eq : Real.exp (-lam_i * t) * (-lam_i) = -lam_i * Real.exp (-lam_i * t) := by ring
    rw [h_eq] at h_exp
    exact h_exp
  have h_c2_deriv_raw : HasDerivAt c2
      ((-lam_i * Real.exp (-lam_i * t)) * G t +
        Real.exp (-lam_i * t) * (Real.exp (lam_i * t) * hf_scalar t)) t :=
    h_exp_neg_deriv.mul h_G_deriv
  have h_exp_cancel : Real.exp (-lam_i * t) * Real.exp (lam_i * t) = 1 := by
    rw [← Real.exp_add]
    have h_sum : -lam_i * t + lam_i * t = 0 := by ring
    rw [h_sum, Real.exp_zero]
  have h_c2_value : c2 t = Real.exp (-lam_i * t) * G t := rfl
  have h_c2_deriv : HasDerivAt c2 (-lam_i * c2 t + hf_scalar t) t := by
    have h_target_eq :
        (-lam_i * Real.exp (-lam_i * t)) * G t +
          Real.exp (-lam_i * t) * (Real.exp (lam_i * t) * hf_scalar t) =
        -lam_i * c2 t + hf_scalar t := by
      rw [h_c2_value]
      have h_assoc : Real.exp (-lam_i * t) * (Real.exp (lam_i * t) * hf_scalar t) =
          (Real.exp (-lam_i * t) * Real.exp (lam_i * t)) * hf_scalar t := by ring
      rw [h_assoc, h_exp_cancel, one_mul]
      ring
    rw [← h_target_eq]
    exact h_c2_deriv_raw
  have h_c1_value : c1 t = Real.exp (-lam_i * t) * c_u := rfl
  have h_c1_deriv' : HasDerivAt c1 (-lam_i * c1 t) t := by
    have h_target_eq : -lam_i * Real.exp (-lam_i * t) * c_u = -lam_i * c1 t := by
      rw [h_c1_value]; ring
    rw [← h_target_eq]
    exact h_c1_deriv
  have h_sum_deriv : HasDerivAt (fun s => c1 s + c2 s)
      (-lam_i * c1 t + (-lam_i * c2 t + hf_scalar t)) t :=
    h_c1_deriv'.add h_c2_deriv
  have h_target_eq : -lam_i * c1 t + (-lam_i * c2 t + hf_scalar t) =
      -lam_i * (c1 t + c2 t) + hf_scalar t := by ring
  rw [h_target_eq] at h_sum_deriv
  have h_at_t : c1 t + c2 t = ⟪b i, mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ :=
    (h_split t ht.le).symm
  rw [h_at_t] at h_sum_deriv
  have h_pos_nhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
  have h_eventually_eq :
      (fun s : ℝ =>
        ⟪b i, mildSolution (I := I) (M := M) g u_0 f s⟫_ℝ) =ᶠ[𝓝 t]
      (fun s : ℝ => c1 s + c2 s) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ioi (0 : ℝ), h_pos_nhds, ?_⟩
    intro s hs
    have hs_nn : 0 ≤ s := le_of_lt hs
    exact h_split s hs_nn
  exact h_sum_deriv.congr_of_eventuallyEq h_eventually_eq

end HeatEquation
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Heat/Semigroup/Solution/MildEquation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Heat/Semigroup/Solution/Strong.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

def IsStrongSolutionAt
    (g : SmoothRiemannianMetric I M)
    (u f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) : Prop :=
  ∃ u_h : laplacianDomain (I := I) (M := M) g,
    H1ComplToLp (I := I) (M := M) g (u_h : H1Compl g) = u t ∧
      HasDerivAt u (laplacianOp (I := I) (M := M) g u_h + f t) t

def IsStrongSolutionOn
    (g : SmoothRiemannianMetric I M)
    (u f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsStrongSolutionAt (I := I) (M := M) g u f t

theorem mildSolution_hasDerivAt_laplacianOp_add_of_lift
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    {v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hderiv : HasDerivAt (mildSolution (I := I) (M := M) g u_0 f) v t)
    (u_h : laplacianDomain (I := I) (M := M) g)
    (hu_h : H1ComplToLp (I := I) (M := M) g (u_h : H1Compl g) =
      mildSolution (I := I) (M := M) g u_0 f t) :
    HasDerivAt (mildSolution (I := I) (M := M) g u_0 f)
      (laplacianOp (I := I) (M := M) g u_h + f t) t := by
  have hv : v = laplacianOp (I := I) (M := M) g u_h + f t := by
    set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
    apply b.repr.injective
    ext i
    have hinner : HasDerivAt
        (fun s : ℝ => ⟪b i, mildSolution (I := I) (M := M) g u_0 f s⟫_ℝ)
        ⟪b i, v⟫_ℝ t := by
      have hcomp := (innerSL (𝕜 := ℝ)
        (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
        (b i)).hasFDerivAt.comp_hasDerivAt t hderiv
      simpa [Function.comp_def, innerSL_apply_apply] using hcomp
    have hmodal := hasDerivAt_mildSolution_inner_basis
      (I := I) (M := M) g u_0 hf ht i
    have hcoeff := hinner.unique hmodal
    calc
      (b.repr v) i = ⟪b i, v⟫_ℝ := HilbertBasis.repr_apply_apply b v i
      _ = -(EigenIdx.lambda (I := I) (M := M) i) *
          ⟪b i, mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ + ⟪b i, f t⟫_ℝ :=
        hcoeff
      _ = ⟪b i, laplacianOp (I := I) (M := M) g u_h + f t⟫_ℝ := by
        rw [inner_add_right]
        rw [laplacianOp_inner_eigenbasis (I := I) (M := M) g u_h i]
        rw [hu_h]
      _ = (b.repr (laplacianOp (I := I) (M := M) g u_h + f t)) i :=
        (HilbertBasis.repr_apply_apply b _ i).symm
  simpa [hv] using hderiv

theorem mildSolution_isStrongSolutionAt_of_differentiable
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hdiff : DifferentiableAt ℝ (mildSolution (I := I) (M := M) g u_0 f) t)
    (u_h : laplacianDomain (I := I) (M := M) g)
    (hu_h : H1ComplToLp (I := I) (M := M) g (u_h : H1Compl g) =
      mildSolution (I := I) (M := M) g u_0 f t) :
    IsStrongSolutionAt (I := I) (M := M) g
      (mildSolution (I := I) (M := M) g u_0 f) f t := by
  refine ⟨u_h, hu_h, ?_⟩
  exact mildSolution_hasDerivAt_laplacianOp_add_of_lift
    (I := I) (M := M) g u_0 hf ht hdiff.hasDerivAt u_h hu_h

theorem heatSemigroup_isStrongSolutionAt
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {t : ℝ} (ht : 0 < t) :
    IsStrongSolutionAt (I := I) (M := M) g
      (fun s : ℝ => heatSemigroup (I := I) (M := M) g s u_0)
      (fun _ => 0) t := by
  let u_h : laplacianDomain (I := I) (M := M) g :=
    ⟨heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0,
      heatSemigroupExplicitLift_zero_mem_laplacianDomain
        (I := I) (M := M) g t u_0⟩
  refine ⟨u_h, ?_, ?_⟩
  · exact H1ComplToLp_heatSemigroupExplicitLift (I := I) (M := M) g 0 ht u_0
  · simpa [u_h] using
      hasDerivAt_heatSemigroup_eq_laplacianOp (I := I) (M := M) g ht u_0

theorem heatSemigroup_isStrongSolutionOn
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    IsStrongSolutionOn (I := I) (M := M) g
      (fun s : ℝ => heatSemigroup (I := I) (M := M) g s u_0)
      (fun _ => 0) (Set.Ioi 0) := by
  intro t ht
  exact heatSemigroup_isStrongSolutionAt (I := I) (M := M) g u_0 ht

theorem mildSolution_zero_forcing_isStrongSolutionAt
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {t : ℝ} (ht : 0 < t) :
    IsStrongSolutionAt (I := I) (M := M) g
      (mildSolution (I := I) (M := M) g u_0 (fun _ => 0))
      (fun _ => 0) t := by
  have hpath : mildSolution (I := I) (M := M) g u_0 (fun _ => 0) =
      fun s => heatSemigroup (I := I) (M := M) g s u_0 := by
    funext s
    exact mildSolution_zero_forcing (I := I) (M := M) g u_0 s
  rw [hpath]
  exact heatSemigroup_isStrongSolutionAt (I := I) (M := M) g u_0 ht

theorem mildSolution_zero_forcing_isStrongSolutionOn
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    IsStrongSolutionOn (I := I) (M := M) g
      (mildSolution (I := I) (M := M) g u_0 (fun _ => 0))
      (fun _ => 0) (Set.Ioi 0) := by
  intro t ht
  exact mildSolution_zero_forcing_isStrongSolutionAt
    (I := I) (M := M) g u_0 ht

private lemma exp_convolution_derivative_identity
    (lam : ℝ) {t : ℝ}
    {h dh : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt h (dh s) s)
    (hdh : Continuous dh) :
    Real.exp (-lam * t) * h 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * dh s =
      -lam * (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * h s) + h t := by
  let phi : ℝ → ℝ := fun s => Real.exp (-lam * (t - s))
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  have hphi : Continuous phi := by
    unfold phi
    fun_prop
  have hphi_deriv : ∀ s : ℝ, HasDerivAt phi (lam * phi s) s := by
    intro s
    have harg : HasDerivAt (fun r : ℝ => -lam * (t - r)) lam s := by
      convert ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam) using 1
      all_goals (try rfl)
      all_goals ring
    have hexp := harg.exp
    simpa [phi, mul_comm] using hexp
  have hprod : ∀ s : ℝ, HasDerivAt (fun r => phi r * h r)
      (lam * (phi s * h s) + phi s * dh s) s := by
    intro s
    convert (hphi_deriv s).mul (hderiv s) using 1
    all_goals ring
  have hfirst : Continuous (fun s => lam * (phi s * h s)) :=
    continuous_const.mul (hphi.mul hh)
  have hsecond : Continuous (fun s => phi s * dh s) := hphi.mul hdh
  have hsum : Continuous (fun s => lam * (phi s * h s) + phi s * dh s) := by
    exact hfirst.add hsecond
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) (fun s _ => hprod s) (hsum.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_add (hfirst.intervalIntegrable 0 t)
      (hsecond.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul] at hftc
  have hphi_zero : phi 0 = Real.exp (-lam * t) := by simp [phi]
  have hphi_t : phi t = 1 := by simp [phi]
  rw [hphi_zero, hphi_t, one_mul] at hftc
  have hphi_identity : phi 0 * h 0 + ∫ s in (0 : ℝ)..t, phi s * dh s =
      -lam * (∫ s in (0 : ℝ)..t, phi s * h s) + h t := by
    rw [hphi_zero]
    ring_nf at hftc ⊢
    linarith
  simpa [phi] using hphi_identity

private theorem mildSolution_strongDerivative_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f f' : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Continuous f') {t : ℝ} (ht : 0 < t)
    (i : EigenIdx (I := I) (M := M) g) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
      -(heatPower (I := I) (M := M) g 1 t u_0) +
        mildSolution (I := I) (M := M) g (f 0) f' t⟫_ℝ =
      -(EigenIdx.lambda (I := I) (M := M) i) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ +
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f t⟫_ℝ := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  set lam := EigenIdx.lambda (I := I) (M := M) i
  let h : ℝ → ℝ := fun s => ⟪b i, f s⟫_ℝ
  let dh : ℝ → ℝ := fun s => ⟪b i, f' s⟫_ℝ
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hderiv : ∀ s : ℝ, HasDerivAt h (dh s) s := by
    intro s
    have hcomp := (innerSL (𝕜 := ℝ)
      (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
      (b i)).hasFDerivAt.comp_hasDerivAt s (hf s)
    simpa [h, dh, Function.comp_def, innerSL_apply_apply] using hcomp
  have hdh : Continuous dh := by
    exact (innerSL (𝕜 := ℝ)
      (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
      (b i)).continuous.comp hf'
  have hconv := exp_convolution_derivative_identity (t := t) lam hderiv hdh
  have horig := mildSolution_inner_basis (I := I) (M := M) g u_0 hf_cont ht.le i
  have hder := mildSolution_inner_basis (I := I) (M := M) g (f 0) hf' ht.le i
  rw [inner_add_right, inner_neg_right,
    heatPower_inner_eigenbasis (I := I) (M := M) g 1 ht i u_0,
    pow_one, hder, horig]
  change -(lam * Real.exp (-lam * t) * ⟪b i, u_0⟫_ℝ) +
      (Real.exp (-lam * t) * h 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * dh s) =
    -lam * (Real.exp (-lam * t) * ⟪b i, u_0⟫_ℝ +
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * h s) + h t
  rw [hconv]
  ring

theorem mildSolution_hasDerivAt_of_hasDerivAt_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f f' : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Continuous f') {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mildSolution (I := I) (M := M) g u_0 f)
      (-(heatPower (I := I) (M := M) g 1 t u_0) +
        mildSolution (I := I) (M := M) g (f 0) f' t) t := by
  let v : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    fun s => -(heatPower (I := I) (M := M) g 1 s u_0) +
      mildSolution (I := I) (M := M) g (f 0) f' s
  have hpow : ContinuousOn
      (fun s : ℝ => heatPower (I := I) (M := M) g 1 s u_0) (Set.Ioi 0) :=
    (continuousOn_heatPower_Ioi (I := I) (M := M) g 1).clm_apply continuousOn_const
  have hmild : ContinuousOn
      (mildSolution (I := I) (M := M) g (f 0) f') (Set.Ioi 0) :=
    (mildSolution_continuous (I := I) (M := M) g (f 0) hf').mono Ioi_subset_Ici_self
  have hv : ContinuousOn v (Set.Ioi 0) := hpow.neg.add hmild
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  apply hasDerivAt_of_inner_hilbertBasis
    (resolventHilbertEigenbasisSigma (I := I) (M := M) g)
    isOpen_Ioi hv
  · intro s hs i
    have hmodal := hasDerivAt_mildSolution_inner_basis
      (I := I) (M := M) g u_0 hf_cont hs i
    have hcoeff := mildSolution_strongDerivative_inner_basis
      (I := I) (M := M) g u_0 hf hf' hs i
    rw [hcoeff]
    exact hmodal
  · exact ht

theorem mildSolution_isStrongSolutionAt_of_hasDerivAt_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f f' : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Continuous f') {t : ℝ} (ht : 0 < t) :
    IsStrongSolutionAt (I := I) (M := M) g
      (mildSolution (I := I) (M := M) g u_0 f) f t := by
  let derivative := -(heatPower (I := I) (M := M) g 1 t u_0) +
    mildSolution (I := I) (M := M) g (f 0) f' t
  let laplacian := derivative - f t
  have hcoeff : ∀ i : EigenIdx (I := I) (M := M) g,
      ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, laplacian⟫_ℝ =
        -(EigenIdx.lambda (I := I) (M := M) i) *
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
            mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ := by
    intro i
    rw [show laplacian = derivative - f t from rfl, inner_sub_right,
      show derivative = -(heatPower (I := I) (M := M) g 1 t u_0) +
        mildSolution (I := I) (M := M) g (f 0) f' t from rfl,
      mildSolution_strongDerivative_inner_basis
        (I := I) (M := M) g u_0 hf hf' ht i]
    ring
  obtain ⟨u_h, hu_h, hlap⟩ :=
    (exists_laplacianDomain_lift_iff_inner_eigenbasis
      (I := I) (M := M) (g := g)
      (u := mildSolution (I := I) (M := M) g u_0 f t) (w := laplacian)).mpr hcoeff
  refine ⟨u_h, hu_h, ?_⟩
  rw [hlap]
  have hderiv := mildSolution_hasDerivAt_of_hasDerivAt_forcing
    (I := I) (M := M) g u_0 hf hf' ht
  change HasDerivAt (mildSolution (I := I) (M := M) g u_0 f)
    (laplacian + f t) t
  convert hderiv using 1
  change (derivative - f t) + f t = derivative
  abel

theorem mildSolution_isStrongSolutionOn_of_hasDerivAt_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f f' : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Continuous f') :
    IsStrongSolutionOn (I := I) (M := M) g
      (mildSolution (I := I) (M := M) g u_0 f) f (Set.Ioi 0) := by
  intro t ht
  exact mildSolution_isStrongSolutionAt_of_hasDerivAt_forcing
    (I := I) (M := M) g u_0 hf hf' ht

theorem mildSolution_hasDerivAt_of_contDiff_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mildSolution (I := I) (M := M) g u_0 f)
      (-(heatPower (I := I) (M := M) g 1 t u_0) +
        mildSolution (I := I) (M := M) g (f 0) (deriv f) t) t := by
  apply mildSolution_hasDerivAt_of_hasDerivAt_forcing
    (I := I) (M := M) g u_0 (f' := deriv f)
  · intro s
    exact (hf.differentiable (by norm_num) s).hasDerivAt
  · exact hf.continuous_deriv_one
  · exact ht

theorem mildSolution_isStrongSolutionOn_of_contDiff_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContDiff ℝ 1 f) :
    IsStrongSolutionOn (I := I) (M := M) g
      (mildSolution (I := I) (M := M) g u_0 f) f (Set.Ioi 0) := by
  apply mildSolution_isStrongSolutionOn_of_hasDerivAt_forcing
    (I := I) (M := M) g u_0 (f' := deriv f)
  · intro s
    exact (hf.differentiable (by norm_num) s).hasDerivAt
  · exact hf.continuous_deriv_one

end HeatEquation
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Heat/Semigroup/Solution/Strong.lean ======
