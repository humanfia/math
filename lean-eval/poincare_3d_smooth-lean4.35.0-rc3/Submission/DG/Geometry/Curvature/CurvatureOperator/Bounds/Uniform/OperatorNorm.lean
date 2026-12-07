-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/PointwiseBounds/UniformChartCoefficients.lean, DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Curvature/RiemannTensor.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/OperatorNorm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalSecondDerivativeFormula
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Analysis.Sobolev.Chart.SmoothDensity.Defs
import Submission.DG.Analysis.Elliptic.TensorRegularity.Defs
import Submission.DG.Geometry.Curvature.Riemann.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
import Submission.DG.Geometry.Metric.Coordinates.QuadraticBounds
import Submission.DG.Analysis.Spectral.Tensor.UniformChartBounds.Metric.GramUpperBound
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/PointwiseBounds/UniformChartCoefficients.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma pouTsupport_image_isCompact (α : M) :
    IsCompact
      ((fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
        tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) := by
  classical
  have h_tsupp_compact : IsCompact (tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    (isClosed_tsupport _).isCompact
  have h_tsupp_sub :
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
        (extChartAt I α).source := by
    intro x hx
    rw [extChartAt_source (I := I)]
    exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α hx
  have h_cont_extChart : ContinuousOn (extChartAt I α)
      (tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    (continuousOn_extChartAt α).mono h_tsupp_sub
  have h_image_compact : IsCompact ((extChartAt I α) ''
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    h_tsupp_compact.image_of_continuousOn h_cont_extChart
  have h_te_image_compact : IsCompact
      ((toEuclidean (E := E)) ''
        ((extChartAt I α) ''
          tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))) :=
    h_image_compact.image toEuclidean.continuous
  have h_image_eq :
      ((fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
        tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) =
      (toEuclidean (E := E)) ''
        ((extChartAt I α) ''
          tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) := by
    rw [Set.image_image]
  rw [h_image_eq]
  exact h_te_image_compact

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma pouTsupport_image_subset_chartTargetEuclid (α : M) :
    ((fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  classical
  rintro y ⟨b, hb_tsupp, rfl⟩
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]
    exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate
      I M α hb_tsupp
  have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  exact ⟨(extChartAt I α) b, hb_target, rfl⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma exists_sup_bound_of_contDiffOn_on_compact_subset
    {U : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKU : K ⊆ U) {f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, |f y| ≤ C := by
  classical
  have hcont : ContinuousOn f U := hf.continuousOn
  have hcontK : ContinuousOn f K := hcont.mono hKU
  have hcontK_abs : ContinuousOn (fun y => |f y|) K := hcontK.abs
  rcases hK.bddAbove_image hcontK_abs with ⟨B, hB⟩
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro y hy
  exact (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)

theorem rawTensorConnLap_chartα_coeffs_uniform_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (idx : Fin r → Fin (Module.finrank ℝ E))
    (jdx : Fin s → Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          chartLeviCivitaGoodSet (I := I) α →
        (tensorChartComponentRaw (I := I) (M := M) g r s
              (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b) ^ 2 ≤
          K * (∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  (euclidPartial (E := E) l
                    (euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw
                          (I := I) (M := M) g r s T₀ α idx jdx)))
                    ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2 + 1) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hn_def : n = Module.finrank ℝ E := rfl
  set K_set : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
    with hK_set_def
  have hK_compact : IsCompact K_set :=
    pouTsupport_image_isCompact (I := I) (M := M) α
  have hK_sub : K_set ⊆ chartTargetEuclid (I := I) (M := M) α :=
    pouTsupport_image_subset_chartTargetEuclid (I := I) (M := M) α
  have h_each_C : ∀ kl : Fin n × Fin n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ K_set,
        |weightedInvGramEuclid (I := I) (M := M) g α kl.1 kl.2 y| ≤ C := by
    intro kl
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (weightedInvGramEuclid_contDiffOn (I := I) (M := M) g α kl.1 kl.2)
  choose C_fn hC_fn_nn hC_fn_bd using h_each_C
  set B_C : ℝ :=
    (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty C_fn
    with hB_C_def
  have hB_C_nn : 0 ≤ B_C := by
    rcases Finset.univ_nonempty (α := Fin n × Fin n) with ⟨kl₀, _⟩
    exact (hC_fn_nn kl₀).trans
      (Finset.le_sup'_of_le C_fn (Finset.mem_univ kl₀) (le_refl _))
  have hB_C_bd : ∀ k l : Fin n, ∀ y ∈ K_set,
      |weightedInvGramEuclid (I := I) (M := M) g α k l y| ≤ B_C := by
    intro k l y hy
    have h := hC_fn_bd ⟨k, l⟩ y hy
    refine h.trans ?_
    exact Finset.le_sup'_of_le C_fn (Finset.mem_univ (⟨k, l⟩ : Fin n × Fin n))
      (le_refl _)
  have h_chartPushed_raw_contDiffOn : ContDiffOn ℝ ∞
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx))
      (chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M) g r s
      (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_each_partial : ∀ k : Fin n,
      ContDiffOn ℝ ∞
        (euclidPartial (E := E) k
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx)))
        (chartTargetEuclid (I := I) (M := M) α) := fun k =>
    euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M) g r s T₀ α k idx jdx
  have h_each_partial2 : ∀ k l : Fin n,
      ContDiffOn ℝ ∞
        (euclidPartial (E := E) l
          (euclidPartial (E := E) k
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx))))
        (chartTargetEuclid (I := I) (M := M) α) := by
    intro k l
    set u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      euclidPartial (E := E) k
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx))
      with hu_def
    have hu := h_each_partial k
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin h_open.uniqueDiffOn).mp hsucc).2.2
    have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
        (chartTargetEuclid (I := I) (M := M) α) := by
      refine hfw.congr (fun z hz => ?_)
      exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) h_open hz).symm
    have hcomp : ContDiffOn ℝ ∞
        ((fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
            L (EuclideanSpace.single l 1)) ∘ (fun z => fderiv ℝ u z))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfderiv
    refine hcomp.congr (fun z _ => ?_)
    rfl
  set Coeff_LO_fn : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y =>
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx)) y -
      (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        weightedInvGramEuclid (I := I) (M := M) g α k l y *
          euclidPartial (E := E) l
            (euclidPartial (E := E) k
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s
                  T₀ α idx jdx))) y)
    with hCoeff_LO_fn_def
  have hCoeff_LO_fn_contDiffOn : ContDiffOn ℝ ∞ Coeff_LO_fn
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine ContDiffOn.sub h_chartPushed_raw_contDiffOn ?_
    refine ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => ?_))
    exact (weightedInvGramEuclid_contDiffOn (I := I) (M := M) g α k l).mul
      (h_each_partial2 k l)
  obtain ⟨B_LO, hB_LO_nn, hB_LO_bd⟩ :=
    exists_sup_bound_of_contDiffOn_on_compact_subset
      hK_compact hK_sub hCoeff_LO_fn_contDiffOn
  refine ⟨2 * ((n : ℝ) ^ 2 * B_C ^ 2 + 1) * (1 + B_LO ^ 2), by positivity, ?_⟩
  intro b hb_inter
  obtain ⟨U, _hU_open, hb_U, _hU_good, _Coeff_2, _Coeff_LO,
    _hC2_cd, _hCLO_cd, hidentity⟩ :=
    tensorChartComponentRaw_rawTensorConnLap_eq_chart_α_coord_formula
      (I := I) g r s α T₀ idx jdx hb_inter
  have hLHS := hidentity b hb_U
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hb_tsupp : b ∈ tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := hb_inter.1
  have hy_K : y ∈ K_set := ⟨b, hb_tsupp, rfl⟩
  let lhs : ℝ := tensorChartComponentRaw (I := I) (M := M) g r s
      (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b
  have hlhs_def : lhs = tensorChartComponentRaw (I := I) (M := M) g r s
      (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b := rfl
  have hlhs_eq_b : tensorChartComponentRaw (I := I) (M := M) g r s
      (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b = lhs := rfl
  have h_lhs_eq :
      lhs = (∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                weightedInvGramEuclid (I := I) (M := M) g α k l y *
                  euclidPartial (E := E) l
                    (euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M) g r s
                          T₀ α idx jdx))) y) +
              Coeff_LO_fn y := by
    have h_chartPushed_eq :
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s
            (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx)) y = lhs := by
      have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hb_inter.2
      have hb_source : b ∈ (extChartAt I α).source :=
        chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
      have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
        (extChartAt I α).map_source hb_source
      have hy_chartTarget : y ∈ chartTargetEuclid (I := I) (M := M) α :=
        ⟨(extChartAt I α) b, hb_target, rfl⟩
      rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy_chartTarget]
      have hsymm_te : (toEuclidean (E := E)).symm
          ((toEuclidean (E := E)) ((extChartAt I α) b)) = (extChartAt I α) b :=
        (toEuclidean (E := E)).symm_apply_apply _
      have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
        (extChartAt I α).left_inv hb_source
      simp only [hy_def, hsymm_te, hleft_inv, hlhs_def]
    simp only [hCoeff_LO_fn_def, h_chartPushed_eq]
    ring
  set principal_sum : ℝ := ∑ k : Fin (Module.finrank ℝ E),
                            ∑ l : Fin (Module.finrank ℝ E),
                              weightedInvGramEuclid (I := I) (M := M) g α k l y *
                                euclidPartial (E := E) l
                                  (euclidPartial (E := E) k
                                    (chartPushedRaw I α
                                      (tensorChartComponentRaw
                                        (I := I) (M := M) g r s T₀ α idx jdx))) y
    with hps_def
  let SumPart2 : ℝ := ∑ k : Fin (Module.finrank ℝ E),
                  ∑ l : Fin (Module.finrank ℝ E),
                    (euclidPartial (E := E) l
                      (euclidPartial (E := E) k
                        (chartPushedRaw I α
                          (tensorChartComponentRaw
                            (I := I) (M := M) g r s T₀ α idx jdx)))
                      y) ^ 2
  have hSumPart2_def : SumPart2 = ∑ k : Fin (Module.finrank ℝ E),
                  ∑ l : Fin (Module.finrank ℝ E),
                    (euclidPartial (E := E) l
                      (euclidPartial (E := E) k
                        (chartPushedRaw I α
                          (tensorChartComponentRaw
                            (I := I) (M := M) g r s T₀ α idx jdx)))
                      y) ^ 2 := rfl
  have hSumPart2_nn : 0 ≤ SumPart2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h_principal_sq : principal_sum ^ 2 ≤ (n : ℝ) ^ 2 * B_C ^ 2 * SumPart2 := by
    set Ckl : Fin n → Fin n → ℝ :=
      fun k l => weightedInvGramEuclid (I := I) (M := M) g α k l y with hCkl_def
    set Dkl : Fin n → Fin n → ℝ :=
      fun k l => euclidPartial (E := E) l
        (euclidPartial (E := E) k
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx))) y
      with hDkl_def
    have hps_eq : principal_sum = ∑ k : Fin n, ∑ l : Fin n, Ckl k l * Dkl k l :=
      rfl
    have h_cs : (∑ k : Fin n, ∑ l : Fin n, Ckl k l * Dkl k l) ^ 2 ≤
        (∑ k : Fin n, ∑ l : Fin n, Ckl k l ^ 2) *
          (∑ k : Fin n, ∑ l : Fin n, Dkl k l ^ 2) := by
      have h_prod_sum : ∀ (φ : Fin n × Fin n → ℝ),
          (∑ k : Fin n, ∑ l : Fin n, φ ⟨k, l⟩) =
            ∑ kl : Fin n × Fin n, φ kl := by
        intro φ
        rw [← Finset.sum_product']
        rfl
      have h1 := h_prod_sum (fun kl => Ckl kl.1 kl.2 * Dkl kl.1 kl.2)
      have h2 := h_prod_sum (fun kl => Ckl kl.1 kl.2 ^ 2)
      have h3 := h_prod_sum (fun kl => Dkl kl.1 kl.2 ^ 2)
      rw [h1, h2, h3]
      exact Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin n × Fin n))
        (fun kl => Ckl kl.1 kl.2) (fun kl => Dkl kl.1 kl.2)
    have h_C_sq_bd : (∑ k : Fin n, ∑ l : Fin n, Ckl k l ^ 2) ≤
        (n : ℝ) ^ 2 * B_C ^ 2 := by
      have h_each : ∀ k l : Fin n, Ckl k l ^ 2 ≤ B_C ^ 2 := by
        intro k l
        have h1 : |Ckl k l| ≤ B_C := hB_C_bd k l y hy_K
        have h2 : Ckl k l ^ 2 = |Ckl k l| ^ 2 := (sq_abs _).symm
        rw [h2]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (∑ k : Fin n, ∑ l : Fin n, Ckl k l ^ 2)
          ≤ ∑ k : Fin n, ∑ l : Fin n, B_C ^ 2 :=
            Finset.sum_le_sum (fun k _ =>
              Finset.sum_le_sum (fun l _ => h_each k l))
        _ = (n : ℝ) ^ 2 * B_C ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
    calc principal_sum ^ 2
        = (∑ k : Fin n, ∑ l : Fin n, Ckl k l * Dkl k l) ^ 2 := by rw [hps_eq]
      _ ≤ (∑ k : Fin n, ∑ l : Fin n, Ckl k l ^ 2) *
            (∑ k : Fin n, ∑ l : Fin n, Dkl k l ^ 2) := h_cs
      _ ≤ ((n : ℝ) ^ 2 * B_C ^ 2) *
            (∑ k : Fin n, ∑ l : Fin n, Dkl k l ^ 2) := by
            have hD_nn : 0 ≤ ∑ k : Fin n, ∑ l : Fin n, Dkl k l ^ 2 :=
              Finset.sum_nonneg (fun _ _ =>
                Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            exact mul_le_mul_of_nonneg_right h_C_sq_bd hD_nn
      _ = (n : ℝ) ^ 2 * B_C ^ 2 * SumPart2 := by rfl
  have h_LO_abs : |Coeff_LO_fn y| ≤ B_LO := hB_LO_bd y hy_K
  have h_LO_sq : (Coeff_LO_fn y) ^ 2 ≤ B_LO ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (Coeff_LO_fn y)) h_LO_abs 2
    rw [sq_abs] at this
    exact this
  have h_lhs_sq : lhs ^ 2 ≤ 2 * principal_sum ^ 2 + 2 * (Coeff_LO_fn y) ^ 2 := by
    rw [h_lhs_eq]
    nlinarith [sq_nonneg (principal_sum - Coeff_LO_fn y)]
  have h_final : lhs ^ 2 ≤
      2 * ((n : ℝ) ^ 2 * B_C ^ 2 + 1) * (1 + B_LO ^ 2) * (SumPart2 + 1) := by
    calc lhs ^ 2
        ≤ 2 * principal_sum ^ 2 + 2 * (Coeff_LO_fn y) ^ 2 := h_lhs_sq
      _ ≤ 2 * ((n : ℝ) ^ 2 * B_C ^ 2 * SumPart2) + 2 * B_LO ^ 2 := by
          gcongr
      _ ≤ 2 * ((n : ℝ) ^ 2 * B_C ^ 2 + 1) * (1 + B_LO ^ 2) * (SumPart2 + 1) := by
          have ha : 0 ≤ (n : ℝ) ^ 2 * B_C ^ 2 := by positivity
          have hb : 0 ≤ B_LO ^ 2 := sq_nonneg _
          nlinarith [hSumPart2_nn, ha, hb, mul_nonneg ha hSumPart2_nn,
            mul_nonneg hb hSumPart2_nn, mul_nonneg ha hb,
            mul_nonneg (mul_nonneg ha hb) hSumPart2_nn]
  rw [hlhs_eq_b, ← hSumPart2_def]
  exact h_final

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/PointwiseBounds/UniformChartCoefficients.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Curvature/RiemannTensor.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def chartRiemannEuclid (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => chartRiemannTensor (I := I) g α i j k l (toEuclidean.symm y)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartRiemannEuclid_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartRiemannEuclid (I := I) g α i j k l y =
      chartRiemannTensor (I := I) g α i j k l (toEuclidean.symm y) := rfl

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma partialDeriv_contDiffOn_interior_of_contDiffOn
    (α : M) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (interior ((extChartAt I α).target : Set E)))
    (a : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a f)
      (interior ((extChartAt I α).target : Set E)) := by
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ f)
      (interior ((extChartAt I α).target : Set E)) :=
    hf.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])
  have hrw : (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a f) =
      fun y => fderiv ℝ f y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a) := rfl
  rw [hrw]
  exact hfderiv.clm_apply contDiffOn_const

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannTensor_contDiffOn_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartRiemannTensor (I := I) g α i j k l)
      (interior ((extChartAt I α).target : Set E)) := by
  classical
  set U : Set E := interior ((extChartAt I α).target : Set E) with hU_def
  have hΓ : ∀ p q r : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α p q r) U :=
    fun p q r => chartChristoffel_contDiffOn_interior (I := I) g α p q r
  have hdΓ1 : ContDiffOn ℝ ∞
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l)) U :=
    partialDeriv_contDiffOn_interior_of_contDiffOn (I := I) α (hΓ i k l) j
  have hdΓ2 : ContDiffOn ℝ ∞
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l)) U :=
    partialDeriv_contDiffOn_interior_of_contDiffOn (I := I) α (hΓ i j l) k
  have hΓΓ : ContDiffOn ℝ ∞
      (fun y : E => ∑ m : Fin (Module.finrank ℝ E),
        (chartChristoffel (I := I) g α j m l y *
            chartChristoffel (I := I) g α i k m y -
          chartChristoffel (I := I) g α k m l y *
            chartChristoffel (I := I) g α i j m y)) U := by
    refine ContDiffOn.sum (fun m _ => ?_)
    exact ((hΓ j m l).mul (hΓ i k m)).sub ((hΓ k m l).mul (hΓ i j m))
  have hrw : (chartRiemannTensor (I := I) g α i j k l) =
      fun y : E =>
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l) y) +
        (∑ m : Fin (Module.finrank ℝ E),
          (chartChristoffel (I := I) g α j m l y *
              chartChristoffel (I := I) g α i k m y -
            chartChristoffel (I := I) g α k m l y *
              chartChristoffel (I := I) g α i j m y)) := by
    funext y; rw [chartRiemannTensor_def]
  rw [hrw]
  exact (hdΓ1.sub hdΓ2).add hΓΓ

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannEuclid_contDiffOn [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartRiemannEuclid (I := I) g α i j k l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hE_int : ContDiffOn ℝ ∞ (chartRiemannTensor (I := I) g α i j k l)
      (interior ((extChartAt I α).target : Set E)) :=
    chartRiemannTensor_contDiffOn_interior (I := I) g α i j k l
  have htarget_open : IsOpen ((extChartAt I α).target : Set E) :=
    isOpen_extChartAt_target (I := I) α
  have hE : ContDiffOn ℝ ∞ (chartRiemannTensor (I := I) g α i j k l)
      ((extChartAt I α).target) := by
    rw [show ((extChartAt I α).target : Set E) =
        interior ((extChartAt I α).target : Set E) from
      htarget_open.interior_eq.symm]
    exact hE_int
  have hcomp :
      ContDiffOn ℝ ∞
        (chartRiemannTensor (I := I) g α i j k l ∘
          (toEuclidean.symm :
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
        (chartTargetEuclid (I := I) (M := M) α) := by
    refine hE.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      exact DifferentialGeometry.Analysis.Laplacian.MetricExtension.toEuclidean_symm_mem_target
        (I := I) (M := M) hy
  exact hcomp

theorem exists_chartRiemannData_uniform_bound_pouTsupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          chartLeviCivitaGoodSet (I := I) α →
        ∀ (i j k l : Fin (Module.finrank ℝ E)),
          |chartRiemannTensor (I := I) g α i j k l ((extChartAt I α) b)| ≤ C := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set K_set : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
    with hK_set_def
  have hK_compact : IsCompact K_set :=
    pouTsupport_image_isCompact (I := I) (M := M) α
  have hK_sub : K_set ⊆ chartTargetEuclid (I := I) (M := M) α :=
    pouTsupport_image_subset_chartTargetEuclid (I := I) (M := M) α
  have h_each : ∀ q : (Fin n × Fin n) × (Fin n × Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ K_set,
        |chartRiemannEuclid (I := I) g α q.1.1 q.1.2 q.2.1 q.2.2 y| ≤ C := by
    intro q
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (chartRiemannEuclid_contDiffOn (I := I) (M := M) g α q.1.1 q.1.2 q.2.1 q.2.2)
  choose C_fn hC_fn_nn hC_fn_bd using h_each
  set C : ℝ :=
    (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).sup'
      Finset.univ_nonempty C_fn with hC_def
  have hC_nn : 0 ≤ C := by
    rcases Finset.univ_nonempty
      (α := (Fin n × Fin n) × (Fin n × Fin n)) with ⟨q₀, _⟩
    exact (hC_fn_nn q₀).trans
      (Finset.le_sup'_of_le C_fn (Finset.mem_univ q₀) (le_refl _))
  refine ⟨C, hC_nn, ?_⟩
  intro b hb_inter i j k l
  have hb_tsupp : b ∈ tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := hb_inter.1
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hy_K : y ∈ K_set := ⟨b, hb_tsupp, rfl⟩
  have hval : chartRiemannEuclid (I := I) g α i j k l y =
      chartRiemannTensor (I := I) g α i j k l ((extChartAt I α) b) := by
    rw [chartRiemannEuclid_def, hy_def]
    congr 1
    exact toEuclidean.symm_apply_apply ((extChartAt I α) b)
  have hbd_q := hC_fn_bd ((i, j), (k, l)) y hy_K
  have hq_le : C_fn ((i, j), (k, l)) ≤ C :=
    Finset.le_sup'_of_le C_fn (Finset.mem_univ ((i, j), (k, l))) (le_refl _)
  calc |chartRiemannTensor (I := I) g α i j k l ((extChartAt I α) b)|
      = |chartRiemannEuclid (I := I) g α i j k l y| := by rw [hval]
    _ ≤ C_fn ((i, j), (k, l)) := hbd_q
    _ ≤ C := hq_le

theorem exists_chartRiemannData_uniform_bound_compact
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧
      ∀ {α : M}, α ∈ chartAtlasPOUFinset (I := I) (M := M) →
        ∀ {b : M},
          b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
            chartLeviCivitaGoodSet (I := I) α →
          ∀ (i j k l : Fin (Module.finrank ℝ E)),
            |chartRiemannTensor (I := I) g α i j k l ((extChartAt I α) b)| ≤
              C_g := by
  classical
  have h_each : ∀ α : M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          chartLeviCivitaGoodSet (I := I) α →
        ∀ (i j k l : Fin (Module.finrank ℝ E)),
          |chartRiemannTensor (I := I) g α i j k l ((extChartAt I α) b)| ≤ C :=
    fun α => exists_chartRiemannData_uniform_bound_pouTsupport (I := I) (M := M) g α
  choose C_fn hC_fn_nn hC_fn_bd using h_each
  set S : Finset M := chartAtlasPOUFinset (I := I) (M := M) with hS_def
  set C_g : ℝ := ∑ α ∈ S, C_fn α with hC_g_def
  have hC_g_nn : 0 ≤ C_g :=
    Finset.sum_nonneg (fun α _ => hC_fn_nn α)
  refine ⟨C_g, hC_g_nn, ?_⟩
  intro α hα b hb_inter i j k l
  have hbd : |chartRiemannTensor (I := I) g α i j k l ((extChartAt I α) b)| ≤
      C_fn α := hC_fn_bd α hb_inter i j k l
  have hα_S : α ∈ S := hα
  have h_le : C_fn α ≤ C_g := by
    rw [hC_g_def]
    exact Finset.single_le_sum (f := C_fn) (fun a _ => hC_fn_nn a) hα_S
  exact hbd.trans h_le

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Curvature/RiemannTensor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/OperatorNorm.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_self_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0]; simp
  · exact (g.pos x v hv0).le


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
private lemma pouTsupport_subset_goodSet (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      chartLeviCivitaGoodSet (I := I) α := by
  intro b hb
  have heq : chartLeviCivitaGoodSet (I := I) α = (chartAt H α).source := by
    rw [DifferentialGeometry.Geometry.Connection.chartLeviCivitaGoodSet_eq_extChartAt_source
          (I := I) α]
    exact extChartAt_source_eq_chartAt_source (I := I) α
  rw [heq]
  exact chartAtlasPOU_isSubordinate I M α hb

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem exists_chartGramMatrix_quadForm_lower_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j * ξ i * ξ j := by
  obtain ⟨c, hc, hbound⟩ :=
    DifferentialGeometry.Tensor.Coordinates.exists_pos_mul_dotProduct_le_chartGramMatrix g α
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_isCompact (I := I) α)
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet (I := I) α)
  refine ⟨c, hc, fun b hb ξ => ?_⟩
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, sq, mul_comm, mul_left_comm,
    mul_assoc] using hbound b hb ξ

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma gInner_self_eq_chartGram_quadForm
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I x) :
    g.inner x v v =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j *
            (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).repr v i *
            (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).repr v j := by
  classical
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).repr v i with hc_def
  have hv : v = ∑ i, c i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).sum_repr v
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc_def, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hx i]
  have hdot := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g α x c
  have hgi : g.inner x (∑ i, c i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
        (∑ j, c j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
      = ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * c i * c j := by
    rw [← hdot]
    simp only [dotProduct, Matrix.mulVec, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  calc g.inner x v v
      = g.inner x (∑ i, c i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
          (∑ j, c j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) := by rw [← hv]
    _ = _ := hgi


omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma riemannOp_LeviCivita_chartAlpha_frame_expand
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx_good : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (v w u : TangentSpace I x) :
    riemannOp (cov := LeviCivita (I := I) g) x v w u =
      ∑ l : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr u i *
                (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr v j *
                (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr w k *
                chartRiemannTensor (I := I) g α i j k l (extChartAt I α x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x := by
  classical
  set eα : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x with heα_def
  set a : Fin (Module.finrank ℝ E) → ℝ :=
    fun j => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr v j with ha_def
  set b : Fin (Module.finrank ℝ E) → ℝ :=
    fun k => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr w k with hb_def
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr u i with hc_def
  have hv : v = ∑ j, a j • eα j := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).sum_repr v
    rw [← h]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ha_def, heα_def, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hx_base j]
  have hw : w = ∑ k, b k • eα k := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).sum_repr w
    rw [← h]; refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hb_def, heα_def, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hx_base k]
  have hu : u = ∑ i, c i • eα i := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).sum_repr u
    rw [← h]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc_def, heα_def, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hx_base i]
  have hbasis : ∀ i j k : Fin (Module.finrank ℝ E),
      riemannOp (cov := LeviCivita (I := I) g) x (eα j) (eα k) (eα i) =
        ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) g α i j k l (extChartAt I α x) • eα l := by
    intro i j k
    have hgood : x ∈ chartLeviCivitaGoodSet (I := I) α := hx_good
    exact riemannOp_chartBasisVec_alpha_eq (I := I) g α i j k hgood
  have htri : riemannOp (cov := LeviCivita (I := I) g) x v w u =
      ∑ i, ∑ k, ∑ j, (c i * (b k * a j)) •
        riemannOp (cov := LeviCivita (I := I) g) x (eα j) (eα k) (eα i) := by
    conv_lhs => rw [hv, hw, hu]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, Finset.smul_sum, smul_smul]
  rw [htri]
  have hexpand : (∑ i, ∑ k, ∑ j, (c i * (b k * a j)) •
        riemannOp (cov := LeviCivita (I := I) g) x (eα j) (eα k) (eα i)) =
      ∑ i, ∑ k, ∑ j, ∑ l,
        (c i * a j * b k *
          chartRiemannTensor (I := I) g α i j k l (extChartAt I α x)) • eα l := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hbasis i j k, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [smul_smul]
    congr 1
    ring
  rw [hexpand]
  set t : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i j k l => (c i * a j * b k *
      chartRiemannTensor (I := I) g α i j k l (extChartAt I α x)) • eα l with ht_def
  change (∑ i, ∑ k, ∑ j, ∑ l, t i j k l) =
      ∑ l, (∑ i, ∑ j, ∑ k, (c i * a j * b k *
        chartRiemannTensor (I := I) g α i j k l (extChartAt I α x))) • eα l
  have hRHS_distr : (∑ l, (∑ i, ∑ j, ∑ k, (c i * a j * b k *
          chartRiemannTensor (I := I) g α i j k l (extChartAt I α x))) • eα l) =
      ∑ l, ∑ i, ∑ j, ∑ k, t i j k l := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_smul]
  rw [hRHS_distr]
  rw [show (∑ i, ∑ k, ∑ j, ∑ l, t i j k l) = ∑ i, ∑ k, ∑ l, ∑ j, t i j k l from by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]]
  rw [show (∑ i, ∑ k, ∑ l, ∑ j, t i j k l) = ∑ i, ∑ l, ∑ k, ∑ j, t i j k l from by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma riemannOp_normSq_le_chartConstants
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx_good : x ∈ chartLeviCivitaGoodSet (I := I) α)
    {CR CG cg : ℝ} (hCG : 0 ≤ CG) (hcg : 0 < cg)
    (hCRbound : ∀ i j k l : Fin (Module.finrank ℝ E),
      |chartRiemannTensor (I := I) g α i j k l (extChartAt I α x)| ≤ CR)
    (hCGbound : ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * ξ i * ξ j ≤
        CG * ∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2)
    (hcgbound : ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      cg * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * ξ i * ξ j)
    (v w u : TangentSpace I x) :
    g.inner x (riemannOp (cov := LeviCivita (I := I) g) x v w u)
        (riemannOp (cov := LeviCivita (I := I) g) x v w u) ≤
      CG * CR ^ 2 * (Module.finrank ℝ E : ℝ) ^ 4 * cg⁻¹ ^ 3 *
        g.inner x v v * g.inner x w w * g.inner x u u := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set a : Fin n → ℝ := fun j => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr v j with ha_def
  set b : Fin n → ℝ := fun k => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr w k with hb_def
  set c : Fin n → ℝ := fun i => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr u i with hc_def
  set R : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun i j k l => chartRiemannTensor (I := I) g α i j k l (extChartAt I α x) with hR_def
  set coeff : Fin n → ℝ := fun l => ∑ i, ∑ j, ∑ k, c i * a j * b k * R i j k l with hcoeff_def
  have hRvwu : riemannOp (cov := LeviCivita (I := I) g) x v w u =
      ∑ l, coeff l • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x := by
    rw [riemannOp_LeviCivita_chartAlpha_frame_expand (I := I) g α hx_base hx_good v w u]
  have hgnorm_eq : g.inner x (riemannOp (cov := LeviCivita (I := I) g) x v w u)
        (riemannOp (cov := LeviCivita (I := I) g) x v w u) =
      ∑ l, ∑ l', DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x l l' * coeff l * coeff l' := by
    rw [hRvwu]
    have hdot := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g α x coeff
    rw [← hdot]
    simp only [dotProduct, Matrix.mulVec, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l' _ => ?_)
    ring
  have hgnorm_le_CGcoeff : g.inner x (riemannOp (cov := LeviCivita (I := I) g) x v w u)
        (riemannOp (cov := LeviCivita (I := I) g) x v w u) ≤
      CG * ∑ l, coeff l ^ 2 := by
    rw [hgnorm_eq]; exact hCGbound coeff
  set Sa : ℝ := ∑ j, |a j| with hSa_def
  set Sb : ℝ := ∑ k, |b k| with hSb_def
  set Sc : ℝ := ∑ i, |c i| with hSc_def
  have hk_collapse : ∀ i j : Fin n,
      (∑ k, |c i| * |a j| * |b k|) = |c i| * |a j| * Sb := by
    intro i j
    rw [hSb_def, Finset.mul_sum]
  have hj_collapse : ∀ i : Fin n,
      (∑ j, |c i| * |a j| * Sb) = |c i| * Sa * Sb := by
    intro i
    rw [hSa_def]
    rw [show |c i| * (∑ j, |a j|) * Sb = (∑ j, |a j|) * (|c i| * Sb) from by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_); ring
  have hprod_factor : (∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k|) = Sc * (Sa * Sb) := by
    have hstep : (∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k|) =
        ∑ i, |c i| * Sa * Sb := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show (∑ j, ∑ k, |c i| * |a j| * |b k|) = ∑ j, |c i| * |a j| * Sb from
        Finset.sum_congr rfl (fun j _ => hk_collapse i j)]
      exact hj_collapse i
    rw [hstep, hSc_def]
    rw [show (∑ i, |c i| * Sa * Sb) = (∑ i, |c i|) * (Sa * Sb) from by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_); ring]
  have hcoeff_abs : ∀ l, |coeff l| ≤ CR * (Sc * Sa * Sb) := by
    intro l
    rw [hcoeff_def]
    have hstep : |∑ i, ∑ j, ∑ k, c i * a j * b k * R i j k l| ≤
        ∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k| * CR := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => ?_))
      rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCRbound i j k l)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    refine le_trans hstep ?_
    have heq : (∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k| * CR) =
        (∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k|) * CR := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
    rw [heq, hprod_factor]
    exact le_of_eq (by ring)
  have hcoeff_sq : ∀ l, coeff l ^ 2 ≤ CR ^ 2 * (Sc * Sa * Sb) ^ 2 := by
    intro l
    have h1 : |coeff l| ≤ CR * (Sc * Sa * Sb) := hcoeff_abs l
    calc coeff l ^ 2 = |coeff l| ^ 2 := (sq_abs _).symm
      _ ≤ (CR * (Sc * Sa * Sb)) ^ 2 := by
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = CR ^ 2 * (Sc * Sa * Sb) ^ 2 := by ring
  have hsum_coeff_sq : ∑ l, coeff l ^ 2 ≤
      (n : ℝ) * (CR ^ 2 * (Sc * Sa * Sb) ^ 2) := by
    calc ∑ l, coeff l ^ 2 ≤ ∑ _l : Fin n, CR ^ 2 * (Sc * Sa * Sb) ^ 2 :=
          Finset.sum_le_sum (fun l _ => hcoeff_sq l)
      _ = (n : ℝ) * (CR ^ 2 * (Sc * Sa * Sb) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSa_sq : Sa ^ 2 ≤ (n : ℝ) * ∑ j, a j ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => |a j|)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have heq : ∑ j, |a j| ^ 2 = ∑ j, a j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => sq_abs _)
    rw [heq] at h
    exact h
  have hSb_sq : Sb ^ 2 ≤ (n : ℝ) * ∑ k, b k ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => |b k|)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have heq : ∑ k, |b k| ^ 2 = ∑ k, b k ^ 2 :=
      Finset.sum_congr rfl (fun k _ => sq_abs _)
    rw [heq] at h
    exact h
  have hSc_sq : Sc ^ 2 ≤ (n : ℝ) * ∑ i, c i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => |c i|)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have heq : ∑ i, |c i| ^ 2 = ∑ i, c i ^ 2 :=
      Finset.sum_congr rfl (fun i _ => sq_abs _)
    rw [heq] at h
    exact h
  have hgvv_eq : g.inner x v v =
      ∑ i, ∑ j, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * a i * a j := by
    rw [gInner_self_eq_chartGram_quadForm (I := I) g α hx_base v]
  have hgww_eq : g.inner x w w =
      ∑ i, ∑ j, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * b i * b j := by
    rw [gInner_self_eq_chartGram_quadForm (I := I) g α hx_base w]
  have hguu_eq : g.inner x u u =
      ∑ i, ∑ j, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * c i * c j := by
    rw [gInner_self_eq_chartGram_quadForm (I := I) g α hx_base u]
  have hQa_le : ∑ j, a j ^ 2 ≤ cg⁻¹ * g.inner x v v := by
    have hlow : cg * (∑ j, a j ^ 2) ≤ g.inner x v v := by rw [hgvv_eq]; exact hcgbound a
    rw [inv_mul_eq_div, le_div_iff₀' hcg]; exact hlow
  have hQb_le : ∑ k, b k ^ 2 ≤ cg⁻¹ * g.inner x w w := by
    have hlow : cg * (∑ k, b k ^ 2) ≤ g.inner x w w := by rw [hgww_eq]; exact hcgbound b
    rw [inv_mul_eq_div, le_div_iff₀' hcg]; exact hlow
  have hQc_le : ∑ i, c i ^ 2 ≤ cg⁻¹ * g.inner x u u := by
    have hlow : cg * (∑ i, c i ^ 2) ≤ g.inner x u u := by rw [hguu_eq]; exact hcgbound c
    rw [inv_mul_eq_div, le_div_iff₀' hcg]; exact hlow
  have hgvv_nonneg : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) g x v
  have hgww_nonneg : 0 ≤ g.inner x w w := metric_inner_self_nonneg (I := I) g x w
  have hguu_nonneg : 0 ≤ g.inner x u u := metric_inner_self_nonneg (I := I) g x u
  have hQa_nonneg : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQb_nonneg : 0 ≤ ∑ k, b k ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQc_nonneg : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hCG_nonneg : 0 ≤ CG := hCG
  have hScab_sq : (Sc * Sa * Sb) ^ 2 ≤
      (n : ℝ) ^ 3 * ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)) := by
    have hexp : (Sc * Sa * Sb) ^ 2 = Sc ^ 2 * Sa ^ 2 * Sb ^ 2 := by ring
    rw [hexp]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hScsq_nn : (0 : ℝ) ≤ Sc ^ 2 := sq_nonneg _
    have hSasq_nn : (0 : ℝ) ≤ Sa ^ 2 := sq_nonneg _
    have hnQc_nn : (0 : ℝ) ≤ (n : ℝ) * ∑ i, c i ^ 2 :=
      mul_nonneg hn_nonneg hQc_nonneg
    have hnQa_nn : (0 : ℝ) ≤ (n : ℝ) * ∑ j, a j ^ 2 :=
      mul_nonneg hn_nonneg hQa_nonneg
    calc Sc ^ 2 * Sa ^ 2 * Sb ^ 2
        ≤ ((n : ℝ) * ∑ i, c i ^ 2) * ((n : ℝ) * ∑ j, a j ^ 2) *
            ((n : ℝ) * ∑ k, b k ^ 2) :=
          mul_le_mul (mul_le_mul hSc_sq hSa_sq hSasq_nn hnQc_nn) hSb_sq (sq_nonneg _)
            (mul_nonneg hnQc_nn hnQa_nn)
      _ = (n : ℝ) ^ 3 * ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)) := by ring
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcg_inv_nonneg : (0 : ℝ) ≤ cg⁻¹ := le_of_lt (inv_pos.mpr hcg)
  have hCR2_nonneg : (0 : ℝ) ≤ CR ^ 2 := sq_nonneg _
  have hsum_coeff_sq' : ∑ l, coeff l ^ 2 ≤
      CR ^ 2 * (n : ℝ) ^ 4 * ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)) := by
    calc ∑ l, coeff l ^ 2 ≤ (n : ℝ) * (CR ^ 2 * (Sc * Sa * Sb) ^ 2) := hsum_coeff_sq
      _ ≤ (n : ℝ) * (CR ^ 2 *
            ((n : ℝ) ^ 3 * ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)))) := by
          gcongr
      _ = CR ^ 2 * (n : ℝ) ^ 4 *
            ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)) := by ring
  have hQprod_le : (∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2) ≤
      cg⁻¹ ^ 3 * (g.inner x u u * g.inner x v v * g.inner x w w) := by
    calc (∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)
        ≤ (cg⁻¹ * g.inner x u u) * (cg⁻¹ * g.inner x v v) * (cg⁻¹ * g.inner x w w) := by
          gcongr
      _ = cg⁻¹ ^ 3 * (g.inner x u u * g.inner x v v * g.inner x w w) := by ring
  calc g.inner x (riemannOp (cov := LeviCivita (I := I) g) x v w u)
        (riemannOp (cov := LeviCivita (I := I) g) x v w u)
      ≤ CG * ∑ l, coeff l ^ 2 := hgnorm_le_CGcoeff
    _ ≤ CG * (CR ^ 2 * (n : ℝ) ^ 4 *
          ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_coeff_sq' hCG_nonneg
    _ ≤ CG * (CR ^ 2 * (n : ℝ) ^ 4 *
          (cg⁻¹ ^ 3 * (g.inner x u u * g.inner x v v * g.inner x w w))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQprod_le
            (mul_nonneg hCR2_nonneg (pow_nonneg hn_nonneg 4))) hCG_nonneg
    _ = CG * CR ^ 2 * (n : ℝ) ^ 4 * cg⁻¹ ^ 3 *
          g.inner x v v * g.inner x w w * g.inner x u u := by ring

theorem exists_uniform_riemannOp_LeviCivita_gNorm_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ Kbase : ℝ, 0 ≤ Kbase ∧
      ∀ (x : M) (v w u : TangentSpace I x),
        g.inner x (riemannOp (cov := LeviCivita (I := I) g) x v w u)
            (riemannOp (cov := LeviCivita (I := I) g) x v w u) ≤
          Kbase * g.inner x v v * g.inner x w w * g.inner x u u := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  have hCR_ex : ∀ α : M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ∀ i j k l : Fin n,
          |chartRiemannTensor (I := I) g α i j k l (extChartAt I α b)| ≤ C := by
    intro α
    obtain ⟨C, hC0, hCbound⟩ :=
      exists_chartRiemannData_uniform_bound_pouTsupport (I := I) g α
    refine ⟨C, hC0, fun b hb i j k l => ?_⟩
    exact hCbound ⟨hb, pouTsupport_subset_goodSet (I := I) α hb⟩ i j k l
  have hCG_ex : ∀ α : M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ∀ ξ : Fin n → ℝ,
          ∑ i, ∑ j, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j * ξ i * ξ j ≤ C * ∑ i, ξ i ^ 2 := by
    intro α
    obtain ⟨C, hC0, hCbound⟩ :=
      exists_chartGramMatrix_quadForm_upper_bound_on_pouTsupport (I := I) g α
    refine ⟨C, hC0, fun b hb ξ => ?_⟩
    have h := hCbound hb ξ
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  choose CR hCR0 hCRbound using hCR_ex
  choose CG hCG0 hCGbound using hCG_ex
  choose cg hcg0 hcgbound using fun α =>
    exists_chartGramMatrix_quadForm_lower_bound_on_pouTsupport (I := I) g α
  set Kα : M → ℝ := fun α =>
    CG α * CR α ^ 2 * (n : ℝ) ^ 4 * (cg α)⁻¹ ^ 3 with hKα_def
  have hKα_nonneg : ∀ α, 0 ≤ Kα α := by
    intro α
    rw [hKα_def]
    have hcgα : 0 < cg α := hcg0 α
    have hinv : 0 ≤ (cg α)⁻¹ ^ 3 := by positivity
    have hCRα : 0 ≤ CR α := hCR0 α
    have hCGα : 0 ≤ CG α := hCG0 α
    positivity
  refine ⟨∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Kα α, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun α _ => hKα_nonneg α)
  intro x v w u
  have hsum := DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
    (I := I) (M := M) x
  have hex_pos : ∃ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ((chartAtlasPOU I M) α) x ≠ 0 := by
    by_contra hno
    have hno' : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M) α) x = 0 := by
      intro α hα
      by_contra hne
      exact hno ⟨α, hα, hne⟩
    have hzero : ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M) α) x = 0 :=
      Finset.sum_eq_zero (fun α hα => hno' α hα)
    rw [hzero] at hsum
    exact one_ne_zero hsum.symm
  obtain ⟨α, hα_mem, hα_pos⟩ := hex_pos
  have hx_tsupport : x ∈ tsupport
      (fun y : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y) := by
    apply subset_tsupport
    exact hα_pos
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) α :=
    pouTsupport_subset_goodSet (I := I) α hx_tsupport
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  have hpt := riemannOp_normSq_le_chartConstants (I := I) g α hx_base hx_good
    (CR := CR α) (CG := CG α) (cg := cg α) (hCG0 α) (hcg0 α)
    (fun i j k l => hCRbound α x hx_tsupport i j k l)
    (fun ξ => hCGbound α x hx_tsupport ξ)
    (fun ξ => hcgbound α x hx_tsupport ξ) v w u
  have hKα_le : Kα α ≤ ∑ β ∈ chartAtlasPOUFinset (I := I) (M := M), Kα β :=
    Finset.single_le_sum (fun β _ => hKα_nonneg β) hα_mem
  have hgvv_nonneg : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) g x v
  have hgww_nonneg : 0 ≤ g.inner x w w := metric_inner_self_nonneg (I := I) g x w
  have hguu_nonneg : 0 ≤ g.inner x u u := metric_inner_self_nonneg (I := I) g x u
  calc g.inner x (riemannOp (cov := LeviCivita (I := I) g) x v w u)
        (riemannOp (cov := LeviCivita (I := I) g) x v w u)
      ≤ Kα α * g.inner x v v * g.inner x w w * g.inner x u u := by
        rw [hKα_def]; exact hpt
    _ ≤ (∑ β ∈ chartAtlasPOUFinset (I := I) (M := M), Kα β) *
          g.inner x v v * g.inner x w w * g.inner x u u := by
        gcongr

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/OperatorNorm.lean ======
