-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/LeviCivita/Chart/Smoothness.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Defs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Local
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Submission.DG.Geometry.Connection.LeviCivita.Koszul.Formula
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Torsion
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Metric
import Submission.DG.Geometry.Connection.LeviCivita.Characterization.Torsion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Chart/Smoothness.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartLeviCivitaGoodSet_image_isOpen (α : M) :
    IsOpen ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  set S : Set M := chartLeviCivitaGoodSet (I := I) α
  have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) :=
    isOpen_interior
  have heq :
      (extChartAt I α) '' S =
        interior ((extChartAt I α).target : Set E) ∩ (extChartAt I α).symm ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hxS, ?_⟩
      change (extChartAt I α).symm (extChartAt I α x) ∈ S
      have hxsrc : x ∈ (extChartAt I α).source :=
        chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hxS
      rw [(extChartAt I α).left_inv hxsrc]
      exact hxS
    · rintro ⟨hy_int, hy_pre⟩
      refine ⟨(extChartAt I α).symm y, hy_pre, ?_⟩
      have hy_target : y ∈ (extChartAt I α).target := interior_subset hy_int
      exact (extChartAt I α).right_inv hy_target
  rw [heq]
  have hS_open : IsOpen S := chartLeviCivitaGoodSet_isOpen (I := I) α
  have hsymm_cont : ContinuousOn (extChartAt I α).symm
      (interior ((extChartAt I α).target : Set E)) := by
    have htgt_cont : ContinuousOn (extChartAt I α).symm
        ((extChartAt I α).target : Set E) :=
      continuousOn_extChartAt_symm α
    exact htgt_cont.mono interior_subset
  exact hsymm_cont.isOpen_inter_preimage hint_open hS_open

def christoffelBlockCLM (i k : Fin (Module.finrank ℝ E)) : E →L[ℝ] E :=
  (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).smulRight
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)

def christoffelCorrectionCLM (g : SmoothRiemannianMetric I M)
    (α : M) (σ : Π x : M, TangentSpace I x) (x : M) : E →L[ℝ] E :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (chartESectionRepr (I := I) α σ x) j *
            chartChristoffel (I := I) g α i j k (extChartAt I α x)) •
          christoffelBlockCLM (E := E) i k)

omit [NeZero (Module.finrank ℝ E)] in
lemma christoffelCorrectionCLM_apply
    (g : SmoothRiemannianMetric I M) (α : M)
    (σ : Π x : M, TangentSpace I x) (x : M) (w : E) :
    christoffelCorrectionCLM (I := I) g α σ x w =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w) i *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                    (chartESectionRepr (I := I) α σ x)) j *
                chartChristoffel (I := I) g α i j k (extChartAt I α x)) •
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
  classical
  unfold christoffelCorrectionCLM
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [smul_apply]
  change ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (chartESectionRepr (I := I) α σ x) j *
        chartChristoffel (I := I) g α i j k (extChartAt I α x)) •
      christoffelBlockCLM (E := E) i k w =
    _
  unfold christoffelBlockCLM
  rw [ContinuousLinearMap.smulRight_apply]
  change ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (chartESectionRepr (I := I) α σ x) j *
        chartChristoffel (I := I) g α i j k (extChartAt I α x)) •
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w) i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) = _
  rw [smul_smul]
  congr 1
  ring

omit [NeZero (Module.finrank ℝ E)] in
lemma christoffelCorrection_eq_christoffelCorrectionCLM
    (g : SmoothRiemannianMetric I M) (α : M)
    (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (w : E) :
    christoffelCorrection (I := I) g α x
        (chartESectionRepr (I := I) α σ x)
        (trivFromE (I := I) α x w) =
      christoffelCorrectionCLM (I := I) g α σ x w := by
  classical
  rw [christoffelCorrection_apply, christoffelCorrectionCLM_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hround :
      trivToE (I := I) α x (trivFromE (I := I) α x w) = w :=
    trivToE_trivFromE (I := I) α hx w
  rw [hround]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartE_pullback_contDiffOn_goodSet
    (α : M) {σ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ)
      (chartLeviCivitaGoodSet (I := I) α)) :
    ContDiffOn ℝ ∞
      (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  set hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_isOpen (I := I) α
  intro y hy
  rcases hy with ⟨x, hxS, rfl⟩
  have hx_source : x ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hxS
  have hx_base :
      x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hxS
  have hfE_at : ContMDiffAt I 𝓘(ℝ, E) ∞
      (chartESectionRepr (I := I) α σ) x := by
    have hσ_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% σ) x :=
      hσ.contMDiffAt (hgood_open.mem_nhds hxS)
    exact (contMDiffAt_section_iff_chartE I α σ (k := (⊤ : ℕ∞)) hx_base).mp hσ_at
  set φ := extChartAt I α
  have hxφ_source : x ∈ φ.source := by
    rw [extChartAt_source]; exact hx_source
  have hxφ_target : φ x ∈ φ.target := φ.map_source hxφ_source
  have hxφ_inv : φ.symm (φ x) = x := φ.left_inv hxφ_source
  have hsymm_at : ContMDiffWithinAt 𝓘(ℝ, E) I (∞ : WithTop ℕ∞) φ.symm φ.target (φ x) := by
    have hsymm_on : ContMDiffOn 𝓘(ℝ, E) I (∞ : WithTop ℕ∞) φ.symm φ.target :=
      contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := α)
    exact hsymm_on (φ x) hxφ_target
  have hcomp_at : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (chartESectionRepr (I := I) α σ ∘ φ.symm) φ.target (φ x) := by
    have hfE_at' : ContMDiffAt I 𝓘(ℝ, E) ∞
        (chartESectionRepr (I := I) α σ) (φ.symm (φ x)) := by
      rw [hxφ_inv]; exact hfE_at
    exact hfE_at'.comp_contMDiffWithinAt (φ x) hsymm_at
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at hcomp_at
  refine hcomp_at.mono ?_
  intro z hz
  rcases hz with ⟨x', hx'_good, rfl⟩
  exact interior_subset
    (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx'_good)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartE_section_repr_contMDiffOn_goodSet
    (α : M) {σ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ)
      (chartLeviCivitaGoodSet (I := I) α)) :
    ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun x : M => chartESectionRepr (I := I) α σ x)
      (chartLeviCivitaGoodSet (I := I) α) := by
  classical
  set hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_isOpen (I := I) α
  intro x hx
  have hx_base :
      x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hσ_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% σ) x :=
    hσ.contMDiffAt (hgood_open.mem_nhds hx)
  have h := (contMDiffAt_section_iff_chartE I α σ (k := (⊤ : ℕ∞)) hx_base).mp hσ_at
  exact h.contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
lemma chartE_section_repr_basis_component_contMDiffOn
    (α : M) {σ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ)
      (chartLeviCivitaGoodSet (I := I) α))
    (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M =>
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (chartESectionRepr (I := I) α σ x)) j)
      (chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have hbase :
      ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun x : M => chartESectionRepr (I := I) α σ x)
        (chartLeviCivitaGoodSet (I := I) α) :=
    chartE_section_repr_contMDiffOn_goodSet (I := I) α hσ
  have hcoord_clm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap) :=
    (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap).contMDiff
  intro x hx
  exact (hcoord_clm.contMDiffAt).comp_contMDiffWithinAt x (hbase x hx)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartChristoffel_contMDiffOn_goodSet
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M => chartChristoffel (I := I) g α i j k (extChartAt I α x))
      (chartLeviCivitaGoodSet (I := I) α) := by
  classical
  intro x hx
  have hx_source : x ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hx
  have hφ_at : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I α) x :=
    contMDiffAt_extChartAt' (I := I) (n := ∞) hx_source
  have hΓ_chart : ContDiffAt ℝ ∞ (chartChristoffel (I := I) g α i j k)
      (extChartAt I α x) := by
    have hΓ_on : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
        (interior (extChartAt I α).target) :=
      chartChristoffel_contDiffOn_interior (I := I) g α i j k
    have hxint :
        extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
      chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx
    exact hΓ_on.contDiffAt (isOpen_interior.mem_nhds hxint)
  exact (hΓ_chart.comp_contMDiffAt hφ_at).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
lemma christoffelCorrectionCLM_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {σ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ)
      (chartLeviCivitaGoodSet (I := I) α)) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (christoffelCorrectionCLM (I := I) g α σ)
      (chartLeviCivitaGoodSet (I := I) α) := by
  classical
  unfold christoffelCorrectionCLM
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun i _ => ?_)
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun j _ => ?_)
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun k _ => ?_)
  have hrepr_smooth :=
    chartE_section_repr_basis_component_contMDiffOn (I := I) α (j := j) hσ
  have hΓ_smooth :=
    chartChristoffel_contMDiffOn_goodSet (I := I) g α i j k
  have hscalar : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M =>
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (chartESectionRepr (I := I) α σ x)) j *
        chartChristoffel (I := I) g α i j k (extChartAt I α x))
      (chartLeviCivitaGoodSet (I := I) α) :=
    hrepr_smooth.mul hΓ_smooth
  have hblock_const : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun (_ : M) => christoffelBlockCLM (E := E) i k)
      (chartLeviCivitaGoodSet (I := I) α) :=
    contMDiffOn_const
  exact hscalar.smul hblock_const

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma fderiv_chartE_pullback_contDiffOn_goodSet
    (α : M) {σ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ)
      (chartLeviCivitaGoodSet (I := I) α)) :
    ContDiffOn ℝ ∞
      (fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm))
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have hpull : ContDiffOn ℝ ∞
      (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
    chartE_pullback_contDiffOn_goodSet (I := I) α hσ
  have himg_open := chartLeviCivitaGoodSet_image_isOpen (I := I) α
  have h_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [ENat.coe_top_add_one]
  exact hpull.fderiv_of_isOpen himg_open h_le

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma fderiv_chartE_pullback_contMDiffOn
    (α : M) {σ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ)
      (chartLeviCivitaGoodSet (I := I) α)) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun x : M =>
        fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
          (extChartAt I α x))
      (chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have h_fd_on := fderiv_chartE_pullback_contDiffOn_goodSet (I := I) α hσ
  have himg_open := chartLeviCivitaGoodSet_image_isOpen (I := I) α
  intro x hx
  have hx_source : x ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hx
  have hφ_at : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I α) x :=
    contMDiffAt_extChartAt' (I := I) (n := ∞) hx_source
  have hfd_chart : ContDiffAt ℝ ∞
      (fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm))
      (extChartAt I α x) :=
    h_fd_on.contDiffAt (himg_open.mem_nhds (Set.mem_image_of_mem _ hx))
  exact (hfd_chart.comp_contMDiffAt hφ_at).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
lemma inCoordinates_chartLeviCivita_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      α x α x (chartLeviCivita (I := I) g α σ x) =
      fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
        (extChartAt I α x) +
      christoffelCorrectionCLM (I := I) g α σ x := by
  classical
  have hx_base := chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  ext w
  have hLHS_unfold :
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        α x α x (chartLeviCivita (I := I) g α σ x) w =
      trivToE (I := I) α x
        ((chartLeviCivita (I := I) g α σ x) (trivFromE (I := I) α x w)) := rfl
  rw [hLHS_unfold]
  rw [chartLeviCivita_apply (I := I) g α σ hx (trivFromE (I := I) α x w)]
  rw [trivToE_trivFromE (I := I) α hx_base]
  rw [trivToE_trivFromE (I := I) α hx_base]
  rw [show christoffelCorrection (I := I) g α x
        (chartESectionRepr (I := I) α σ x) (trivFromE (I := I) α x w) =
      christoffelCorrectionCLM (I := I) g α σ x w from
    christoffelCorrection_eq_christoffelCorrectionCLM (I := I) g α σ hx_base w]
  rw [add_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartLeviCivita_contMDiffCovariantDerivativeOn
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContMDiffCovariantDerivativeOn (V := (TangentSpace I : M → Type _))
      E (∞ : WithTop ℕ∞) (chartLeviCivita (I := I) g α)
      (chartLeviCivitaGoodSet (I := I) α) where
  contMDiff := by
    intro σ hσ
    classical
    have hσ_inf : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ)
        (chartLeviCivitaGoodSet (I := I) α) := by
      have h_le : (∞ : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) + 1 := by
        rw [ENat.coe_top_add_one]
      exact hσ.of_le h_le
    have h_fd_on :=
      fderiv_chartE_pullback_contMDiffOn (I := I) α hσ_inf
    have h_χ_on :=
      christoffelCorrectionCLM_contMDiffOn (I := I) g α hσ_inf
    have h_sum : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun x : M =>
          fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
            (extChartAt I α x) +
          christoffelCorrectionCLM (I := I) g α σ x)
        (chartLeviCivitaGoodSet (I := I) α) :=
      h_fd_on.add h_χ_on
    intro x hx
    have hx_base :
        x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
      chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
    have hx_hom_base :
        x ∈ (trivializationAt (E →L[ℝ] E)
              (fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b) α).baseSet := by
      change x ∈ (trivializationAt E (TangentSpace I) α).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet
      exact ⟨hx_base, hx_base⟩
    rw [(trivializationAt (E →L[ℝ] E)
          (fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b) α).contMDiffWithinAt_section
      (chartLeviCivitaGoodSet (I := I) α) hx_hom_base]
    refine ((h_sum x hx).congr_of_eventuallyEq ?_ ?_)
    · filter_upwards
        [self_mem_nhdsWithin (s := chartLeviCivitaGoodSet (I := I) α)] with x' hx'
      symm
      have hcov :
          ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            α x' α x' (chartLeviCivita (I := I) g α σ x') =
          fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
            (extChartAt I α x') +
          christoffelCorrectionCLM (I := I) g α σ x' :=
        inCoordinates_chartLeviCivita_eq (I := I) g α σ hx'
      have htriv :
          (trivializationAt (E →L[ℝ] E)
              (fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b) α
              ⟨x', chartLeviCivita (I := I) g α σ x'⟩).2 =
            ContinuousLinearMap.inCoordinates E (TangentSpace I) E
              (TangentSpace I) α x' α x'
              (chartLeviCivita (I := I) g α σ x') := rfl
      rw [htriv, hcov]
    · symm
      have hcov :=
        inCoordinates_chartLeviCivita_eq (I := I) g α σ hx
      have htriv :
          (trivializationAt (E →L[ℝ] E)
              (fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b) α
              ⟨x, chartLeviCivita (I := I) g α σ x⟩).2 =
            ContinuousLinearMap.inCoordinates E (TangentSpace I) E
              (TangentSpace I) α x α x
              (chartLeviCivita (I := I) g α σ x) := rfl
      rw [htriv, hcov]

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Chart/Smoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Defs.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
lemma self_mem_chartLeviCivitaGoodSet (α : M) :
    α ∈ chartLeviCivitaGoodSet (I := I) α := by
  classical
  refine mem_chartLeviCivitaGoodSet_iff.mpr ⟨?_, ?_, ?_⟩
  · exact mem_extChartAt_source α
  · exact FiberBundle.mem_baseSet_trivializationAt' α
  · have hint : I.IsInteriorPoint α := BoundarylessManifold.isInteriorPoint
    exact (ModelWithCorners.isInteriorPoint_iff).mp hint

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
lemma iUnion_chartLeviCivitaGoodSet :
    (⋃ α : M, chartLeviCivitaGoodSet (I := I) α) = (Set.univ : Set M) := by
  classical
  refine Set.eq_univ_of_forall ?_
  intro x
  refine mem_iUnion.mpr ⟨x, ?_⟩
  exact self_mem_chartLeviCivitaGoodSet (I := I) (α := x)

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartLeviCivita_chart_overlap
    (g : SmoothRiemannianMetric I M) (α β : M)
    {Y : Π x : M, TangentSpace I x} {x : M}
    (hxα : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (hxβ : x ∈ chartLeviCivitaGoodSet (I := I) β)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    chartLeviCivita (I := I) g α Y x v =
      chartLeviCivita (I := I) g β Y x v := by
  classical
  obtain ⟨X, hXx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  have hX : MDiffAt (T% fun y => X y) x := X.mdifferentiableAt
  set s : Set M := {x} with hs
  have hxs : x ∈ s := rfl
  have hTFα : ∀ ⦃A B : Π y : M, TangentSpace I y⦄ ⦃y : M⦄,
      MDiffAt (T% A) y → MDiffAt (T% B) y → y ∈ s →
      chartLeviCivita (I := I) g α B y (A y) -
        chartLeviCivita (I := I) g α A y (B y) =
        VectorField.mlieBracket I A B y := by
    intro A B y hA hB hy
    have hyx : y = x := hy
    subst hyx
    exact chartLeviCivita_torsion_free_on (I := I) g α hA hB hxα
  have hTFβ : ∀ ⦃A B : Π y : M, TangentSpace I y⦄ ⦃y : M⦄,
      MDiffAt (T% A) y → MDiffAt (T% B) y → y ∈ s →
      chartLeviCivita (I := I) g β B y (A y) -
        chartLeviCivita (I := I) g β A y (B y) =
        VectorField.mlieBracket I A B y := by
    intro A B y hA hB hy
    have hyx : y = x := hy
    subst hyx
    exact chartLeviCivita_torsion_free_on (I := I) g β hA hB hxβ
  have hMCα : IsMetricCompatibleOn (chartLeviCivita (I := I) g α) g s :=
    (chartLeviCivita_isMetricCompatibleOn (I := I) g α).mono
      (by intro y hy; have : y = x := hy; subst this; exact hxα)
  have hMCβ : IsMetricCompatibleOn (chartLeviCivita (I := I) g β) g s :=
    (chartLeviCivita_isMetricCompatibleOn (I := I) g β).mono
      (by intro y hy; have : y = x := hy; subst this; exact hxβ)
  have hloc :
      chartLeviCivita (I := I) g α Y x (X x) =
        chartLeviCivita (I := I) g β Y x (X x) :=
    koszul_local_uniqueness (s := s)
      hTFα hTFβ hMCα hMCβ hX hY hxs
  simpa [hXx] using hloc

def leviCivitaStitched (g : SmoothRiemannianMetric I M) :
    (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :=
  fun σ x => chartLeviCivita (I := I) g x σ x

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma leviCivitaStitched_eq_chart
    (g : SmoothRiemannianMetric I M) (α : M)
    {Y : Π x : M, TangentSpace I x} {x : M}
    (hxα : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    leviCivitaStitched (I := I) g Y x v =
      chartLeviCivita (I := I) g α Y x v := by
  unfold leviCivitaStitched
  exact chartLeviCivita_chart_overlap (I := I) g x α
    (self_mem_chartLeviCivitaGoodSet (I := I) (α := x)) hxα hY v

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma leviCivitaStitched_add_on_goodSet
    (g : SmoothRiemannianMetric I M) (α : M)
    {σ σ' : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    leviCivitaStitched (I := I) g (σ + σ') x =
      leviCivitaStitched (I := I) g σ x + leviCivitaStitched (I := I) g σ' x := by
  classical
  have hsum_at : MDiffAt (T% (σ + σ')) x :=
    mdifferentiableAt_add_section hσ hσ'
  apply ContinuousLinearMap.ext
  intro v
  rw [leviCivitaStitched_eq_chart (I := I) g α hx hsum_at v]
  rw [(chartLeviCivita_isCovariantDerivativeOn (I := I) g α).add hσ hσ' hx]
  rw [add_apply,
      ← leviCivitaStitched_eq_chart (I := I) g α hx hσ v,
      ← leviCivitaStitched_eq_chart (I := I) g α hx hσ' v]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma leviCivitaStitched_leibniz_on_goodSet
    (g : SmoothRiemannianMetric I M) (α : M)
    {σ : Π x : M, TangentSpace I x} {f : M → ℝ} {x : M}
    (hσ : MDiffAt (T% σ) x) (hf : MDiffAt f x)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    leviCivitaStitched (I := I) g (f • σ) x =
      f x • leviCivitaStitched (I := I) g σ x +
        (mvfderiv (I := I) f x).smulRight (σ x) := by
  classical
  have hsmul_at : MDiffAt (T% (f • σ)) x :=
    hf.smul_section hσ
  apply ContinuousLinearMap.ext
  intro v
  rw [leviCivitaStitched_eq_chart (I := I) g α hx hsmul_at v]
  rw [(chartLeviCivita_isCovariantDerivativeOn (I := I) g α).leibniz hσ hf hx]
  rw [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply,
      ← leviCivitaStitched_eq_chart (I := I) g α hx hσ v]
  simp [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma leviCivitaStitched_isCovariantDerivativeOn
    (g : SmoothRiemannianMetric I M) (α : M) :
    IsCovariantDerivativeOn (V := (TangentSpace I : M → Type _)) E
      (leviCivitaStitched (I := I) g) (chartLeviCivitaGoodSet (I := I) α) where
  add hσ hσ' hx := leviCivitaStitched_add_on_goodSet (I := I) g α hσ hσ' hx
  leibniz hσ hf hx := leviCivitaStitched_leibniz_on_goodSet (I := I) g α hσ hf hx

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma leviCivitaStitched_isCovariantDerivativeOn_univ
    (g : SmoothRiemannianMetric I M) :
    IsCovariantDerivativeOn (V := (TangentSpace I : M → Type _)) E
      (leviCivitaStitched (I := I) g) Set.univ := by
  classical
  rw [← iUnion_chartLeviCivitaGoodSet (I := I) (M := M)]
  exact IsCovariantDerivativeOn.iUnion (s := fun α => chartLeviCivitaGoodSet (I := I) α)
    (fun α => leviCivitaStitched_isCovariantDerivativeOn (I := I) g α)

def LeviCivita (g : SmoothRiemannianMetric I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  leviCivitaConnectionOfMetric (I := I) g

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem LeviCivita_eq_leviCivitaConnectionOfMetric (g : SmoothRiemannianMetric I M) :
    LeviCivita (I := I) g = leviCivitaConnectionOfMetric (I := I) g := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem LeviCivita_chart_apply (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    {σ : Π x : M, TangentSpace I x} (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    (LeviCivita (I := I) g).toFun σ x v = chartLeviCivita (I := I) g α σ x v := by
  classical
  obtain ⟨X, hXx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  have hX : MDiffAt (T% fun y => X y) x := X.mdifferentiableAt
  set s : Set M := {x} with hs
  have hxs : x ∈ s := rfl
  have htor0 : (leviCivitaConnectionOfMetric (I := I) g).torsion = 0 :=
    funext fun y => leviCivitaConnectionOfMetric_isTorsionFree (I := I) g y
  have hTF₁ : ∀ ⦃A B : Π y : M, TangentSpace I y⦄ ⦃y : M⦄,
      MDiffAt (T% A) y → MDiffAt (T% B) y → y ∈ s →
      (leviCivitaConnectionOfMetric (I := I) g).toFun B y (A y) -
        (leviCivitaConnectionOfMetric (I := I) g).toFun A y (B y) =
        VectorField.mlieBracket I A B y := by
    intro A B y hA hB _
    exact (CovariantDerivative.torsion_eq_zero_iff
      (leviCivitaConnectionOfMetric (I := I) g)).mp htor0 hA hB
  have hTF₂ : ∀ ⦃A B : Π y : M, TangentSpace I y⦄ ⦃y : M⦄,
      MDiffAt (T% A) y → MDiffAt (T% B) y → y ∈ s →
      chartLeviCivita (I := I) g α B y (A y) -
        chartLeviCivita (I := I) g α A y (B y) =
        VectorField.mlieBracket I A B y := by
    intro A B y hA hB hy
    have hyx : y = x := hy
    subst hyx
    exact chartLeviCivita_torsion_free_on (I := I) g α hA hB hx
  have hMC₁ : IsMetricCompatibleOn (leviCivitaConnectionOfMetric (I := I) g).toFun g s := by
    exact (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g).mono
      (Set.subset_univ s)
  have hMC₂ : IsMetricCompatibleOn (chartLeviCivita (I := I) g α) g s :=
    (chartLeviCivita_isMetricCompatibleOn (I := I) g α).mono
      (by intro y hy; have : y = x := hy; subst this; exact hx)
  have hloc :=
    koszul_local_uniqueness (s := s) hTF₁ hTF₂ hMC₁ hMC₂ hX hσ hxs
  rw [hXx] at hloc
  exact hloc

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem LeviCivita_torsion_eq_zero (g : SmoothRiemannianMetric I M) :
    (LeviCivita (I := I) g).torsion = 0 := by
  classical
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY
  have hx : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  rw [LeviCivita_chart_apply (I := I) g x hx hY (X x),
      LeviCivita_chart_apply (I := I) g x hx hX (Y x)]
  exact chartLeviCivita_torsion_free_on (I := I) g x hX hY hx

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem LeviCivita_isMetricCompatible (g : SmoothRiemannianMetric I M) :
    IsMetricCompatible (LeviCivita (I := I) g) g := by
  classical
  change IsMetricCompatibleOn (LeviCivita (I := I) g).toFun g Set.univ
  rw [show (Set.univ : Set M) = ⋃ α : M, chartLeviCivitaGoodSet (I := I) α from
    (iUnion_chartLeviCivitaGoodSet (I := I) (M := M)).symm]
  refine IsMetricCompatibleOn.iUnion (s := fun α => chartLeviCivitaGoodSet (I := I) α) ?_
  intro α Y Z x hY hZ hxα v
  rw [LeviCivita_chart_apply (I := I) g α hxα hY v,
      LeviCivita_chart_apply (I := I) g α hxα hZ v]
  exact chartLeviCivita_isMetricCompatibleOn (I := I) g α hY hZ hxα v

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma LeviCivita_section_contMDiffOn_univ (g : SmoothRiemannianMetric I M)
    {σ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% σ) Set.univ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M =>
        (⟨x, (LeviCivita (I := I) g).toFun σ x⟩ :
          TotalSpace (E →L[ℝ] E) (fun x : M =>
            TangentSpace I x →L[ℝ] TangentSpace I x))) Set.univ := by
  classical
  apply contMDiffOn_of_locally_contMDiffOn
  intro x _hx
  refine ⟨chartLeviCivitaGoodSet (I := I) x,
    chartLeviCivitaGoodSet_isOpen (I := I) x,
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x), ?_⟩
  have hσ_on : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% σ)
      (chartLeviCivitaGoodSet (I := I) x) :=
    hσ.mono (Set.subset_univ _)
  have hchart :=
    (chartLeviCivita_contMDiffCovariantDerivativeOn (I := I) g x).contMDiff
      (σ := σ) hσ_on
  rw [Set.univ_inter]
  refine hchart.congr ?_
  intro y hy
  have hσ_at : MDiffAt (T% σ) y := by
    have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% σ) y :=
      hσ.contMDiffAt Filter.univ_mem
    have h2 : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% σ) y := by
      have h_le : (∞ : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) + 1 := by
        rw [ENat.coe_top_add_one]
      exact h1.of_le h_le
    exact h2.mdifferentiableAt (by simp)
  have hfib :
      (LeviCivita (I := I) g).toFun σ y = chartLeviCivita (I := I) g x σ y := by
    apply ContinuousLinearMap.ext
    intro v
    exact LeviCivita_chart_apply (I := I) g x hy hσ_at v
  simp [hfib]

instance LeviCivita_isContMDiff (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita (I := I) g) ∞ where
  contMDiff :=
    { contMDiff := fun hσ => LeviCivita_section_contMDiffOn_univ (I := I) g hσ }

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem LeviCivita_unique (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0) (hmc : IsMetricCompatible cov g)
    {σ : Π x : M, TangentSpace I x} {x : M} (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    cov.toFun σ x v = (LeviCivita (I := I) g).toFun σ x v :=
  koszul_levi_civita_unique_of_torsionFree_metricCompatible cov (LeviCivita (I := I) g)
    htor (LeviCivita_torsion_eq_zero (I := I) g)
    hmc (LeviCivita_isMetricCompatible (I := I) g)
    hσ v

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Defs.lean ======
