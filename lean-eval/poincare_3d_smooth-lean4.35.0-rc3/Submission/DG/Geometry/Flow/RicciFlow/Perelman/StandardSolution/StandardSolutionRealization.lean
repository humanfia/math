-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/MetricFamilyRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/RicciFamilyRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ScalarFamilyRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardSolutionRealization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Family.Cartesian
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import Submission.DG.Geometry.Flow.RicciFlow.Extension.Regularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/MetricFamilyRegularity.lean ======
section


set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.PDE.RicciFlow

theorem PartialStandardSolution.metricFamilySmoothOn (S : PartialStandardSolution) :
    MetricFamilySmoothOn (lifetimeInterval S.lifetime S.lifetime_pos) S.metric := by
  exact metricFamilySmoothOn_of_cartesian_smooth _ S.metric S.smooth

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/MetricFamilyRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/RicciFamilyRegularity.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def cartesianTimeDerivative (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (K : Set ℝ) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderivWithin ℝ (cartesianMetricFamily g) (K ×ˢ (univ : Set E)) p (1, 0)

def cartesianRicciFamily (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) :
    ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun p => by exact ricciTensor (g p.1) p.2

omit [FiniteDimensional ℝ E] in
theorem cartesianTimeDerivative_contDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hK : UniqueDiffOn ℝ K)
    (hg : ContDiffOn ℝ ∞ (cartesianMetricFamily g) (K ×ˢ (univ : Set E))) :
    ContDiffOn ℝ ∞ (cartesianTimeDerivative g K) (K ×ˢ (univ : Set E)) := by
  exact (hg.fderivWithin (hK.prod uniqueDiffOn_univ) (by simp)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] in
private theorem timeDerivative_slot
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContDiffOn ℝ ∞ (cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (t : ℝ) (ht : t ∈ K) (x : E) (v w : E) :
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (cartesianTimeDerivative g K (t, x) v w) K t := by
  have hG := (hg.differentiableOn (by simp)) (t, x) ⟨ht, mem_univ x⟩
  have hcurve : HasDerivWithinAt (fun s : ℝ => (s, x)) (1, 0) K t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hFD : HasFDerivWithinAt (cartesianMetricFamily g)
      (fderivWithin ℝ (cartesianMetricFamily g) (K ×ˢ (univ : Set E)) (t, x))
      (K ×ˢ (univ : Set E)) (t, x) := hG.hasFDerivWithinAt
  have hD : HasDerivWithinAt (fun s => cartesianMetricFamily g (s, x))
      (cartesianTimeDerivative g K (t, x)) K t := by
    have h := HasFDerivWithinAt.comp_hasDerivWithinAt
      (l := cartesianMetricFamily g)
      (l' := fderivWithin ℝ (cartesianMetricFamily g) (K ×ˢ (univ : Set E)) (t, x))
      (f := fun s : ℝ => (s, x)) (f' := (1, 0)) t hFD hcurve
      (show MapsTo (fun s : ℝ => (s, x)) K (K ×ˢ (univ : Set E)) from
        fun _ hs => ⟨hs, mem_univ x⟩)
    exact h
  have hfirst : HasDerivWithinAt (fun s => cartesianMetricFamily g (s, x) v)
      (cartesianTimeDerivative g K (t, x) v) K t := by
    simpa only [map_zero, add_zero] using hD.clm_apply (hasDerivWithinAt_const t K v)
  have hslot : HasDerivWithinAt (fun s => cartesianMetricFamily g (s, x) v w)
      (cartesianTimeDerivative g K (t, x) v w) K t := by
    simpa only [map_zero, add_zero] using hfirst.clm_apply (hasDerivWithinAt_const t K w)
  exact hslot

theorem cartesianRicciFamily_contDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hK : UniqueDiffOn ℝ K)
    (hg : ContDiffOn ℝ ∞ (cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (hRF : ∀ t ∈ K, ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (g t) x v w) K t) :
    ContDiffOn ℝ ∞ (cartesianRicciFamily g) (K ×ˢ (univ : Set E)) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hD : ContDiffOn ℝ ∞ (fun p : ℝ × E => cartesianTimeDerivative g K p v w)
      (K ×ˢ (univ : Set E)) :=
    ((cartesianTimeDerivative_contDiffOn g K hK hg).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const
  have hscaled : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      (-1 / 2 : ℝ) * cartesianTimeDerivative g K p v w) (K ×ˢ (univ : Set E)) :=
    contDiffOn_const.mul hD
  apply hscaled.congr
  intro p hp
  have he := (hK p.1 hp.1).eq_deriv K
    (timeDerivative_slot g K hg p.1 hp.1 p.2 v w) (hRF p.1 hp.1 p.2 v w)
  change ricciTensor (g p.1) p.2 v w = (-1 / 2 : ℝ) * cartesianTimeDerivative g K p v w
  linarith

theorem uniqueDiffOn_lifetimeInterval (T : ℝ≥0∞) (hT : 0 < T) :
    UniqueDiffOn ℝ (lifetimeInterval T hT).carrier := by
  by_cases htop : T = ⊤
  · simpa only [lifetimeInterval, htop, dite_true, RealTimeInterval.closedInfinite] using
      uniqueDiffOn_Ici (0 : ℝ)
  · simpa only [lifetimeInterval, htop, dite_false, RealTimeInterval.closedOpen] using
      uniqueDiffOn_Ico (0 : ℝ) T.toReal

theorem PartialStandardSolution.ricci_contDiffOn (S : PartialStandardSolution) :
    ContDiffOn ℝ ∞ (cartesianRicciFamily S.metric)
      (S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  apply cartesianRicciFamily_contDiffOn S.metric S.domain
    (uniqueDiffOn_lifetimeInterval S.lifetime S.lifetime_pos) S.smooth
  intro t ht x v w
  exact (S.equation t ht x v w).mono
    (fun s hs => ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos s).mp hs).1)

open DifferentialGeometry.Integral.Measure in
theorem ricciFamilyContinuous_of_cartesian
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContinuousOn (cartesianRicciFamily g) (K ×ˢ (univ : Set E))) :
    tensor0SFamilyContinuousOnSet (I := 𝓘(ℝ, E)) (M := E) 2 K
      (fun t x => metricRicci (g t) x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply tensor0SFamilyContinuousOnSet_of_chartComp
    (N := fun _ => (univ : Set E)) (hN := fun _ => Filter.univ_mem)
  intro x₀ idx
  have hfull : Continuous (fun q : {t : ℝ // t ∈ K} × E =>
      cartesianRicciFamily g (q.1.val, q.2)) :=
    hg.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ q.2⟩)
  have hpair := (hfull.clm_apply (continuous_const (y := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx 0)))).clm_apply
    (continuous_const (y := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx 1)))
  apply hpair.continuousOn.congr
  intro q _
  simp only [metricRicci_apply, TangentBundle.symmL_model_space]
  change metricRicciAt (g q.1.val) q.2 (fun k => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx k)) =
    cartesianRicciFamily g (q.1.val, q.2) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx 0)) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx 1))
  have he : (fun k : Fin 2 => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx k)) =
      vec2 (I := 𝓘(ℝ, E)) (x := q.2) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx 0)) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx 1)) := by
    funext k
    fin_cases k <;> rfl
  rw [he]
  exact metricRicciAt_apply_eq_ricciTensor (g q.1.val) q.2
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx 0)) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (idx 1))

theorem PartialStandardSolution.ricciFamilyContinuous (S : PartialStandardSolution) :
    tensor0SFamilyContinuousOnSet (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) 2 S.domain
      (fun t x => metricRicci (S.metric t) x) :=
  ricciFamilyContinuous_of_cartesian S.metric S.domain S.ricci_contDiffOn.continuousOn
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/RicciFamilyRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ScalarFamilyRegularity.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal BigOperators Matrix
namespace DifferentialGeometry.PDE.RicciFlow

private theorem matrixDet_contDiffOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : V → Matrix ι ι ℝ) (K : Set V)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) K) :
    ContDiffOn ℝ ∞ (fun p => (A p).det) K := by
  have he : (fun p => (A p).det) =
      (fun p => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A p (σ i) i) := by
    funext p
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [he]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => hA (σ i) i)

private theorem matrixInverseEntry_contDiffOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : V → Matrix ι ι ℝ) (K : Set V)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) K)
    (hdet : ∀ p ∈ K, (A p).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ ∞ (fun p => (A p)⁻¹ i j) K := by
  have hadj : ContDiffOn ℝ ∞ (fun p => (A p).adjugate i j) K := by
    have he : (fun p => (A p).adjugate i j) =
        fun p => ((A p).updateRow j (Pi.single i (1 : ℝ))).det := by
      funext p
      exact Matrix.adjugate_apply _ _ _
    rw [he]
    apply matrixDet_contDiffOn
    intro a b
    by_cases hab : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using
        (contDiffOn_const (c := (Pi.single (M := fun _ : ι => ℝ) i (1 : ℝ)) b) (s := K))
    · simpa only [Matrix.updateRow_ne hab] using hA a b
  have hs := ((matrixDet_contDiffOn A K hA).inv hdet).mul hadj
  apply hs.congr
  intro p _
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem cartesianInverseMetric_contDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContDiffOn ℝ ∞ (cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartInvGramMatrix (g p.1) p.2 p.2 i j)
      (K ×ˢ (univ : Set E)) := by
  apply matrixInverseEntry_contDiffOn
  · intro a b
    have hpair := (hg.clm_apply (contDiffOn_const (c := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a))).clm_apply
      (contDiffOn_const (c := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E b))
    apply hpair.congr
    intro p _
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber, TangentBundle.symmL_model_space]
    rfl
  · intro p _
    exact ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (g p.1) p.2
      (FiberBundle.mem_baseSet_trivializationAt' p.2))

theorem scalarFamily_contDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContDiffOn ℝ ∞ (cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (hRic : ContDiffOn ℝ ∞ (cartesianRicciFamily g) (K ×ˢ (univ : Set E))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => metricScalarAt (g p.1) p.2)
      (K ×ˢ (univ : Set E)) := by
  have hsum : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (g p.1) p.2 p.2 i j *
          cartesianRicciFamily g p (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j))
      (K ×ˢ (univ : Set E)) := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact (cartesianInverseMetric_contDiffOn g K hg i j).mul
      ((hRic.clm_apply (contDiffOn_const (c := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i))).clm_apply
        (contDiffOn_const (c := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)))
  apply hsum.congr
  intro p _
  rw [metric_scalar_at_eq_chart_ricci_sum]
  simp only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply]
  rfl

theorem PartialStandardSolution.scalar_contDiffOn (S : PartialStandardSolution) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      metricScalarAt (S.metric p.1) p.2) (S.domain ×ˢ univ) :=
  scalarFamily_contDiffOn S.metric S.domain S.smooth S.ricci_contDiffOn

private theorem timeSlice_differentiableWithinAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × V → ℝ) (D : Set ℝ)
    (hf : ContDiffOn ℝ ∞ f (D ×ˢ univ))
    {K : Set ℝ} {t : ℝ} (ht : t ∈ K) (hK : K ⊆ D) (x : V) :
    DifferentiableWithinAt ℝ (fun s => f (s, x)) K t := by
  have hcurve : ContDiffOn ℝ ∞ (fun s : ℝ => (s, x)) D :=
    contDiffOn_id.prodMk contDiffOn_const
  have hcomp : ContDiffOn ℝ ∞ (fun s => f (s, x)) D :=
    hf.comp hcurve (fun _ hs => ⟨hs, mem_univ x⟩)
  exact ((hcomp.differentiableOn (by simp)) t (hK ht)).mono hK

theorem PartialStandardSolution.scalarTime (S : PartialStandardSolution)
    {K : Set ℝ} {t : ℝ} (ht : t ∈ K) (hK : K ⊆ S.domain)
    (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableWithinAt ℝ (fun s => metricScalarAt (S.metric s) x) K t :=
  timeSlice_differentiableWithinAt (fun p => metricScalarAt (S.metric p.1) p.2)
    S.domain S.scalar_contDiffOn ht hK x
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ScalarFamilyRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardSolutionRealization.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem chartGram_contMDiffOn_of_cartesian
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContDiffOn ℝ ∞ (cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (x₀ : E) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (K ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet) := by
  have hpair := (hg.clm_apply (contDiffOn_const (c := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i))).clm_apply
    (contDiffOn_const (c := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j))
  have hgram : ContDiffOn ℝ ∞
      (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (K ×ˢ (univ : Set E)) := by
    apply hpair.congr
    intro p _
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber, TangentBundle.symmL_model_space]
    rfl
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (hgram.mono (prod_mono Subset.rfl (subset_univ _))).contMDiffOn

theorem rm04FamilyContinuous_of_cartesian
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hK : UniqueDiffOn ℝ K)
    (hg : ContDiffOn ℝ ∞ (cartesianMetricFamily g) (K ×ˢ (univ : Set E))) :
    tensor0SFamilyContinuousOnSet (I := 𝓘(ℝ, E)) (M := E) 4 K
      (fun t x => metricRm04 (g t) x) := by
  have h := rm04Cont_of_joint g K hK (chartGram_contMDiffOn_of_cartesian g K hg)
  exact h.congr (fun _ _ _ => by simp only [metricRm04_apply])

theorem PartialStandardSolution.rm04FamilyContinuous (S : PartialStandardSolution) :
    tensor0SFamilyContinuousOnSet (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) 4 S.domain
      (fun t x => metricRm04 (S.metric t) x) :=
  rm04FamilyContinuous_of_cartesian S.metric S.domain
    (uniqueDiffOn_lifetimeInterval S.lifetime S.lifetime_pos) S.smooth

def PartialStandardSolution.toSolutionOn (S : PartialStandardSolution) :
    SolutionOn (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (lifetimeInterval S.lifetime S.lifetime_pos) where
  base := { metric := S.metric }

@[simp] theorem PartialStandardSolution.toSolutionOn_metric (S : PartialStandardSolution) (t : ℝ) :
    S.toSolutionOn.base.metric t = S.metric t := rfl

private theorem actualRicciNorm_smooth (S : PartialStandardSolution) (t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ricciNorm S.toSolutionOn t) := by
  have h := DifferentialGeometry.Tensor.RSTensor.normSq02_smooth (S.metric t)
    (metricRicci (S.metric t))
  exact h.congr (fun _ => rfl)

theorem PartialStandardSolution.isSolutionOn (S : PartialStandardSolution) :
    IsSolutionOn S.toSolutionOn := by
  refine
    { smoothMetric := S.metricFamilySmoothOn
      smoothConnection := ?_
      equation := ?_
      scalarCont := S.scalar_contDiffOn.continuousOn
      scalarTime := ?_
      ricciCont := ?_
      rm04Cont := S.rm04FamilyContinuous
      ricciNormSpace := ?_
      ricciNormGrad := ?_ }
  · intro t
    exact leviCivitaConnectionOfMetric_contMDiffCovariantDerivative (S.metric t.val)
  · intro t x v w
    have ht : t.val ∈ S.domain :=
      (lifetimeInterval S.lifetime S.lifetime_pos).regular_subset t.property
    have heq := (S.equation t.val ht x v w).mono
      (fun s hs => ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos s).mp hs).1)
    simpa only [MetricVariationEquationOn, MetricConnectionFamilyVariationEquationOn,
      PartialStandardSolution.toSolutionOn, SolutionOn.family, RicciAtFamily.toTensorField,
      SolutionOn.ricciAt, SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using heq
  · intro K t ht hK x
    exact S.scalarTime ht hK x
  · exact S.ricciFamilyContinuous.congr (fun _ _ _ => rfl)
  · intro t _ x
    exact (actualRicciNorm_smooth S t).mdifferentiableAt (by simp)
  · intro t _ x
    exact gradientFun_mdiffAt (S.metric t) (actualRicciNorm_smooth S t) x
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardSolutionRealization.lean ======
