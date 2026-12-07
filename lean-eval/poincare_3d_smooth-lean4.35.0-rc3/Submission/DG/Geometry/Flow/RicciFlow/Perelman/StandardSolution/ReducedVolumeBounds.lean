-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/PositiveDefinite/GaussianTail.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CutTime.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ShortTime/JacobianLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/SmallReducedComplete.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobian/SourceGaussian.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinVector
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinPrefix
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.ReducedLengthLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinNonconjugacy
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.RedJacobian
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeComplete
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
import Submission.DG.Analysis.Integration.Measure.Chart.Density
import Submission.DG.Geometry.Metric.PointwiseInner.DualMetric
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeMonotonicity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/PositiveDefinite/GaussianTail.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open Filter Matrix MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private abbrev Eucl := EuclideanSpace Real n

private def standardGauss (y : Eucl (n := n)) : Real :=
  ((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
    Real.exp (-‖y‖ ^ 2)

omit [DecidableEq n] in
private theorem standardGauss_int :
    Integrable (standardGauss (n := n)) := by
  change Integrable (fun y : Eucl (n := n) ↦
    ((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
      Real.exp (-‖y‖ ^ 2))
  simpa only [neg_one_mul] using
    (gauss_integrable (V := Eucl (n := n)) (a := 1) zero_lt_one).const_mul
      (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹)

omit [DecidableEq n] in
private theorem standardGauss_tail :
    Tendsto
      (fun R : Real ↦
        ∫⁻ y : Eucl (n := n) in {y | R < ‖y‖},
          ENNReal.ofReal (standardGauss y) ∂volume)
      atTop (nhds 0) := by
  let s : Real → Set (Eucl (n := n)) := fun R ↦ {y | R < ‖y‖}
  let ν : Measure (Eucl (n := n)) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (standardGauss y))
  have hs : ∀ R, MeasurableSet (s R) := by
    intro R
    exact measurableSet_lt measurable_const continuous_norm.measurable
  have hanti : Antitone s := by
    intro R R' hRR' y hy
    exact lt_of_le_of_lt hRR' hy
  have hinter : ⋂ R, s R = ∅ := by
    apply le_antisymm
    · intro y hy
      exact False.elim ((lt_irrefl ‖y‖) (mem_iInter.mp hy ‖y‖))
    · exact empty_subset _
  have hstd_nonneg : ∀ y : Eucl (n := n), 0 ≤ standardGauss y := by
    intro y
    exact mul_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg Real.pi_pos.le _))
      (Real.exp_pos _).le
  have hνfin : ν Set.univ ≠ (⊤ : ENNReal) := by
    simp only [ν, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (lintegral_ofReal_ne_top_iff_integrable
      standardGauss_int.aestronglyMeasurable
      (ae_of_all _ hstd_nonneg)).2 standardGauss_int
  have hfin : ∃ R, ν (s R) ≠ (⊤ : ENNReal) := by
    refine ⟨0, ne_of_lt ((measure_mono (subset_univ (s 0))).trans_lt ?_)⟩
    exact lt_top_iff_ne_top.mpr hνfin
  have ht := tendsto_measure_iInter_atTop
    (μ := ν) (s := s) (fun R ↦ (hs R).nullMeasurableSet) hanti hfin
  have ht' : Tendsto (ν ∘ s) atTop (nhds 0) := by
    simpa only [hinter, measure_empty] using ht
  have heq :
      (ν ∘ s) =
        (fun R : Real ↦
          ∫⁻ y : Eucl (n := n) in {y | R < ‖y‖},
            ENNReal.ofReal (standardGauss y) ∂volume) := by
    funext R
    simp only [Function.comp_apply, ν, withDensity_apply _ (hs R), s]
  rw [heq] at ht'
  exact ht'

omit [Nonempty n] in
theorem gaussSPDTail_eq
    (A : Matrix n n Real) (hA : A.PosDef) (R : Real) :
    (∫⁻ x : Eucl (n := n) in
        {x | R < Real.sqrt
          (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))},
        ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.sqrt A.det *
            Real.exp (-inner Real x
              (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) ∂volume) =
      ∫⁻ y : Eucl (n := n) in {y | R < ‖y‖},
        ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.exp (-‖y‖ ^ 2)) ∂volume := by
  let L := spdSqrtEquiv A hA
  let d : Real := LinearMap.det
    (L : Eucl (n := n) →ₗ[Real] Eucl (n := n))
  let f : Eucl (n := n) → ENNReal :=
    fun y ↦ ENNReal.ofReal (standardGauss y)
  let s : Set (Eucl (n := n)) := {y | R < ‖y‖}
  have hd : d = Real.sqrt A.det := spdSqrt_det A hA
  have hdpos : 0 < d := hd ▸ Real.sqrt_pos.2 hA.det_pos
  have hdetpos : 0 < LinearMap.det
      (L : Eucl (n := n) →ₗ[Real] Eucl (n := n)) := by
    simpa only [d] using hdpos
  have hmap : Measure.map
      (L : Eucl (n := n) →ₗ[Real] Eucl (n := n))
      (volume : Measure (Eucl (n := n))) =
        ENNReal.ofReal (d⁻¹) • volume := by
    dsimp only [d]
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Eucl (n := n))) hdetpos.ne']
    rw [abs_of_pos (inv_pos.mpr hdetpos)]
  have hset :
      {x : Eucl (n := n) | R < Real.sqrt
        (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))} =
        L ⁻¹' s := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, s]
    rw [← spdSqrt_norm_sq A hA]
    rw [Real.sqrt_sq (norm_nonneg (L x))]
  have hf : Measurable f := by
    dsimp only [f, standardGauss]
    fun_prop
  have hs : MeasurableSet s := by
    exact measurableSet_lt measurable_const continuous_norm.measurable
  let g : Eucl (n := n) → ENNReal := s.indicator f
  have hg : Measurable g := hf.indicator hs
  have hdens : ∀ x : Eucl (n := n),
      ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.sqrt A.det *
            Real.exp (-inner Real x
              (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) =
        ENNReal.ofReal d * f (L x) := by
    intro x
    rw [← hd, ← spdSqrt_norm_sq A hA]
    dsimp only [f, standardGauss]
    let c : Real :=
      ((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹
    have hc : 0 ≤ c :=
      inv_nonneg.mpr (Real.rpow_nonneg Real.pi_pos.le _)
    have he : 0 ≤ Real.exp (-‖L x‖ ^ 2) := (Real.exp_pos _).le
    change ENNReal.ofReal (c * d * Real.exp (-‖L x‖ ^ 2)) =
      ENNReal.ofReal d * ENNReal.ofReal (c * Real.exp (-‖L x‖ ^ 2))
    calc
      ENNReal.ofReal (c * d * Real.exp (-‖L x‖ ^ 2)) =
          ENNReal.ofReal c * ENNReal.ofReal d *
            ENNReal.ofReal (Real.exp (-‖L x‖ ^ 2)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hc hdpos.le),
          ENNReal.ofReal_mul hc]
      _ = ENNReal.ofReal d *
          ENNReal.ofReal (c * Real.exp (-‖L x‖ ^ 2)) := by
        rw [ENNReal.ofReal_mul hc]
        ring
  have hcancel : ENNReal.ofReal d * ENNReal.ofReal (d⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hdpos.le, mul_inv_cancel₀ hdpos.ne']
    norm_num
  rw [hset]
  calc
    (∫⁻ x : Eucl (n := n) in L ⁻¹' s,
        ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.sqrt A.det *
            Real.exp (-inner Real x
              (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) ∂volume) =
        ∫⁻ x : Eucl (n := n), ENNReal.ofReal d * g (L x) ∂volume := by
      rw [← lintegral_indicator (hs.preimage L.continuous.measurable)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : L x ∈ s
      · have hx' : x ∈ L ⁻¹' s := hx
        simp only [Set.indicator_of_mem hx', g, Set.indicator_of_mem hx]
        exact hdens x
      · have hx' : x ∉ L ⁻¹' s := hx
        simp only [Set.indicator_of_notMem hx', g,
          Set.indicator_of_notMem hx, mul_zero]
    _ = ENNReal.ofReal d * ∫⁻ x : Eucl (n := n), g (L x) ∂volume := by
      simpa only [Function.comp_apply] using
        (lintegral_const_mul (ENNReal.ofReal d)
          (hg.comp L.continuous.measurable))
    _ = ENNReal.ofReal d * ∫⁻ y : Eucl (n := n), g y
          ∂(Measure.map (L : Eucl (n := n) →ₗ[Real] Eucl (n := n)) volume) := by
      congr 1
      exact (lintegral_map hg L.continuous.measurable).symm
    _ = ENNReal.ofReal d *
          (ENNReal.ofReal (d⁻¹) * ∫⁻ y : Eucl (n := n), g y ∂volume) := by
      rw [hmap, lintegral_smul_measure]
      rfl
    _ = ∫⁻ y : Eucl (n := n), g y ∂volume := by
      rw [← mul_assoc, hcancel, one_mul]
    _ = ∫⁻ y : Eucl (n := n) in {y | R < ‖y‖},
          ENNReal.ofReal
            (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
              Real.exp (-‖y‖ ^ 2)) ∂volume := by
      rw [← lintegral_indicator hs]
      exact lintegral_congr fun _ ↦ rfl

theorem gaussianPosDef_uniform_tail (eps : ENNReal) (heps : 0 < eps) :
    ∃ R : Real, 0 ≤ R ∧ ∀ (A : Matrix n n Real), A.PosDef →
      (∫⁻ x : Eucl (n := n) in
          {x | R < Real.sqrt
            (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))},
          ENNReal.ofReal
            (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
              Real.sqrt A.det *
              Real.exp (-inner Real x
                (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) ∂volume) ≤ eps := by
  have hevent := (tendsto_order.1 (standardGauss_tail (n := n))).2 eps heps
  obtain ⟨R₀, hR₀⟩ := hevent.exists_forall_of_atTop
  let R := max 0 R₀
  refine ⟨R, le_max_left _ _, ?_⟩
  intro A hA
  rw [gaussSPDTail_eq A hA R]
  exact (hR₀ R (le_max_right 0 R₀)).le

end DifferentialGeometry.Analysis.Parabolic.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/PositiveDefinite/GaussianTail.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CutTime.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private theorem lInjDomain_eq_iUnion_rat_of_down
    (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M) (tau : ℝ)
    (hdown : ∀ {Z : E} {sigma rho : ℝ},
      (Z, sigma) ∈ lMinDomain S T x →
      0 < rho → rho ≤ sigma →
      (Z, rho) ∈ lMinDomain S T x) :
    lInjDomain S T x tau =
      ⋃ q : {q : ℚ // max tau 0 < (q : ℝ)},
        {Z : E | (Z, (q.1 : ℝ)) ∈ lMinDomain S T x} := by
  ext Z
  change (∃ sigma > tau, (Z, sigma) ∈ lMinDomain S T x) ↔ _
  constructor
  · rintro ⟨sigma, hsigma, hmin⟩
    have hsigmaPos : 0 < sigma :=
      lMinDomain_pos S T x Z sigma hmin
    obtain ⟨q, hqlo, hqhi⟩ :=
      exists_rat_btwn (max_lt hsigma hsigmaPos)
    refine mem_iUnion.mpr ⟨⟨q, hqlo⟩, ?_⟩
    exact hdown hmin ((le_max_right tau 0).trans_lt hqlo) hqhi.le
  · intro hZ
    rcases mem_iUnion.mp hZ with ⟨q, hq⟩
    exact ⟨(q.1 : ℝ), (le_max_left tau 0).trans_lt q.2, hq⟩

private theorem lCutDomain_eq_diff
    (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M) (tau : ℝ) :
    lCutDomain S T x tau =
      {Z : E | (Z, tau) ∈ lMinDomain S T x} \
        lInjDomain S T x tau := by
  ext Z
  exact mem_lCutDomain S T x tau Z

noncomputable def lCutTime
    (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M) (Z : E) : ℝ≥0∞ :=
  ⨆ sigma : {sigma : ℝ // (Z, sigma) ∈ lMinDomain S T x},
    ENNReal.ofReal sigma.1

theorem ofReal_lt_lCutTime_iff
    (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M) (tau : ℝ) (Z : E) :
    ENNReal.ofReal tau < lCutTime S T x Z ↔
      Z ∈ lInjDomain S T x tau := by
  unfold lCutTime
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨sigma, hsigma⟩
    refine ⟨sigma.1, ?_, sigma.2⟩
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lMinDomain_pos S T x Z sigma.1 sigma.2)).1 hsigma
  · rintro ⟨sigma, hsigma, hmin⟩
    refine ⟨⟨sigma, hmin⟩, ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lMinDomain_pos S T x Z sigma hmin)).2 hsigma

theorem mem_lCutDomain_iff_lCutTime_eq
    (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M) (tau : ℝ) (Z : E) :
    Z ∈ lCutDomain S T x tau ↔
      (Z, tau) ∈ lMinDomain S T x ∧ lCutTime S T x Z = ENNReal.ofReal tau := by
  rw [mem_lCutDomain S T x tau Z]
  constructor
  · rintro ⟨hmin, hnot⟩
    refine ⟨hmin, le_antisymm ?_ ?_⟩
    · exact le_of_not_gt (fun h => hnot ((ofReal_lt_lCutTime_iff S T x tau Z).mp h))
    · exact le_iSup_of_le (⟨tau, hmin⟩ : {sigma : ℝ // (Z, sigma) ∈ lMinDomain S T x}) le_rfl
  · rintro ⟨hmin, heq⟩
    refine ⟨hmin, ?_⟩
    intro hinj
    have hlt := (ofReal_lt_lCutTime_iff S T x tau Z).mpr hinj
    rw [heq] at hlt
    exact (lt_irrefl _) hlt

section Measurable

variable [MeasurableSpace E]

private theorem lInjDomain_meas_of_down
    (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M) (tau : ℝ)
    (hdown : ∀ {Z : E} {sigma rho : ℝ},
      (Z, sigma) ∈ lMinDomain S T x →
      0 < rho → rho ≤ sigma →
      (Z, rho) ∈ lMinDomain S T x)
    (hslice : ∀ rho : ℝ, 0 < rho →
      MeasurableSet {Z : E | (Z, rho) ∈ lMinDomain S T x}) :
    MeasurableSet (lInjDomain S T x tau) := by
  rw [lInjDomain_eq_iUnion_rat_of_down S T x tau hdown]
  apply MeasurableSet.iUnion
  intro q
  exact hslice (q.1 : ℝ) ((le_max_right tau 0).trans_lt q.2)

private theorem lCutTime_measurable_of_inj
    (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M)
    (hinj : ∀ tau : ℝ,
      MeasurableSet (lInjDomain S T x tau)) :
    Measurable (lCutTime S T x) := by
  apply measurable_of_Ioi (f := lCutTime S T x)
  intro a
  by_cases ha : a = (∞ : ℝ≥0∞)
  · subst a
    simpa only [Ioi_top, preimage_empty] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set E))
  · have heq :
        (lCutTime S T x) ⁻¹' Ioi a =
          lInjDomain S T x a.toReal := by
      ext Z
      change a < lCutTime S T x Z ↔ _
      simpa only [ENNReal.ofReal_toReal ha] using
        (ofReal_lt_lCutTime_iff S T x a.toReal Z)
    rw [heq]
    exact hinj a.toReal

end Measurable

private theorem downward_minimality_of_regular_slab_bounds
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ K) :
    ∀ {Z : E} {sigma rho : ℝ}, (Z, sigma) ∈ lMinDomain S T x →
      0 < rho → rho ≤ sigma → (Z, rho) ∈ lMinDomain S T x := by
  intro Z sigma rho hmin hrho hle
  have hdom := ((mem_lMinDomain S T x Z sigma).mp hmin).1
  have hsigma := lMinDomain_pos S T x Z sigma hmin
  have hreg : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have ht0 : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have htS : T - t ≤ sigma := by linarith only [ht.1]
    have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt htS⟩
    have h := lExpPosDom_regularity S T x Z hdom hsqrt
    have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by rw [Real.sq_sqrt ht0]; ring
    simpa only [heq] using h
  obtain ⟨K, hK⟩ := hRm sigma hsigma hreg
  exact lMinDomain_down_of_rm S hS K T x Z hmin hrho hle hK

theorem measurableSet_lInjDomain_of_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ K)
    (tau : ℝ) : @MeasurableSet E (borel E) (lInjDomain S T x tau) := by
  let : MeasurableSpace E := borel E
  exact lInjDomain_meas_of_down S T x tau
    (downward_minimality_of_regular_slab_bounds S hS T x hRm)
    (fun rho _hrho => measurableSet_lMinDomain_slice_of_rm S hS T x hRm rho)

theorem measurableSet_lCutDomain_of_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ K)
    (tau : ℝ) : @MeasurableSet E (borel E) (lCutDomain S T x tau) := by
  let : MeasurableSpace E := borel E
  rw [lCutDomain_eq_diff S T x tau]
  exact (measurableSet_lMinDomain_slice_of_rm S hS T x hRm tau).diff
    (measurableSet_lInjDomain_of_rm S hS T x hRm tau)

theorem measurable_lCutTime_of_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ K) :
    @Measurable E ℝ≥0∞ (borel E) (borel ℝ≥0∞) (lCutTime S T x) := by
  let : MeasurableSpace E := borel E
  exact lCutTime_measurable_of_inj S T x
    (measurableSet_lInjDomain_of_rm S hS T x hRm)
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CutTime.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ShortTime/JacobianLimit.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tendsto_normalized_lRegularizedJacobiField_chartRepAtBase_at_zero
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (Z V : TangentSpace I x) (hT : T ∈ D.regular) :
    Tendsto
      (fun s : Real ↦ (2 * s)⁻¹ •
        chartRepAtBase (I := I) x (lRegularizedCurve S T x Z)
          (lRegularizedJacobiField S T x Z V) s)
      (nhdsWithin (0 : Real) (Ioi 0))
      (nhds ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt
        Real x V)) := by
  let gamma : Real → M := lRegularizedCurve S T x Z
  let Y : ∀ s, TangentSpace I (gamma s) := lRegularizedJacobiField S T x Z V
  let e := trivializationAt E (TangentSpace I) x
  let rep : Real → E := chartRepAtBase (I := I) x gamma Y
  have h0dom : (0 : Real) ∈ lRegularizedDomain S T x Z :=
    zero_mem_lRegularizedDomain S hS T x Z hT
  have hJacobian : HasLRegularizedJacobiAt S T gamma Y 0 := by
    exact lRegularizedCurve_jacobi S hS T x Z V (lRegularizedDomain S T x Z)
      (fun _ hs ↦ hs) 0 h0dom
  have hgamma : MDifferentiableAt (modelWithCornersSelf Real Real) I gamma 0 := hJacobian.1
  have hY : DifferentiableAt Real
      (chartRepAt (I := I) gamma Y 0) 0 := hJacobian.2.1
  have hxchart : gamma 0 ∈ (chartAt H x).source := by
    simpa only [gamma, lRegularizedCurve_zero] using mem_chart_source H x
  have hrepDiff : DifferentiableAt Real rep 0 := by
    exact chartRep_base_diff (I := I) gamma Y 0 x hgamma hxchart hY
  have hcov := covDeriv_chartAt (I := I) (S.base.metric T) gamma Y 0 x
    hgamma hxchart hY
  have hrep0 : rep 0 = 0 := by
    simp only [rep, chartRepAtBase_apply, Y, gamma, lRegularizedJacobi_zero, map_zero]
  have hchartCov :
      chartCovDerivAlong (I := I) (S.base.metric T) x gamma rep 0 =
        deriv rep 0 := by
    rw [chartCovDerivAlong_def, hrep0,
      ChartChristoffel.contraction_zero_right, add_zero]
  have hcov' : e.symmL Real x (deriv rep 0) = (2 : Real) • V := by
    have hd0 := lRegularizedJacobi_d0 (I := I) S hS T x Z V hT
    rw [show gamma 0 = x by simp only [gamma, lRegularizedCurve_zero], hchartCov] at hcov
    simpa only [gamma, Y, e] using hcov.trans hd0
  have hxbase : x ∈ e.baseSet := by
    exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hderiv : deriv rep 0 = (2 : Real) • e.continuousLinearMapAt Real x V := by
    have h := congrArg (e.continuousLinearMapAt Real x) hcov'
    rw [e.continuousLinearMapAt_symmL (R := Real) hxbase,
      map_smul] at h
    exact h
  have hslope := (hrepDiff.hasDerivAt.congr_deriv hderiv).tendsto_slope_zero_right
  have hhalf : Tendsto
      (fun s : Real ↦ (1 / 2 : Real) • (s⁻¹ • (rep (0 + s) - rep 0)))
      (nhdsWithin (0 : Real) (Ioi 0))
      (nhds (e.continuousLinearMapAt Real x V)) := by
    simpa [smul_smul] using
      hslope.const_smul (1 / 2 : Real)
  refine hhalf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt hs
  simp only [zero_add, hrep0, sub_zero, smul_smul]
  change ((1 / 2 : Real) * s⁻¹) • rep s =
    (2 * s)⁻¹ • rep s
  congr 1
  field_simp [hs0]

section GramLimit

universe v vE vH

variable {F : Type vE} [NormedAddCommGroup F] [InnerProductSpace Real F]
attribute [-instance] InnerProductSpace.toNormedSpace in
local instance instNormedSpaceRealDifferentialGeometry : NormedSpace Real F :=
  InnerProductSpace.toNormedSpace
attribute [-instance] InnerProductSpace.toNormedSpace
variable [FiniteDimensional Real F] [NeZero (Module.finrank Real F)]
variable {JH : Type vH} [TopologicalSpace JH]
variable {J : ModelWithCorners Real F JH} [J.Boundaryless]
variable {N : Type v} [PseudoMetricSpace N] [ChartedSpace JH N]
  [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
variable {K : RealTimeInterval}

private noncomputable def lNormGram
    (S : SolutionOn (I := J) (M := N) K) (T : Real) (x : N)
    (Z : TangentSpace J x) (s : Real) :
    Matrix (Fin (Module.finrank Real F)) (Fin (Module.finrank Real F)) Real :=
  Matrix.of fun i j ↦
    (S.base.metric (T - s ^ 2)).inner (lRegularizedCurve S T x Z s)
      ((2 * s)⁻¹ • lRegularizedJacobiField S T x Z ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis F) i) s)
      ((2 * s)⁻¹ • lRegularizedJacobiField S T x Z ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis F) j) s)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompactSpace N] in
omit [NeZero (Module.finrank ℝ F)] in
private theorem tendsto_lNormGram
    (S : SolutionOn (I := J) (M := N) K) (hS : IsSolutionOn (I := J) S)
    (T : Real) (x : N) (Z : TangentSpace J x) (hT : T ∈ K.regular) :
    Tendsto (lNormGram S T x Z)
      (nhdsWithin (0 : Real) (Ioi 0))
      (nhds (lSourceGram S T x)) := by
  classical
  let gamma : Real → N := lRegularizedCurve S T x Z
  let e := trivializationAt F (TangentSpace J) x
  let Y (V : TangentSpace J x) : ∀ s, TangentSpace J (gamma s) :=
    lRegularizedJacobiField S T x Z V
  let U (V : TangentSpace J x) (s : Real) : F :=
    if s = 0 then e.continuousLinearMapAt Real x V
    else (2 * s)⁻¹ • chartRepAtBase (I := J) x gamma (Y V) s
  let W (V : TangentSpace J x) (s : Real) : TangentSpace J (gamma s) :=
    e.symmL Real (gamma s) (U V s)
  have hgamma : ContinuousAt gamma 0 := by
    have hjoint := (lRegularizedCurve_smoothAt (I := J) (M := N) S hS T x Z hT).continuousAt
    exact hjoint.comp (continuousAt_const.prodMk continuousAt_id)
  have hgamma0 : gamma 0 = x := by
    simp only [gamma, lRegularizedCurve_zero]
  have hxbase : x ∈ e.baseSet := by
    exact FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) x
  have hbase : ∀ᶠ s in nhds 0, gamma s ∈ e.baseSet := by
    have hgamma' : Tendsto gamma (nhds 0) (nhds x) := by
      change Tendsto gamma (nhds 0) (nhds (gamma 0)) at hgamma
      rw [hgamma0] at hgamma
      exact hgamma
    exact hgamma'.eventually (e.open_baseSet.mem_nhds hxbase)
  have hU (V : TangentSpace J x) :
      ContinuousWithinAt (U V) (Ioi 0) 0 := by
    change Tendsto (U V) (nhdsWithin (0 : Real) (Ioi 0)) (nhds (U V 0))
    have hU0 : U V 0 = e.continuousLinearMapAt Real x V := by
      simp only [U, ite_eq_left]
    rw [hU0]
    refine (tendsto_normalized_lRegularizedJacobiField_chartRepAtBase_at_zero S hS T x Z V hT).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s := hs
    have hs0 : s ≠ 0 := ne_of_gt hspos
    simp only [U, hs0, ite_false, Y, gamma]
  have hW (V : TangentSpace J x) : ContinuousWithinAt
      (fun s ↦ (TotalSpace.mk' F (gamma s) (W V s) : TangentBundle J N))
      (Ioi 0) 0 := by
    rw [FiberBundle.continuousWithinAt_totalSpace]
    refine ⟨hgamma.continuousWithinAt, ?_⟩
    have heq :
        (fun s ↦ ((trivializationAt F (TangentSpace J) (gamma 0))
          (TotalSpace.mk' F (gamma s) (W V s))).2) =ᶠ[nhdsWithin 0 (Ioi 0)]
          U V := by
      have hbase' : ∀ᶠ s in nhdsWithin 0 (Ioi 0), gamma s ∈ e.baseSet :=
        hbase.filter_mono inf_le_left
      filter_upwards [hbase'] with s hs
      rw [hgamma0]
      have hcoord :
          ((trivializationAt F (TangentSpace J) x)
            (TotalSpace.mk' F (gamma s) (W V s))).2 =
            e.continuousLinearMapAt Real (gamma s) (W V s) := by
        symm
        rw [e.continuousLinearMapAt_apply (R := Real)]
        rw [e.coe_linearMapAt_of_mem hs]
      rw [hcoord]
      exact e.continuousLinearMapAt_symmL (R := Real) hs (U V s)
    have heq0 :
        ((trivializationAt F (TangentSpace J) (gamma 0))
          (TotalSpace.mk' F (gamma 0) (W V 0))).2 = U V 0 := by
      rw [hgamma0]
      have hcoord :
          ((trivializationAt F (TangentSpace J) x)
            (TotalSpace.mk' F x (W V 0))).2 =
            e.continuousLinearMapAt Real x (W V 0) := by
        symm
        rw [e.continuousLinearMapAt_apply (R := Real)]
        rw [e.coe_linearMapAt_of_mem hxbase]
      rw [hcoord]
      have hW0 : W V 0 = e.symmL Real x (U V 0) := by
        simp only [W]
        rw [hgamma0]
      rw [hW0]
      exact e.continuousLinearMapAt_symmL (R := Real) hxbase (U V 0)
    exact (hU V).congr_of_eventuallyEq heq heq0
  refine tendsto_pi_nhds.2 ?_
  intro i
  refine tendsto_pi_nhds.2 ?_
  intro j
  let bi : TangentSpace J x := show F from (DifferentialGeometry.Tensor.Coordinates.chartModelBasis F) i
  let bj : TangentSpace J x := show F from (DifferentialGeometry.Tensor.Coordinates.chartModelBasis F) j
  let q : Real → Real × N := fun s ↦ (T - s ^ 2, gamma s)
  have hq : ContinuousAt q 0 := by
    exact (continuousAt_const.sub (continuousAt_id.pow 2)).prodMk hgamma
  have hmetric₀ := hS.smoothMetric.metricCLMSmoothAt
    (t := T) (x := gamma 0) (K.regular_isOpen.mem_nhds hT)
  have hmetric : ContinuousAt
      (fun s ↦ TotalSpace.mk' (F →L[Real] F →L[Real] Real)
        (E := fun y ↦ TangentSpace J y →L[Real]
          TangentSpace J y →L[Real] Real)
        (gamma s) ((S.base.metric (T - s ^ 2)).inner (gamma s))) 0 := by
    have hcomp := ContinuousAt.comp_of_eq
      (f := q)
      (g := fun p : Real × N ↦
        TotalSpace.mk' (F →L[Real] F →L[Real] Real)
          (E := fun y ↦ TangentSpace J y →L[Real]
            TangentSpace J y →L[Real] Real)
          p.2 ((S.family.metric p.1).inner p.2))
      hmetric₀.continuousAt hq (by norm_num [q])
    change ContinuousAt
      ((fun p : Real × N ↦
        TotalSpace.mk' (F →L[Real] F →L[Real] Real)
          (E := fun y ↦ TangentSpace J y →L[Real]
            TangentSpace J y →L[Real] Real)
          p.2 ((S.family.metric p.1).inner p.2)) ∘ q) 0
    exact hcomp
  have htotal := ContinuousWithinAt.clm_bundle_apply₂
    (E₁ := fun y : N ↦ TangentSpace J y)
    (E₂ := fun y : N ↦ TangentSpace J y)
    (E₃ := fun _ : N ↦ Real)
    hmetric.continuousWithinAt (hW bi) (hW bj)
  rw [FiberBundle.continuousWithinAt_totalSpace] at htotal
  have hscalar : ContinuousWithinAt
      (fun s ↦ (S.base.metric (T - s ^ 2)).inner (gamma s)
        (W bi s) (W bj s))
      (Ioi 0) 0 := by
    let eR := trivializationAt Real (Bundle.Trivial N Real) (gamma 0)
    have heqR : ∀ s : Real,
        (eR (TotalSpace.mk' Real (gamma s)
          ((S.base.metric (T - s ^ 2)).inner (gamma s)
            (W bi s) (W bj s)))).2 =
          (S.base.metric (T - s ^ 2)).inner (gamma s)
            (W bi s) (W bj s) := by
      intro s
      simp only [eR, Trivial.fiberBundle_trivializationAt']
      rfl
    exact htotal.2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall heqR) (heqR 0)
  have hlim : Tendsto
      (fun s ↦ (S.base.metric (T - s ^ 2)).inner (gamma s)
        (W bi s) (W bj s))
      (nhdsWithin (0 : Real) (Ioi 0))
      (nhds ((S.base.metric T).inner x
        bi bj)) := by
    change Tendsto _ (nhdsWithin (0 : Real) (Ioi 0))
      (nhds ((S.base.metric T).inner x
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis F) i) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis F) j)))
    change Tendsto _ (nhdsWithin (0 : Real) (Ioi 0))
      (nhds ((S.base.metric (T - 0 ^ 2)).inner (gamma 0)
        (W bi 0) (W bj 0))) at hscalar
    have hval :
        (S.base.metric (T - 0 ^ 2)).inner (gamma 0)
          (W bi 0) (W bj 0) =
        (S.base.metric T).inner x bi bj := by
      norm_num only [zero_pow, sub_zero]
      rw [hgamma0]
      simp only [W, U, ite_eq_left]
      rw [hgamma0]
      with_unfolding_all
        rw [e.symmL_continuousLinearMapAt (R := Real) hxbase,
          e.symmL_continuousLinearMapAt (R := Real) hxbase]
    rw [hval] at hscalar
    exact hscalar
  refine hlim.congr' ?_
  have hbase' : ∀ᶠ s in nhdsWithin 0 (Ioi 0), gamma s ∈ e.baseSet :=
    hbase.filter_mono inf_le_left
  filter_upwards [self_mem_nhdsWithin, hbase'] with s hs hsbase
  have hs0 : s ≠ 0 := ne_of_gt hs
  simp only [lNormGram, Matrix.of_apply, W, U, hs0, ite_false]
  change (S.base.metric (T - s ^ 2)).inner (gamma s)
      (e.symmL Real (gamma s)
        ((2 * s)⁻¹ • e.continuousLinearMapAt Real (gamma s)
          (Y bi s)))
      (e.symmL Real (gamma s)
        ((2 * s)⁻¹ • e.continuousLinearMapAt Real (gamma s)
          (Y bj s))) = _
  have hWi : e.symmL Real (gamma s)
      ((2 * s)⁻¹ • e.continuousLinearMapAt Real (gamma s)
        (Y bi s)) =
      (2 * s)⁻¹ • Y bi s := by
    rw [map_smul, e.symmL_continuousLinearMapAt (R := Real) hsbase]
  have hWj : e.symmL Real (gamma s)
      ((2 * s)⁻¹ • e.continuousLinearMapAt Real (gamma s)
        (Y bj s)) =
      (2 * s)⁻¹ • Y bj s := by
    rw [map_smul, e.symmL_continuousLinearMapAt (R := Real) hsbase]
  rw [hWi, hWj]

omit [CompactSpace N] [NeZero (Module.finrank Real F)] in
private theorem lNormGram_eq
    (S : SolutionOn (I := J) (M := N) K) (T : Real) (x : N)
    (Z : TangentSpace J x) {s : Real} (hs : 0 < s) :
    lNormGram S T x Z s =
      ((2 * s)⁻¹ ^ 2) • lExpGram S T x Z (s ^ 2) := by
  classical
  ext i j
  simp only [lNormGram, lExpGram, lGram, Matrix.of_apply,
    Matrix.smul_apply, lExpField]
  let bi : TangentSpace J x := show F from (DifferentialGeometry.Tensor.Coordinates.chartModelBasis F) i
  let bj : TangentSpace J x := show F from (DifferentialGeometry.Tensor.Coordinates.chartModelBasis F) j
  change (S.base.metric (T - s ^ 2)).inner (lRegularizedCurve S T x Z s)
      ((2 * s)⁻¹ • lRegularizedJacobiField S T x Z bi s)
      ((2 * s)⁻¹ • lRegularizedJacobiField S T x Z bj s) =
    ((2 * s)⁻¹ ^ 2) •
      (S.base.metric (T - s ^ 2)).inner (lExp S T x Z (s ^ 2))
        (mfderiv 𝓘(Real, F) J (fun W : F ↦ lExp S T x W (s ^ 2)) Z bi)
        (mfderiv 𝓘(Real, F) J (fun W : F ↦ lExp S T x W (s ^ 2)) Z bj)
  with_unfolding_all
    rw [lExpJacobi_eq, lExpJacobi_eq, lExp, Real.sqrt_sq hs.le]
  simp only [smul_eq_mul]
  let beta := (S.base.metric (T - s ^ 2)).inner (lRegularizedCurve S T x Z s)
  let Xi := lRegularizedJacobiField S T x Z bi s
  let Xj := lRegularizedJacobiField S T x Z bj s
  change beta ((2 * s)⁻¹ • Xi) ((2 * s)⁻¹ • Xj) =
    ((2 * s)⁻¹ ^ 2) * beta Xi Xj
  have hleft : beta ((2 * s)⁻¹ • Xi) ((2 * s)⁻¹ • Xj) =
      (2 * s)⁻¹ * beta Xi ((2 * s)⁻¹ • Xj) := by
    have h := congrArg
      (fun L : TangentSpace J (lRegularizedCurve S T x Z s) →L[Real] Real ↦
        L ((2 * s)⁻¹ • Xj))
      (beta.map_smul (2 * s)⁻¹ Xi)
    simpa only [smul_apply, smul_eq_mul] using h
  have hright : beta Xi ((2 * s)⁻¹ • Xj) =
      (2 * s)⁻¹ * beta Xi Xj := by
    simpa only [smul_eq_mul] using (beta Xi).map_smul (2 * s)⁻¹ Xj
  rw [hleft, hright, pow_two]
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompactSpace N] in
omit [NeZero (Module.finrank ℝ F)] in
theorem tendsto_normalized_lExpDensity_at_zero
    (S : SolutionOn (I := J) (M := N) K) (hS : IsSolutionOn (I := J) S)
    (T : Real) (x : N) (Z : TangentSpace J x) (hT : T ∈ K.regular) :
    Tendsto
      (fun s : Real ↦ lExpDensity S T x Z (s ^ 2) /
        (2 * s) ^ (Module.finrank Real F))
      (nhdsWithin (0 : Real) (Ioi 0))
      (nhds (lSourceDensity S T x)) := by
  have hmatrix := tendsto_lNormGram S hS T x Z hT
  have hdet : Tendsto (fun s ↦ (lNormGram S T x Z s).det)
      (nhdsWithin (0 : Real) (Ioi 0))
      (nhds (lSourceGram S T x).det) := by
    change Tendsto ((fun A ↦ A.det) ∘ lNormGram S T x Z)
      (nhdsWithin (0 : Real) (Ioi 0)) (nhds (lSourceGram S T x).det)
    exact continuous_id.matrix_det.continuousAt.tendsto.comp hmatrix
  have hsqrt : Tendsto (fun s ↦ Real.sqrt (lNormGram S T x Z s).det)
      (nhdsWithin (0 : Real) (Ioi 0))
      (nhds (lSourceDensity S T x)) := by
    change Tendsto
      ((fun r : Real ↦ Real.sqrt r) ∘ fun s ↦ (lNormGram S T x Z s).det)
      (nhdsWithin (0 : Real) (Ioi 0))
      (nhds (Real.sqrt (lSourceGram S T x).det))
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hdet
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hspos : 0 < s := hs
  have h2s : 0 < 2 * s := mul_pos (by norm_num) hspos
  have hinv : 0 < (2 * s)⁻¹ := inv_pos.mpr h2s
  have hinvpow : 0 < (2 * s)⁻¹ ^ (Module.finrank Real F) :=
    pow_pos hinv _
  simp only [lExpDensity]
  rw [lNormGram_eq S T x Z hspos, Matrix.det_smul, Fintype.card_fin]
  have hpow :
      (((2 * s)⁻¹ ^ 2) ^ (Module.finrank Real F)) =
        ((2 * s)⁻¹ ^ (Module.finrank Real F)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  rw [hpow,
    Real.sqrt_mul (sq_nonneg ((2 * s)⁻¹ ^ (Module.finrank Real F))),
    Real.sqrt_sq_eq_abs, abs_of_pos hinvpow]
  rw [div_eq_mul_inv, inv_pow]
  ring

end GramLimit

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ShortTime/JacobianLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/SmallReducedComplete.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private theorem original_min_terminal_regular
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M)
    (Z : TangentSpace I x) {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S T x) :
    T ∈ D.regular := by
  have hdom : (Z, sigma) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z sigma).mp hmin).1
  have hclock := lExpPosDom_regularity S T x Z hdom
    (show (0 : ℝ) ∈ Icc (0 : ℝ) (Real.sqrt sigma) from
      ⟨le_rfl, Real.sqrt_nonneg sigma⟩)
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] using hclock

theorem lRedLen_sq_lim_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (K T : ℝ) (x : M)
    (Z : TangentSpace I x) {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4
        (S.base.rm04 t y) ≤ K) :
    Tendsto
      (fun s : ℝ ↦ redLength S T x (lExp S T x Z (s ^ 2)) (s ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((S.base.metric T).inner x Z Z)) := by
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hT : T ∈ D.regular := original_min_terminal_regular S T x Z hmin
  have hsToZero : Tendsto (fun s : Real ↦ s ^ 2)
      (𝓝[>] (0 : Real)) (𝓝 (0 : Real)) := by
    have hid : Tendsto (fun s : Real ↦ s) (𝓝[>] (0 : Real))
        (𝓝 (0 : Real)) :=
      tendsto_id.mono_left inf_le_left
    simpa only [zero_pow (by norm_num : (2 : Nat) ≠ 0)] using hid.pow 2
  have hsLt : ∀ᶠ s in 𝓝[>] (0 : Real), s ^ 2 < sigma :=
    hsToZero.eventually (Iio_mem_nhds hsigma)
  have hEq :
      (fun s : Real ↦
        lRegularizedAction S T (lRegularizedCurve S T x Z) 0 s / (2 * s)) =ᶠ[𝓝[>] (0 : Real)]
      fun s : Real ↦
        redLength (I := I) S T x (lExp (I := I) S T x Z (s ^ 2))
          (s ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hsLt] with s hs hsSq
    have hs0 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hminSq : (Z, s ^ 2) ∈ lMinDomain S T x :=
      lMinDomain_down_of_rm S hS K T x Z hmin hs0 hsSq.le hRm
    have hcost := ((mem_lMinDomain S T x Z (s ^ 2)).1 hminSq).2
    have hlen :
        lLength S T (fun r : Real ↦ lExp S T x Z r) 0 (s ^ 2) =
          lRegularizedAction S T (lRegularizedCurve S T x Z) 0 s := by
      change lLength S T (squareRootReparametrization (lRegularizedCurve S T x Z)) 0 (s ^ 2) = _
      have hlenSq := lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T
        (lRegularizedCurve S T x Z) (s ^ 2) hs0.le
      rw [Real.sqrt_sq hs.le] at hlenSq
      exact hlenSq
    change lRegularizedAction S T (lRegularizedCurve S T x Z) 0 s / (2 * s) =
      lCost S T x (lExp S T x Z (s ^ 2)) (s ^ 2) /
        (2 * Real.sqrt (s ^ 2))
    rw [Real.sqrt_sq hs.le]
    exact congrArg (fun q : Real ↦ q / (2 * s)) (hlen.symm.trans hcost)
  exact (tendsto_lRegularizedAction_div_at_zero S hS T x Z hT).congr' hEq

theorem lRedJac_zero_lim_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (K T : ℝ) (x : M)
    (Z : TangentSpace I x) {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4
        (S.base.rm04 t y) ≤ K) :
    Tendsto (fun s : ℝ ↦ lReducedJacobian S T x Z (s ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
        Real.exp (-(S.base.metric T).inner x Z Z))) := by
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hT : T ∈ D.regular := original_min_terminal_regular S T x Z hmin
  have hden := tendsto_normalized_lExpDensity_at_zero S hS T x Z hT
  have hlen := lRedLen_sq_lim_of_rm S hS K T x Z hmin hRm
  have hexp : Tendsto
      (fun s : Real ↦ Real.exp
        (-redLength S T x (lExp S T x Z (s ^ 2)) (s ^ 2)))
      (𝓝[>] (0 : Real))
      (𝓝 (Real.exp (-(S.base.metric T).inner x Z Z))) :=
    by simpa only [Real.exp_eq_exp_ℝ] using hlen.neg.exp
  have hpi : Tendsto
      (fun _ : Real ↦ ((Real.pi : Real) ^
        ((Module.finrank Real E : Real) / 2))⁻¹)
      (𝓝[>] (0 : Real))
      (𝓝 (((Real.pi : Real) ^
        ((Module.finrank Real E : Real) / 2))⁻¹)) :=
    tendsto_const_nhds
  have hcore : Tendsto
      (fun s : Real ↦
        (lExpDensity S T x Z (s ^ 2) /
            (2 * s) ^ (Module.finrank Real E)) *
          ((Real.pi : Real) ^
            ((Module.finrank Real E : Real) / 2))⁻¹ *
          Real.exp
            (-redLength S T x (lExp S T x Z (s ^ 2)) (s ^ 2)))
      (𝓝[>] (0 : Real))
      (𝓝 (lSourceDensity S T x *
        ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        Real.exp (-(S.base.metric T).inner x Z Z))) :=
    (hden.mul hpi).mul hexp
  have hsToZero : Tendsto (fun s : Real ↦ s ^ 2)
      (𝓝[>] (0 : Real)) (𝓝 (0 : Real)) := by
    have hid : Tendsto (fun s : Real ↦ s) (𝓝[>] (0 : Real))
        (𝓝 (0 : Real)) :=
      tendsto_id.mono_left inf_le_left
    simpa only [zero_pow (by norm_num : (2 : Nat) ≠ 0)] using hid.pow 2
  have hsLt : ∀ᶠ s in 𝓝[>] (0 : Real), s ^ 2 < sigma :=
    hsToZero.eventually (Iio_mem_nhds hsigma)
  have heq :
      (fun s : Real ↦ lReducedJacobian S T x Z (s ^ 2) * lSourceDensity S T x) =ᶠ[𝓝[>] (0 : Real)]
      fun s : Real ↦
        (lExpDensity S T x Z (s ^ 2) /
            (2 * s) ^ (Module.finrank Real E)) *
          ((Real.pi : Real) ^
            ((Module.finrank Real E : Real) / 2))⁻¹ *
          Real.exp
            (-redLength S T x (lExp S T x Z (s ^ 2)) (s ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin, hsLt] with s hs hsSq
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hsSq0 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hdomSq : (Z, s ^ 2) ∈ lExpPosDom S T x :=
      lExpPosDom_down S T x Z
        (((mem_lMinDomain S T x Z sigma).mp hmin).1) hsSq0 hsSq.le
    have hnconjSq : ¬ IsLConjugate S T x Z (s ^ 2) :=
      lMinVec_nconj_lt_of_rm S hS K T x hmin hsSq hRm
    have hsPow : Real.exp
        ((Module.finrank Real E : Real) / 2 * Real.log (s ^ 2)) =
        s ^ (Module.finrank Real E) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hsSq0, ← Real.rpow_two s,
        ← Real.rpow_mul hs.le]
      rw [show (2 : Real) * ((Module.finrank Real E : Real) / 2) =
          (Module.finrank Real E : Real) by ring, Real.rpow_natCast]
    have hfourPi : 0 < (4 : Real) * Real.pi :=
      mul_pos (by norm_num) Real.pi_pos
    have hfourPow : Real.exp
        ((Module.finrank Real E : Real) / 2 * Real.log (4 * Real.pi)) =
        (2 : Real) ^ (Module.finrank Real E) *
          (Real.pi : Real) ^ ((Module.finrank Real E : Real) / 2) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hfourPi]
      rw [show (4 : Real) * Real.pi = (2 : Real) ^ 2 * Real.pi by ring,
        Real.mul_rpow (sq_nonneg (2 : Real)) Real.pi_pos.le,
        ← Real.rpow_two (2 : Real),
        ← Real.rpow_mul (by norm_num : (0 : Real) ≤ 2)]
      rw [show (2 : Real) * ((Module.finrank Real E : Real) / 2) =
          (Module.finrank Real E : Real) by ring, Real.rpow_natCast]
    have hpi0 : (Real.pi : Real) ^
        ((Module.finrank Real E : Real) / 2) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
    rw [lRedJac_mul_src_of_nonconj S T x Z (s ^ 2) hdomSq hnconjSq]
    unfold DifferentialGeometry.PDE.RicciFlow.Perelman.redDensity
    rw [Real.exp_sub, Real.exp_sub, hsPow, hfourPow]
    field_simp [hs0, hpi0]
    ring
  have hprod : Tendsto
      (fun s : Real ↦ lReducedJacobian S T x Z (s ^ 2) * lSourceDensity S T x)
      (𝓝[>] (0 : Real))
      (𝓝 (lSourceDensity S T x *
        ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        Real.exp (-(S.base.metric T).inner x Z Z))) :=
    hcore.congr' heq.symm
  have hsrc0 : lSourceDensity S T x ≠ 0 :=
    ne_of_gt (lSourceDensity_pos S T x)
  have hdiv := hprod.div_const (lSourceDensity S T x)
  have hfun :
      (fun s : Real ↦
        (lReducedJacobian S T x Z (s ^ 2) * lSourceDensity S T x) /
          lSourceDensity S T x) =
      (fun s : Real ↦ lReducedJacobian S T x Z (s ^ 2)) := by
    funext s
    exact mul_div_cancel_right₀ _ hsrc0
  have htarget :
      (lSourceDensity S T x *
          ((Real.pi : Real) ^
            ((Module.finrank Real E : Real) / 2))⁻¹ *
          Real.exp (-(S.base.metric T).inner x Z Z)) /
        lSourceDensity S T x =
      ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        Real.exp (-(S.base.metric T).inner x Z Z) := by
    field_simp [hsrc0]
  rw [hfun, htarget] at hdiv
  exact hdiv

theorem lRedJac_tau_lim_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (K T : ℝ) (x : M)
    (Z : TangentSpace I x) {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4
        (S.base.rm04 t y) ≤ K) :
    Tendsto (fun tau : ℝ ↦ lReducedJacobian S T x Z tau)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
        Real.exp (-(S.base.metric T).inner x Z Z))) := by
  have hsqrt : Tendsto Real.sqrt
      (𝓝[>] (0 : Real)) (𝓝[>] (0 : Real)) :=
    tendsto_nhdsWithin_iff.mpr ⟨
      by
        simpa only [Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto (0 : Real)).mono_left nhdsWithin_le_nhds,
      by
        filter_upwards [self_mem_nhdsWithin] with tau htau
        exact Real.sqrt_pos.2 htau⟩
  have hlim := (lRedJac_zero_lim_of_rm S hS K T x Z hmin hRm).comp hsqrt
  have heq :
      (fun tau : Real ↦ lReducedJacobian S T x Z tau) =ᶠ[𝓝[>] (0 : Real)]
        (fun tau : Real ↦ lReducedJacobian S T x Z (Real.sqrt tau ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with tau htau
    rw [Real.sq_sqrt htau.le]
  exact hlim.congr' heq.symm

variable [NeZero (Module.finrank ℝ E)]

theorem lRedJac_le_gauss_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4
        (S.base.rm04 t y) ≤ K) :
    lReducedJacobian S T x Z tau ≤
      ((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
        Real.exp (-(S.base.metric T).inner x Z Z) := by
  have hclock : Tendsto (fun r : ℝ ↦ r)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < tau :=
    hclock.eventually (Iio_mem_nhds htau)
  have hanti := lRedJac_antitoneOn_of_rm S hS K T x hmin hRm
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      lReducedJacobian S T x Z tau ≤ lReducedJacobian S T x Z r := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hrt
    exact hanti ⟨hr, hrt.trans hlt⟩ ⟨htau, hlt⟩ hrt.le
  exact ge_of_tendsto
    (lRedJac_tau_lim_of_rm S hS K T x Z hmin hRm) hle

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/SmallReducedComplete.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobian/SourceGaussian.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Matrix MeasureTheory
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lSourceGram_eq_gramMatrixAt
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    lSourceGram S T x =
      DifferentialGeometry.TensorMetric.gramMatrixAt
        (I := I) (M := M) (S.base.metric T) x := by
  ext i j
  simp only [lSourceGram, Matrix.of_apply,
    DifferentialGeometry.TensorMetric.gramMatrixAt_apply,
    DifferentialGeometry.TensorMetric.modelInnerAt_apply]
  with_unfolding_all
    simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGram_posDef
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    (lSourceGram S T x).PosDef := by
  rw [lSourceGram_eq_gramMatrixAt S T x]
  exact DifferentialGeometry.TensorMetric.gramMatrixAt_posDef
    (I := I) (M := M) (S.base.metric T) x

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGram_quadraticForm
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) (Z : E) :
    inner Real (toEuclidean Z)
        (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
          (𝕜 := Real) (lSourceGram S T x) (toEuclidean Z)) =
      (S.base.metric T).inner x Z Z := by
  classical
  let v := toEuclidean Z
  let w : E := ∑ i : Fin (Module.finrank Real E),
    v i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i
  have hw : w = Z := by
    have hvsum :
        v = ∑ i : Fin (Module.finrank Real E),
          v i • EuclideanSpace.single i (1 : Real) := by
      let b := (EuclideanSpace.basisFun
        (Fin (Module.finrank Real E)) Real).toBasis
      simpa [b, EuclideanSpace.basisFun_apply] using (b.sum_repr v).symm
    calc
      w = (toEuclidean (E := E)).symm v := by
        rw [hvsum]
        rw [map_sum]
        simp only [w, map_smul, DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]
      _ = Z := by
        simpa only [v] using (toEuclidean (E := E)).symm_apply_apply Z
  let g := S.base.metric T
  calc
    inner Real v
        (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
          (𝕜 := Real) (lSourceGram S T x) v) =
        ∑ i : Fin (Module.finrank Real E),
          ∑ j : Fin (Module.finrank Real E),
            v i * v j *
              DifferentialGeometry.TensorMetric.modelInnerAt
                (I := I) (M := M) g x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := by
      rw [lSourceGram_eq_gramMatrixAt S T x]
      rw [Matrix.inner_toEuclideanCLM]
      simp only [dotProduct, Matrix.mulVec,
        DifferentialGeometry.TensorMetric.gramMatrixAt_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = DifferentialGeometry.TensorMetric.modelInnerAt
        (I := I) (M := M) g x w w := by
      symm
      change DifferentialGeometry.TensorMetric.modelInnerAt
          (I := I) (M := M) g x
          (∑ i : Fin (Module.finrank Real E),
            v i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (∑ j : Fin (Module.finrank Real E),
            v j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsm1 :
          DifferentialGeometry.TensorMetric.modelInnerAt
              (I := I) (M := M) g x
              (∑ i : Fin (Module.finrank Real E),
                v i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
              (v j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) =
            v j * DifferentialGeometry.TensorMetric.modelInnerAt
              (I := I) (M := M) g x
              (∑ i : Fin (Module.finrank Real E),
                v i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := by
        have h := ContinuousLinearMap.map_smul
          (DifferentialGeometry.TensorMetric.modelInnerAt
            (I := I) (M := M) g x
            (∑ i : Fin (Module.finrank Real E),
              v i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
          (v j) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
        simpa only [smul_eq_mul] using h
      rw [hsm1]
      rw [map_sum, _root_.sum_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsm2 :
          DifferentialGeometry.TensorMetric.modelInnerAt
              (I := I) (M := M) g x (v i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) =
            v i * DifferentialGeometry.TensorMetric.modelInnerAt
              (I := I) (M := M) g x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := by
        have h :
            DifferentialGeometry.TensorMetric.modelInnerAt
                (I := I) (M := M) g x (v i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) =
              v i • DifferentialGeometry.TensorMetric.modelInnerAt
                (I := I) (M := M) g x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) :=
          ContinuousLinearMap.map_smul
            (DifferentialGeometry.TensorMetric.modelInnerAt
              (I := I) (M := M) g x) (v i) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        rw [h, _root_.smul_apply, smul_eq_mul]
      rw [hsm2]
      rw [DifferentialGeometry.TensorMetric.modelInnerAt_symm
        (I := I) (M := M) g x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)]
      ring
    _ = DifferentialGeometry.TensorMetric.modelInnerAt
        (I := I) (M := M) g x Z Z := by rw [hw]
    _ = (S.base.metric T).inner x Z Z := by
      simp only [DifferentialGeometry.TensorMetric.modelInnerAt_apply,
        g]
      with_unfolding_all
        simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply]

noncomputable def lSourceGaussian
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) (Z : E) : Real :=
  ((Real.pi : Real) ^
      ((Module.finrank Real E : Real) / 2))⁻¹ *
    lSourceDensity S T x *
    Real.exp (-inner Real (toEuclidean Z)
      (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
        (𝕜 := Real) (lSourceGram S T x) (toEuclidean Z)))

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_eq_metric_norm
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) (Z : E) :
    lSourceGaussian S T x Z =
      ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        lSourceDensity S T x *
        Real.exp (-(S.base.metric T).inner x Z Z) := by
  rw [lSourceGaussian, lSourceGram_quadraticForm]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_mass
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    ∫⁻ Z : E, ENNReal.ofReal (lSourceGaussian S T x Z)
      ∂(modelHaar (E := E)) = 1 := by
  classical
  let A := lSourceGram S T x
  let L := spdSqrtEquiv A (lSourceGram_posDef S T x)
  let f : EuclideanSpace Real (Fin (Module.finrank Real E)) → Real :=
    fun y ↦ Real.exp (-‖y‖ ^ 2)
  let q : EuclideanSpace Real (Fin (Module.finrank Real E)) → Real :=
    fun y ↦ Real.exp (-inner Real y
      (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
        (𝕜 := Real) A y))
  have hf : Integrable f := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace Real (Fin (Module.finrank Real E)))
      (b := (1 : Complex)) (by norm_num) (0 : Complex) 0
    have hn := hc.norm
    refine hn.congr ?_
    filter_upwards with y
    simp only [f, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.one_re, zero_mul, add_zero]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [Complex.neg_im, Complex.one_im, neg_zero,
      Complex.ofReal_im, mul_zero, sub_zero, neg_one_mul]
  have hdet : LinearMap.det
      ((L : EuclideanSpace Real (Fin (Module.finrank Real E)) →L[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E))) :
          EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
            EuclideanSpace Real (Fin (Module.finrank Real E))) =
      Real.sqrt A.det := spdSqrt_det A (lSourceGram_posDef S T x)
  have hdet_pos : 0 < LinearMap.det
      ((L : EuclideanSpace Real (Fin (Module.finrank Real E)) →L[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E))) :
          EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
            EuclideanSpace Real (Fin (Module.finrank Real E))) := by
    rw [hdet]
    exact Real.sqrt_pos.2 (lSourceGram_posDef S T x).det_pos
  have hmap : Measure.map
      (L : EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E)))
      (volume : Measure (EuclideanSpace Real (Fin (Module.finrank Real E)))) =
        ENNReal.ofReal ((LinearMap.det
          ((L : EuclideanSpace Real (Fin (Module.finrank Real E)) →L[Real]
            EuclideanSpace Real (Fin (Module.finrank Real E))) :
              EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
                EuclideanSpace Real (Fin (Module.finrank Real E))))⁻¹) • volume := by
    have hout := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace Real (Fin (Module.finrank Real E))))
      hdet_pos.ne'
    rw [abs_of_pos (inv_pos.mpr hdet_pos)] at hout
    exact hout
  have hq : Integrable q := by
    have hfmap : Integrable f
        (Measure.map
          (L : EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
            EuclideanSpace Real (Fin (Module.finrank Real E))) volume) := by
      rw [hmap]
      exact hf.smul_measure (by simp)
    have hcomp := hfmap.comp_measurable
      (L : EuclideanSpace Real (Fin (Module.finrank Real E)) →L[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E))).continuous.measurable
    have heq : (f ∘ L) = q := by
      funext y
      simp only [Function.comp_apply, q, f, L]
      rw [spdSqrt_norm_sq]
    exact heq ▸ hcomp
  let c : Real := ((Real.pi : Real) ^
      ((Module.finrank Real E : Real) / 2))⁻¹ * lSourceDensity S T x
  have hc0 : 0 ≤ c := mul_nonneg
    (inv_nonneg.mpr (Real.rpow_nonneg Real.pi_pos.le _))
    (lSourceDensity_pos S T x).le
  have hF : Integrable (fun y ↦ c * q y) := hq.const_mul c
  have hFn : ∀ y, 0 ≤ c * q y := fun y ↦ mul_nonneg hc0 (Real.exp_pos _).le
  have hFint : ∫ y, c * q y = 1 := by
    rw [integral_const_mul, gaussSPD_int A (lSourceGram_posDef S T x)]
    simp only [c, A, Fintype.card_fin]
    rw [show lSourceDensity S T x = Real.sqrt (lSourceGram S T x).det from rfl]
    have hsqrt : Real.sqrt (lSourceGram S T x).det ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (lSourceGram_posDef S T x).det_pos)
    have hpi : (Real.pi : Real) ^
        ((Module.finrank Real E : Real) / 2) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
    field_simp
  calc
    ∫⁻ Z : E, ENNReal.ofReal (lSourceGaussian S T x Z)
        ∂(modelHaar (E := E)) =
        ∫⁻ Z : E, ENNReal.ofReal (c * q (toEuclidean Z))
          ∂(modelHaar (E := E)) := by
      refine lintegral_congr fun Z ↦ congrArg ENNReal.ofReal ?_
      rfl
    _ = ∫⁻ y, ENNReal.ofReal (c * q y)
          ∂(Measure.map (toEuclidean (E := E)) (modelHaar (E := E))) := by
      symm
      exact (toEuclidean (E := E)).toHomeomorph.measurableEmbedding.lintegral_map _
    _ = ∫⁻ y, ENNReal.ofReal (c * q y)
          ∂(volume : Measure (EuclideanSpace Real
            (Fin (Module.finrank Real E)))) := by
      rw [map_toEuclidean_modelHaar_eq_volume (E := E)]
    _ = ENNReal.ofReal (∫ y, c * q y) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF
        (ae_of_all _ hFn)).symm
    _ = 1 := by rw [hFint]; norm_num

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobian/SourceGaussian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeBounds.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
theorem lSourceGaussian_tail_eq_spd
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M) (R : ℝ) :
    (∫⁻ Z : E in {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
      ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E)) =
      ∫⁻ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) in
        {y | R < Real.sqrt (inner ℝ y
          (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E))
            (𝕜 := ℝ) (lSourceGram S T x) y))},
        ENNReal.ofReal
          (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
            Real.sqrt (lSourceGram S T x).det *
            Real.exp (-inner ℝ y
              (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E))
                (𝕜 := ℝ) (lSourceGram S T x) y))) ∂volume := by
  classical
  let A := lSourceGram S T x
  let e := toEuclidean (E := E)
  let sE : Set E := {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)}
  let sU : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    {y | R < Real.sqrt (inner ℝ y
      (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ) A y))}
  let G : E → ℝ≥0∞ := sE.indicator (fun Z ↦ ENNReal.ofReal (lSourceGaussian S T x Z))
  have hsE : MeasurableSet sE := by
    dsimp only [sE]
    apply measurableSet_lt measurable_const
    fun_prop
  have hsU : MeasurableSet sU := by
    dsimp only [sU]
    apply measurableSet_lt measurable_const
    fun_prop
  have hmem : ∀ y, e.symm y ∈ sE ↔ y ∈ sU := by
    intro y
    simp only [sE, sU, Set.mem_ofPred_eq]
    have hquad := lSourceGram_quadraticForm S T x (e.symm y)
    simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hquad
    rw [← hquad]
  have hpoint : ∀ y,
      G (e.symm y) =
        sU.indicator
          (fun z ↦ ENNReal.ofReal
            (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
              Real.sqrt A.det * Real.exp (-inner ℝ z
                (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E))
                  (𝕜 := ℝ) A z)))) y := by
    intro y
    by_cases hy : y ∈ sU
    · have hEy : e.symm y ∈ sE := (hmem y).mpr hy
      simp only [G, Set.indicator_of_mem hEy, Set.indicator_of_mem hy]
      rw [lSourceGaussian_eq_metric_norm]
      have hquad := lSourceGram_quadraticForm S T x (e.symm y)
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hquad
      rw [← hquad]
      rfl
    · have hEy : e.symm y ∉ sE := fun h ↦ hy ((hmem y).mp h)
      simp only [G, Set.indicator_of_notMem hEy,
        Set.indicator_of_notMem hy]
  calc
    (∫⁻ Z : E in sE, ENNReal.ofReal (lSourceGaussian S T x Z)
        ∂modelHaar (E := E)) =
        ∫⁻ Z : E, G Z ∂modelHaar (E := E) := by
      rw [← lintegral_indicator hsE]
    _ = ∫⁻ y, G ((toEuclidean (E := E)).symm y)
        ∂Measure.map (toEuclidean (E := E)) (modelHaar (E := E)) := by
      symm
      calc
        (∫⁻ y, G ((toEuclidean (E := E)).symm y)
            ∂Measure.map (toEuclidean (E := E)) (modelHaar (E := E))) =
            ∫⁻ Z, G ((toEuclidean (E := E)).symm (toEuclidean Z))
              ∂modelHaar (E := E) :=
          (toEuclidean (E := E)).toHomeomorph.measurableEmbedding.lintegral_map _
        _ = ∫⁻ Z, G Z ∂modelHaar (E := E) := by
          refine lintegral_congr fun Z ↦ ?_
          rw [ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫⁻ y, G ((toEuclidean (E := E)).symm y)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
      rw [map_toEuclidean_modelHaar_eq_volume (E := E)]
    _ = ∫⁻ y in sU, ENNReal.ofReal
        (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
          Real.sqrt A.det * Real.exp (-inner ℝ y
            (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E))
              (𝕜 := ℝ) A y))) ∂volume := by
      rw [← lintegral_indicator hsU]
      exact lintegral_congr fun y ↦ by
        simpa only [e] using hpoint y

theorem lRedJac_src_le_of_rm
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    (tau : ℝ) (htau : 0 < tau) {Z : E}
    (hZ : Z ∈ lInjDomain S T x tau) :
    ENNReal.ofReal (lReducedJacobian S T x Z tau * lSourceDensity S T x) ≤
      ENNReal.ofReal (lSourceGaussian S T x Z) := by
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  have hsigmapos : 0 < sigma := htau.trans hsigma
  have hdom : (Z, sigma) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z sigma).mp hmin).1
  have hregSigma : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ sigma := by linarith only [ht.1]
    have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩
    have hclock := lExpPosDom_regularity S T x Z hdom hsqrt
    have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
      rw [Real.sq_sqrt hnonneg]
      ring
    simpa only [heq] using hclock
  obtain ⟨K, hK⟩ := hRm sigma hsigmapos hregSigma
  apply ENNReal.ofReal_le_ofReal
  rw [lSourceGaussian_eq_metric_norm]
  calc
    lReducedJacobian S T x Z tau * lSourceDensity S T x ≤
        (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
          Real.exp (-(S.base.metric T).inner x Z Z)) * lSourceDensity S T x :=
      mul_le_mul_of_nonneg_right
        (lRedJac_le_gauss_of_rm S hS K T x hmin htau hsigma hK)
        (lSourceDensity_pos S T x).le
    _ = ((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
        lSourceDensity S T x * Real.exp (-(S.base.metric T).inner x Z Z) := by
      ring

theorem lRedJac_tail_le_of_rm
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    (tau R : ℝ) (htau : 0 < tau) :
    (∫⁻ Z : E in lInjDomain S T x tau ∩
        {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
      ENNReal.ofReal (lReducedJacobian S T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E)) ≤
      ∫⁻ Z : E in {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
        ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E) := by
  have hgauss : Measurable (fun Z : E ↦ ENNReal.ofReal (lSourceGaussian S T x Z)) := by
    unfold lSourceGaussian
    fun_prop
  calc
    (∫⁻ Z : E in lInjDomain S T x tau ∩
        {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
      ENNReal.ofReal (lReducedJacobian S T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E)) ≤
        ∫⁻ Z : E in lInjDomain S T x tau ∩
          {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
          ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E) :=
      setLIntegral_mono hgauss fun Z hZ ↦
        lRedJac_src_le_of_rm S hS T x hRm tau htau hZ.1
    _ ≤ ∫⁻ Z : E in {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
        ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E) :=
      lintegral_mono_set inter_subset_right

theorem lRedJac_tail_unif_of_rm (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D),
        IsSolutionOn (I := I) S → ∀ (T : ℝ) (x : M),
        (∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
          ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
            normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K) →
        ∀ tau : ℝ, 0 < tau →
        (∫⁻ Z : E in lInjDomain S T x tau ∩
            {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
          ENNReal.ofReal (lReducedJacobian S T x Z tau * lSourceDensity S T x)
            ∂modelHaar (E := E)) ≤ eps := by
  let : Nonempty (Fin (Module.finrank ℝ E)) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  obtain ⟨R, hR, htail⟩ :=
    gaussianPosDef_uniform_tail (n := Fin (Module.finrank ℝ E)) eps heps
  refine ⟨R, hR, ?_⟩
  intro D S hS T x hRm tau htau
  refine (lRedJac_tail_le_of_rm S hS T x hRm tau R htau).trans ?_
  rw [lSourceGaussian_tail_eq_spd S T x R]
  simpa only [Fintype.card_fin] using htail (lSourceGram S T x) (lSourceGram_posDef S T x)

variable [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

theorem redVolume_le_one_of_rm
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (hg : RiemannianMetricComplete (I := I) (S.base.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    (tau : ℝ) (htau : 0 < tau) (hslab : Icc (T - tau) T ⊆ D.regular) :
    DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau ≤ 1 := by
  rw [redVolume_lint_of_rm S hS T hg x hRm tau htau hslab]
  calc
    (∫⁻ Z in lInjDomain S T x tau,
        ENNReal.ofReal (lReducedJacobian S T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E)) ≤
        ∫⁻ Z in lInjDomain S T x tau,
          ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E) := by
      refine setLIntegral_mono'
        (measurableSet_lInjDomain_of_rm S hS T x hRm tau) ?_
      intro Z hZ
      exact lRedJac_src_le_of_rm S hS T x hRm tau htau hZ
    _ ≤ ∫⁻ Z : E, ENNReal.ofReal (lSourceGaussian S T x Z)
        ∂modelHaar (E := E) := setLIntegral_le_lintegral _ _
    _ = 1 := lSourceGaussian_mass S T x

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeBounds.lean ======
