import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Local

/-!
# Green's identity on the compact surface

`global_green`: for a finite measure with a chart description at every point, smooth `u, w`,
the frame Laplacian `L` of `w` and the pairing `P = ⟨∇u, ∇w⟩`,
`∫ u L dμ = -∫ P dμ`. The proof cuts `u` with a smooth partition of unity subordinate to
finitely many chart sources and applies `local_green` to each piece.
-/

open Bundle Set Filter ContinuousLinearMap Module MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- A pairing function is continuous on every chart carrying a `Q`. -/
theorem continuousOn_pair_chart (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    {x₀ : M} {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hQs : ContDiffOn ℝ ∞ Q (extChartAt I x₀).target)
    (hQ : QPair I g₀ x₀ Q) {a w P : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hP : PairPred I g₀ a w P) :
    ContinuousOn (fun y => P ((extChartAt I x₀).symm y)) (extChartAt I x₀).target := by
  have hTo := isOpen_extChartAt_target (I := I) x₀
  have hat : ContDiffOn ℝ ∞ (fun y => a ((extChartAt I x₀).symm y)) (extChartAt I x₀).target :=
    contDiffOn_comp_extChartAt_symm (I := I) x₀ ha
  have hwt : ContDiffOn ℝ ∞ (fun y => w ((extChartAt I x₀).symm y)) (extChartAt I x₀).target :=
    contDiffOn_comp_extChartAt_symm (I := I) x₀ hw
  have h1 := hwt.continuousOn_fderiv_of_isOpen hTo (by simp)
  have h2 := hat.continuousOn_fderiv_of_isOpen hTo (by simp)
  apply (h1.clm_apply (hQs.continuousOn.clm_apply h2)).congr
  intro y hy
  have := hQ a w P ha hw hP ((extChartAt I x₀).symm y) ((extChartAt I x₀).map_target hy)
  rwa [(extChartAt I x₀).right_inv hy] at this

variable [CompactSpace M]

/-- Green's identity. -/
theorem global_green (hE : finrank ℝ E = 2)
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    {μ : Measure M} [IsFiniteMeasure μ]
    (hchart : ∀ x₀ : M, ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E),
      ChartDatum I g₀ x₀ ρ Q ∧
      Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
        ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target).withDensity
          (fun y => ENNReal.ofReal (ρ y)))
    {u w L P : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hL : LapPred I g₀ cov w L) (hP : PairPred I g₀ u w P) :
    ∫ x, u x * L x ∂μ = - ∫ x, P x ∂μ := by
  classical
  choose ρ Q hD hmap using hchart
  let e : Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
  -- a finite cover by chart sources
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (extChartAt I x).source)
    (fun x => isOpen_extChartAt_source x) (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩)
  have hcov : (univ : Set M) ⊆ ⋃ i : t, (extChartAt I (i : M)).source := by
    intro x _
    have := ht (mem_univ x)
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, hx⟩ := this
    exact ⟨⟨i, hi⟩, hx⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := t) I isClosed_univ
    (fun i : t => (extChartAt I (i : M)).source) (fun i => isOpen_extChartAt_source _) hcov
  have hsum : ∀ x, ∑ i : t, f i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one (mem_univ x)
  -- the pieces of `u`
  set a : t → M → ℝ := fun i x => f i x * u x with ha_def
  have ha : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i) := fun i => (f i).contMDiff.mul hu
  have haS : ∀ i, tsupport (a i) ⊆ (extChartAt I (i : M)).source := fun i =>
    (tsupport_mul_subset_left).trans (hf i)
  set Pa : t → M → ℝ := fun i => pairFn I g₀ hE (a i) w with hPa_def
  have hPa : ∀ i, PairPred I g₀ (a i) w (Pa i) := fun i => pairPred_pairFn g₀ hE (a i) w
  have hloc : ∀ i, ∫ x, a i x * L x ∂μ = - ∫ x, Pa i x ∂μ := fun i =>
    local_green hE g₀ hg cov htor hmet (i : M) (hD i) (hmap i) (ha i) (haS i) hw hL (hPa i)
  have hu_sum : (fun x => ∑ i : t, a i x) = u := by
    funext x
    simp only [ha_def, ← Finset.sum_mul, hsum, one_mul]
  have hP_sum : P = fun x => ∑ i : t, Pa i x := by
    have h := PairPred.finset_sum g₀ Finset.univ a w Pa
      (fun i _ => (ha i).mdifferentiable (by simp)) (fun i _ => hPa i)
    rw [hu_sum] at h
    exact PairPred.unique g₀ hE hP h
  -- continuity, hence integrability
  have hLc : Continuous L := continuous_of_chart fun x₀ =>
    continuousOn_lap_chart hE g₀ hg cov htor hmet (hD x₀) e hw hL
  have hPac : ∀ i, Continuous (Pa i) := fun i => continuous_of_chart fun x₀ =>
    continuousOn_pair_chart g₀ (hD x₀).Q_smooth (hD x₀).Q_pair (ha i) hw (hPa i)
  have hint : ∀ {g : M → ℝ}, Continuous g → Integrable g μ := fun hg' =>
    hg'.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  calc ∫ x, u x * L x ∂μ = ∫ x, ∑ i : t, a i x * L x ∂μ := by
        congr 1
        funext x
        rw [← Finset.sum_mul]
        exact congrArg (· * L x) (congrFun hu_sum x).symm
    _ = ∑ i : t, ∫ x, a i x * L x ∂μ :=
        integral_finset_sum _ fun i _ => hint ((ha i).continuous.mul hLc)
    _ = ∑ i : t, - ∫ x, Pa i x ∂μ := Finset.sum_congr rfl fun i _ => hloc i
    _ = - ∫ x, ∑ i : t, Pa i x ∂μ := by
        rw [integral_finset_sum _ fun i _ => hint (hPac i), Finset.sum_neg_distrib]
    _ = - ∫ x, P x ∂μ := by rw [hP_sum]

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
