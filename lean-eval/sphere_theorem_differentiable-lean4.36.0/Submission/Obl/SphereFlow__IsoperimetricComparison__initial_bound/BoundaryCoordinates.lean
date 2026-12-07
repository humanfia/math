import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.CurveCoordinates

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma diskBoundary_speed {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) (t : ℝ) :
    ‖mfderiv 𝓘(ℝ) I (fun s => F (Real.cos s, Real.sin s)) t 1‖ =
      Real.sqrt (diskGram (RiemannianBundle.g (E := (TangentSpace I : M → Type _))) F
        (Real.cos t, Real.sin t) (-Real.sin t, Real.cos t) (-Real.sin t, Real.cos t)) := by
  erw [mfderiv_diskBoundary hF t]
  exact norm_eq_sqrt_real_inner _

/-- A short disk boundary lies in its centered chart, with coordinate radius
bounded by twice its Riemannian perimeter. -/
theorem normalChart_short_disk_boundary
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g (E := (TangentSpace I : M → Type _))).inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F)
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hsmall : C * R ^ 2 ≤ 1/2)
    (hchart : NormalChartAt (I := I) R C (F (1, 0)))
    (hshort : 2 * diskLength (RiemannianBundle.g (E := (TangentSpace I : M → Type _))) F < R) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ,ℝ × ℝ) I (ℝ × ℝ) M ∞,
      closedBall 0 R ⊆ φ.source ∧
      (∀ z ∈ closedBall 0 R, ∀ a b,
        |diskGram (RiemannianBundle.g (E := (TangentSpace I : M → Type _))) φ z a b -
          (a.1*b.1+a.2*b.2)| ≤ C * ‖z‖ ^ 2 * ‖a‖ * ‖b‖) ∧
      ∀ t : ℝ, F (Real.cos t, Real.sin t) ∈ φ.target ∧
        ‖planeComplex (φ.symm (F (Real.cos t, Real.sin t)))‖ ≤
          2 * diskLength (RiemannianBundle.g (E := (TangentSpace I : M → Type _))) F := by
  obtain ⟨φ, hφ0, hs, hm⟩ := hchart
  let γ : ℝ → M := fun t => F (Real.cos t, Real.sin t)
  let l : ℝ → ℝ := fun t => Real.sqrt (diskGram (RiemannianBundle.g (E := (TangentSpace I : M → Type _))) F
    (Real.cos t, Real.sin t) (-Real.sin t, Real.cos t) (-Real.sin t, Real.cos t))
  have hγ : ContMDiff 𝓘(ℝ) I ∞ γ := contMDiff_diskBoundary hF
  have hl : Continuous l := continuous_diskLengthDensity _ hg hF
  have hstart : γ 0 = φ 0 := by simpa [γ] using hφ0.symm
  have hc (t : ℝ) (ht : γ t ∈ φ.target) :
      ContDiffAt ℝ 2 (fun s => planeComplex (φ.symm (γ s))) t := by
    exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp t
      (contDiffAt_curve_coordinates φ (hγ.contMDiffAt) ht)).of_le (by norm_num)
  have hv (t : ℝ) (ht : γ t ∈ φ.target) (hz : ‖φ.symm (γ t)‖ ≤ R) :
      ‖deriv (fun s => planeComplex (φ.symm (γ s))) t‖ ≤ 2 * l t := by
    have h := curve_coordinates_speed_le φ hC hR.le hsmall hm (hγ.contMDiffAt) ht hz
    simpa only [γ, diskBoundary_speed hF t] using h
  have hbound := short_curve_in_partialChart φ.toOpenPartialHomeomorph hR
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hs hγ.continuous hstart hl
    (fun _ => Real.sqrt_nonneg _) hc hv hshort
  have hp : Function.Periodic γ (2 * Real.pi) := by
    intro t
    simp only [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨φ, hs, hm, ?_⟩
  intro t
  obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico₀ (by positivity) t
  change γ t ∈ φ.target ∧ _
  change γ t ∈ φ.target ∧ ‖planeComplex (φ.symm (γ t))‖ ≤ _
  rw [he]
  exact hbound u ⟨hu.1, hu.2.le⟩

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
