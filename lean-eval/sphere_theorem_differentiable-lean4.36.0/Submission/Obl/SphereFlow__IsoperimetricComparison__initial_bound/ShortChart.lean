import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.MetricEstimates

open Set Metric Filter MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- A curve shorter than the coordinate radius cannot exit a chart whose
inverse coordinate speed is bounded by twice its supplied speed. -/
theorem short_curve_in_partialChart {M : Type*} [TopologicalSpace M] [T2Space M]
    (φ : OpenPartialHomeomorph (ℝ × ℝ) M) {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hsource : closedBall 0 R ⊆ φ.source)
    {γ : ℝ → M} (hγ : Continuous γ) (hstart : γ 0 = φ 0)
    {l : ℝ → ℝ} (hl : Continuous l) (hlpos : ∀ t, 0 ≤ l t)
    (hc : ∀ t, γ t ∈ φ.target → ContDiffAt ℝ 2 (fun s => planeComplex (φ.symm (γ s))) t)
    (hv : ∀ t, γ t ∈ φ.target → ‖φ.symm (γ t)‖ ≤ R →
      ‖deriv (fun s => planeComplex (φ.symm (γ s))) t‖ ≤ 2 * l t)
    (hshort : 2 * (∫ t in (0 : ℝ)..T, l t) < R) :
    ∀ t ∈ Icc (0 : ℝ) T,
      γ t ∈ φ.target ∧
        ‖planeComplex (φ.symm (γ t))‖ ≤ 2 * (∫ s in (0 : ℝ)..T, l s) := by
  let K := φ '' closedBall (0 : ℝ × ℝ) R
  let U := φ '' ball (0 : ℝ × ℝ) R
  let c : ℝ → ℂ := fun s => planeComplex (φ.symm (γ s))
  have hKs : K ⊆ φ.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact φ.map_source (hsource hp)
  have hKbound {x : M} (hx : x ∈ K) : ‖φ.symm x‖ ≤ R := by
    obtain ⟨p, hp, rfl⟩ := hx
    rw [φ.left_inv (hsource hp)]
    exact mem_closedBall_zero_iff.mp hp
  have hKclosed : IsClosed K :=
    ((isCompact_closedBall (0 : ℝ × ℝ) R).image_of_continuousOn
      (φ.continuousOn.mono hsource)).isClosed
  have hUopen : IsOpen U := φ.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hsource)
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hzero : (0 : ℝ × ℝ) ∈ φ.source := hsource (mem_closedBall_self hR.le)
  have hc0 : c 0 = 0 := by
    simp only [c, hstart, φ.left_inv hzero, planeComplex, map_zero]
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
      (hstay : ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ K) :
      ‖c t‖ ≤ 2 * (∫ s in (0 : ℝ)..T, l s) := by
    have hcd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : ContDiffAt ℝ 2 c s := hc s (hKs (hstay s hs))
    have hdcont : ContinuousOn (deriv c) (Icc (0 : ℝ) t) := by
      intro s hs
      exact ((hcd s hs).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    have hi := hdcont.intervalIntegrable_of_Icc (μ := volume) ht.1
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) (fun s hs =>
        ((hcd s (by rwa [uIcc_of_le ht.1] at hs)).differentiableAt (by norm_num)).hasDerivAt) hi
    rw [hc0, sub_zero] at he
    rw [← he]
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, ‖deriv c s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, 2 * l s := by
        apply intervalIntegral.integral_mono_on ht.1 hi.norm ((hl.const_mul 2).intervalIntegrable _ _)
        intro s hs
        exact hv s (hKs (hstay s hs)) (hKbound (hstay s hs))
      _ = 2 * (∫ s in (0 : ℝ)..t, l s) := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * (∫ s in (0 : ℝ)..T, l s) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall hlpos) (hl.intervalIntegrable _ _)
  have hstay : Icc (0 : ℝ) T ⊆ γ ⁻¹' K := by
    apply ((hKclosed.preimage hγ).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    · exact ⟨0, mem_closedBall_self hR.le, hstart.symm⟩
    · intro t ht hprev
      have hb := hbound t ⟨ht.1, ht.2.le⟩ hprev
      have htK := hprev (right_mem_Icc.mpr ht.1)
      have hnorm : ‖φ.symm (γ t)‖ < R :=
        (norm_le_planeComplex _).trans hb |>.trans_lt hshort
      have htU : γ t ∈ U := ⟨φ.symm (γ t), mem_ball_zero_iff.mpr hnorm, φ.right_inv (hKs htK)⟩
      exact hγ.continuousAt.continuousWithinAt
        (mem_of_superset (hUopen.mem_nhds htU) hUK)
  intro t ht
  exact ⟨hKs (hstay ht), hbound t ht (fun s hs => hstay ⟨hs.1, hs.2.trans ht.2⟩)⟩

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
