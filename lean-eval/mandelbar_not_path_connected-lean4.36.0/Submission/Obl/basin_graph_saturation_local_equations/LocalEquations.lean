import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Saturation

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Metric

/-- A closed plane set given locally by holomorphic equations has closed interior. -/
theorem isClosed_interior_of_local_equations {K : Set ℂ} (hK : IsClosed K)
    (hlocal : ∀ y ∈ K, ∃ g : ℂ → ℂ, AnalyticAt ℂ g y ∧
      ∀ᶠ t in 𝓝 y, t ∈ K ↔ g t = 0) :
    IsClosed (interior K) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hyK : y ∈ K := (closure_minimal interior_subset hK) hy
  obtain ⟨g, hga, hge⟩ := hlocal y hyK
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hga.eventually_analyticAt.and hge)
  have hga' : AnalyticOnNhd ℂ g (ball y r) := fun t ht => (hball ht).1
  obtain ⟨v, hvball, hvint⟩ := mem_closure_iff_nhds.mp hy (ball y r)
    (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hzero : g =ᶠ[𝓝 v] 0 := by
    filter_upwards [isOpen_interior.mem_nhds hvint, isOpen_ball.mem_nhds hvball] with t ht htball
    exact (hball htball).2.mp (interior_subset ht)
  have heq : EqOn g 0 (ball y r) :=
    hga'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball y r).isPreconnected hvball hzero
  exact mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) fun t ht =>
      (hball ht).2.mpr (heq ht)

/-- A bounded closed plane set with local holomorphic equations has empty interior. -/
theorem interior_eq_empty_of_bounded_local_equations {K : Set ℂ}
    (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (hlocal : ∀ y ∈ K, ∃ g : ℂ → ℂ, AnalyticAt ℂ g y ∧
      ∀ᶠ t in 𝓝 y, t ∈ K ↔ g t = 0) :
    interior K = ∅ := by
  have hclopen : IsClopen (interior K) :=
    ⟨isClosed_interior_of_local_equations hK hlocal, isOpen_interior⟩
  rcases isClopen_iff.mp hclopen with hempty | hall
  · exact hempty
  · have hKuniv : K = univ := by
      apply eq_univ_of_univ_subset
      simpa only [hall] using (interior_subset (s := K))
    have hbound := hKb
    rw [hKuniv] at hbound
    obtain ⟨M, hM⟩ := hbound.exists_norm_le
    have hb := hM ((M + 1 : ℝ) : ℂ) (mem_univ _)
    rw [Complex.norm_real, Real.norm_eq_abs] at hb
    have hMlt := le_abs_self (M + 1)
    linarith

/-- Local equations on a closed set with bounded vertical fibres cannot vanish on a vertical
neighbourhood. No dynamical assumptions are needed for this implication. -/
theorem nonvertical_of_local_equations {C : Set (ℂ × ℂ)} (hC : IsClosed C)
    (hbounded : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s)
    (hlocal : ∀ p ∈ C, ∃ h : (ℂ × ℂ) → ℂ, AnalyticAt ℂ h p ∧
      ∀ᶠ q in 𝓝 p, q ∈ C ↔ h q = 0)
    {p : ℂ × ℂ} (_hp : p ∈ C) {h : (ℂ × ℂ) → ℂ}
    (heq : ∀ᶠ q in 𝓝 p, q ∈ C ↔ h q = 0) :
    ¬ ∀ᶠ y in 𝓝 p.2, h (p.1, y) = 0 := by
  let K : Set ℂ := {y | (p.1, y) ∈ C}
  have hK : IsClosed K := hC.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨s, hs⟩ := hbounded ‖p.1‖
  have hKb : Bornology.IsBounded K := by
    apply (isBounded_closedBall (x := (0 : ℂ)) (r := s)).subset
    intro y hy
    exact mem_closedBall_zero_iff.mpr (hs p.1 y hy le_rfl)
  have hlocalK : ∀ y ∈ K, ∃ g : ℂ → ℂ, AnalyticAt ℂ g y ∧
      ∀ᶠ t in 𝓝 y, t ∈ K ↔ g t = 0 := by
    intro y hy
    obtain ⟨g, hga, hge⟩ := hlocal (p.1, y) hy
    refine ⟨fun t => g (p.1, t), hga.comp (analyticAt_const.prod analyticAt_id), ?_⟩
    exact (continuousAt_const.prodMk continuousAt_id).eventually hge
  have hempty := interior_eq_empty_of_bounded_local_equations hK hKb hlocalK
  intro hv
  have heq' : ∀ᶠ y in 𝓝 p.2, y ∈ K ↔ h (p.1, y) = 0 :=
    (continuousAt_const.prodMk continuousAt_id).eventually heq
  have hmem : K ∈ 𝓝 p.2 := by
    filter_upwards [heq', hv] with y hy hyzero using hy.mpr hyzero
  have : p.2 ∈ interior K := mem_interior_iff_mem_nhds.mpr hmem
  simp only [hempty, mem_empty_iff_false] at this

/-- For a closed set with the uniform fibre bound, the local equation conclusion automatically
has the nonvertical qualification used in the frozen obligation. -/
theorem local_equations_with_nonvertical {C : Set (ℂ × ℂ)} (hC : IsClosed C)
    (hbounded : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s)
    (hlocal : ∀ p ∈ C, ∃ h : (ℂ × ℂ) → ℂ, AnalyticAt ℂ h p ∧
      ∀ᶠ q in 𝓝 p, q ∈ C ↔ h q = 0) :
    ∀ p ∈ C, ∃ h : (ℂ × ℂ) → ℂ, AnalyticAt ℂ h p ∧
      (∀ᶠ q in 𝓝 p, q ∈ C ↔ h q = 0) ∧
      ¬ ∀ᶠ y in 𝓝 p.2, h (p.1, y) = 0 := by
  intro p hp
  obtain ⟨h, ha, he⟩ := hlocal p hp
  exact ⟨h, ha, he, nonvertical_of_local_equations hC hbounded hlocal hp he⟩

/-- Compactness and isolated zeros give finite fibres once local equations have been supplied. -/
theorem finite_fiber_of_local_equations {C : Set (ℂ × ℂ)} (hC : IsClosed C)
    (hbounded : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s)
    (hlocal : ∀ p ∈ C, ∃ h : (ℂ × ℂ) → ℂ, AnalyticAt ℂ h p ∧
      ∀ᶠ q in 𝓝 p, q ∈ C ↔ h q = 0) (x : ℂ) :
    Set.Finite {y : ℂ | (x, y) ∈ C} := by
  apply (isCompact_fiber hC hbounded x).finite
  rw [isDiscrete_iff_nhdsNE]
  intro y hy
  obtain ⟨h, ha, he⟩ := hlocal (x, y) hy
  have hv : AnalyticAt ℂ (fun t => h (x, t)) y :=
    ha.comp (analyticAt_const.prod analyticAt_id)
  have hn : ∀ᶠ t in 𝓝[≠] y, h (x, t) ≠ 0 :=
    hv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (nonvertical_of_local_equations hC hbounded hlocal hy he)
  have he' : ∀ᶠ t in 𝓝 y, (x, t) ∈ C ↔ h (x, t) = 0 :=
    (continuousAt_const.prodMk continuousAt_id).eventually he
  rw [inf_principal_eq_bot]
  filter_upwards [hn, he'.filter_mono nhdsWithin_le_nhds] with t ht hte
  exact fun hc => ht (hte.mp hc)

end Submission.Obl.basin_graph_saturation_local_equations
