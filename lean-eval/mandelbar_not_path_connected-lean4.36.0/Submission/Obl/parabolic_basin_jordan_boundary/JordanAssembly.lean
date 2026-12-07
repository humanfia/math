import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.BarrierTrap
import Submission.Obl.parabolic_basin_jordan_boundary.BoundaryUniqueness
import Submission.Obl.parabolic_basin_jordan_boundary.BoundaryInjective
import Submission.Obl.characteristic_basin_antiquadratic_cover.Uniformization

/-!
# Jordan boundary from a uniformly locally connected barrier

A bounded simply connected domain whose frontier lies in a compact, connected, uniformly
locally connected set `Γ` missing the domain, and which is surrounded by an unbounded connected
set `A`, is a Jordan domain: the inverse Riemann map is uniformly continuous (barrier trap),
its boundary extension is injective (winding numbers), and it covers the frontier.
-/

open Set Filter Topology Metric Function

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- A uniformly continuous map on a subset of `ℂ` has a limit at every point of the closure. -/
lemma exists_tendsto_of_uniformContinuousOn {A : Set ℂ} {f : ℂ → ℂ}
    (hf : UniformContinuousOn f A) {x : ℂ} (hx : x ∈ closure A) :
    ∃ y, Tendsto f (𝓝[A] x) (𝓝 y) := by
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
  refine ⟨f '' (A ∩ ball x (δ / 2)), ?_, ?_⟩
  · exact image_mem_map (inter_mem_nhdsWithin A (ball_mem_nhds x (by positivity)))
  · rintro _ ⟨a, ⟨haA, hax⟩, rfl⟩ _ ⟨b, ⟨hbA, hbx⟩, rfl⟩
    apply hδf a haA b hbA
    rw [mem_ball] at hax hbx
    calc dist a b ≤ dist a x + dist b x := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hax hbx
      _ = δ := by ring

/-- **Jordan recognition through a barrier.** -/
theorem jordan_frontier_of_barrier {U Γ A : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hsc : IsSimplyConnected U)
    (hΓc : IsCompact Γ) (hΓpre : IsPreconnected Γ)
    (hfr : frontier U ⊆ Γ) (hUΓ : Disjoint U Γ)
    (hulc : ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ Γ, ∃ Λ ⊆ Γ, IsCompact Λ ∧ IsPreconnected Λ ∧
      Γ ∩ closedBall g ρ ⊆ Λ ∧ Λ ⊆ closedBall g η)
    (hA : IsPreconnected A) (hAunb : ¬ Bornology.IsBounded A)
    (hAU : Disjoint A (closure U)) (hfrA : frontier U ⊆ closure A) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U := by
  obtain ⟨v, hv⟩ := hUc.nonempty
  have hne : U ≠ univ := fun h => NormedSpace.unbounded_univ ℂ ℂ (h ▸ hUb)
  obtain ⟨b, hbs, hbt, -, hbi, -⟩ :=
    Submission.Obl.characteristic_basin_antiquadratic_cover.normalized_analytic_disc_chart
      hU hsc hne hv
  set e := b.symm with he_def
  have hes : e.source = ball (0:ℂ) 1 := by rw [he_def, OpenPartialHomeomorph.symm_source, hbt]
  have het : e.target = U := by rw [he_def, OpenPartialHomeomorph.symm_target, hbs]
  have hea : AnalyticOnNhd ℂ (fun w => e w) e.source := by
    rw [he_def, OpenPartialHomeomorph.symm_source]
    exact hbi
  have hev : (fun w => e w) '' ball (0:ℂ) 1 = U := by
    rw [← hes, ← het]
    exact e.image_source_eq_target
  have huc : UniformContinuousOn (fun w => e w) (ball (0:ℂ) 1) :=
    uniformContinuousOn_disc_of_barrier hU hUc hUb hΓc hΓpre hfr hUΓ hulc e
      hes.symm.subset hea hev
  set φ : ℂ → ℂ := extendFrom (ball (0:ℂ) 1) (fun w => e w) with hφ_def
  have hcl : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hlim : ∀ x ∈ closedBall (0:ℂ) 1,
      ∃ y, Tendsto (fun w => e w) (𝓝[ball (0:ℂ) 1] x) (𝓝 y) := by
    intro x hx
    exact exists_tendsto_of_uniformContinuousOn huc (hcl ▸ hx)
  have hφc : ContinuousOn φ (closedBall (0:ℂ) 1) :=
    continuousOn_extendFrom (hcl ▸ subset_rfl) hlim
  have hφe : ∀ w ∈ ball (0:ℂ) 1, φ w = e w :=
    extendFrom_extends huc.continuousOn
  have hφd : DifferentiableOn ℂ φ (ball (0:ℂ) 1) := by
    have hd : DifferentiableOn ℂ (fun w => e w) (ball (0:ℂ) 1) := by
      rw [← hes]
      exact hea.differentiableOn
    exact hd.congr hφe
  have hφi : InjOn φ (ball (0:ℂ) 1) := by
    intro w hw w' hw' h
    rw [hφe w hw, hφe w' hw'] at h
    exact e.injOn (hes ▸ hw) (hes ▸ hw') h
  have hφU : MapsTo φ (ball (0:ℂ) 1) U := by
    intro w hw
    rw [hφe w hw, ← het]
    exact e.map_source (hes ▸ hw)
  -- the inverse chart undoes `e` on the disc
  have hbe : ∀ w ∈ ball (0:ℂ) 1, b (e w) = w := by
    intro w hw
    exact b.right_inv (hbt ▸ hw)
  have hφS : MapsTo φ (sphere (0:ℂ) 1) (frontier U) := by
    intro ξ hξ
    have hξc : ξ ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall hξ
    have hT : Tendsto (fun w => e w) (𝓝[ball (0:ℂ) 1] ξ) (𝓝 (φ ξ)) :=
      tendsto_extendFrom (hlim ξ hξc)
    have : (𝓝[ball (0:ℂ) 1] ξ).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ hξc)
    have hcl' : φ ξ ∈ closure U := by
      apply mem_closure_of_tendsto hT
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [← het]
      exact e.map_source (hes ▸ hw)
    refine ⟨hcl', ?_⟩
    rw [hU.interior_eq]
    intro hφU'
    have hbc : ContinuousAt b (φ ξ) := b.continuousAt (hbs ▸ hφU')
    have h1 : Tendsto (fun w => b (e w)) (𝓝[ball (0:ℂ) 1] ξ) (𝓝 (b (φ ξ))) :=
      hbc.tendsto.comp hT
    have h2 : Tendsto (fun w => b (e w)) (𝓝[ball (0:ℂ) 1] ξ) (𝓝 ξ) := by
      apply (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hbe w hw).symm
    have heq : b (φ ξ) = ξ := tendsto_nhds_unique h1 h2
    have hmem : b (φ ξ) ∈ ball (0:ℂ) 1 := hbt ▸ b.map_source (hbs ▸ hφU')
    rw [heq, mem_ball, dist_zero_right] at hmem
    rw [mem_sphere, dist_zero_right] at hξ
    linarith
  have hsurj : frontier U ⊆ φ '' sphere (0:ℂ) 1 := by
    intro x hx
    obtain ⟨u, huU, hux⟩ := mem_closure_iff_seq_limit.mp hx.1
    have hbu : ∀ n, b (u n) ∈ closedBall (0:ℂ) 1 := fun n =>
      ball_subset_closedBall (hbt ▸ b.map_source (hbs ▸ huU n))
    obtain ⟨ζ, hζ, ψ, hψ, hlimψ⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq hbu
    have hxU : x ∉ U := by
      have := hx.2
      rwa [hU.interior_eq] at this
    have heu : ∀ n, e (b (u n)) = u n := fun n => b.left_inv (hbs ▸ huU n)
    have hux' : Tendsto (fun n => u (ψ n)) atTop (𝓝 x) := hux.comp hψ.tendsto_atTop
    by_cases hζb : ζ ∈ ball (0:ℂ) 1
    · exfalso
      have hec : ContinuousAt e ζ := e.continuousAt (hes ▸ hζb)
      have h1 : Tendsto (fun n => e (b (u (ψ n)))) atTop (𝓝 (e ζ)) :=
        hec.tendsto.comp hlimψ
      simp only [heu] at h1
      have : x = e ζ := tendsto_nhds_unique hux' h1
      apply hxU
      rw [this, ← het]
      exact e.map_source (hes ▸ hζb)
    · have hζs : ζ ∈ sphere (0:ℂ) 1 := by
        rw [mem_sphere, dist_zero_right]
        rw [mem_closedBall, dist_zero_right] at hζ
        rw [mem_ball, dist_zero_right] at hζb
        linarith
      refine ⟨ζ, hζs, ?_⟩
      have hcw : Tendsto φ (𝓝[closedBall (0:ℂ) 1] ζ) (𝓝 (φ ζ)) := hφc ζ hζ
      have h1 : Tendsto (fun n => φ (b (u (ψ n)))) atTop (𝓝 (φ ζ)) :=
        hcw.comp (tendsto_nhdsWithin_iff.mpr ⟨hlimψ, Eventually.of_forall fun n => hbu _⟩)
      have h2 : ∀ n, φ (b (u (ψ n))) = u (ψ n) := by
        intro n
        rw [hφe _ (hbt ▸ b.map_source (hbs ▸ huU _)), heu]
      simp only [h2] at h1
      exact tendsto_nhds_unique h1 hux'
  have hsphere : φ '' sphere (0:ℂ) 1 = frontier U :=
    subset_antisymm (image_subset_iff.mpr hφS) hsurj
  have hnc : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ ε > (0:ℝ), ∀ x : ℂ,
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ dist ζ ξ < ε ∧ φ ζ ≠ x :=
    fun ξ hξ ε hε x => exists_ne_on_sphere_arc hφc hφd hφi hξ hε x
  have hinj : InjOn φ (sphere (0:ℂ) 1) :=
    injOn_sphere_of_unbounded_complement hU hUc.isPreconnected hφc hφd hφi hφU hφS hnc
      hA hAunb hAU hfrA
  have hcirc : ∀ t : Circle, (t : ℂ) ∈ sphere (0:ℂ) 1 := fun t => by
    simp
  refine ⟨fun t : Circle => φ t, ?_, ?_, ?_⟩
  · exact hφc.comp_continuous continuous_subtype_val
      (fun t => sphere_subset_closedBall (hcirc t))
  · intro s t h
    exact Subtype.ext (hinj (hcirc s) (hcirc t) h)
  · rw [← hsphere]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, hcirc t, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩
      have hξ' : ‖ξ‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hξ
      exact ⟨⟨ξ, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hξ'⟩, rfl⟩

end Submission.Obl.parabolic_basin_jordan_boundary
