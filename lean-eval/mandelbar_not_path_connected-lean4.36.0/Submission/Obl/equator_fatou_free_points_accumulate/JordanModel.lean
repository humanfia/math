import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.JordanComp
import Submission.Obl.equator_fatou_free_points_accumulate.ClassifyPetal

/-!
# Carathéodory models of the Fatou components

Every component of `interior K` is the image of the open unit disc under a map that is
holomorphic and injective on the disc and extends to a homeomorphism of the closed disc onto
the closure of the component (the inverse Riemann map is uniformly continuous by the barrier
theorem of o039 and injective on the circle by its boundary-injectivity theorem).
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- A Carathéodory model of a bounded domain `V`: a map of the closed unit disc, continuous and
injective on it, holomorphic on the open disc, sending the open disc onto `V` and the circle
onto `frontier V`. -/
structure JordanModel (V : Set ℂ) where
  φ : ℂ → ℂ
  cont : ContinuousOn φ (closedBall (0:ℂ) 1)
  inj : InjOn φ (closedBall (0:ℂ) 1)
  diff : DifferentiableOn ℂ φ (ball (0:ℂ) 1)
  ball_eq : φ '' ball (0:ℂ) 1 = V
  sphere_eq : φ '' sphere (0:ℂ) 1 = frontier V

/-- **Carathéodory model through a barrier.** Under the hypotheses of the barrier theorem
`parabolic_basin_jordan_boundary.jordan_frontier_of_barrier`, the boundary extension of the
inverse of a Riemann chart of `U` is a Carathéodory model of `U`: it is uniformly continuous on
the disc (barrier trap), injective on the circle (boundary injectivity), and a point of the
circle never meets a point of the disc, the circle going to `frontier U` and the disc onto the
open set `U`. -/
theorem jm_model_of_barrier {U Γ A : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hsc : IsSimplyConnected U)
    (hΓc : IsCompact Γ) (hΓpre : IsPreconnected Γ)
    (hfr : frontier U ⊆ Γ) (hUΓ : Disjoint U Γ)
    (hulc : ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ Γ, ∃ Λ ⊆ Γ, IsCompact Λ ∧ IsPreconnected Λ ∧
      Γ ∩ closedBall g ρ ⊆ Λ ∧ Λ ⊆ closedBall g η)
    (hA : IsPreconnected A) (hAunb : ¬ Bornology.IsBounded A)
    (hAU : Disjoint A (closure U)) (hfrA : frontier U ⊆ closure A) :
    Nonempty (JordanModel U) := by
  obtain ⟨v, hv⟩ := hUc.nonempty
  have hne : U ≠ univ := fun h => NormedSpace.unbounded_univ ℂ ℂ (h ▸ hUb)
  -- the Riemann chart `b : U ≃ 𝔻` and its inverse `e`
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
    Submission.Obl.parabolic_basin_jordan_boundary.uniformContinuousOn_disc_of_barrier
      hU hUc hUb hΓc hΓpre hfr hUΓ hulc e hes.symm.subset hea hev
  -- its extension to the closed disc
  have hcl : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  set φ : ℂ → ℂ := extendFrom (ball (0:ℂ) 1) (fun w => e w) with hφ_def
  have hφc : ContinuousOn φ (closedBall (0:ℂ) 1) := by
    refine continuousOn_extendFrom hcl.symm.subset fun x hx => ?_
    rw [← hcl] at hx
    exact Submission.Obl.parabolic_basin_jordan_boundary.exists_tendsto_of_uniformContinuousOn
      huc hx
  have hφe : EqOn φ (fun w => e w) (ball (0:ℂ) 1) := fun w hw =>
    extendFrom_extends huc.continuousOn w hw
  have hφd : DifferentiableOn ℂ φ (ball (0:ℂ) 1) := by
    have hd : DifferentiableOn ℂ (fun w => e w) (ball (0:ℂ) 1) := by
      rw [← hes]
      exact hea.differentiableOn
    exact hd.congr hφe
  have hφi : InjOn φ (ball (0:ℂ) 1) := by
    intro w hw w' hw' h
    rw [hφe hw, hφe hw'] at h
    exact e.injOn (hes ▸ hw) (hes ▸ hw') h
  have hball : φ '' ball (0:ℂ) 1 = U := by
    rw [hφe.image_eq, hev]
  have hφU : MapsTo φ (ball (0:ℂ) 1) U := by
    rw [← hball]
    exact mapsTo_image φ _
  -- the closed disc goes onto `closure U`
  have hclosed : φ '' closedBall (0:ℂ) 1 = closure U := by
    apply subset_antisymm
    · have h : φ '' closure (ball (0:ℂ) 1) ⊆ closure (φ '' ball (0:ℂ) 1) :=
        ContinuousOn.image_closure (by rw [hcl]; exact hφc)
      rwa [hcl, hball] at h
    · apply closure_minimal
      · rw [← hball]
        exact image_mono ball_subset_closedBall
      · exact ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn hφc).isClosed
  -- the circle goes into `frontier U`: a circle point with image in `U` would be pulled back
  -- by the chart `b` to a point of the open disc
  have hφS : MapsTo φ (sphere (0:ℂ) 1) (frontier U) := by
    intro ξ hξ
    have hξc : ξ ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall hξ
    rw [hU.frontier_eq]
    refine ⟨hclosed ▸ mem_image_of_mem φ hξc, fun hφξ => ?_⟩
    have : (𝓝[ball (0:ℂ) 1] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ hξc)
    have hT : Tendsto φ (𝓝[ball (0:ℂ) 1] ξ) (𝓝 (φ ξ)) :=
      (hφc ξ hξc).mono_left (nhdsWithin_mono _ ball_subset_closedBall)
    have h1 : Tendsto (fun w => b (φ w)) (𝓝[ball (0:ℂ) 1] ξ) (𝓝 (b (φ ξ))) :=
      (b.continuousAt (hbs ▸ hφξ)).tendsto.comp hT
    have h2 : Tendsto (fun w => b (φ w)) (𝓝[ball (0:ℂ) 1] ξ) (𝓝 ξ) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hφe hw]
      exact (b.right_inv (hbt ▸ hw)).symm
    have hmem : b (φ ξ) ∈ ball (0:ℂ) 1 := hbt ▸ b.map_source (hbs ▸ hφξ)
    rw [tendsto_nhds_unique h1 h2, mem_ball] at hmem
    rw [mem_sphere] at hξ
    linarith
  -- and onto it, since the disc goes onto `U`, which misses `frontier U`
  have hsphere : φ '' sphere (0:ℂ) 1 = frontier U := by
    refine subset_antisymm (image_subset_iff.mpr hφS) fun x hx => ?_
    have hxcl : x ∈ φ '' closedBall (0:ℂ) 1 := hclosed ▸ frontier_subset_closure hx
    rw [← ball_union_sphere, image_union, hball] at hxcl
    rcases hxcl with hxU | hxS
    · exact absurd (hU.interior_eq.symm ▸ hxU) hx.2
    · exact hxS
  -- injectivity on the circle (o039's boundary injectivity theorem)
  have hinjS : InjOn φ (sphere (0:ℂ) 1) :=
    Submission.Obl.parabolic_basin_jordan_boundary.injOn_sphere_of_unbounded_complement
      hU hUc.isPreconnected hφc hφd hφi hφU hφS
      (fun ξ hξ ε hε x =>
        Submission.Obl.parabolic_basin_jordan_boundary.exists_ne_on_sphere_arc
          hφc hφd hφi hξ hε x)
      hA hAunb hAU hfrA
  -- injectivity on the closed disc
  have hsep : ∀ w ∈ ball (0:ℂ) 1, ∀ ξ ∈ sphere (0:ℂ) 1, φ w ≠ φ ξ := by
    intro w hw ξ hξ h
    have h1 : φ ξ ∈ frontier U := hφS hξ
    rw [← h, hU.frontier_eq] at h1
    exact h1.2 (hφU hw)
  have hinj : InjOn φ (closedBall (0:ℂ) 1) := by
    intro x hx y hy hxy
    rw [← ball_union_sphere] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hφi hx hy hxy
    · exact absurd hxy (hsep x hx y hy)
    · exact absurd hxy.symm (hsep y hy x hx)
    · exact hinjS hx hy hxy
  exact ⟨⟨φ, hφc, hinj, hφd, hball, hsphere⟩⟩

/-- Every Fatou component has a Carathéodory model. -/
theorem fcomp_jordanModel {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {v : ℂ} (hv : v ∈ interior (filledJulia c)) :
    Nonempty (JordanModel (fcomp c v)) := by
  -- `fcomp c v` is simply connected: it is a component of an iterated preimage of the
  -- (simply connected) characteristic component
  obtain ⟨m, hm⟩ := interior_eventually_mem_char hinj hfix hper hd hd2 ht hv
  obtain ⟨hsc1, hne1⟩ := jc_char_simplyConnected hinj hfix hper hd hd2 ht
  have hVsc : IsSimplyConnected (fcomp c v) := by
    rw [jc_fcomp_eq_preimage_component hv hm]
    exact Submission.Obl.characteristic_basin_antiquadratic_cover.simplyConnected_iterated_preimage_component
      (isOpen_fcomp c c) hsc1 hne1 m v hm
  -- the barrier is the Julia set, surrounded by the basin of infinity
  obtain ⟨hJpre, hJulc⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.julia_frontier_ulc hinj hfix hper hd hd2 ht
  have hKcpt : IsCompact (filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c
  have hfr : frontier (fcomp c v) ⊆ frontier (filledJulia c) :=
    (Submission.Obl.parabolic_basin_jordan_boundary.frontier_connectedComponentIn_subset_frontier
      isOpen_interior v).trans frontier_interior_subset
  have hVJ : Disjoint (fcomp c v) (frontier (filledJulia c)) :=
    Set.disjoint_left.mpr fun w hwV hwJ => hwJ.2 (fcomp_subset_interior c v hwV)
  have hAunb : ¬ Bornology.IsBounded (filledJulia c)ᶜ := by
    intro hb
    apply NormedSpace.unbounded_univ ℂ ℂ
    rw [← Set.union_compl_self (filledJulia c)]
    exact hKcpt.isBounded.union hb
  have hAV : Disjoint (filledJulia c)ᶜ (closure (fcomp c v)) :=
    Set.disjoint_left.mpr fun w hw hwV => hw (closure_fcomp_subset c v hwV)
  have hfrA : frontier (fcomp c v) ⊆ closure (filledJulia c)ᶜ := fun w hw => by
    have h1 := hfr hw
    rw [frontier_eq_closure_inter_closure] at h1
    exact h1.2
  exact jm_model_of_barrier (isOpen_fcomp c v) ⟨⟨v, mem_fcomp hv⟩, isPreconnected_fcomp c v⟩
    (hKcpt.isBounded.subset (fcomp_subset c v)) hVsc
    (hKcpt.of_isClosed_subset isClosed_frontier hKcpt.isClosed.frontier_subset) hJpre hfr hVJ
    hJulc
    (Submission.Obl.parabolic_basin_jordan_boundary.isConnected_compl_filledJulia c).isPreconnected
    hAunb hAV hfrA

end Submission.Obl.equator_fatou_free_points_accumulate
