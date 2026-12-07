import Submission.P2M.Context_a0f92e0ffb7d4a74953a346eeb90491e
import Submission.Theorems.Thm_Geometry_Equichordal_convex_frontier_arc_charts
import Submission.Theorems.Thm_Geometry_Equichordal_circle_two_fixed_dynamics_of_attracting_orbits
import Submission.Theorems.Thm_Geometry_Equichordal_strong_boundary_germ_local_attraction
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_dynamics
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_tdyn_vertical_sign
import Mathlib.Tactic
                                                                   
                                                                                       
                                                                              
                                                                     
                                                              
                                                           
                     

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_e3e61ed9da8b44b3ae8cce46d6257460.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg)
    (D : FixedLineHornData) (R : HornRetraction D) (x : ℂ)
    (hgerm : StrongBoundaryGermAt D R (frontier cfg.K) E.left x)
    (hagrees : ∀ z ∈ frontier cfg.K, complexifyPoint z ∈ R.horn →
      D.T (complexifyPoint z) = complexifyPoint (tdynFormula cfg.b z)) :
    ∃ T : frontier cfg.K ≃ₜ frontier cfg.K,
      (∀ z, (T z).1 = tdynFormula cfg.b z.1) ∧
      (∀ z, T z = z ↔ z.1 = E.left ∨ z.1 = E.right) ∧
      (∀ z, z.1 ≠ E.right →
        Tendsto (fun n : ℕ ↦ ((T^[n]) z).1) atTop (𝓝 E.left)) ∧
      (∀ z, z.1 ≠ E.left →
        Tendsto (fun n : ℕ ↦ ((T.symm^[n]) z).1) atTop (𝓝 E.right)) := by
  have hleft : E.left ∈ frontier cfg.K := by
    have h : E.left ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hright : E.right ∈ frontier cfg.K := by
    have h : E.right ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  let p : frontier cfg.K := ⟨E.left, hleft⟩
  let q : frontier cfg.K := ⟨E.right, hright⟩
  have hp : p.1 0 < -cfg.b := by
    change E.left 0 < -cfg.b
    rw [E.left_eq]
    change E.center - 1 / 2 < -cfg.b
    have hc := (abs_lt.mp E.center_bound).2
    linarith
  have hq : -cfg.b < q.1 0 := by
    change -cfg.b < E.right 0
    rw [E.right_eq]
    change -cfg.b < E.center + 1 / 2
    have hc := (abs_lt.mp E.center_bound).1
    linarith [cfg.b_pos]
  have haxis : ∀ z : frontier cfg.K, z.1 1 = 0 ↔ z = p ∨ z = q := by
    intro z
    constructor
    · intro hz
      have h : z.1 ∈ ({E.left, E.right} : Set Plane) := by
        rw [← E.frontier_axis]
        exact ⟨z.2, hz⟩
      rcases h with hl | hr
      · exact Or.inl (Subtype.ext hl)
      · exact Or.inr (Subtype.ext hr)
    · rintro (rfl | rfl)
      · change E.left 1 = 0
        rw [E.left_eq]
        simp [axisPoint]
      · change E.right 1 = 0
        rw [E.right_eq]
        simp [axisPoint]
  obtain ⟨A, hA⟩ := convex_frontier_arc_charts cfg.K cfg.compact_K cfg.convex_K
    (-cfg.b) cfg.chord_left.1 p q hp hq haxis
  obtain ⟨T, hT, hfixed⟩ := normalized_boundary_dynamics cfg E
  have hfix : ∀ z, T z = z ↔ z = p ∨ z = q := by
    intro z
    rw [hfixed]
    change (z.1 = p.1 ∨ z.1 = q.1) ↔ (z = p ∨ z = q)
    simp only [Subtype.ext_iff]
  have hinv : ∀ ε, MapsTo T (A.arc ε) (A.arc ε) := by
    intro ε z hz
    have hmid := endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right z.2
    have hsecond := endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_left hmid.2
    have hdomain : z.1 ∈ dynDomain cfg.b := ⟨hmid.1, hsecond.1⟩
    have hsign := tdyn_vertical_sign hdomain
    rw [hA] at hz ⊢
    rw [hT]
    cases ε with
    | false => exact hsign.1.mpr hz
    | true => exact hsign.2.mpr hz
  have hlocal : ∀ᶠ z : frontier cfg.K in 𝓝 p,
      Tendsto (fun n : ℕ ↦ (T^[n]) z) atTop (𝓝 p) := by
    apply strong_boundary_germ_local_attraction D R (frontier cfg.K) p x T hgerm
    intro z hz
    rw [hT]
    exact hagrees z.1 z.2 hz
  have horbits : ∀ ε, ∃ z ∈ A.arc ε,
      Tendsto (fun n : ℕ ↦ (T^[n]) z) atTop (𝓝 p) := by
    intro ε
    have hparam : Tendsto (A.param ε) (𝓝[Ioi 0] 0) (𝓝 p) := by
      have h := (A.continuous_param ε).tendsto 0
      rw [A.param_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, t < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) ∈ Iio 1))
    obtain ⟨t, ht, htpos, htlt⟩ := ((hparam.eventually hlocal).and (hpos.and hlt)).exists
    refine ⟨A.param ε t, ?_, ht⟩
    rw [A.param_eq ε ⟨t, htpos, htlt⟩]
    exact (A.arcEquiv ε ⟨t, htpos, htlt⟩).2
  obtain ⟨hforward, hbackward⟩ := circle_two_fixed_dynamics_of_attracting_orbits A T hfix hinv horbits
  refine ⟨T, hT, hfixed, ?_, ?_⟩
  · intro z hz
    exact continuous_subtype_val.continuousAt.tendsto.comp
      (hforward z (fun h ↦ hz (congrArg Subtype.val h)))
  · intro z hz
    exact continuous_subtype_val.continuousAt.tendsto.comp
      (hbackward z (fun h ↦ hz (congrArg Subtype.val h)))

