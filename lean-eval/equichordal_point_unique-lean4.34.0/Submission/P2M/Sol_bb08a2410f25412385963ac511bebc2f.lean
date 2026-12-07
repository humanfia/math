import Submission.P2M.Context_d24d033a31c74bc3ae461f4a5a086eb1
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regular_frontier_locally_finite
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_open
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_punctured_neighborhoods
                                                                                              
                                                                                      
                                                                              

open Geometry.Equichordal Set Filter Topology Function

theorem _root_.P2M_Sol_bb08a2410f25412385963ac511bebc2f.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M X : Type*} [TopologicalSpace M] [T1Space M]
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : Continuous P) (hPf : ∀ y, (P ⁻¹' {y}).Finite)
    (hrange : range P ⊆ closure T.regularAffineLocus)
    (π : X → M × M) (hπ : Continuous π)
    (hfst : ∀ y, IsDiscrete ((fun x => (π x).1) ⁻¹' {y}))
    (hsnd : ∀ y, IsDiscrete ((fun x => (π x).2) ⁻¹' {y}))
    (hR : IsProperMap (fun x => (P (π x).1, P (π x).2))) :
    let G : Set X := {x | P (π x).1 ∈ T.regularAffineLocus ∧
      P (π x).2 ∈ T.regularAffineLocus}
    IsOpen G ∧ Dense G ∧ IsDiscrete Gᶜ ∧
      (∀ K : Set X, IsCompact K → (K \ G).Finite) ∧
      range (fun x => (P (π x).1, P (π x).2)) =
        closure ((fun x => (P (π x).1, P (π x).2)) '' G) := by
  let U := T.regularAffineLocus
  let G : Set X := {x | P (π x).1 ∈ U ∧ P (π x).2 ∈ U}
  have hU : IsOpen U := (rawBoundaryTrajectory_regularAffineLocus_open cfg D T).1
  have hG : IsOpen G := (hU.preimage (hP.comp hπ.fst)).inter
    (hU.preimage (hP.comp hπ.snd))
  have hfront : IsDiscrete (frontier U) :=
    (rawBoundaryTrajectory_regular_frontier_locally_finite cfg D T).1
  have hPD : IsDiscrete (P ⁻¹' frontier U) :=
    hfront.preimage' hP.continuousOn (fun y => (hPf y).isDiscrete)
  have h1D : IsDiscrete ((fun x => (π x).1) ⁻¹' (P ⁻¹' frontier U)) :=
    hPD.preimage' hπ.fst.continuousOn hfst
  have h2D : IsDiscrete ((fun x => (π x).2) ⁻¹' (P ⁻¹' frontier U)) :=
    hPD.preimage' hπ.snd.continuousOn hsnd
  have h1C : IsClosed ((fun x => (π x).1) ⁻¹' (P ⁻¹' frontier U)) :=
    isClosed_frontier.preimage (hP.comp hπ.fst)
  have h2C : IsClosed ((fun x => (π x).2) ⁻¹' (P ⁻¹' frontier U)) :=
    isClosed_frontier.preimage (hP.comp hπ.snd)
  have hcompl : Gᶜ = ((fun x => (π x).1) ⁻¹' (P ⁻¹' frontier U)) ∪
      ((fun x => (π x).2) ⁻¹' (P ⁻¹' frontier U)) := by
    ext x
    have h1 : P (π x).1 ∈ closure U := hrange (mem_range_self _)
    have h2 : P (π x).2 ∈ closure U := hrange (mem_range_self _)
    simp only [G, mem_compl_iff, mem_setOf_eq, mem_union, mem_preimage,
      frontier, mem_diff, hU.interior_eq, h1, h2, true_and, not_and_or]
  have hdisc : IsDiscrete Gᶜ := by
    rw [hcompl]
    exact h1D.union h2D h1C h2C
  have hdense : Dense G := by
    intro x
    letI := (complex_curve_punctured_neighborhoods x).1
    have hav : G ∈ 𝓝[≠] x := by
      have hh := (isClosed_and_discrete_iff.mp ⟨hG.isClosed_compl, hdisc⟩) x
      simpa only [disjoint_principal_right, compl_compl] using hh
    have hav' : ∀ᶠ y in 𝓝[≠] x, y ∈ G := hav
    exact mem_closure_iff_frequently.mpr
      (hav'.frequently.filter_mono nhdsWithin_le_nhds)
  refine ⟨hG, hdense, hdisc, ?_, ?_⟩
  · intro K hK
    have hc : IsCompact (K \ G) := hK.diff hG
    exact hc.finite (hdisc.mono (sdiff_subset_compl K G))
  · apply subset_antisymm
    · rintro y ⟨x, rfl⟩
      exact mem_closure_image hR.continuous.continuousAt (hdense x)
    · apply closure_minimal (image_subset_range _ _)
      simpa only [image_univ] using hR.isClosedMap univ isClosed_univ

