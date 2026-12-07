import Submission.P2M.Context_d594aad0a368407dbd0838dcc0776f20
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_stage_regular_loci
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_ordinary_frontier_discrete
                                                                                 
                                                                                           

open Geometry.Equichordal Set Metric Topology

theorem _root_.P2M_Sol_ade89282f2bb4a6fbfde412578e2b842.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    IsDiscrete (frontier T.regularAffineLocus) ∧
      (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition),
        IsCompact K → (K ∩ frontier T.regularAffineLocus).Finite) ∧
      (∀ n : ℕ, (frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary}).Finite) ∧
      ∀ x ∈ frontier T.regularAffineLocus, T.parameter x ≠ 0 := by
  let R := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let : T2Space R := T.hausdorff
  have hdis : IsDiscrete (frontier T.regularAffineLocus) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    obtain ⟨n, H, rfl⟩ := DirectLimit.exists_eq_mk T.transition x
    let j : BoundaryAnchoredHistory D n → R := fun H => ⟦⟨n, H⟩⟧
    have he : j ⁻¹' frontier T.regularAffineLocus =
        frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary} :=
      (rawBoundaryTrajectory_stage_regular_loci cfg D T n).2.2
    have hH : H ∈ frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
      rw [← he]
      exact hx
    obtain ⟨U, hU, hUF⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      (boundaryAnchoredHistory_ordinary_frontier_discrete cfg D n).1 H hH
    have hHU : H ∈ U := by
      have hh : H ∈ U ∩ frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary} :=
        hUF.symm ▸ mem_singleton H
      exact hh.1
    refine ⟨j '' U, (T.stage_open n).isOpenMap U hU, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨V, hV, rfl⟩, hy⟩
      have hVF : V ∈ frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
        rw [← he]
        exact hy
      have hVH : V = H := mem_singleton_iff.mp (hUF ▸ ⟨hV, hVF⟩)
      simpa only [hVH] using (mem_singleton (j H))
    · intro hy
      have hyH : y = j H := mem_singleton_iff.mp hy
      subst y
      exact ⟨⟨H, hHU, rfl⟩, hx⟩
  have hfin (K : Set R) (hK : IsCompact K) :
      (K ∩ frontier T.regularAffineLocus).Finite :=
    (hK.inter_right isClosed_frontier).finite (hdis.mono inter_subset_right)
  refine ⟨hdis, hfin, fun n => ?_, ?_⟩
  · let j : BoundaryAnchoredHistory D n → R := fun H => ⟦⟨n, H⟩⟧
    have he := (rawBoundaryTrajectory_stage_regular_loci cfg D T n).2.2
    apply Set.Finite.of_finite_image (f := j) (hi := (T.stage_open n).injective.injOn)
    apply (hfin (closure (range j)) (T.stage_precompact n)).subset
    rintro _ ⟨H, hH, rfl⟩
    refine ⟨subset_closure (mem_range_self H), ?_⟩
    have hp : H ∈ j ⁻¹' frontier T.regularAffineLocus := he.symm ▸ hH
    exact hp
  · intro x hx hzero
    obtain ⟨n, H, rfl⟩ := DirectLimit.exists_eq_mk T.transition x
    have hH : H ∈ frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
      rw [← (rawBoundaryTrajectory_stage_regular_loci cfg D T n).2.2]
      exact hx
    obtain ⟨ε, hε, _, hbound⟩ :=
      (boundaryAnchoredHistory_ordinary_frontier_discrete cfg D n).2.2.2.2
    have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt D.B.μ_mem.1)
    have hprod : ((D.B.μ : ℂ) ^ n)⁻¹ * (anchoredHistoryParameter H).val = 0 :=
      (T.parameter_formula n H).symm.trans hzero
    have hq : (anchoredHistoryParameter H).val = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (inv_ne_zero (pow_ne_zero _ hμ))
    have hb := hbound H hH
    rw [hq, norm_zero] at hb
    exact (not_le_of_gt hε) hb

