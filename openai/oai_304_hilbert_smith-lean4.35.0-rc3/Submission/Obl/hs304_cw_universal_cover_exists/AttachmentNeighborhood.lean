import Submission.Obl.hs304_finite_cw_no_edges_loops.AnnulusDeformation
import Submission.Obl.hs304_cw_universal_cover_exists.LocalContractibilityTools
import Submission.Obl.hs304_finite_cw_no_edges_loops.AttachmentCover

/-! # An open neighborhood retraction for a single disk attachment -/

open Set Topology Metric unitInterval

namespace Submission.Obl.hs304_cw_universal_cover_exists

open Submission.Obl.hs304_finite_cw_no_edges_loops

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

/-- The open outer collar of an attached disk has an ambient deformation onto
its attaching base, fixing that base. No dimension assumption is needed. -/
theorem attachment_neighborhood_retraction (Φ : E → X) (A : Set X)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hA : IsClosed A)
    (hinj : InjOn Φ (ball 0 1)) (hboundary : Φ '' sphere 0 1 ⊆ A)
    (hdisj : Disjoint (Φ '' ball 0 1) A)
    (hcover : A ∪ Φ '' closedBall 0 1 = univ) :
    ∃ (N : Set X) (hAN : A ⊆ N), IsOpen N ∧
      ∃ r : ContinuousMap N A,
        r.comp (ContinuousMap.inclusion hAN) = ContinuousMap.id A ∧
        ∃ H : (ContinuousMap.subtypeVal N).Homotopy ((ContinuousMap.subtypeVal A).comp r),
          ∀ (t : I) (a : A), H (t, ContinuousMap.inclusion hAN a) = a.val := by
  let c : ℝ := 1 / 2
  have hc : 0 < c := by norm_num [c]
  have hc1 : c < 1 := by norm_num [c]
  let N : Set X := (Φ '' closedBall 0 c)ᶜ
  let S : Set X := A ∪ Φ '' {z : E | c ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hsmall : closedBall (0 : E) c ⊆ ball 0 1 :=
    fun z hz => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hc1)
  have hNo : IsOpen N :=
    ((isCompact_closedBall (0 : E) c).image_of_continuousOn
      (hΦ.mono (hsmall.trans ball_subset_closedBall))).isClosed.isOpen_compl
  have hAN : A ⊆ N := by
    rintro a ha ⟨z, hz, he⟩
    exact hdisj.notMem_of_mem_left ⟨z, hsmall hz, he⟩ ha
  have hNS : N ⊆ S := by
    intro z hz
    have hzC : z ∈ A ∪ Φ '' closedBall 0 1 := by rw [hcover]; trivial
    rcases hzC with ha | ⟨w, hw, rfl⟩
    · exact Or.inl ha
    · have hcw : c < ‖w‖ := by
        apply lt_of_not_ge
        intro hwc
        exact hz ⟨w, mem_closedBall_zero_iff.mpr hwc, rfl⟩
      exact Or.inr ⟨w, ⟨hcw.le, mem_closedBall_zero_iff.mp hw⟩, rfl⟩
  obtain ⟨F, hzero, hone, hfix, -⟩ :=
    annulus_deformation Φ A c hc hΦ hA hinj hboundary hdisj
  let j : ContinuousMap N S := ContinuousMap.inclusion hNS
  let r : ContinuousMap N A := ⟨fun z => ⟨F (1, j z), hone (j z)⟩,
    (F.continuous.comp (continuous_const.prodMk j.continuous)).subtype_mk _⟩
  have hr : r.comp (ContinuousMap.inclusion hAN) = ContinuousMap.id A := by
    ext a
    exact hfix 1 _ a.property
  let H : (ContinuousMap.subtypeVal N).Homotopy ((ContinuousMap.subtypeVal A).comp r) :=
    { toFun p := F (p.1, j p.2)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk (j.continuous.comp continuous_snd))
      map_zero_left z := hzero (j z)
      map_one_left _ := rfl }
  exact ⟨N, hAN, hNo, r, hr, H, fun t a => hfix t _ a.property⟩

/-- Attaching one disk preserves classical local contractibility. -/
theorem locallyContractible_of_attachment (Φ : E → X) (ψ : X → E) (A : Set X)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hA : IsClosed A)
    (hinj : InjOn Φ (ball 0 1)) (hboundary : Φ '' sphere 0 1 ⊆ A)
    (hdisj : Disjoint (Φ '' ball 0 1) A)
    (hcover : A ∪ Φ '' closedBall 0 1 = univ)
    (hψ : ContinuousOn ψ (Φ '' ball 0 1)) (hleft : LeftInvOn ψ Φ (ball 0 1))
    (hLC : LocallyContractibleSpace A) : LocallyContractibleSpace X := by
  obtain ⟨N, hAN, hNo, r, hr, H, hfix⟩ :=
    attachment_neighborhood_retraction Φ A hΦ hA hinj hboundary hdisj hcover
  let V := Φ '' ball 0 1
  have hVeq : V = Aᶜ := by
    ext x
    constructor
    · intro hx
      exact hdisj.notMem_of_mem_left hx
    · intro hxA
      have hxC : x ∈ A ∪ Φ '' closedBall 0 1 := by rw [hcover]; trivial
      obtain ⟨z, hz, he⟩ := hxC.resolve_left hxA
      refine ⟨z, ?_, he⟩
      apply mem_ball_zero_iff.mpr
      by_contra! hz1
      have hnorm : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) hz1
      exact hxA (he ▸ hboundary ⟨z, mem_sphere_zero_iff_norm.mpr hnorm, rfl⟩)
  have hVo : IsOpen V := hVeq ▸ hA.isOpen_compl
  have hLCV : LocallyContractibleSpace V := by
    let : StronglyLocallyContractibleSpace E := normedSpace_stronglyLocallyContractible E
    let : StronglyLocallyContractibleSpace (ball (0 : E) 1) :=
      isOpen_ball.stronglyLocallyContractibleSpace
    exact locallyContractible_of_homeomorph
      (chartHomeomorph Φ ψ (ball 0 1) (hΦ.mono ball_subset_closedBall) hψ hleft)
      StronglyLocallyContractibleSpace.locallyContractible
  intro x U hU
  by_cases hxA : x ∈ A
  · exact localContractibility_at_of_strong_neighborhood_retraction
      hAN hNo r hr H hfix hLC ⟨x, hxA⟩ U hU
  · have hxV : x ∈ V := hVeq.symm ▸ hxA
    exact localContractibility_at_of_isOpen hVo hLCV ⟨x, hxV⟩ U hU

end Submission.Obl.hs304_cw_universal_cover_exists
