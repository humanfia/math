import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.NoForcedReplacement
import Submission.Obl.br3_critical_packet_forced_root_reduction.FixedTimeClass
import Submission.Obl.br3_critical_packet_forced_root_reduction.CanonicalSaturation
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicState

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open Filter

/-- Leastness and the absence of forced root coherence give an actual
canonical isotropic starting family, with arbitrary saturation accuracy. -/
theorem no_forced_isotropic_start {γ β : ℝ}
    (hnot : ¬ ForcedSaturation γ β) (hG : PacketGrowth γ β)
    (hminimal : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 < β)
    (h η : ℝ) (hη : 0 < η) :
    IsotropicAttainable γ β h (1 / 2) η 0 := by
  classical
  obtain ⟨δ, hδ, hrepl⟩ :=
    Cut.no_forced_uniform_isotropic_replacement hnot hG hγ hγ1 hη
  let α := min (δ / 8) (β / 16)
  have hα : 0 < α := lt_min (by positivity) (by positivity)
  have hαδ : α ≤ δ / 8 := min_le_left _ _
  have hαβ : α ≤ β / 16 := min_le_right _ _
  obtain ⟨B₀, hB₀, tests, hprec, htests⟩ :=
    exists_canonical_unit_saturation_row hγ hG hminimal hα
  have hHhi : 1 ≤ B₀.Hhi := by
    have h0 := htests 0
    have htHP := h0.1.1.2.2.2.2.2.2.1
    have hHP := h0.1.1.2.2.2.2.1
    rw [h0.2.1] at htHP
    exact htHP.trans hHP
  let B := ClassBounds.atFixedTime B₀ 1
  have hB : B.Valid := ClassBounds.valid_atFixedTime hB₀ (by norm_num) hHhi
  have hvalid (n : ℕ) : (tests n).Valid B γ :=
    ⟨PacketSystem.inClass_atFixedTime (htests n).1.1 (htests n).2.1,
      (htests n).1.2⟩
  obtain ⟨εH, hεH, hhigh⟩ := ScoreTest.uniform_highOutput hB hγ hγ1 hβ.le hG hα
    (show 8 * α ≤ β * B.tlo by change 8 * α ≤ β * 1; linarith)
  obtain ⟨Bₑ, εR, hBₑ, hεR, hreplace⟩ := hrepl B hB hHhi
  apply IsotropicAttainable.start Bₑ hBₑ
  intro ε₀ hε₀
  have hsmall : 0 < min ε₀ (min εH εR) := lt_min hε₀ (lt_min hεH hεR)
  obtain ⟨n, hn⟩ := (hprec.eventually (gt_mem_nhds hsmall)).exists
  have hn₀ : (tests n).system.ε < ε₀ := hn.trans_le (min_le_left _ _)
  have hnH : (tests n).system.ε < εH :=
    (hn.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hnR : (tests n).system.ε < εR :=
    (hn.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hdef : (tests n).deficit γ β ≤ α := by
    have hlower := (htests n).2.2.2.1
    have hell := PacketSystem.ℓ_pos_of_inClass (hvalid n).1
    have hlow := (lt_div_iff₀ hell).mpr hlower
    change (tests n).rootBound + (β - α) * (tests n).system.t <
      (tests n).nscore γ at hlow
    rw [(htests n).2.1] at hlow
    unfold ScoreTest.deficit
    rw [(htests n).2.1]
    linarith
  obtain ⟨-, hT, hfloor, hdefT⟩ := hhigh (tests n) (hvalid n) hnH hdef
  let T := (tests n).highOutput B
  let V := T.restrictPhysicalFloor B
  have hV : V.Valid B γ := ScoreTest.valid_restrictPhysicalFloor hT hfloor
  have htV : V.system.t = 1 := (htests n).2.1
  have hdefV : V.deficit γ β ≤ δ := by
    change (T.restrictPhysicalFloor B).deficit γ β ≤ δ
    rw [ScoreTest.deficit_restrictPhysicalFloor hT hfloor]
    linarith
  have hcanV : V.rootBound = PacketSystem.rootLevel V.system γ := by
    have heq := PacketSystem.rootLevel_of_sameInput
      (ScoreTest.sameInput_restrictPhysicalFloor T B) γ
    change V.rootBound = PacketSystem.rootLevel V.system γ
    rw [heq]
    exact (htests n).2.2.1
  obtain ⟨U, hU, hsame, htU, hK, hshape, hdefU⟩ := hreplace V hV hnR htV
    (ScoreTest.hasPhysicalFloor_restrictPhysicalFloor T B) hdefV
  refine ⟨U, hU, ?_, htU, ?_, ?_, hdefU, ?_⟩
  · rw [PacketSystem.ε_of_sameInput hsame]
    exact hn₀
  · rw [PacketSystem.HP_of_sameInput hsame]
    change 1 ≤ (tests n).system.HP
    rw [← (htests n).2.1]
    exact (hvalid n).1.2.2.2.2.2.2.1
  · rw [hK, PacketSystem.rootLevel_of_sameInput hsame, hcanV]
  · rw [PacketSystem.HP_of_sameInput hsame]
    exact hshape

end Submission.Obl.br3_critical_packet_forced_root_reduction
