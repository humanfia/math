import Submission.Obl.br3_selected_profile_affine_block_laws.NativeTestTransfer
import Submission.Obl.br3_selected_profile_affine_block_laws.ClockGroupInformationBridge
import Submission.Obl.br3_selected_profile_affine_block_laws.NativeBlockExtractor

namespace Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlocks

open Finset Filter Set MeasureTheory PhysicalProfile
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical Topology FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

/-- The native original homogeneous menu and its original information
budget produce the frozen finite affine block law. -/
theorem native_block_extractor {γ β m : ℝ} (M : MixedSelectedMeshProfile γ β m) :
    NativeBlockExtractor M := by
  intro hm n N r A i v w h s σ η κ hn hn4 hA hs hσ hN hNη hη hη1 hκη
    hi hv hvw hw hh hgap hgapm C Hinfo
  let ρ := fun l => (M.limits.precisionAt l) ^ h
  let B := fun l => M.limits.finiteBlockAt i v w h l
  let p := fun l => (M.limits.meshAt l).p
  let base := fun l => M.limits.physicalAt v (matchedApertureDepths m i v) l
  have hρ (l : ℕ) : 0 < ρ l := Real.rpow_pos_of_pos (M.limits.precisionAt_pos l) h
  have hρ1 (l : ℕ) : ρ l < 1 :=
    Real.rpow_lt_one (M.limits.precisionAt_pos l).le (M.limits.precisionAt_lt_one l) hh
  have hlim : Tendsto ρ atTop (𝓝 0) := M.limits.precisionAt_tendsto.rpow_const_nhds_zero hh
  have hsmall : ∀ᶠ l in atTop, ρ l ≤ 1 / 8 :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun _ hl => hl.le
  have hy : ∀ᶠ l in atTop, ∀ P j, |(B l).frozenPoint P j| ≤ 1 / 4 := by
    filter_upwards [hsmall] with l hl
    have hb := (matchedFiniteBlock_bounds (M.limits.precisionAt_pos l)
      (M.limits.precisionAt_lt_one l).le (hρ l) hl hm.le hi hv.1.le hvw
      (M.limits.timeAt l) (M.limits.normalAt l)
      (M.limits.VAt l ∘ M.limits.particleAt l) (M.limits.AAt l ∘ M.limits.particleAt l)).1
    intro P j
    fin_cases j
    · exact (hb P).1
    · exact (hb P).2.1
    · exact (hb P).2.2.1
    · exact (hb P).2.2.2
  have hge : ∀ᶠ l in atTop, ∀ θ, |(B l).c θ| ≤ 1 / 4 ∧ |(B l).r θ| ≤ 1 / 4 := by
    filter_upwards [hsmall] with l hl
    exact (matchedFiniteBlock_bounds (M.limits.precisionAt_pos l)
      (M.limits.precisionAt_lt_one l).le (hρ l) hl hm.le hi hv.1.le hvw
      (M.limits.timeAt l) (M.limits.normalAt l)
      (M.limits.VAt l ∘ M.limits.particleAt l) (M.limits.AAt l ∘ M.limits.particleAt l)).2
  have hinfo : ∀ᶠ l in atTop,
      information (tableMeasure (p l)) (B l).point (B l).label (base l) +
      conditionalCoordinateMultiInformation (p l) (base l) (B l).point (B l).label
        (fun j P θ => finiteCoreCoordinateCode
          (frozenGroupCode r (ρ l) (B l).frozenPoint (B l).c (B l).r) j (P, θ)) ≤
        η / 64 * Real.log (1 / ρ l) := by
    filter_upwards [Hinfo] with l hl
    have hp := matchedFiniteBlock_pair_information_eq (p l)
      (M.limits.meshAt l).nonneg (M.limits.meshAt l).prob
      (M.limits.precisionAt l) (ρ l) m i v w (M.limits.timeAt l) (M.limits.normalAt l)
      (M.limits.VAt l ∘ M.limits.particleAt l) (M.limits.AAt l ∘ M.limits.particleAt l)
    have hg := matchedFiniteBlock_clock_information_eq (p l)
      (M.limits.meshAt l).nonneg (M.limits.meshAt l).prob
      (ρ := ρ l) (i := i) (M.limits.precisionAt_pos l) (M.limits.precisionAt_lt_one l).le
      hm.le hvw (M.limits.timeAt l) (M.limits.normalAt l)
      (M.limits.VAt l ∘ M.limits.particleAt l) (M.limits.AAt l ∘ M.limits.particleAt l) r
    dsimp only at hp hg
    have hp' : information (tableMeasure (p l)) (B l).point (B l).label (base l) =
        M.limits.originalBlockPairInformation i v w h l := by
      simpa only [B, base, ρ, p, DyadicShapeTimeLimits.finiteBlockAt,
        DyadicShapeTimeLimits.originalBlockPairInformation, DyadicShapeTimeLimits.physicalAt,
        physicalGridObservation, matchedBlockBase, DyadicShapeTimeLimits.blockPreCodeAt,
        FiniteApertureMesh.sampleMeasure,
        information_tableMeasure_eq_obs _ (M.limits.meshAt l).nonneg (M.limits.meshAt l).prob,
        Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condMutInf, obs_ent_canonical] using! hp
    have hg' : conditionalCoordinateMultiInformation (p l) (base l) (B l).point (B l).label
        (fun j P θ => finiteCoreCoordinateCode
          (frozenGroupCode r (ρ l) (B l).frozenPoint (B l).c (B l).r) j (P, θ)) =
        clockGroupMultiInformation (p l) (M.limits.blockParentAt i v w l) r (ρ l)
          (M.limits.blockDataAt i v w h l) := by
      simpa only [frozenGroupCode, FiniteAffineBlock.frozenPoint_data,
        B, base, ρ, p, DyadicShapeTimeLimits.finiteBlockAt,
        DyadicShapeTimeLimits.blockParentAt, matchedBlockParent,
        DyadicShapeTimeLimits.physicalAt, physicalGridObservation, matchedBlockBase,
        DyadicShapeTimeLimits.blockDataAt, conditionalCoordinateMultiInformation,
        conditional_tableMeasure_eq_obs _ (M.limits.meshAt l).nonneg (M.limits.meshAt l).prob,
        obs_condEnt_canonical] using! hg
    rw [hp', hg']
    exact hl
  have hfamily {T : Type} [Fintype T] (tied : T → Fin (N + 1) × Fin (N + 1))
      (htie : ∀ t : T, r 1 = r 2) (horder : ∀ t : T, (tied t).1 ≤ (tied t).2)
      (hcover : r 1 = r 2 → ∀ k₀ k₁ : Fin (N + 1), k₀ ≤ k₁ → ∃ t : T, tied t = (k₀, k₁)) :
      ∀ᶠ l in atTop, FiniteAffineBlockLaw n r A s σ (ρ l) κ := by
    refine eventually_finiteAffineBlockLaw_of_tails tied ρ hρ hρ1 hlim p
      (fun l => (M.limits.meshAt l).nonneg) (fun l => (M.limits.meshAt l).prob) base
      (fun l => (B l).point) (fun l => (B l).label) hn hn4 r A hA hs hσ
      (fun l => (B l).frozenPoint) (fun l => (B l).c) (fun l => (B l).r)
      hy hge hη hη1 hκη hN hNη (C.frozenCenter tied) C.group_close C.parameter_lower
      (fun t _ => C.tied_lower (htie t) (tied t).1 (tied t).2 (horder t)) hcover hinfo ?_
    intro test
    exact (C.frozen_homogeneous hm.le hvw tied htie horder test).2 η hη
  by_cases htie : r 1 = r 2
  · let T := {k : Fin (N + 1) × Fin (N + 1) // k.1 ≤ k.2}
    exact hfamily (T := T) Subtype.val (fun _ => htie) (fun t => t.property)
      (fun _ k₀ k₁ hkk => ⟨⟨(k₀, k₁), hkk⟩, rfl⟩)
  · exact hfamily (T := Empty) Empty.elim (fun t => t.elim) (fun t => t.elim)
      (fun h => False.elim (htie h))

end Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlocks
