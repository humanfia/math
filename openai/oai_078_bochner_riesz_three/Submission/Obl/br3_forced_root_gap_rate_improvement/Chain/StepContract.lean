import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.AfterFloorStatement
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.StepScales
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.PhysicalFloorState
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Monotone
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentDepthSelection

/-!
# The prepared step contract from the native after-floor continuation

`AfterFloorFactory` packages the native continuation of all-row-floor tests
(`AfterFloorContinuation`) for every admissible choice of the step parameters.  From it,
`preparedStepContract_of_afterFloor` proves `PreparedStepContract`: with `M = 10000`, at the
chain time `t = r - 2ih` of a schedule step, choose the effective error
`εE = min ε (min ((4β-2γ)h/2) (2h))`, the scalar `ν` (`exists_step_error`) and, after the
factory's `δ₀`, the incoming tolerance (`exists_step_incoming_tolerance`).  A state of credit `k`
(reset to `0` when negative) passes to its all-row physical floor test
(`exists_physical_floor_credit_test`), whose incoming credit is either trivial (`k = 0`, the
endpoint law with constant labels) or its literal incoming geometry; the factory gives the
earlier test, and monotonicity weakens `εE` to `ε`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- **The native factory**: the after-floor continuation for every admissible step. -/
def AfterFloorFactory (γ β : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : γ / 2 < β)
    (hG : PacketGrowth γ β) (htransport : PositiveTransport) : Prop :=
  ∀ (α κ h t ε outTol ν : ℝ) (hα : 0 < α) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hh : 0 < h),
    0 < ε → ε ≤ (4 * β - 2 * γ) * h / 2 → ε ≤ 2 * h → 0 < outTol → 0 < ν → ν ≤ 1 →
    100 * ν ≤ h → 1000 * ν ≤ ε → 100 * ν ≤ outTol * (ε / (4 * h)) →
    10000 * ν ≤ depthSelectionTolerance hγ hγ1 hβ hG htransport hα hκ hκ3 hh hh
      (by norm_num : (0 : ℝ) < 1 / 16) →
    100000 * ν ≤ γ * α → h ≤ γ * α / 40000 → 2 * h < t - 2 * h → t ≤ min α (κ / 4) →
    t ≤ 1 → AfterFloorContinuation γ β α κ h t ε outTol ν

/-- A chain state of any credit is a chain state of credit `0`. -/
theorem Attainable.zero {γ β α κ h t η k : ℝ} (hA : Attainable γ β α κ h t η k) :
    Attainable γ β α κ h t η 0 := by
  obtain ⟨B, hB, C, hC, hfam⟩ := hA
  refine ⟨B, hB, C, hC, fun ε₀ hε₀ => ?_⟩
  obtain ⟨T, hT, hε, ht, hcan, hdef, hgap, -⟩ := hfam ε₀ hε₀
  exact ⟨T, hT, hε, ht, hcan, hdef, hgap, Or.inl le_rfl⟩

/-- **The prepared step contract from the native factory.** -/
theorem preparedStepContract_of_afterFloor {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (hβ : γ / 2 < β) (hG : PacketGrowth γ β) (htransport : PositiveTransport)
    (hfac : AfterFloorFactory γ β hγ hγ1 hβ hG htransport) : PreparedStepContract γ β := by
  intro α κ hα hκ hκ3 q
  refine ⟨10000, by norm_num, ?_⟩
  intro r h hs hstart ε hε i hi outTol hout
  have hh : 0 < h := hs.2.2.2.1
  obtain ⟨hhγα, h2h, -, htα, ht1⟩ := schedule_step_bounds hγ hs hi
  have hgain : 0 < 4 * β - 2 * γ := by linarith
  have hβ0 : 0 < β := by linarith
  -- the effective error, the scales and the scalar ν
  set εE := min ε (min ((4 * β - 2 * γ) * h / 2) (2 * h)) with hεEdef
  have hεE0 : 0 < εE := lt_min hε (lt_min (by positivity) (by positivity))
  have hεEε : εE ≤ ε := min_le_left _ _
  have hεEg : εE ≤ (4 * β - 2 * γ) * h / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεE2 : εE ≤ 2 * h := (min_le_right _ _).trans (min_le_right _ _)
  have hρ : 0 < εE / (4 * h) := by positivity
  have hdd := depthSelectionTolerance_pos hγ hγ1 hβ hG htransport hα hκ hκ3 hh hh
    (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨ν, hν, hν1, h100, h1000, hρν, hddν, hγαν⟩ :=
    exists_step_error hγ hα hh hεE0 hout hρ hdd
  obtain ⟨δ₀, hδ₀, Hc⟩ := hfac α κ h (r - 2 * (i : ℝ) * h) εE outTol ν hα hκ hκ3 hh hεE0 hεEg
    hεE2 hout hν hν1 h100 h1000 hρν hddν hγαν hhγα h2h htα ht1
  obtain ⟨inTol, hin, hinν, hinβ, hin12, hin1200⟩ :=
    exists_step_incoming_tolerance hν hh hβ0 hδ₀
  refine ⟨inTol, hin, ?_⟩
  -- the core step, for nonnegative incoming credit
  have core : ∀ k : ℝ, 0 ≤ k → Attainable γ β α κ h (r - 2 * (i : ℝ) * h) inTol k →
      Attainable γ β α κ h (r - 2 * (i : ℝ) * h - 2 * h) outTol
        (k + (4 * β - 2 * γ) * h - εE) := by
    intro k hk0 hA
    obtain ⟨B, hB, C, hC, hfam⟩ := hA
    -- `2h ≤ B.Hhi` from one witness
    obtain ⟨T1, hT1, -, hT1t, -, -, -, -⟩ := hfam 1 one_pos
    have h2B : 2 * h ≤ B.Hhi := by
      have hHP := hT1.1.2.2.2.2.1
      have htHP := hT1.1.2.2.2.2.2.2.1
      rw [hT1t] at htHP
      linarith only [hHP, htHP, h2h, hh]
    -- the physical floor and the continuation precisions
    obtain ⟨εf, hεf, Hf⟩ := exists_physical_floor_credit_test hγ.le hγ1.le hG
      (δ := inTol / h) (by positivity) hinβ hν B hB
    obtain ⟨Bₑ, Cb, εc, hBₑ, hCb, hεc, Hk⟩ := Hc (12 * inTol / h) (by positivity) hin12
      hin1200 B hB C hC h2B
    refine ⟨Bₑ, hBₑ, Cb, hCb, fun ε₀ hε₀ => ?_⟩
    obtain ⟨T, hT, hTε, hTt, hTroot, hTdef, hTgap, hTcred⟩ :=
      hfam (min ε₀ (min εf εc)) (lt_min hε₀ (lt_min hεf hεc))
    have hTε0 : T.system.ε < ε₀ := hTε.trans_le (min_le_left _ _)
    have hTεf : T.system.ε < εf := hTε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hTεc : T.system.ε < εc := hTε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hth : h ≤ T.system.t := by rw [hTt]; linarith only [h2h, hh]
    have hTdef' : T.deficit γ β ≤ inTol / h * T.system.t := by
      refine hTdef.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hh]
      exact mul_le_mul_of_nonneg_left hth hin.le
    obtain ⟨U, hU, hsame, hUt, hUε, hUroot, hUfloor, hUdef, hUcred⟩ :=
      Hf T hT hTεf hTdef' k inTol h C (by linarith only [hC]) hTcred
    have hUroot' : U.rootBound = PacketSystem.rootLevel U.system γ := by
      rw [hUroot, hTroot, PacketSystem.rootLevel_of_sameInput hsame]
    have hUgap : PacketSystem.RootGap U.system γ α κ := PacketSystem.rootGap_of_sameInput hsame hTgap
    have ht1' : T.system.t ≤ 1 := by rw [hTt]; exact ht1
    have hUdef' : U.deficit γ β ≤ 12 * inTol / h := by
      refine hUdef.trans ?_
      have hq : 0 ≤ inTol / h := by positivity
      calc 12 * (inTol / h) * T.system.t ≤ 12 * (inTol / h) * 1 :=
            mul_le_mul_of_nonneg_left ht1' (by positivity)
        _ = 12 * inTol / h := by ring
    have hUεc : U.system.ε < εc := by rw [hUε]; exact hTεc
    have hUt' : U.system.t = r - 2 * (i : ℝ) * h := by rw [hUt, hTt]
    have ha0 : 0 ≤ inTol + ν := by positivity
    have ha2 : inTol + ν ≤ 2 * ν := by linarith only [hinν]
    -- the incoming law of the floor test: trivial (`k = 0`) or its literal geometry
    have hout' : ∃ U' : ScoreTest, U'.Valid Bₑ γ ∧ PacketSystem.SameInput U.system U'.system ∧
        U'.system.t = r - 2 * (i : ℝ) * h - 2 * h ∧ U'.rootBound = U.rootBound ∧
        U'.deficit γ β ≤ outTol ∧
        HasGeometricCredit U' (k + (4 * β - 2 * γ) * h - εE) outTol h Cb := by
      rcases hUcred with hk0' | hg
      · have hk : k = 0 := le_antisymm hk0' hk0
        have hε0 : 0 < U.system.ε := hU.1.1
        have hε1 : U.system.ε ≤ 1 := hU.1.2.1.le
        refine Hk U hU hUεc hUt' hUroot' hUgap hUfloor hUdef' k (inTol + ν) hk0 ha0 ha2
          (Fin U.system.m × Fin U.labels) (ofEndpointLaw hU.2.2)
          (ofEndpointLaw_physicalTable hU.2.2) (fun _ => ()) (fun _ => 0) ?_ (Or.inl hk)
        intro ω _
        have hge : 1 ≤ U.system.ε ^ (k - (inTol + ν)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1
            (by rw [hk]; linarith only [hin, hν])
        have hfib : fiberMass (ofEndpointLaw hU.2.2).probability
            (fun z => ((fun _ => (0 : ℤ)) z, (fun _ => ()) z)) ((0 : ℤ), ()) =
            fiberMass (ofEndpointLaw hU.2.2).probability (fun _ => ()) () := by
          unfold fiberMass
          simp
        rw [hfib]
        have hnn : 0 ≤ fiberMass (ofEndpointLaw hU.2.2).probability (fun _ => ()) () :=
          Finset.sum_nonneg fun ω _ => by
            split_ifs
            · exact (ofEndpointLaw hU.2.2).nonneg ω
            · exact le_rfl
        calc fiberMass (ofEndpointLaw hU.2.2).probability (fun _ => ()) ()
            = 1 * fiberMass (ofEndpointLaw hU.2.2).probability (fun _ => ()) () := (one_mul _).symm
          _ ≤ U.system.ε ^ (k - (inTol + ν)) *
              fiberMass (ofEndpointLaw hU.2.2).probability (fun _ => ()) () :=
            mul_le_mul_of_nonneg_right hge hnn
      · obtain ⟨Ω, hΩ, x, j, Key, hKey, key, keyGeo, frame, hphys, hframe, hgeo, hangle, htag,
          hpoint⟩ := hg
        letI := hΩ
        letI := hKey
        letI : MeasurableSpace Ω := ⊤
        haveI : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
        letI : DecidableEq Ω := Classical.decEq Ω
        let fine : Ω → ℤ := fun ω => normalBin (frame (key ω))
          (U.system.ε ^ ((U.system.HP - U.system.t) / 2)) (U.system.W (x.site ω))
        let I : IncomingGeometry x key fine (inTol + ν) h C :=
          { shift := j
            keyGeo := keyGeo
            frame := frame
            unit := hframe
            geometric := hgeo
            angle := hangle
            tags := htag
            fine_eq := fun _ => rfl }
        exact Hk U hU hUεc hUt' hUroot' hUgap hUfloor hUdef' k (inTol + ν) hk0 ha0 ha2 Ω x hphys
          key fine hpoint (Or.inr ⟨I⟩)
    obtain ⟨U', hU', hsame', hU't, hU'root, hU'def, hU'cred⟩ := hout'
    refine ⟨U', hU', ?_, hU't, ?_, hU'def, PacketSystem.rootGap_of_sameInput hsame' hUgap,
      Or.inr hU'cred⟩
    · rw [PacketSystem.ε_of_sameInput hsame', hUε]
      exact hTε0
    · rw [hU'root, hUroot', PacketSystem.rootLevel_of_sameInput hsame']
  intro k hA
  have htnext : r - 2 * ((i : ℝ) + 1) * h = r - 2 * (i : ℝ) * h - 2 * h := by ring
  rw [htnext]
  by_cases hk : 0 ≤ k
  · exact (core k hk hA).mono le_rfl (by linarith only [hεEε])
  · exact (core 0 le_rfl hA.zero).mono le_rfl (by linarith only [hεEε, hk])

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
