import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicBuffer
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicMonotone
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedEvents
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedContinuation
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentBenchmark
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.CurrentRepayment
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.PreparedBridge
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.FloorBridge
import Submission.Obl.br3_critical_packet_forced_root_reduction.FixedTimeClass
import Submission.Obl.br3_critical_packet_forced_root_reduction.Precision

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Cut

set_option maxHeartbeats 8000000 in
/-- The actual uniform backward isotropic step. Its incoming saturation
accuracy is chosen before the incoming analytic class and geometric
constant. The returned family has the original canonical input and the
credit increment proved by the prepared cell repayment. -/
theorem uniform_isotropic_step (hH : MovingCoherence)
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    {γ β : ℝ} (hnot : ¬ ForcedSaturation γ β) (hG : PacketGrowth γ β)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 < β)
    {t h ε outTol : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 8)
    (hrmin : 1 / 4 ≤ t - 2 * h) (htmax : t ≤ 1 / 2)
    (hε : 0 < ε) (hout : 0 < outTol) :
    ∃ inTol : ℝ, 0 < inTol ∧ ∀ kf : ℝ,
      IsotropicAttainable γ β h t inTol kf →
      IsotropicAttainable γ β h (t - 2 * h) outTol
        (kf + (4 * β - 2 * γ) * h - ε) := by
  classical
  have ht : 0 < t := by linarith
  let r := t - 2 * h
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hrt : r ≤ t := by dsimp [r]; linarith
  have hd : t - r = 2 * h := by dsimp [r]; ring
  let ζ := outTol / 8
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  let θ := min (h / 2) (min (ε / 10000) (outTol / 10000))
  have hθ : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθh : θ ≤ h / 2 := min_le_left _ _
  have hθε : θ ≤ ε / 10000 := (min_le_right _ _).trans (min_le_left _ _)
  have hθout : θ ≤ outTol / 10000 := (min_le_right _ _).trans (min_le_right _ _)
  let κ := ε / 10000
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨η, hη, hcapClasses⟩ := no_forced_composition_cap_threshold hnot hG hγ.le hζ
    (show (0 : ℝ) < 1 by norm_num)
  let a := min (β * t / 32) (min (η * (2 * h) / 10000)
    (min (ε / 100000000) (outTol / 100000000)))
  have ha : 0 < a := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have haβ : a ≤ β * t / 32 := min_le_left _ _
  have haη : a ≤ η * (2 * h) / 10000 := (min_le_right _ _).trans (min_le_left _ _)
  have haε : a ≤ ε / 100000000 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have haout : a ≤ outTol / 100000000 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let ξ := a / 100
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξa : ξ ≤ a / 100 := le_rfl
  refine ⟨a, ha, ?_⟩
  intro kf hattain
  obtain ⟨B₀, hB₀, Cin, hCin, hfam⟩ := hattain
  obtain ⟨T₀, hT₀, -, -, hHP₀, -⟩ := hfam 1 (by norm_num)
  have hHhi : 1 ≤ B₀.Hhi := hHP₀.trans hT₀.1.2.2.2.2.1
  let B := ClassBounds.atFixedTime B₀ t
  have hB : B.Valid := ClassBounds.valid_atFixedTime hB₀ ht (by linarith)
  have hHhiB : 1 ≤ B.Hhi := hHhi
  let ν := a / (B.Hhi + 1)
  have hν : 0 < ν := div_pos ha (by linarith)
  obtain ⟨εF, hεF, hfloor⟩ := IsotropicSample.uniform_physical_floor hB hγ.le hγ1.le hβ.le
    hG ha hν (show 8 * a ≤ β * B.tlo by change 8 * a ≤ β * t; linarith)
  obtain ⟨εB, hεB, hbuffer⟩ := IsotropicSample.uniform_buffered_sample hG hB hν
  obtain ⟨εP, hεP, hprepare⟩ := uniform_prepared_events hG hB
    (show 0 < 128 * a by positivity) hν
  let floorPower := 4 * B.Hhi + 2
  let Pcut := (floorPower / 2 + ξ + 1) / (2 * h) + 1
  have hPcut : 0 < Pcut := by dsimp [Pcut, floorPower]; positivity
  have hpower : floorPower / 2 + ξ + 1 ≤ (2 * h) * Pcut := by
    dsimp [Pcut]
    have h2h : (2 * h) ≠ 0 := by positivity
    field_simp
    nlinarith
  obtain ⟨B', Ccut, Q, E, Kenergy, εC, Hf, hB', hCcut, hQ, hE, hKenergy,
    hHf, hεC, hcuts⟩ := uniform_geometric_class_families B hB (2 * h)
      (by positivity) (by linarith) floorPower ξ Pcut hξ hPcut hpower
  let Bₑ := geometricEarlierBounds B B' (1 / 4)
  have hBₑ : Bₑ.Valid := valid_geometricEarlierBounds hB (by norm_num)
  let nm := ⌈(E * B'.Hhi + ξ) / ξ⌉₊ + 1
  let ng := ⌈((Q * B'.Hhi + ξ) + 2 * (B'.Hhi / 2)) / ξ⌉₊ + 1
  have hnm : 0 < nm := by dsimp [nm]; omega
  have hng : 0 < ng := by dsimp [ng]; omega
  obtain ⟨εcap, hεcap, hcap⟩ := hcapClasses B' hB'
  obtain ⟨εL, hεL, hgrowthL⟩ := PacketGrowth.uniform_nscore_le hG hB' ha
  obtain ⟨εE, hεE, hgrowthE⟩ := PacketGrowth.uniform_nscore_le hG hBₑ ha
  obtain ⟨εloss, hεloss, herrors⟩ := uniform_prepared_errors B' hB' Ccut Q hCcut hQ
    nm ng hnm hng ha hξa
  let logTol := min a θ / 1000
  have hlogTol : 0 < logTol := by dsimp [logTol]; positivity
  obtain ⟨εtags, hεtags, htags⟩ := uniform_prepared_tag_precision B' hB' Ccut Q hCcut hQ
    nm ng hnm hng hlogTol
  obtain ⟨εpow, hεpow, hpow⟩ := exists_power_precision hθ
  let ktail := ⌈(floorPower / 2 + 2) / θ⌉₊
  have htailOrder : floorPower / 2 + 1 < θ * ((ktail : ℝ) + 1) := by
    have hn := Nat.le_ceil ((floorPower / 2 + 2) / θ)
    have hn' := (div_le_iff₀ hθ).mp hn
    nlinarith
  obtain ⟨Cco, Htail, εR, hCco, hHtail, hεR, hrepay⟩ :=
    Cell.current_iso_repayment hH htransport B B' hB' B'.R le_rfl
      (by linarith [hB'.2.2.2.2.1]) ktail γ κ (B.Hhi + 4) h hγ hγ1 hκ hh (by linarith)
  obtain ⟨εtail, hεtail, htail⟩ := Cell.exists_tail_guard
    (P := floorPower) (θ := θ) (ξ := 1)
    (A := Htail * Real.sqrt (Ccut * Kenergy)) htailOrder (by positivity)
  obtain ⟨εbin, hεbin, hbin⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (3 / 2 : ℝ) * Real.log 2) ha
  obtain ⟨εlog, hεlog, hlog⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log 2) (show 0 < min (θ / 2) h by positivity)
  let L := 3 * Real.log (4 * 1) + Real.log (Cell.winnerCount Cin 1 : ℝ) +
    Cell.natConst B'.R Cin B'.J Cco γ
  obtain ⟨εconst, hεconst, hconst⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := L) ha
  let threshold : Fin 16 → ℝ := ![εF, εB, εP, εC, εcap, εL, εE, εloss,
    εtags, εpow, εR, εtail, εbin, εlog, εconst, 1]
  have hthreshold (i : Fin 16) : 0 < threshold i := by
    fin_cases i <;> simp [threshold] <;> positivity
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_common_precision threshold hthreshold
  refine ⟨Bₑ, hBₑ, 64 * (2 * B'.R + 1), ?_, ?_⟩
  · linarith [hB'.2.2.2.2.1]
  intro εrequest hrequest
  obtain ⟨T, hT₀, he, htT, hHP, hcan, hdef, hshape, hc⟩ :=
    hfam (min εrequest ε₀) (lt_min hrequest hε₀)
  have heReq : T.system.ε < εrequest := he.trans_le (min_le_left _ _)
  have hsmall' (i : Fin 16) : T.system.ε < threshold i :=
    hsmall T.system.ε (he.trans_le (min_le_right _ _)) i
  have he1 : T.system.ε < 1 := hsmall' 15
  have hT : T.Valid B γ :=
    ⟨PacketSystem.inClass_atFixedTime hT₀.1 htT, hT₀.2⟩
  have hell := PacketSystem.ℓ_pos_of_inClass hT.1
  have hbinary : (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ ≤ a :=
    (hbin T.system.ε hT.1.1 (lt_min (hsmall' 12) he1)).le
  have hlog2half : Real.log 2 / T.system.ℓ ≤ θ / 2 :=
    (hlog T.system.ε hT.1.1 (lt_min (hsmall' 13) he1)).le.trans (min_le_left _ _)
  have hlog2 : Real.log 2 / T.system.ℓ ≤ θ := by linarith
  have hlogh : Real.log 2 / T.system.ℓ ≤ h :=
    (hlog T.system.ε hT.1.1 (lt_min (hsmall' 13) he1)).le.trans (min_le_right _ _)
  obtain ⟨hehalf, heT₀⟩ := hpow T.system.ε hT.1.1 (hsmall' 9)
  have hνt : ν * T.system.t ≤ a := by
    have htH : T.system.t ≤ B.Hhi := hT.1.2.2.2.2.2.2.1.trans hT.1.2.2.2.2.1
    have hn : ν * (B.Hhi + 1) = a := by dsimp [ν]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left htH hν.le]
  have hc' := hc.geometry hT ha.le (by linarith)
  obtain ⟨Ω, P, Wt, _, _, _, s, hphysical⟩ := hc'.exists_sample
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSpace P := ⊤
  letI : MeasurableSpace Wt := ⊤
  have hsTest : s.x.toTest T.rootBound = T := by
    change ⟨T.system, T.rootBound, T.labels, s.x.physicalTable, T.aperture⟩ = T
    rw [hphysical]
  have hsdef : (s.x.toTest T.rootBound).deficit γ β ≤ a := by rw [hsTest]; exact hdef
  have hsshape (ω) (hω : 0 < s.x.probability ω) :
      (T.aperture (s.x.label ω)).b = (T.system.HP - t) / 2 ∧
      (T.aperture (s.x.label ω)).a = (T.system.HP - t) / 2 := by
    apply hshape
    rw [← hphysical]
    exact Submission.Lib.BR3PacketFinite.Information.fiber_mass_pos
      s.x.probability s.x.nonneg (fun v => (s.x.site v, s.x.label v)) ω hω
  obtain ⟨sF, hvalidF, hphysicalF, hdefF, hlabelF, hsuppF⟩ :=
    hfloor T.system hT.1 (hsmall' 0) T.rootBound hT.2.1 T.labels T.aperture Ω P Wt
      kf a h Cin θ s hsdef hθ hehalf
  let SF := Cut.PacketSystem.fiberSystem T.system (physicalFloorTag T.system B) true
  have hSF : SF.InClass B := hvalidF.1
  have hrootF : SF.RootBoundedS γ T.rootBound := hvalidF.2.1
  have htF : SF.t = t := htT
  have hfloorF (O : Fin SF.m) : SF.ε ^ floorPower * (∑ i, ‖SF.co i‖ ^ 2) ≤ SF.mass O :=
    hphysicalF O
  let sF' := sF.weaken hSF.1 hSF.2.1.le
    (show kf - (a + 2 * θ) ≤ kf - (a + θ + Real.log 2 / T.system.ℓ) by linarith)
  have hdefF' : (sF'.x.toTest T.rootBound).deficit γ β ≤ 16 * a := by
    change (sF.x.toTest T.rootBound).deficit γ β ≤ _
    linarith only [hdefF, hbinary, hνt, ha.le]
  have henergyF : 0 < ∑ i, ‖SF.co i‖ ^ 2 := by
    have htotal : 0 < ∑ ω, sF'.x.probability ω := by rw [sF'.x.total]; norm_num
    obtain ⟨ω, -, hω⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => sF'.x.nonneg ω)).mp htotal
    exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos
      (sF'.x.support ω hω).2.2
  obtain ⟨F, hmenus⟩ := hcuts SF hSF (hsmall' 3) henergyF hfloorF r 0 hr (by norm_num)
    (by linarith [hSF.2.2.2.2.2.2.1]) (by rw [htF]; linarith only [hd])
  let M : ∀ j : GeometricIndex SF r 0,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ SF.ε SF.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng :=
    fun j => Classical.choice (hmenus γ hγ.le hγ1.le j)
  obtain ⟨color, hearlier⟩ := F.exists_earlierSystem_inClass hB hB' hSF
    (show (0 : ℝ) < 1 / 4 by norm_num) hrmin (by rw [htF]; exact hrt)
    (by norm_num) (by linarith [hSF.2.2.2.2.2.2.1])
  let col := fun i => (color i).val
  let off : GeometricIndex SF r 0 → Fin 4 → ℝ := fun _ _ => 0
  obtain ⟨shift, sB, hdefB, hsiteB, hlabelB, hsuppB, hbufB⟩ :=
    hbuffer SF hSF (hsmall' 1) T.rootBound hrootF B' r floorPower Ccut Q E Kenergy Hf F
      T.labels T.aperture Ω P Wt kf (a + 2 * θ) h Cin (16 * a) θ B'.R sF'
      (by positivity) hdefF' hθ hehalf (by linarith [hB'.2.2.2.2.1]) off
  let sB' := sB.weaken hSF.1 hSF.2.1.le
    (show kf - (a + 4 * θ) ≤ kf - ((a + 2 * θ) + θ + Real.log 2 / SF.ℓ) by
      change kf - (a + 4 * θ) ≤ kf - ((a + 2 * θ) + θ + Real.log 2 / T.system.ℓ)
      linarith only [hlog2])
  have hdefB' : (sB'.x.toTest T.rootBound).deficit γ β ≤ 128 * a := by
    change (sB.x.toTest T.rootBound).deficit γ β ≤ _
    change (sB.x.toTest T.rootBound).deficit γ β ≤
      4 * (16 * a + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ + ν * T.system.t) at hdefB
    linarith only [hdefB, hbinary, hνt, ha.le]
  let prep := F.preparedPartition M hSF hCcut hQ B'.R shift off
  have hq : 0 < F.preparedTagCount nm ng := by
    simp only [GeometricCutFamily.preparedTagCount, GeometricCutFamily.PreparedAlphabet,
      FiniteCut.PreparedTag, Fintype.card_prod, Fintype.card_fin]
    positivity
  have hbase (ω : Ω) (hω : 0 < sB'.x.probability ω) :
      0 ≤ (T.aperture (sB'.x.label ω)).b := (sB'.x.support ω hω).1.1
  obtain ⟨R⟩ := F.exists_current_refinement hSF hr (by norm_num) (by rw [htF]; exact hrt)
    sB'.x hbase (fun ω _ => hfloorF (sB'.x.site ω))
  obtain ⟨w⟩ := F.exists_current_winners sB'.x R hq prep (fun ω _ => hfloorF (sB'.x.site ω))
  have hsub (j) : w.retained j ⊆ (M j.1).whole (F.preparedMassCap j) :=
    F.preparedPartition_subset M hSF hCcut hQ B'.R shift off j
  have hloss : PreparedErrors B' Ccut ξ a SF.ℓ (F.preparedTagCount nm ng) :=
    herrors SF.ε hSF.1 (lt_min (hsmall' 7) he1)
  obtain ⟨hrel, hiso, hgeom, hlower⟩ := w.composition_prepared M F.preparedMassCap
    hB' hSF hγ.le hγ1.le hξ hr (by rw [htF]; exact hrt) hCcut hq col hearlier hrootF
    hsub ha.le hloss
  have hellF : 0 < SF.ℓ := hell
  change Real.log 2 / SF.ℓ ≤ θ / 2 at hlog2half
  change Real.log 2 / SF.ℓ ≤ θ at hlog2
  change Real.log 2 / SF.ℓ ≤ h at hlogh
  change (3 / 2 : ℝ) * Real.log 2 / SF.ℓ ≤ a at hbinary
  let A := w.composition M F.preparedMassCap T.rootBound
  have hbefore : A.Kstar 0 ≤ T.rootBound + β * r + 2 * a := by
    have hh := A.Kstar_le_of_earlier_growth hrel (fun U hU heU =>
      hgrowthE U hU (by rw [heU]; exact hsmall' 6))
    change A.Kstar 0 ≤ T.rootBound + β * (SF.t - (SF.t - r)) + 2 * a at hh
    convert hh using 1 <;> ring
  have hlocal (j) (hj : 0 < A.p j) :
      (A.loc j).nscore γ ≤ (A.loc j).rootBound + β * (SF.t - r) + a := by
    obtain ⟨hv, htj, hej, -⟩ := hrel.1.2.2.1 j hj
    have hh := hgrowthL (A.loc j) hv (by rw [hej]; exact hsmall' 5)
    change (A.loc j).system.t = SF.t - r at htj
    rw [htj] at hh
    exact hh
  have hcapnear (j) (hj : 0 < A.p j)
      (hsat : (A.loc j).deficit γ β ≤ η * (SF.t - r)) : A.g j ≤ SF.HP - r + ζ := by
    have hg := hcap (sB'.x.toTest T.rootBound) A (SF.t - r) a (hsmall' 4)
      hrel.1 hgeom (by rw [htF, hd]; linarith) (by dsimp [ζ]; linarith) j hj hsat
      (by linarith [hlower j])
    change A.g j < SF.HP - (SF.t - (SF.t - r)) + ζ at hg
    have hid : SF.t - (SF.t - r) = r := by ring
    rw [hid] at hg
    exact hg.le
  have hbadBudget : (sB'.x.toTest T.rootBound).deficit γ β + 5 * a ≤
      (η * (SF.t - r) + a) / 2 := by
    rw [htF, hd]
    nlinarith only [hdefB', haη, ha.le]
  have hcapMass := w.cap_event_mass_ge_half M F.preparedMassCap hSF hrel.1 hbefore hlocal
    hcapnear (show 0 < η * (SF.t - r) + a by rw [htF, hd]; positivity) hbadBudget
  have htags' : Real.log (F.preparedTagCount nm ng : ℝ) ≤ logTol * SF.ℓ :=
    htags SF.ε hSF.1 (lt_min (hsmall' 8) he1)
  have hlogq : Real.log (F.preparedTagCount nm ng : ℝ) / SF.ℓ ≤ logTol :=
    (div_le_iff₀ hellF).mpr htags'
  have hlogTola : logTol ≤ a / 1000 := by dsimp [logTol]; gcongr; exact min_le_left _ _
  have hlogTolθ : logTol ≤ θ / 1000 := by dsimp [logTol]; gcongr; exact min_le_right _ _
  let LN := Nat.log 2 F.preparedPopulationBound + 1
  have hLN : 0 < LN := by dsimp [LN]; omega
  have hLNq : LN ≤ F.preparedTagCount nm ng := by
    simp only [GeometricCutFamily.preparedTagCount, GeometricCutFamily.PreparedAlphabet,
      FiniteCut.PreparedTag, Fintype.card_prod, Fintype.card_fin]
    change LN ≤ (nm * ng) * (LN * LN)
    have hm : 1 ≤ nm * ng := Nat.succ_le_of_lt (Nat.mul_pos hnm hng)
    have hsq : LN ≤ LN * LN := by nlinarith
    nlinarith
  have hLNreal : 0 < (LN : ℝ) := by exact_mod_cast hLN
  have hqreal : 0 < (F.preparedTagCount nm ng : ℝ) := by exact_mod_cast hq
  have hlogL : Real.log (LN : ℝ) / SF.ℓ ≤ logTol :=
    (div_le_div_of_nonneg_right
      (Real.log_le_log hLNreal (by exact_mod_cast hLNq)) hellF.le).trans hlogq
  have hlog2L : Real.log (2 * (LN : ℝ)) / SF.ℓ ≤ θ := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hLNreal.ne', add_div]
    change Real.log 2 / SF.ℓ + Real.log (LN : ℝ) / SF.ℓ ≤ θ
    linarith only [hlog2half, hlogL, hlogTolθ, hθ.le]
  have htagCost : (3 / 2 : ℝ) * Real.log (Nat.log 2 F.preparedPopulationBound + 1) ≤
      (16 * (128 * a)) * SF.ℓ := by
    have hh := (div_le_iff₀ hellF).mp (hlogL.trans hlogTola)
    change Real.log (LN : ℝ) ≤ a / 1000 * SF.ℓ at hh
    dsimp only [LN] at hh
    norm_num only [Nat.cast_add, Nat.cast_one] at hh
    nlinarith only [hh, mul_pos ha hellF]
  obtain ⟨b, sP, RP, wP, hwinP, hsiteP, hlabelP, hsuppP, hdefP, hcapP, hbP⟩ :=
    hprepare SF hSF (hsmall' 2) T.rootBound hrootF B' r floorPower Ccut Q E Kenergy Hf F
      hCcut hQ ξ nm ng M B'.R shift off T.labels T.aperture Ω P Wt kf (a + 4 * θ)
      h Cin θ ζ sB' R w hdefB' hθ hehalf (by exact hbinary.trans (by linarith))
      (by exact hνt.trans (by linarith)) hlog2 hlog2L htagCost hcapMass
  have hprepared := F.retained_prepared_common_level M hSF hCcut hQ B'.R shift off wP b hbP
  have hsubP (j) : wP.retained j ⊆ (M j.1).whole (F.preparedMassCap j) :=
    F.preparedPartition_subset M hSF hCcut hQ B'.R shift off j
  obtain ⟨hrelP, hisoP, hgeomP, hlowerP⟩ := wP.composition_prepared M F.preparedMassCap
    hB' hSF hγ.le hγ1.le hξ hr (by rw [htF]; exact hrt) hCcut hq col hearlier hrootF
    hsubP ha.le hloss
  let AP := wP.composition M F.preparedMassCap T.rootBound
  have hbeforeP : AP.Kstar 0 ≤ T.rootBound + β * r + 2 * a := by
    have hh := AP.Kstar_le_of_earlier_growth hrelP (fun U hU heU =>
      hgrowthE U hU (by rw [heU]; exact hsmall' 6))
    change AP.Kstar 0 ≤ T.rootBound + β * (SF.t - (SF.t - r)) + 2 * a at hh
    convert hh using 1 <;> ring
  have hbench := (wP.benchmark_le_Kstar M F.preparedMassCap hSF hrelP.1).trans hbeforeP
  have hcapAll (j) (hj : 0 < AP.p j) : AP.g j ≤ SF.HP - r + ζ := by
    let jj := (Fintype.equivFin (GeometricIndex SF r 0 × Fin (F.preparedTagCount nm ng))).symm j
    exact sP.x.tag_property_of_support (F.jointWinnerTag sP.x wP.win)
      (fun j => (((F.preparedMassCap j).2.val : ℝ) * ξ) ≤ SF.HP - r + ζ) hcapP jj hj
  let ν₂ := a / (2 * h)
  have hν₂ : ν₂ * (SF.t - r) = a := by rw [htF, hd]; dsimp [ν₂]; field_simp
  have hlocalP (j) (hj : 0 < AP.p j) : (AP.loc j).nscore γ ≤
      (AP.loc j).rootBound + (β + ν₂) * (SF.t - r) := by
    obtain ⟨hv, htj, hej, -⟩ := hrelP.1.2.2.1 j hj
    have hh := hgrowthL (AP.loc j) hv (by rw [hej]; exact hsmall' 5)
    rw [htj] at hh
    nlinarith only [hh, hν₂]
  obtain ⟨U, hU, hsameU, htU, hKU, hshapeU, hdefU, hcreditU⟩ :=
    wP.exists_prepared_isotropic_continuation M F.preparedMassCap hSF hCcut hq col hearlier hrootF
      (by exact (show r ≤ SF.t by rw [htF]; exact hrt).trans hSF.2.2.2.2.2.2.1)
      (by rw [htF]; exact hd) (by linarith [hB'.2.2.2.2.1]) shift off
      F.preparedSizeLevel b.val hprepared hrelP hlocalP hcapAll hloss.2.2.2.2.1
  have hisoSource (ω) (hω : 0 < sP.x.probability ω) :
      (T.aperture (sP.x.label ω)).b = (SF.HP - SF.t) / 2 ∧
      (T.aperture (sP.x.label ω)).a = (SF.HP - SF.t) / 2 := by
    have hpB := hsuppP ω hω
    have hpF := hsuppB ω hpB
    have hp := hsuppF ω hpF
    rw [hlabelP]
    change (T.aperture (sB.x.label ω)).b = _ ∧ (T.aperture (sB.x.label ω)).a = _
    rw [hlabelB]
    change (T.aperture (sF.x.label ω)).b = _ ∧ (T.aperture (sF.x.label ω)).a = _
    rw [hlabelF, htF]
    exact hsshape ω hp
  let buf : Fin SF.m → Prop := fun O =>
    Cell.Buffered (F.localSystem (geometricTag SF r 0 O))
      (F.preparedWidth B'.R (geometricTag SF r 0 O)) (shift (geometricTag SF r 0 O))
      (off (geometricTag SF r 0 O)) (geometricSite SF r 0 (geometricTag SF r 0 O) O)
  have hbufP (ω) (hω : 0 < sP.x.probability ω) : buf (sP.x.site ω) := by
    have hb := hbufB ω (hsuppP ω hω)
    change buf (sB'.x.site ω) at hb
    rw [hsiteP]
    exact hb
  have hloglam : Real.log 2 ≤ (SF.HP - r) * SF.ℓ := by
    have hl : Real.log 2 ≤ h * SF.ℓ := (div_le_iff₀ hellF).mp hlogh
    have hhp : 1 ≤ SF.HP := hHP
    have hrmax : r ≤ 1 / 2 := hrt.trans htmax
    have hm := mul_le_mul_of_nonneg_right (show h ≤ SF.HP - r by linarith) hellF.le
    linarith only [hl, hm]
  have hqpower : (F.preparedTagCount nm ng : ℝ) ≤ SF.ε ^ (-(1 : ℝ)) := by
    have hlogTol1 : logTol ≤ 1 := by nlinarith only [hlogTolθ, hθh, hh1]
    have hlogq1 : Real.log (F.preparedTagCount nm ng : ℝ) ≤ SF.ℓ := by
      have hm := mul_le_mul_of_nonneg_right hlogTol1 hellF.le
      linarith only [htags', hm]
    apply (Real.log_le_log_iff hqreal (Real.rpow_pos_of_pos hSF.1 _)).mp
    rw [Real.log_rpow hSF.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hSF]
    nlinarith only [hlogq1]
  have htailguard := htail SF.ε hSF.1 (hsmall' 11) (F.preparedTagCount nm ng) hqpower
  have htailfloor (ω) (hω : 0 < sP.x.probability ω) :=
    Cell.retained_tail_floor hSF wP hCcut.le hKenergy hq hω hHtail
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hSF.1 (-θ)) _).le
      (hfloorF (sP.x.site ω)) (by convert htailguard using 1 <;> ring)
  have hretCut (j) (hj : 0 < wP.currentProb j) : wP.retained j =
      Cell.cutClass B'.R (F.localSystem j.1) LinearIsometry.id (shift j.1) (off j.1)
        (fun q => geometricVelocity SF r 0 j.1 q) ((M j.1).whole (F.preparedMassCap j))
        (F.preparedSizeLevel j) b.val := by
    rw [hprepared j hj]
    rfl
  have hsatP : (T.rootBound + β * SF.t - 65536 * a) * SF.ℓ ≤ sP.x.score γ := by
    have hh := hdefP
    change T.rootBound + β * SF.t - sP.x.score γ / SF.ℓ ≤ 512 * (128 * a) at hh
    apply (le_div_iff₀ hellF).mp
    linarith only [hh]
  have hl2 : 0 ≤ Real.log 2 / SF.ℓ := div_nonneg (Real.log_nonneg (by norm_num)) hellF.le
  have hrep := hrepay SF T.aperture Ω sP.x r h F RP prep wP M F.preparedMassCap
    P Wt sP.coarse sP.fine sP.index sP.anchor sP.vcenter sP.xcenter
    (fun _ => LinearIsometry.id) shift off (fun j q => geometricVelocity SF r 0 j q)
    F.preparedSizeLevel b.val θ Cin kf _ T.rootBound β (65536 * a) (2 * a)
    hSF hr (by rw [htF]; dsimp [r]; ring) hh hq hξ
    (fun j => Cell.localSystem_lam_ge_two F hSF j hloglam) F.window_support
    (lt_min (hsmall' 10) he1) (by linarith only [hh.le, hl2])
    (by have hHPhi := hSF.2.2.2.2.1; rw [htF]; nlinarith only [hHPhi, ht.le, hlogh, hh1, hHhiB])
    (by have hhp : 1 ≤ SF.HP := hHP; rw [htF]; linarith only [hh1, htmax, hhp])
    hθ (by linarith only [hθh, hh.le]) heT₀ (by linarith only [hCin])
    hisoSource hbufP hretCut htailfloor sP.index_injective sP.absolute_bin sP.geometry sP.credit
    hsatP hbench
  have hwinner1 : 0 < (Cell.winnerCount Cin 1 : ℝ) := by
    dsimp [Cell.winnerCount]
    positivity
  have hwinner : Cell.winnerCount Cin (F.preparedTagCount nm ng) =
      Cell.winnerCount Cin 1 * F.preparedTagCount nm ng := by
    simp only [Cell.winnerCount, mul_one]
  have hnatCost : (3 * Real.log (4 * 1) +
      Real.log (Cell.winnerCount Cin (F.preparedTagCount nm ng) : ℝ) +
      Cell.natConst B'.R Cin B'.J Cco γ) / SF.ℓ ≤ 2 * a := by
    have hc := hconst SF.ε hSF.1 (lt_min (hsmall' 14) he1)
    change L / SF.ℓ < a at hc
    rw [hwinner, Nat.cast_mul, Real.log_mul hwinner1.ne' hqreal.ne']
    have heq : (3 * Real.log (4 * 1) + (Real.log (Cell.winnerCount Cin 1 : ℝ) +
        Real.log (F.preparedTagCount nm ng : ℝ)) + Cell.natConst B'.R Cin B'.J Cco γ) / SF.ℓ =
        L / SF.ℓ + Real.log (F.preparedTagCount nm ng : ℝ) / SF.ℓ := by dsimp [L]; ring
    rw [heq]
    linarith only [hc, hlogq, hlogTola, ha.le]
  have hlog2a : Real.log 2 / SF.ℓ ≤ a := by
    have hb : (3 / 2 : ℝ) * Real.log 2 / SF.ℓ =
        (3 / 2 : ℝ) * (Real.log 2 / SF.ℓ) := by ring
    rw [hb] at hbinary
    linarith only [hbinary, hl2]
  have hgain : kf + (4 * β - 2 * γ) * h - ε ≤ (b.val : ℝ) * Real.log 2 / SF.ℓ := by
    have hscorecost := hloss.2.1
    have hmesha : ξ ≤ a := by dsimp [ξ]; linarith only [ha.le]
    have hkappa : κ = ε / 10000 := rfl
    linarith only [hrep, hscorecost, hmesha, hnatCost, hlog2a, haε, hθε, hkappa, hε.le]
  have hdefFinal : U.deficit γ β ≤ outTol := by
    have hdf := hdefU
    have hdfP : (sP.x.toTest T.rootBound).deficit γ β ≤ 65536 * a := by
      nlinarith only [hdefP]
    have hz : ζ = outTol / 8 := rfl
    linarith only [hdf, hdfP, hν₂, haout, hz, hout.le]
  have hsameF : PacketSystem.SameInput T.system SF :=
    ScoreTest.sameInput_restrictPhysicalFloor (s.x.toTest T.rootBound) B
  have hsame : PacketSystem.SameInput T.system U.system :=
    PacketSystem.sameInput_trans hsameF hsameU
  refine ⟨U, hU, ?_, htU, ?_, ?_, hdefFinal, ?_, ?_⟩
  · rw [PacketSystem.ε_of_sameInput hsame]
    exact heReq
  · rw [PacketSystem.HP_of_sameInput hsame]
    exact hHP
  · rw [hKU, PacketSystem.rootLevel_of_sameInput hsame]
    exact hcan
  · intro O j hj
    rw [PacketSystem.HP_of_sameInput hsameU]
    exact hshapeU O j hj
  · apply Or.inr
    apply hcreditU.mono hU
    have hround : Real.log 2 / SF.ℓ ≤ outTol := by linarith only [hlog2, hθout, hout.le]
    nlinarith only [hgain, hround]

end Submission.Obl.br3_critical_packet_forced_root_reduction
