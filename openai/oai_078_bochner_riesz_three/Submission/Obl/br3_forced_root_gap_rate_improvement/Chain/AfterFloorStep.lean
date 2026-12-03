import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.AfterFloorStatement
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NativeMeanCount
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Prewinner
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.PreparedNearCurrent
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.IncomingOnLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.StepScales
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.StepPrecision
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedFromMean
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCost
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentSourcePopulation
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.UniformForced
import Submission.Obl.br3_critical_packet_forced_root_reduction.Precision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open Cut
open Submission.Lib.BR3PacketFinite.Information

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The uniform physical continuation after imposing the original
energy floor. All analytic classes and precision thresholds precede the
system, sample, keys, base bin and numerical winners. -/
theorem uniform_after_floor_continuation {γ β α κ h t ε outTol ν : ℝ}
    (hH : MovingCoherence) (htransport : PositiveTransport) (hG : PacketGrowth γ β)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : γ / 2 < β)
    (hα : 0 < α) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hh : 0 < h)
    (hε : 0 < ε) (hεh : ε ≤ (4 * β - 2 * γ) * h / 2) (hεcap : ε ≤ 2 * h)
    (hout : 0 < outTol) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hνh : 100 * ν ≤ h) (hνε : 1000 * ν ≤ ε)
    (hνout : 100 * ν ≤ outTol * (ε / (4 * h)))
    (hνdepth : 10000 * ν ≤ depthSelectionTolerance hγ hγ1 hβ hG htransport
      hα hκ hκ3 hh hh (by norm_num : (0 : ℝ) < 1 / 16))
    (hνaspect : 100000 * ν ≤ γ * α) (hhaspect : h ≤ γ * α / 40000)
    (htime : 2 * h < t - 2 * h) (hearly : t ≤ min α (κ / 4)) (ht1 : t ≤ 1) :
    AfterFloorContinuation γ β α κ h t ε outTol ν := by
  unfold AfterFloorContinuation
  classical
  let ξ := ν / 1000
  let η := ν / 100
  let lam := ν / 100
  let θ := ν / 10000
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθh : θ ≤ h := by dsimp [θ]; linarith only [hνh, hν]
  have hlamh : lam ≤ h := by dsimp [lam]; linarith only [hνh, hν]
  have h2lam : lam + lam ≤ α / 4 := by
    dsimp only [lam]
    nlinarith only [hνh, hhaspect, hγ1, hα, hν]
  have hstartmargin : 40 * h + 4 * η < 2 * γ * (α / 4) := by
    dsimp only [η]
    nlinarith only [hhaspect, hνaspect, hγ, hα]
  obtain ⟨δ₀, hδ₀, Hpre⟩ := exists_prewinner_preparation hG
    (compositionRelHighFloorContract htransport hγ hγ1) hγ.le hγ1.le hβ hκ hκ3 hα
    hh hη hlam hlamh h2lam hstartmargin hh hν
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδδ₀ hδν B hB Cin hCin hτH
  let floorPower := 4 * B.Hhi + 4
  have hHhi : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  have hfloorPower : 0 < floorPower := by dsimp [floorPower]; positivity
  let P := (floorPower / 2 + ξ + 1) / (2 * h) + 1
  have hP : 0 < P := by dsimp only [P]; positivity
  have hpower : floorPower / 2 + ξ + 1 ≤ (2 * h) * P := by
    dsimp only [P]
    have he : (2 * h) ≠ 0 := by positivity
    field_simp
    nlinarith only [hh]
  obtain ⟨B', C, Q, E, Kenergy, εF, H, hB', hC, hQ, hE, hKenergy, hHbounds, hεF, HF⟩ :=
    uniform_prepared_base_families B hB (2 * h) (by positivity) hτH floorPower ξ P γ η
      hξ hP hη hpower hγ.le hγ1.le
  let Bₑ := geometricEarlierBounds B B' h
  have hBₑ : Bₑ.Valid := valid_geometricEarlierBounds hB hh
  let R' := B'.R
  have hR' : 0 ≤ R' := by dsimp [R']; linarith only [hB'.2.2.2.2.1]
  let Cn := 2 * R' + 1
  let Cb := 256 * Cn + 1
  have hCn : 0 < Cn := by dsimp [Cn]; positivity
  have hCb : 1 ≤ Cb := by dsimp [Cb]; linarith only [hCn]
  have hCbN : 256 * (2 * R' + 1) ≤ Cb := by dsimp [Cb, Cn]; linarith
  have hCbR : 2 * R' + 1 ≤ Cb := by dsimp [Cb, Cn]; linarith only [hR']
  let Hbar := B'.Hhi / 2
  let nm := preparedMassBinCount B' E ξ
  let ng := preparedCapBinCount B' Q ξ
  have hnm : 0 < nm := by dsimp only [nm, preparedMassBinCount]; omega
  have hng : 0 < ng := by dsimp only [ng, preparedCapBinCount]; omega
  let A := FiniteCut.CodedAssignedDepthMark Hbar ξ
  letI : Nonempty A := by
    dsimp only [A, FiniteCut.CodedAssignedDepthMark, FiniteCut.AssignedDepthMark]
    exact ⟨(⟨0, by norm_num⟩, ((⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩), false))⟩
  obtain ⟨εPre, hεPre, HPre⟩ := Hpre δ hδ hδδ₀ B hB Cb hCb ν hν
  obtain ⟨εCost, hεCost, HCost⟩ := uniform_prepared_cost_precision B' hB' C Q hC hQ nm ng
    hnm hng A hξ.le hν (by dsimp [ξ]; linarith)
  let εCand := currentCandidatePrecision B' hB' (C * Kenergy) (mul_nonneg hC.le hKenergy)
    floorPower θ hθ
  have hεCand : 0 < εCand := currentCandidatePrecision_pos B' hB' _ _ _ _ _
  let εAlign := preparedAlignmentPrecision B' hB' hR' hh hν
  have hεAlign : 0 < εAlign := preparedAlignmentPrecision_pos B' hB' hR' hh hν
  let εEarlyFloor := currentEarlierFloorPrecision B' hB' floorPower C
  have hεEarlyFloor : 0 < εEarlyFloor := currentEarlierFloorPrecision_pos B' hB' _ _
  let εDepth := depthSelectionPrecision hγ hγ1 hβ hG htransport hα hκ hκ3 hh hh
    (by norm_num : (0 : ℝ) < 1 / 16) Bₑ hBₑ (floorPower + 2 * B'.Hhi + ξ + 4)
  have hεDepth : 0 < εDepth := depthSelectionPrecision_pos hγ hγ1 hβ hG htransport
    hα hκ hκ3 hh hh (by norm_num : (0 : ℝ) < 1 / 16) Bₑ hBₑ _
  let εGrowth := GeometricCutFamily.preparedGrowthPrecision hG B' Bₑ hB' hBₑ hν
  have hεGrowth : 0 < εGrowth := GeometricCutFamily.preparedGrowthPrecision_pos hG B' Bₑ hB' hBₑ hν
  let εNominal := nominalBufferPrecision hG B hB ν hν
  have hεNominal : 0 < εNominal := nominalBufferPrecision_pos hG B hB ν hν
  let Fiber := preparedFiberConstant hH B' hB' R' (le_refl _) hR'
  let Ca := preparedCoherenceConstant hH B' hB' R' (le_refl _) hR'
  let Kc := (8 / 3 : ℝ) ^ 2 * (128 * (B.Hhi / (2 * η) + 2) / 9)
  obtain ⟨εScalar, hεScalar, hεScalar1, HScalar⟩ :=
    exists_step_precision (Fiber := Fiber) (Ca := Ca) (Cn := Cn) (Cs := Cin) (Kc := Kc)
      hν hν1 hh hR' hθ.le (by dsimp [θ]; linarith) hout B' hB' C Q hC hQ nm ng hnm hng A
  obtain ⟨εIn, hεIn, HIn⟩ := exists_const_le_log
    (c := incomingConst Cin (512 * (2 * R' + 1)) (256 * (2 * R' + 1))) hν
  let εBefore := nativeSigmaPrecision htransport B' hB' hγ hγ1 hν hR'
  have hεBefore : 0 < εBefore := nativeSigmaPrecision_pos htransport B' hB' hγ hγ1 hν hR'
  let thresholds : Fin 12 → ℝ := ![εF, εPre, εCost, εCand, εAlign, εEarlyFloor,
    εDepth, εGrowth, εScalar, εIn, εBefore, εNominal]
  have hthresholds : ∀ j, 0 < thresholds j := by
    intro j
    fin_cases j <;> simp only [thresholds, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_fin_one] <;> assumption
  obtain ⟨ε₀, hε₀, Hthresholds⟩ :=
    Submission.Obl.br3_critical_packet_forced_root_reduction.exists_common_precision thresholds hthresholds
  refine ⟨Bₑ, Cb, ε₀, hBₑ, hCb, hε₀, ?_⟩
  intro T hT hsmall ht hcan hgap hfloor hdef kin a hkin ha haν Ω _ _ _ _ x hphys Key _ key fine hpoint hgeo
  have hs := Hthresholds T.system.ε hsmall
  have hS := hT.1
  have hell := PacketSystem.logPrecision_pos hS
  have hε1 := hS.2.1
  have hr : 0 ≤ T.system.t - 2 * h := by rw [ht]; linarith only [htime, hh]
  obtain ⟨L⟩ := HF T.system hS (hs 0) (ScoreTest.energy_pos hT) hfloor (T.system.t - 2 * h) hr
    (by linarith only [hh] : 2 * h ≤ T.system.t - (T.system.t - 2 * h))
  have hHbar (n : PreparedBaseBin T.system η) (j : GeometricIndex T.system
      (T.system.t - 2 * h) ((n.val : ℝ) * η)) : ((L n).family.localSystem j).HP / 2 ≤ Hbar :=
    div_le_div_of_nonneg_right ((L n).family.valid j).2.2.2.2.1 (by norm_num)
  let bound := fun (n : PreparedBaseBin T.system η) =>
    (L n).family.le_preparedPopulationBound hS hC hQ
  let off := fun (n : PreparedBaseBin T.system η)
    (_ : GeometricIndex T.system (T.system.t - 2 * h) ((n.val : ℝ) * η)) (_ : Fin 4) => (0 : ℝ)
  obtain ⟨y, n, jout, Mbuf, predict, shift, coding, R, ⟨W⟩, hysite, hylabel, hn,
      hdy, hsup, hcredit⟩ :=
    HPre T hT (hs 1) (by rw [ht]; linarith only [htime, hh]) (by rwa [ht]) hcan hgap hdef
      Ω x hphys key fine kin a hpoint L hfloor hξ hHbar bound hθh hR' hCbR off
  let F := (L n).family
  let M := (L n).classes
  let G := (L n).assigned
  have hCost := HCost T.system.ε hS.1 (lt_min (hs 2) hε1)
  have hScalar := HScalar T.system.ε hS.1 (hs 8)
  have hlog : Real.log 2 / T.system.ℓ ≤ ν := (div_le_iff₀ hell).mpr hScalar.2.2.2.1
  have hydef : (y.toTest T.rootBound).deficit γ β ≤ 8 * ν := by
    apply hdy.trans
    have hlog' : (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ ≤ (3 / 2 : ℝ) * ν := by
      rw [mul_div_assoc]
      linarith only [hlog]
    have hνt : ν * T.system.t ≤ ν := by
      have ht' : T.system.t ≤ 1 := ht.trans_le ht1
      nlinarith only [ht', hν]
    linarith only [hδν, hlog', hνt, hν]

  rcases hCost with ⟨hqpos, hqbound, hrooterr, hscoreerr, hearliererr⟩
  rcases hScalar with ⟨haligncost, hcohcost, hcapcost, hlogcost, hlogoutcost,
    hlogqcost, hqν, hq1, hCincost, hKccost⟩
  have hbbase (ω : Ω) (hω : 0 < y.probability ω) :
      (n.val : ℝ) * η ≤ (T.aperture (y.label ω)).b := by
    rw [hylabel]
    exact (hsup ω hω).2.1
  have hyshape (ω : Ω) (hω : 0 < y.probability ω) :
      (T.aperture (y.label ω)).b ≤ (n.val : ℝ) * η + η ∧
      (T.system.HP - T.system.t) / 2 - ν ≤ (T.aperture (y.label ω)).a ∧
      α / 4 ≤ (T.aperture (y.label ω)).a - (T.aperture (y.label ω)).b := by
    rw [hylabel]
    obtain ⟨_, _, hb, ha, _, hab, _, _, _⟩ := hsup ω hω
    refine ⟨hb, ?_, hab⟩
    dsimp only [lam] at ha
    linarith only [ha, hν]
  have hyfloor (ω : Ω) (_ : 0 < y.probability ω) :
      T.system.ε ^ floorPower * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass (y.site ω) := hfloor _
  have hnominal (ω : Ω) (hω : 0 < y.probability ω) :
      let geo := geometricTag T.system (T.system.t - 2 * h) ((n.val : ℝ) * η) (y.site ω)
      LocalStrip.Buffered (F.localSystem geo) (64 * ((2 * R' + 1) * (F.localSystem geo).ρt))
        (shift geo) (off n geo)
        (geometricSite T.system (T.system.t - 2 * h) ((n.val : ℝ) * η) geo (y.site ω)) := by
    rw [hysite]
    exact (hsup ω hω).2.2.2.2.2.2.2.2
  have hbuffer (ω : Ω) (hω : 0 < y.probability ω) (z : L.SourceIndex)
      (hz : L.Possible Cb ((T.system.HP - T.system.t) / 2) h θ (y.site ω) z) :
      Mbuf.source z = Mbuf.output (y.site ω) := by
    rw [hysite] at hz ⊢
    exact (hsup ω hω).2.2.2.2.2.2.1 z hz
  have hpredict (ω : Ω) (hω : 0 < y.probability ω) :
      |(apertureFrame (T.aperture (y.label ω)) /
        predict (PacketSystem.bufferedKey T.system Cb (T.system.t - 2 * h)
          ((T.system.HP - T.system.t) / 2) jout (T.system.c (y.site ω))
          (T.system.W (y.site ω)) (T.system.Y (y.site ω)))).im| ≤ T.system.ε ^ (4 * h) := by
    rw [hylabel, hysite]
    exact (hsup ω hω).2.2.2.2.2.2.2.1
  have hbstar := preparedBaseBin_bounds hS hη n
  have hrt : T.system.t - 2 * h ≤ T.system.t := by linarith only [hh]
  obtain ⟨colorFin, hearlier⟩ := F.exists_earlierSystem_inClass hB hB' hS hh
    (by rw [ht]; linarith only [htime, hh]) hrt hbstar.1 hbstar.2
  let color := fun i => (colorFin i).val
  have htT1 : T.system.t ≤ 1 := by rw [ht]; exact ht1
  have hpointcost : 11 * h + 14 * ν + 3 * ξ ≤ γ * α / 4 := by
    dsimp only [ξ]
    linarith only [hhaspect, hνaspect, hν]
  have hmasscost : 2 * (1 / 16 : ℝ) + 24 * (8 * ν + 5 * ν) / (γ * α) ≤ 1 / 4 := by
    have H : 24 * (8 * ν + 5 * ν) / (γ * α) ≤ 1 / 8 :=
      (div_le_iff₀ (mul_pos hγ hα)).mpr (by linarith only [hνaspect, hν])
    linarith only [H]
  let uc := (8 / 3 : ℝ) * (T.system.ε ^ (kin - (a + ν)) *
    (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9))
  have huc : 0 ≤ uc := by
    have he := Real.rpow_nonneg hS.1.le (kin - (a + ν))
    dsimp only [uc]
    positivity
  obtain ⟨event, hdec, hE, W', hwin, hmass, hzdef, hzsup, hznear, hzcredit⟩ :=
    exists_prepared_near_current hH hG htransport hγ hγ1 hβ hα hκ hκ3 hν L n hS hB hB' hC
      hKenergy (le_refl _) hR' hθ hθh hCbN (by ring) (hs 3) (hHbar n) hξ coding predict
      (bound n) W hqbound hyfloor hnominal Mbuf hbuffer hpredict hh hr hh
      (by norm_num : (0 : ℝ) < 1 / 16) hη (by dsimp [η]; linarith)
      (by nlinarith only [hhaspect, hνh, hγ1, hα, hν])
      (by rw [ht]; linarith only [htime, hh]) (by rwa [ht]) htT1 hT.2.1 hcan hgap hn hbbase hyshape
      (lt_min (hs 4) hε1) (hs 5) color hBₑ hearlier (hs 6) (hs 7) (hs 11)
      hrooterr hscoreerr hearliererr (by linarith only [hνdepth, hν]) haligncost hpointcost hmasscost
      hydef hlog key fine huc hcredit
  letI : DecidablePred event := hdec
  let z := y.condition event hE
  have hzsite : z.site = x.site := hysite
  have hzlabel : z.label = x.label := hylabel
  have hzold (ω : Ω) (hω : 0 < z.probability ω) : 0 < x.probability ω :=
    (hsup ω (hzsup ω hω)).1
  have hguards := prepared_truncation_alignment L n hS hB' hC.le hKenergy (le_refl _) hR' hθ hθh
    hCbN (by ring) (hs 3) (hHbar n) hξ coding predict (bound n) W' hqbound
    (fun ω _ => hfloor _) (fun ω hω => hnominal ω (hzsup ω hω)) Mbuf
    (fun ω hω => hbuffer ω (hzsup ω hω)) (fun ω hω => hpredict ω (hzsup ω hω))
  have HB := F.prepared_composition_budget (x := z) M G (hHbar n) hξ coding predict h (bound n)
    hG hB' hS hγ.le hγ1.le hν hr hbstar.1 hrt hbstar.2 htT1 hC hT.2.1
    color hBₑ hearlier (hs 7) (fun ω hω => hbbase ω (hzsup ω hω)) W'
    hrooterr hscoreerr hearliererr

  have hpop (j : F.CodedPreparedIndex nm ng Hbar ξ) :
      Nonempty (Fin (winningSystem (F.localSystem j.1)
        (F.preparedPartition M (F.codedAssignedMarks M G (hHbar n) hξ coding predict h)
          (F.nativeSourceCoarse (2 * R' + 1) shift (off n))
          (F.physicalSourceFine Cb ((T.system.HP - T.system.t) / 2) jout predict) (bound n) j.1) j.2).n) :=
    F.local_source_nonempty_of_physical_floor hS.1 (ScoreTest.energy_pos hT) hfloor j.1
  have hzdepth (ω : Ω) (hω : 0 < z.probability ω) :
      (T.system.HP - T.system.t) / 2 - 2 * lam ≤ (T.aperture (z.label ω)).a := by
    rw [hzlabel]
    exact (hsup ω (hzsup ω hω)).2.2.2.1
  have hbu : (n.val : ℝ) * η ≤ (T.system.HP - T.system.t) / 2 - h := by
    obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => z.nonneg ω)).mp
      (show (0 : ℝ) < ∑ ω, z.probability ω by rw [z.total]; norm_num)
    have hb := hbbase ω (hzsup ω hω)
    have hab := (hyshape ω (hzsup ω hω)).2.2
    have haU := (z.support ω hω).1.2.2
    change (T.aperture (y.label ω)).a ≤ (T.system.HP - T.system.t) / 2 at haU
    have hhα : h ≤ α / 4 := by nlinarith only [hhaspect, hγ1, hα, hh]
    linarith only [hb, hab, haU, hhα]
  have hNb : ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) ≤
      B.Hhi / (2 * η) + 2 := by
    have hu : 0 ≤ (T.system.HP - T.system.t) / 2 := by linarith only [hS.2.2.2.2.2.2.1]
    have ht0 : 0 ≤ T.system.t := by rw [ht]; linarith only [htime, hh]
    have hHhiT : T.system.HP ≤ B.Hhi := hS.2.2.2.2.1
    have huB : (T.system.HP - T.system.t) / 2 ≤ B.Hhi / 2 := by linarith only [hHhiT, ht0]
    have hf := Nat.floor_le (div_nonneg hu hη.le)
    have hd := div_le_div_of_nonneg_right huB hη.le
    have heq : (B.Hhi / 2) / η = B.Hhi / (2 * η) := by ring
    rw [heq] at hd
    linarith only [hf, hd]
  have hratio : (8 / 3 : ℝ) * uc ≤ T.system.ε ^ (kin - 4 * ν) := by
    have hp : 0 ≤ T.system.ε ^ (kin - (a + ν)) := Real.rpow_nonneg hS.1.le _
    have hconst : (8 / 3 : ℝ) ^ 2 *
        (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9) ≤ Kc := by
      dsimp only [Kc]
      linarith only [hNb]
    calc
      (8 / 3 : ℝ) * uc =
        ((8 / 3 : ℝ) ^ 2 * (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9)) *
          T.system.ε ^ (kin - (a + ν)) := by dsimp only [uc]; ring
      _ ≤ Kc * T.system.ε ^ (kin - (a + ν)) := mul_le_mul_of_nonneg_right hconst hp
      _ ≤ T.system.ε ^ (-ν) * T.system.ε ^ (kin - (a + ν)) :=
        mul_le_mul_of_nonneg_right hKccost hp
      _ = T.system.ε ^ (kin - (a + 2 * ν)) := by
        rw [← Real.rpow_add hS.1]
        congr 1
        ring
      _ ≤ T.system.ε ^ (kin - 4 * ν) :=
        Real.rpow_le_rpow_of_exponent_ge hS.1 hε1.le (by linarith only [haν])
  have hpoint4 (ω : Ω) (hω : 0 < z.probability ω) :
      fiberMass z.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
        T.system.ε ^ (kin - 4 * ν) * fiberMass z.probability key (key ω) := by
    apply (hzcredit ω hω).trans
    apply mul_le_mul_of_nonneg_right hratio
    unfold fiberMass
    exact Finset.sum_nonneg (fun v _ => by split_ifs <;> first | exact z.nonneg v | exact le_rfl)

  have hlamν : 2 * lam ≤ ν := by dsimp only [lam]; linarith only [hν]
  have hlamh2 : 2 * lam ≤ h := by dsimp only [lam]; linarith only [hνh, hν]
  have hην : η ≤ (2 * lam) / 2 := by dsimp only [η, lam]; linarith
  have hθν : θ ≤ ν / 8 := by dsimp only [θ]; linarith only [hν]
  have hzshape (ω : Ω) (hω : 0 < z.probability ω) :
      (T.aperture (z.label ω)).b ≤ (n.val : ℝ) * η + η ∧
      (T.system.HP - T.system.t) / 2 - 2 * lam ≤ (T.aperture (z.label ω)).a :=
    ⟨(hyshape ω (hzsup ω hω)).1, hzdepth ω hω⟩
  let Ecoh := 3 * Real.log (2 * LocalStrip.radiusCount T.system.ε θ R' + 1 : ℕ) +
    (2 * lam) * T.system.ℓ + Real.log 13 + (3 / 2 : ℝ) * (Real.log 4 + Real.log Ca)
  have hEcoh : Ecoh / T.system.ℓ ≤ 3 * ν := by
    apply (div_le_iff₀ hell).mpr
    have he := mul_le_mul_of_nonneg_right hlamν hell.le
    change 3 * Real.log (2 * LocalStrip.radiusCount T.system.ε θ R' + 1 : ℕ) + ν * T.system.ℓ +
      Real.log 13 + (3 / 2 : ℝ) * (Real.log 4 + Real.log Ca) ≤ 3 * ν * T.system.ℓ at hcohcost
    dsimp only [Ecoh]
    linarith only [hcohcost, he]
  let km := ∑ j, W'.currentProb j *
    ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
      (Real.log 2 / T.system.ℓ)
  let delta := (z.toTest T.rootBound).deficit γ β
  have hmean : kin + (4 * β - 2 * γ) * h - ε / 2 ≤ km := by
    rcases hgeo with hzero | hgeom
    · have Hmean := prepared_native_mean_count_initial htransport hH hB' hγ hγ1 hν
        (le_refl _) hR' hS (lt_min (hs 10) hε1) F M G (hHbar n) hξ coding predict h (bound n)
        hn W' hh.le (by positivity : 0 ≤ 2 * lam) hη.le hην hlamh2 hθ.le hθh hθν (by ring)
        hbu hzshape hpop HB.1 HB.2.1 (fun j hj => (hguards j hj).1) (fun j hj => (hguards j hj).2)
      dsimp only at Hmean
      change 0 + (4 * β - 2 * γ) * h -
        (2 * delta + 6 * ν + 2 * (Ecoh / T.system.ℓ) + 2 * ξ + 2 * ν +
          2 * (2 * lam) + 0 + Real.log 2 / T.system.ℓ) ≤ km at Hmean
      have Hloss := step_mean_loss_le hν.le hνε hzdef hEcoh
        (show ξ ≤ ν / 1000 from le_rfl) (show (0 : ℝ) ≤ 13 * ν by positivity) hlog
      change 2 * delta + 6 * ν + 2 * (Ecoh / T.system.ℓ) + 2 * ξ + 2 * ν + 2 * ν +
        0 + Real.log 2 / T.system.ℓ ≤ ε / 2 at Hloss
      linarith only [Hmean, Hloss, hlamν, hzero]
    · obtain ⟨I₀⟩ := hgeom
      let Iz := I₀.restrict_to hzsite hzlabel hzold
      let Ntag := ⌈Cin * T.system.ε ^ (-a)⌉₊
      have hCin0 : 0 < Cin := by linarith only [hCin]
      have hNtag : 0 < Ntag := Nat.ceil_pos.mpr
        (mul_pos hCin0 (Real.rpow_pos_of_pos hS.1 _))
      have htag (ω₀ : Ω) : ((Finset.univ.filter fun ω => 0 < z.probability ω ∧
          Iz.keyGeo (key ω) = Iz.keyGeo (key ω₀)).image key).card ≤ Ntag := by
        exact_mod_cast (Iz.tags ω₀).trans (Nat.le_ceil _)
      have hNt : (Ntag : ℝ) ≤ T.system.ε ^ (-(3 * ν)) :=
        ceil_le_rpow_three hS.1 hε1.le hCin0.le ha haν hCincost
      have hp (ω : Ω) (hω : 0 < z.probability ω) :
          fiberMass z.probability
            (fun v => (normalBin (Iz.frame (key v)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
              (T.system.W (z.site v)), key v))
            (normalBin (Iz.frame (key ω)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
              (T.system.W (z.site ω)), key ω) ≤
          T.system.ε ^ (kin - 4 * ν) * fiberMass z.probability key (key ω) := by
        simpa only [Iz.fine_eq] using hpoint4 ω hω
      have Hmean := prepared_native_mean_count htransport hH hB' hγ hγ1 hν
        (le_refl _) hR' hS (lt_min (hs 10) hε1) F M G (hHbar n) hξ coding predict h (bound n)
        hn W' hh.le (by positivity : 0 ≤ 2 * lam) hη.le hην hlamh2 hθ.le hθh hθν (by ring)
        hbu hzshape hpop HB.1 HB.2.1 (fun j hj => (hguards j hj).1) (fun j hj => (hguards j hj).2)
        hT.2.1 hr hbstar.1 hqpos Iz.shift key Iz.keyGeo Iz.frame hCin hNtag Iz.unit
        Iz.geometric Iz.angle htag hp hNt hqν (HIn T.system.ε hS.1 (hs 9))
      dsimp only at Hmean
      change kin + (4 * β - 2 * γ) * h -
        (2 * delta + 6 * ν + 2 * (Ecoh / T.system.ℓ) + 2 * ξ + 2 * ν + 2 * (2 * lam) +
          (4 * ν + 2 * lam + 2 * (3 * ν) + ν + 12 * θ + ν) + Real.log 2 / T.system.ℓ) ≤ km at Hmean
      have heI : 4 * ν + 2 * lam + 2 * (3 * ν) + ν + 12 * θ + ν ≤ 13 * ν := by
        dsimp only [lam, θ]
        linarith only [hν]
      have Hloss := step_mean_loss_le hν.le hνε hzdef hEcoh
        (show ξ ≤ ν / 1000 from le_rfl) heI hlog
      change 2 * delta + 6 * ν + 2 * (Ecoh / T.system.ℓ) + 2 * ξ + 2 * ν + 2 * ν +
        (4 * ν + 2 * lam + 2 * (3 * ν) + ν + 12 * θ + ν) + Real.log 2 / T.system.ℓ ≤ ε / 2 at Hloss
      linarith only [Hmean, Hloss, hlamν]
  let kout := kin + (4 * β - 2 * γ) * h - ε
  have hkout : 0 ≤ kout := by dsimp only [kout]; linarith only [hεh, hkin, hε]
  have hρ : 0 < ε / (4 * h) := div_pos hε (by positivity)
  have hρ1 : ε / (4 * h) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4 * h)).mpr (by linarith only [hεcap, hh])
  have hfinal : (3 / 2 : ℝ) *
      ((30 * ν + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ + ν * T.system.t) /
        ((ε / 2) / (2 * h)) + 5 * ν) - ν ≤ outTol := by
    have heq : (ε / 2) / (2 * h) = ε / (4 * h) := by ring
    rw [heq, mul_div_assoc]
    exact step_outgoing_deficit_le hν hρ hρ1 hout hνout hlog htT1
  obtain ⟨U, hU, hsame, htimeU, hKU, hdU, hcU⟩ :=
    F.exists_prepared_outgoing_of_mean (x := z) M G (hHbar n) hξ coding predict h (bound n)
      (δ := ε / 2) (D0 := 30 * ν) (kout := kout)
      hG hB hB' hS hγ.le hγ1.le hν hh hCn hCb hn hr hbstar.1 (by ring) hbstar.2 htT1
      rfl hC hT.2.1 color hBₑ hearlier (hs 7) (hs 11)
      (fun ω hω => hbbase ω (hzsup ω hω)) hkout (by positivity) (by positivity) hout.le
      ((div_le_iff₀ hell).mpr hcapcost) ((div_le_iff₀ hell).mpr hlogoutcost) hzdef hfinal W'
      hrooterr hscoreerr hearliererr hznear (by
        have H : kout + ε / 2 ≤ km := by dsimp only [kout]; linarith only [hmean]
        simpa only [km, mul_assoc] using H)
  refine ⟨U, hU, hsame, ?_, hKU, hdU, hcU⟩
  rw [htimeU, ht]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
