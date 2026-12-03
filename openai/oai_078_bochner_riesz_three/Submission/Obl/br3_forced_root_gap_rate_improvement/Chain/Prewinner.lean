import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.FloorStart
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NominalBuffer
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCodedDepths
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedSourceMenu
import Submission.Obl.br3_forced_root_gap_rate_improvement.BufferedPredictor

/-!
# The pre-winner preparation of a chain step

On a chain state's test `T` (time `t`, cut `r = t - 2h`) and an actual law `x` of it, with the
simultaneous pre-winner families `L` of all base bins (chosen before any physical buffer or
predictor) and an all-row physical floor:

1. `exists_prepared_start_native` with the possible canonical points `L.Possible` selects the base
   bin `n` (`b₀ = n η`), the physical buffer `Mbuf` over `L`'s source points, a finite label
   predictor and an event, retaining the raw incoming credit;
2. the finite predictor extends to a unit predictor of every physical key (`predictedNormal`);
3. `exists_nominal_buffered_current` selects the second (nominal) grid shift and a good event;
4. `exists_sourceCoding` codes the physical source keys of the selected family;
5. `exists_prepared_current` builds the refinement `R` and the current winners `W` of the full
   coded preparation.

The result is one conditioned law `y2` on the same sample space with the primitive support facts
(shape, physical buffer, physical predictor alignment, nominal buffer), the raw incoming credit and
the deficit, which feed `candidate_mass_bound` and `prepared_predicted_alignment`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- **The pre-winner preparation.** -/
theorem exists_prewinner_preparation {γ β α κ h η : ℝ}
    (hG : PacketGrowth γ β) (hrel : CompositionRelHighFloorContract γ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : γ / 2 < β) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hα : 0 < α)
    (hh : 0 < h) (hη : 0 < η) {lam : ℝ} (hlam : 0 < lam) (hlamh : lam ≤ h)
    (h2lam : lam + lam ≤ α / 4)
    (hmargin : 40 * h + 4 * η < 2 * γ * (α / 4)) {rmin : ℝ} (hrmin : 0 < rmin)
    {ηc : ℝ} (hηc : 0 < ηc) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ (B : ClassBounds) (hB : B.Valid),
      ∀ Cb : ℝ, 1 ≤ Cb → ∀ (ν : ℝ) (hν : 0 < ν), ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ → rmin ≤ T.system.t - 2 * h →
        T.system.t ≤ min α (κ / 4) →
        T.rootBound = PacketSystem.rootLevel T.system γ →
        PacketSystem.RootGap T.system γ α κ → T.deficit γ β ≤ δ →
      ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (x : ExtendedLaw T.system T.aperture Ω), x.physicalTable = T.law →
      ∀ {Key Wt : Type} [DecidableEq Key] [DecidableEq Wt] (key : Ω → Key)
        (fine : Ω → Wt) (kc αc : ℝ),
        (∀ ω, 0 < x.probability ω →
          fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
            T.system.ε ^ (kc - αc) * fiberMass x.probability key (key ω)) →
      ∀ {B' : ClassBounds} {floorPower C Q E Kenergy ξ : ℝ} {H : ℕ → ℝ}
        (L : Cut.PreparedBaseFamilies T.system B B' (T.system.t - 2 * h) floorPower C Q E
          Kenergy γ ξ η H),
        (∀ O, T.system.ε ^ floorPower * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O) →
      ∀ (hξ : 0 < ξ) {Hbar : ℝ}
        (hHbar : ∀ (n : Cut.PreparedBaseBin T.system η) j,
          ((L n).family.localSystem j).HP / 2 ≤ Hbar)
        (bound : ∀ (n : Cut.PreparedBaseBin T.system η) j,
          ((L n).family.localSystem j).n ≤ (L n).family.preparedPopulationBound)
        {θ : ℝ}, θ ≤ h → ∀ {R' : ℝ}, 0 ≤ R' → 2 * R' + 1 ≤ Cb →
      ∀ (off : ∀ n : Cut.PreparedBaseBin T.system η,
          Cut.GeometricIndex T.system (T.system.t - 2 * h) ((n.val : ℝ) * η) → Fin 4 → ℝ),
      ∃ (y2 : ExtendedLaw T.system T.aperture Ω) (n : Cut.PreparedBaseBin T.system η)
        (jout : Fin 16)
        (Mbuf : BufferedMenu T.system L.sourceTime L.sourceVelocity L.sourcePosition Cb
          (T.system.t - 2 * h) ((T.system.HP - T.system.t) / 2) jout)
        (predict : ℝ × (Fin 4 → ℤ) → ℂ)
        (shift : Cut.GeometricIndex T.system (T.system.t - 2 * h) ((n.val : ℝ) * η) → Fin 16)
        (coding : (L n).family.SourceCoding (2 * R' + 1) Cb ((T.system.HP - T.system.t) / 2)
          jout shift (off n))
        (R : (L n).family.CurrentRefinement y2),
        Nonempty ((L n).family.CurrentWinnerData y2 R ((L n).family.preparedPartition
          (L n).classes ((L n).family.codedAssignedMarks (L n).classes (L n).assigned
            (hHbar n) hξ coding predict h)
          ((L n).family.nativeSourceCoarse (2 * R' + 1) shift (off n))
          ((L n).family.physicalSourceFine Cb ((T.system.HP - T.system.t) / 2) jout predict)
          (bound n))) ∧
        y2.site = x.site ∧ y2.label = x.label ∧
        (∀ key, ‖predict key‖ = 1) ∧
        ((y2.toTest T.rootBound).deficit γ β ≤
          (8 / 3 : ℝ) * (1200 * δ / rmin + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ +
            ν * T.system.t)) ∧
        (∀ ω, 0 < y2.probability ω →
          0 < x.probability ω ∧
          (n.val : ℝ) * η ≤ (T.aperture (x.label ω)).b ∧
          (T.aperture (x.label ω)).b ≤ (n.val : ℝ) * η + η ∧
          (T.system.HP - T.system.t) / 2 - 2 * lam ≤ (T.aperture (x.label ω)).a ∧
          (T.aperture (x.label ω)).a ≤ (T.system.HP - T.system.t) / 2 ∧
          α / 4 ≤ (T.aperture (x.label ω)).a - (T.aperture (x.label ω)).b ∧
          (∀ z, L.Possible Cb ((T.system.HP - T.system.t) / 2) h θ (x.site ω) z →
            Mbuf.source z = Mbuf.output (x.site ω)) ∧
          |(apertureFrame (T.aperture (x.label ω)) /
            predict (PacketSystem.bufferedKey T.system Cb (T.system.t - 2 * h)
              ((T.system.HP - T.system.t) / 2) jout (T.system.c (x.site ω))
              (T.system.W (x.site ω)) (T.system.Y (x.site ω)))).im| ≤
            T.system.ε ^ (4 * h) ∧
          LocalStrip.Buffered
            ((L n).family.localSystem
              (Cut.geometricTag T.system (T.system.t - 2 * h) ((n.val : ℝ) * η) (x.site ω)))
            (64 * ((2 * R' + 1) * ((L n).family.localSystem
              (Cut.geometricTag T.system (T.system.t - 2 * h) ((n.val : ℝ) * η)
                (x.site ω))).ρt))
            (shift (Cut.geometricTag T.system (T.system.t - 2 * h) ((n.val : ℝ) * η)
              (x.site ω)))
            (off n (Cut.geometricTag T.system (T.system.t - 2 * h) ((n.val : ℝ) * η)
              (x.site ω)))
            (Cut.geometricSite T.system (T.system.t - 2 * h) ((n.val : ℝ) * η)
              (Cut.geometricTag T.system (T.system.t - 2 * h) ((n.val : ℝ) * η) (x.site ω))
              (x.site ω))) ∧
        (∀ ω, 0 < y2.probability ω →
          fiberMass y2.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
            ((8 / 3 : ℝ) * (T.system.ε ^ (kc - (αc + ηc)) *
              (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9))) *
              fiberMass y2.probability key (key ω)) := by
  classical
  obtain ⟨δ₀, hδ₀, Hstart⟩ := exists_prepared_start_native hG hrel hγ0 hγ1 hβ hκ hκ3 hα hh hη
    hlam hlamh h2lam hmargin hrmin hηc
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδδ₀ B hB Cb hCb ν hν
  obtain ⟨εs, hεs, Hs⟩ := Hstart δ hδ hδδ₀ B hB Cb hCb
  refine ⟨min εs (nominalBufferPrecision hG B hB ν hν),
    lt_min hεs (nominalBufferPrecision_pos hG B hB ν hν), ?_⟩
  intro T hT hε hrmin' htα hroot hgap hdef Ω _ _ _ x hphys Key Wt _ _ key fine kc αc hcredit
    B' floorPower C Q E Kenergy ξ H L hfloorAll hξ Hbar hHbar bound θ hθh R' hR' hCbR off
  have hS := hT.1
  have hr0 : 0 ≤ T.system.t - 2 * h := hrmin.le.trans hrmin'
  -- (1) the prepared start, with the possible canonical points of `L`
  obtain ⟨y, jout, b₀, Mb, plabel, Ev, hEvdec, hEv, ⟨n0, hn0, hb₀⟩, hysite, hylabel, hyfloor,
      hmassE, hdefE, hsupE, hcredE⟩ :=
    Hs T hT (hε.trans_le (min_le_left _ _)) hrmin' htα hroot hgap hdef Ω x hphys key fine kc αc
      hcredit L.sourceTime L.sourceVelocity L.sourcePosition
      (fun ω z => L.Possible Cb ((T.system.HP - T.system.t) / 2) h θ (x.site ω) z) hθh
      (fun ω z hz => hz)
  letI : DecidablePred Ev := hEvdec
  -- the selected base bin
  let n : Cut.PreparedBaseBin T.system η := ⟨n0, Nat.lt_succ_of_le hn0⟩
  have hnb : ((n.val : ℝ) * η) = b₀ := hb₀.symm
  set x1 := y.condition Ev hEv with hx1def
  -- (2) the unit predictor of every physical key
  obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < x1.probability ω := by
    by_contra hcon
    push Not at hcon
    have h1 : (∑ ω, x1.probability ω) ≤ 0 := Finset.sum_nonpos (fun ω hω => hcon ω hω)
    linarith [x1.total]
  haveI : Nonempty (Fin Mb.count) := ⟨Mb.output (x.site ω₀)⟩
  set predict : ℝ × (Fin 4 → ℤ) → ℂ := Mb.predictedNormal T.aperture plabel with hpredictdef
  -- (3) the nominal buffer on the started law
  set uc := T.system.ε ^ (kc - (αc + ηc)) *
    (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9) with hucdef
  have huc0 : 0 ≤ uc := by
    have := Real.rpow_nonneg hS.1.le (kc - (αc + ηc))
    positivity
  obtain ⟨shift, ev2, hev2dec, hE2, hmass2, hdef2, hbuf2, hcred2⟩ :=
    exists_nominal_buffered_current hG hB hS (L n).family hν
      (by positivity : (0 : ℝ) < 2 * R' + 1) (hε.trans_le (min_le_right _ _)) hT.2.1 x1 (off n)
      key fine huc0 (fun ω hω => hcredE ω hω)
  letI : DecidablePred ev2 := hev2dec
  set y2 := x1.condition ev2 hE2 with hy2def
  -- (4) the physical source coding of the selected family
  obtain ⟨coding⟩ := (L n).family.exists_sourceCoding hS hr0
    (by positivity : (0 : ℝ) < 2 * R' + 1) hCbR jout shift (off n)
  -- (5) the actual refinement and current winners of the full coded preparation
  have hq : 0 < Fintype.card (FiniteCut.PreparedSliceTag (Cut.preparedMassBinCount B' E ξ)
      (Cut.preparedCapBinCount B' Q ξ) (L n).family.preparedPopulationBound
      (FiniteCut.CodedAssignedDepthMark Hbar ξ)) := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨(((⟨0, ?_⟩, ⟨0, ?_⟩), (⟨0, by norm_num⟩, ((⟨0, Nat.succ_pos _⟩,
      ⟨0, Nat.succ_pos _⟩), true))), (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩))⟩
    · unfold Cut.preparedMassBinCount
      omega
    · unfold Cut.preparedCapBinCount
      omega
  have hsupp2 : ∀ ω, 0 < y2.probability ω →
      0 < x1.probability ω ∧ 0 < y.probability ω ∧ 0 < x.probability ω := by
    intro ω hω
    have h1 := (x1.condition_support ev2 hE2 hω).2
    have h2 := (y.condition_support Ev hEv h1).2
    exact ⟨h1, h2, (hyfloor ω h2).1⟩
  have hlab2 : y2.label = x.label := hylabel
  have hsite2 : y2.site = x.site := hysite
  obtain ⟨R, hW⟩ := (L n).family.exists_prepared_current (L n).classes
    ((L n).family.codedAssignedMarks (L n).classes (L n).assigned (hHbar n) hξ coding predict h)
    ((L n).family.nativeSourceCoarse (2 * R' + 1) shift (off n))
    ((L n).family.physicalSourceFine Cb ((T.system.HP - T.system.t) / 2) jout predict) (bound n)
    hS hr0 (by positivity) (by linarith) y2 hq
    (fun ω hω => by
      have hb := (hsupE ω (hsupp2 ω hω).1).1
      rw [hlab2, hnb]
      exact hb)
    (fun ω _ => by
      rw [hsite2]
      exact hfloorAll _)
  refine ⟨y2, n, jout, Mb, predict, shift, coding, R, hW, hsite2, hlab2,
    fun key => Mb.predictedNormal_unit T.aperture plabel key, ?_, ?_, hcred2⟩
  · -- the deficit
    have hℓ : 0 < T.system.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
    have ht0 : 0 ≤ T.system.t := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hA : 0 ≤ 1200 * δ / rmin + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ + ν * T.system.t := by
      positivity
    have hm : (0 : ℝ) < x1.eventMass ev2 := hE2
    calc ((y2.toTest T.rootBound).deficit γ β)
        ≤ ((x1.toTest T.rootBound).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ +
            ν * T.system.t) / x1.eventMass ev2 := hdef2
      _ ≤ (1200 * δ / rmin + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ + ν * T.system.t) /
            x1.eventMass ev2 := by
          apply div_le_div_of_nonneg_right _ hm.le
          linarith [hdefE]
      _ ≤ (1200 * δ / rmin + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ + ν * T.system.t) /
            (3 / 8) := div_le_div_of_nonneg_left hA (by norm_num) hmass2
      _ = _ := by ring
  · -- the primitive support facts
    intro ω hω
    obtain ⟨h1, -, h3⟩ := hsupp2 ω hω
    obtain ⟨hb1, hb2, ha1, ha2, hab, hbufP, hnear⟩ := hsupE ω h1
    have hbN := hbuf2 ω hω
    dsimp only at hbN
    rw [show x1.site = x.site from hysite] at hbN
    refine ⟨h3, ?_, ?_, ha1, ha2, hab, hbufP, ?_, hbN⟩
    · rw [hnb]
      exact hb1
    · rw [hnb]
      exact hb2
    · rw [hpredictdef, Mb.predictedNormal_output]
      exact hnear.le

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
