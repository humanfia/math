import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.FamilyChannel
import Submission.Obl.transit_gate_passage.Landing

open Complex Filter Topology Metric
open LeanEval.ComplexAnalysis
namespace Submission.Obl.transit_gate_passage

noncomputable def incomingBox (β : ℝ) (q z : ℂ) (xin H : ℝ) (w : ℂ) : Prop :=
  1 + |(-1 / (q * (w - z))).im| < (-1 / (q * (w - z))).re ∧
  xin ≤ (baseIncoming β (q * (w - z))).re ∧
  (baseIncoming β (q * (w - z))).re ≤ xin + 2 ∧
  |(baseIncoming β (q * (w - z))).im| ≤ H

noncomputable def outgoingWindow (β : ℝ) (q z : ℂ) (xout H : ℝ) (w : ℂ) : Prop :=
  1 + |(-1 / (q * (w - z))).im| < -(-1 / (q * (w - z))).re ∧
  xout - 2 ≤ (baseOutgoing β (q * (w - z))).re ∧
  (baseOutgoing β (q * (w - z))).re ≤ xout + 4 ∧
  |(baseOutgoing β (q * (w - z))).im| ≤ H

namespace PreparedFamily
variable {c z q : ℂ} {β : ℝ}

set_option maxHeartbeats 1600000 in
/-- Uniform passage for any prepared simple odd-parabolic family with real iterative residue. -/
theorem passage (p : PreparedFamily c z q β) (hq : q ≠ 0)
    (ρ H H₂ ε : ℝ) (hρ : 0 < ρ) (hH : 0 < H) (_hH₂ : 0 < H₂) (hε : 0 < ε) :
    ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X →
      ∃ δ > 0, ∀ a : ℂ, dist a c < δ →
        (∀ v : ℂ, dist v z < ρ → (Tantibar a)^[5] v ≠ v) →
        |(p.phase a).im| ≤ 0 ∧
        (∀ w, incomingBox β q z xin H w →
          ‖p.coordinate a w - baseIncoming β (q * (w - z))‖ < ε) ∧
        (∀ w, outgoingWindow β q z xout H₂ w →
          ‖p.coordinate a w - (baseOutgoing β (q * (w - z)) - p.phase a)‖ < ε) ∧
        (∀ w, incomingBox β q z xin H w → ∃ N : ℕ,
          (1 + |(-1 / (q * ((Tantibar a)^[10 * N] w - z))).im| <
              -(-1 / (q * ((Tantibar a)^[10 * N] w - z))).re ∧
            xout ≤ (baseOutgoing β (q * ((Tantibar a)^[10 * N] w - z))).re ∧
            (baseOutgoing β (q * ((Tantibar a)^[10 * N] w - z))).re ≤ xout + 3 / 2 ∧
            |(baseOutgoing β (q * ((Tantibar a)^[10 * N] w - z))).im| ≤ H + 0 + 1) ∧
          ∀ n ≤ N + 2,
            ‖p.coordinate a ((Tantibar a)^[10 * n] w) - (p.coordinate a w + (n : ℂ))‖ < ε) := by
  let η := min (ε / 2) (1 / 16)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηeps : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have hηsmall : η ≤ 1 / 16 := min_le_right _ _
  let J := H + |β| * Real.pi
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let L := 8 * (J + 3)
  have hL : 6 ≤ L := by dsimp only [L]; linarith only [hJ]
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hJL : 2 * J < L := by dsimp only [L]; linarith only [hJ]
  have hHL : (H + 1) + η ≤ L / 2 := by
    have hHJ : H ≤ J := le_add_of_nonneg_right (by positivity)
    dsimp only [L]
    linarith only [hHJ, hJ, hηsmall]
  obtain ⟨R, hR, hunit⟩ := p.uniform_unit_disc hq
  obtain ⟨r, hr, hrsmall, hrR, hLr, hnum, herr, hbudget⟩ :=
    exists_channel_radius hR hη L (|β / 2| + 1) (stepConstant R)
  let D := max (J + 1) (2 / r)
  have hD : 0 < D := lt_of_lt_of_le (by linarith only [hJ]) (le_max_left _ _)
  have hJD : J ≤ D := le_trans (by linarith : J ≤ J + 1) (le_max_left _ _)
  have hDr : 1 / D < r := by
    have hbound : 2 / r ≤ D := le_max_right _ _
    have hm := (div_le_iff₀ hr).mp hbound
    apply (div_lt_iff₀ hD).mpr
    nlinarith only [hm]
  obtain ⟨Xi, hXi⟩ := incoming_box_compact β H D hH hD hJD
  let B := (baseOutgoing β ((r / 2 : ℝ) : ℂ)).re
  refine ⟨max Xi (L + 7 - B), ?_⟩
  intro xin xout hxin hxout
  obtain ⟨Ki₀, hKi₀, hKi₀g, hKi₀mem⟩ := hXi xin ((le_max_left _ _).trans hxin)
  let Ki : Set ℂ := (fun v => z + v / q) '' Ki₀
  have hKi : IsCompact Ki := compact_baseline_preimage hKi₀ q z
  have hKig (w : ℂ) (hw : w ∈ Ki) :
      (q * (w - z)).re < 0 ∧ ‖q * (w - z)‖ < r ∧
        |(q * (w - z)).im| ≤ (2 * J) * (q * (w - z)).re ^ 2 := by
    obtain ⟨v, hv, rfl⟩ := hw
    rw [baseline_inverse hq]
    exact ⟨(hKi₀g v hv).1, (hKi₀g v hv).2.1.trans_lt hDr, (hKi₀g v hv).2.2⟩
  have hKimem (w : ℂ) (hw : incomingBox β q z xin H w) : w ∈ Ki := by
    refine ⟨q * (w - z), hKi₀mem _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2, inverse_baseline hq w⟩
  have hgeometry := p.incoming_geometry hq hKi hJL (fun w hw => (hKig w hw).1)
    (fun w hw => (hKig w hw).2.1) (fun w hw => (hKig w hw).2.2)
  have hincoming := p.incoming_uniform hq hKi (fun w hw => (hKig w hw).1) hη
  obtain ⟨Ko₀, hKo₀, hKo₀g, hKo₀mem⟩ := outgoing_box_compact β H₂ xout
  let Ko : Set ℂ := (fun v => z + v / q) '' Ko₀
  have hKo : IsCompact Ko := compact_baseline_preimage hKo₀ q z
  have hKog (w : ℂ) (hw : w ∈ Ko) : 0 < (q * (w - z)).re := by
    obtain ⟨v, hv, rfl⟩ := hw
    rw [baseline_inverse hq]
    exact hKo₀g v hv
  have hKomem (w : ℂ) (hw : outgoingWindow β q z xout H₂ w) : w ∈ Ko := by
    refine ⟨q * (w - z), hKo₀mem _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2, inverse_baseline hq w⟩
  have houtgoing := p.outgoing_uniform hq hKo hKog hη
  obtain ⟨b, hb, hbr, hbval⟩ := exists_small_outgoing_axis β (xout - L - 1) r hr
  let Kt := terminalTube b r L
  have hKt : IsCompact Kt := isCompact_terminalTube hb hL0
  have hKtg (v : ℂ) (hv : v ∈ Kt) :
      0 < v.re ∧ 1 + |(-1 / v).im| < -(-1 / v).re :=
    terminalTube_outgoing hb hL0 hrsmall (by linarith only [hLr]) hv
  have hterminal := p.normalized_outgoing_uniform hq hKt (fun v hv => (hKtg v hv).1) hη
  have hsector := p.normalized_sector_uniform hq hKt (fun v hv => (hKtg v hv).1)
    (fun v hv => (hKtg v hv).2)
  have hupper : ∀ᶠ a in 𝓝 c,
      xout + 1 / 8 + 4 + L < (p.normalizedOutgoing a ((r / 2 : ℝ) : ℂ)).re := by
    apply continuousAt_const.eventually_lt (p.normalizedOutgoing_axis_cont hq (by positivity : 0 < r / 2))
    rw [p.normalizedOutgoing_zero (by simpa using (show 0 < r / 2 by positivity))]
    have hx : xout ≤ -(L + 7 - B) := hxout.trans (neg_le_neg (le_max_right _ _))
    change xout + 1 / 8 + 4 + L < B
    linarith only [hx]
  have hlower : ∀ᶠ a in 𝓝 c, (p.normalizedOutgoing a (b : ℂ)).re < xout - L := by
    apply (p.normalizedOutgoing_axis_cont hq hb).eventually_lt continuousAt_const
    rw [p.normalizedOutgoing_zero (by simpa using hb)]
    linarith only [hbval]
  have he := hunit.and ((p.normalized_gate ρ hρ).and
    (hgeometry.and (hincoming.and (houtgoing.and (hterminal.and (hsector.and
      (hupper.and (hlower.and ((p.small_parameters hq hr hb).and
        (p.eventually_phase_large hq (xin + 3 - xout)))))))))))
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro a ha hgate
  obtain ⟨hu, hg, hgeom, hin, hout, hterm, hsect, hup, hlo, hpar, hphase⟩ := hδa ha
  obtain ⟨hQa, haR, hU⟩ := hu
  obtain ⟨_, hh, hs, ht, hRs, hRt⟩ := hg hgate
  have hinmatch (w : ℂ) (hw : incomingBox β q z xin H w) :
      ‖p.coordinate a w - baseIncoming β (q * (w - z))‖ < η := by
    rw [p.coordinate_incoming hh (hin w (hKimem w hw)).1]
    exact (hin w (hKimem w hw)).2
  refine ⟨by simp [p.phase_im], fun w hw => (hinmatch w hw).trans hηeps, ?_, ?_⟩
  · intro w hw
    obtain ⟨hside, hmatch⟩ := hout w (hKomem w hw)
    rw [p.coordinate_outgoing hh hside]
    simpa only [sub_sub_sub_cancel_right] using hmatch.trans hηeps
  · intro w hw
    have hm := hinmatch w hw
    obtain ⟨hwl, hwr, hwt⟩ := hgeom w (hKimem w hw)
    have hstart : |(p.coordinate a w).im| ≤ H + 1 := by
      have hi := (Complex.abs_im_le_norm (p.coordinate a w - baseIncoming β (q * (w - z)))).trans hm.le
      simp only [Complex.sub_im] at hi
      have htri := abs_add_le ((p.coordinate a w).im - (baseIncoming β (q * (w - z))).im)
        (baseIncoming β (q * (w - z))).im
      have hwh := hw.2.2.2
      simp only [sub_add_cancel] at htri
      linarith only [htri, hi, hwh, hηsmall]
    have hstartRe : (p.coordinate a w).re < xout - (p.phase a).re + 1 / 8 := by
      have he := (Complex.abs_re_le_norm (p.coordinate a w - baseIncoming β (q * (w - z)))).trans hm.le
      simp only [Complex.sub_re] at he
      have he' := (abs_le.mp he).2
      have hp := hphase hh
      have hw' := hw.2.2.1
      simp only [phase, Complex.neg_re, Complex.ofReal_re]
      linarith only [he', hp, hw', hηsmall]
    have hupper' : xout - (p.phase a).re + 1 / 8 + 4 + L <
        (modelCoordinate (p.residue a) (p.height a) ((r / 2 : ℝ) : ℂ)).re := by
      rw [p.model_outgoing_re hh (by simpa using (show 0 < r / 2 by positivity))]
      simp only [phase, Complex.neg_re, Complex.ofReal_re]
      linarith only [hup]
    have hlower' : (modelCoordinate (p.residue a) (p.height a) (b : ℂ)).re + L <
        xout - (p.phase a).re + 1 / 8 := by
      rw [p.model_outgoing_re hh (by simpa using hb)]
      simp only [phase, Complex.neg_re, Complex.ofReal_re]
      linarith only [hlo]
    obtain ⟨ctl, hctl⟩ := p.family_passageControl hR hr hrsmall hrR hL hLr hnum herr hbudget hHL
      hb hbr hpar hQa haR hU hh hs ht hRs hRt
      ⟨hwl.le, hwr.le.trans hr.le, hwt.le⟩ hstart hstartRe hupper' hlower'
    have hexit (v : ℂ) (hv : v ∈ ctl.channel)
        (hvT : xout - (p.phase a).re + 1 / 8 ≤ (p.coordinate a v).re)
        (_hvupper : (p.coordinate a v).re < xout - (p.phase a).re + 1 / 8 + 5 / 4) :
        1 + |(-1 / (q * (v - z))).im| < -(-1 / (q * (v - z))).re ∧
          ‖p.coordinate a v - (baseOutgoing β (q * (v - z)) - p.phase a)‖ ≤ η := by
      have hvm := hctl v hv hvT
      have hvs := (hKtg _ hvm).1
      refine ⟨?_, ?_⟩
      · simpa only [p.unchart_chart hQa] using hsect _ hvm
      · have he := hterm _ hvm
        rw [p.unchart_chart hQa] at he
        rw [p.coordinate_outgoing hh hvs]
        change ‖p.outgoing a v - p.phase a - (baseOutgoing β (q * (v - z)) - p.phase a)‖ ≤ η
        rw [sub_sub_sub_cancel_right]
        exact he.le
    obtain ⟨N, hN, hprefix⟩ := landing_of_control
      (F := (Tantibar a)^[10]) (χ := p.coordinate a)
      (u := fun v => -1 / (q * (v - z)))
      (ψi := fun v => baseIncoming β (q * (v - z)))
      (ψo := fun v => baseOutgoing β (q * (v - z)))
      (w := w) (xout := xout) (H := H)
      (by linarith only [hηsmall]) hηeps
      (show |(p.phase a).im| ≤ (0 : ℝ) by simp [p.phase_im]) hw.2.2.2 hm.le ctl hexit
    refine ⟨N, ?_, ?_⟩
    · simpa only [← Function.iterate_mul] using hN
    · intro n hn
      simpa only [← Function.iterate_mul] using hprefix n hn

end PreparedFamily
end Submission.Obl.transit_gate_passage
