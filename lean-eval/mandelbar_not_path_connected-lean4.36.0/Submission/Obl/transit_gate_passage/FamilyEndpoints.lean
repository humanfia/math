import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.FamilyGeometry
import Submission.Obl.transit_gate_passage.BaseCoordinates

/-! Uniform endpoint matching for the normalized prepared family. -/

open Complex Filter Topology Metric

namespace Submission.Obl.transit_gate_passage.PreparedFamily

variable {c z q : ℂ} {β : ℝ}

noncomputable def incoming (p : PreparedFamily c z q β) (a w : ℂ) : ℂ :=
  modelEndpoint (-1) (p.residue a) (p.height a) (p.chart a w)
noncomputable def outgoing (p : PreparedFamily c z q β) (a w : ℂ) : ℂ :=
  modelEndpoint 1 (p.residue a) (p.height a) (p.chart a w)
noncomputable def coordinate (p : PreparedFamily c z q β) (a w : ℂ) : ℂ :=
  modelCoordinate (p.residue a) (p.height a) (p.chart a w)
noncomputable def phase (p : PreparedFamily c z q β) (a : ℂ) : ℂ :=
  -((Real.pi / p.height a : ℝ) : ℂ)

theorem phase_im (p : PreparedFamily c z q β) (a : ℂ) : (p.phase a).im = 0 := by simp [phase]

theorem incoming_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) {w : ℂ}
    (hw : (q * (w - z)).re < 0) :
    ContinuousAt (fun x : ℂ × ℂ => p.incoming x.1 x.2) (c, w) := by
  have hs : (-1 : ℂ) * (q * (w - z)) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hw
  apply (continuousAt_modelEndpoint (A := β / 2) hs).comp_of_eq
    (f := fun x : ℂ × ℂ => (p.residue x.1, p.height x.1, p.chart x.1 x.2))
  · exact (p.residue_cont.comp (f := Prod.fst) (x := (c, w)) continuousAt_fst).prodMk
      (((p.height_cont hq).comp (f := Prod.fst) (x := (c, w)) continuousAt_fst).prodMk
        (p.chart_cont hq w))
  · simp only [p.residue_zero', p.height_zero, p.chart_zero hq]

theorem outgoing_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) {w : ℂ}
    (hw : 0 < (q * (w - z)).re) :
    ContinuousAt (fun x : ℂ × ℂ => p.outgoing x.1 x.2) (c, w) := by
  have hs : (1 : ℂ) * (q * (w - z)) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hw
  apply (continuousAt_modelEndpoint (A := β / 2) hs).comp_of_eq
    (f := fun x : ℂ × ℂ => (p.residue x.1, p.height x.1, p.chart x.1 x.2))
  · exact (p.residue_cont.comp (f := Prod.fst) (x := (c, w)) continuousAt_fst).prodMk
      (((p.height_cont hq).comp (f := Prod.fst) (x := (c, w)) continuousAt_fst).prodMk
        (p.chart_cont hq w))
  · simp only [p.residue_zero', p.height_zero, p.chart_zero hq]

theorem incoming_zero (p : PreparedFamily c z q β) (hq : q ≠ 0) {w : ℂ}
    (hw : (q * (w - z)).re < 0) : p.incoming c w = baseIncoming β (q * (w - z)) := by
  rw [incoming, p.residue_zero', p.height_zero, p.chart_zero hq, modelEndpoint_zero_incoming _ hw]
  unfold baseIncoming
  congr 2
  push_cast
  ring

theorem outgoing_zero (p : PreparedFamily c z q β) (hq : q ≠ 0) {w : ℂ}
    (hw : 0 < (q * (w - z)).re) : p.outgoing c w = baseOutgoing β (q * (w - z)) := by
  rw [outgoing, p.residue_zero', p.height_zero, p.chart_zero hq, modelEndpoint_zero_outgoing _ hw]
  unfold baseOutgoing
  congr 2
  push_cast
  ring

theorem coordinate_incoming (p : PreparedFamily c z q β) {a w : ℂ}
    (hh : 0 < p.height a) (hw : (p.chart a w).re < 0) :
    p.coordinate a w = p.incoming a w := modelCoordinate_incoming _ hh.ne' hw

theorem coordinate_outgoing (p : PreparedFamily c z q β) {a w : ℂ}
    (hh : 0 < p.height a) (hw : 0 < (p.chart a w).re) :
    p.coordinate a w = p.outgoing a w - p.phase a := by
  have he := modelCoordinate_outgoing (p.residue a) hh.ne' hw
  change p.coordinate a w - (Real.pi : ℂ) / (p.height a : ℂ) = p.outgoing a w at he
  simp only [phase, Complex.ofReal_div, sub_neg_eq_add]
  linear_combination he

/-- Matching holds uniformly on any fixed incoming compact set. -/
theorem incoming_uniform (p : PreparedFamily c z q β) (hq : q ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) (hside : ∀ w ∈ K, (q * (w - z)).re < 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 c, ∀ w ∈ K, (p.chart a w).re < 0 ∧
      ‖p.incoming a w - baseIncoming β (q * (w - z))‖ < ε := by
  have hmatch := eventually_uniform_small_of_compact hK
    (f := fun a w => p.incoming a w - baseIncoming β (q * (w - z)))
    (fun w hw => (p.incoming_cont hq (hside w hw)).sub
      ((continuousAt_baseIncoming β (hside w hw)).comp
        (f := fun x : ℂ × ℂ => q * (x.2 - z)) (x := (c, w)) (by fun_prop)))
    (fun w hw => by rw [p.incoming_zero hq (hside w hw), sub_self]) hε
  have hsign : ∀ᶠ a in 𝓝 c, ∀ w ∈ K, (p.chart a w).re < 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    exact (Complex.continuous_re.continuousAt.comp (p.chart_cont hq w)).eventually
      (gt_mem_nhds (by simpa only [Function.comp_apply, p.chart_zero hq] using hside w hw))
  filter_upwards [hmatch, hsign] with a hm hs
  exact fun w hw => ⟨hs w hw, hm w hw⟩

/-- Matching holds uniformly on any fixed outgoing compact set. -/
theorem outgoing_uniform (p : PreparedFamily c z q β) (hq : q ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) (hside : ∀ w ∈ K, 0 < (q * (w - z)).re) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 c, ∀ w ∈ K, 0 < (p.chart a w).re ∧
      ‖p.outgoing a w - baseOutgoing β (q * (w - z))‖ < ε := by
  have hmatch := eventually_uniform_small_of_compact hK
    (f := fun a w => p.outgoing a w - baseOutgoing β (q * (w - z)))
    (fun w hw => (p.outgoing_cont hq (hside w hw)).sub
      ((continuousAt_baseOutgoing β (hside w hw)).comp
        (f := fun x : ℂ × ℂ => q * (x.2 - z)) (x := (c, w)) (by fun_prop)))
    (fun w hw => by rw [p.outgoing_zero hq (hside w hw), sub_self]) hε
  have hsign : ∀ᶠ a in 𝓝 c, ∀ w ∈ K, 0 < (p.chart a w).re := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    exact (Complex.continuous_re.continuousAt.comp (p.chart_cont hq w)).eventually
      (lt_mem_nhds (by simpa only [Function.comp_apply, p.chart_zero hq] using hside w hw))
  filter_upwards [hmatch, hsign] with a hm hs
  exact fun w hw => ⟨hs w hw, hm w hw⟩

end Submission.Obl.transit_gate_passage.PreparedFamily
