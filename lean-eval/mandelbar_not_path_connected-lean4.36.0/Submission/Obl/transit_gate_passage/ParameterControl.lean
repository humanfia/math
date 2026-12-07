import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.AffineTools
import Submission.Obl.transit_gate_passage.TerminalWindow

open Complex Filter Topology Metric
namespace Submission.Obl.transit_gate_passage.PreparedFamily
variable {c z q : ℂ} {β : ℝ}

/-- Strict margins on a compact incoming box persist under the perturbed chart. -/
theorem incoming_geometry (p : PreparedFamily c z q β) (hq : q ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) {r L C : ℝ} (hCL : C < L)
    (hside : ∀ w ∈ K, (q * (w - z)).re < 0)
    (hnorm : ∀ w ∈ K, ‖q * (w - z)‖ < r)
    (hthin : ∀ w ∈ K, |(q * (w - z)).im| ≤ C * (q * (w - z)).re ^ 2) :
    ∀ᶠ a in 𝓝 c, ∀ w ∈ K,
      -r < (p.chart a w).re ∧ (p.chart a w).re < 0 ∧
      |(p.chart a w).im| < L * ((p.chart a w).re ^ 2 + p.height a ^ 2) := by
  apply hK.eventually_forall_of_forall_eventually
  intro w hw
  have hc := p.chart_cont hq w
  have hre := Complex.continuous_re.continuousAt.comp hc
  have him := (Complex.continuous_im.continuousAt.comp hc).abs
  have hh := (p.height_cont hq).comp (f := Prod.fst) (x := (c, w)) continuousAt_fst
  have hl : -r < (p.chart c w).re := by
    rw [p.chart_zero hq]
    have hb := (Complex.abs_re_le_norm (q * (w - z))).trans_lt (hnorm w hw)
    exact (abs_lt.mp hb).1
  have hs : (p.chart c w).re < 0 := by rw [p.chart_zero hq]; exact hside w hw
  have ht : |(p.chart c w).im| < L * ((p.chart c w).re ^ 2 + p.height c ^ 2) := by
    rw [p.chart_zero hq, p.height_zero]
    have hp : 0 < (q * (w - z)).re ^ 2 := sq_pos_of_neg (hside w hw)
    have hm := mul_lt_mul_of_pos_right hCL hp
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using (hthin w hw).trans_lt hm
  filter_upwards [continuousAt_const.eventually_lt hre hl,
    hre.eventually_lt continuousAt_const hs,
    him.eventually_lt (continuousAt_const.mul ((hre.pow 2).add (hh.pow 2))) ht] with x hl hs ht
  exact ⟨hl, hs, ht⟩

noncomputable def normalizedOutgoing (p : PreparedFamily c z q β) (a v : ℂ) : ℂ :=
  modelEndpoint 1 (p.residue a) (p.height a) v

theorem normalizedOutgoing_cont (p : PreparedFamily c z q β) (hq : q ≠ 0)
    {v : ℂ} (hv : 0 < v.re) :
    ContinuousAt (fun x : ℂ × ℂ => p.normalizedOutgoing x.1 x.2) (c, v) := by
  have hs : (1 : ℂ) * v ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hv))
  apply (continuousAt_modelEndpoint (A := β / 2) hs).comp_of_eq
    (f := fun x : ℂ × ℂ => (p.residue x.1, p.height x.1, x.2))
  · exact (p.residue_cont.comp (f := Prod.fst) (x := (c, v)) continuousAt_fst).prodMk
      (((p.height_cont hq).comp (f := Prod.fst) (x := (c, v)) continuousAt_fst).prodMk continuousAt_snd)
  · simp only [p.residue_zero', p.height_zero]

theorem normalizedOutgoing_zero (p : PreparedFamily c z q β)
    {v : ℂ} (hv : 0 < v.re) : p.normalizedOutgoing c v = baseOutgoing β v := by
  rw [normalizedOutgoing, p.residue_zero', p.height_zero, modelEndpoint_zero_outgoing _ hv]
  unfold baseOutgoing
  congr 2
  push_cast
  ring

theorem baseline_unchart_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) (v : ℂ) :
    ContinuousAt (fun x : ℂ × ℂ => q * (p.unchart x.1 x.2 - z)) (c, v) :=
  continuousAt_const.mul ((p.unchart_cont hq v).sub continuousAt_const)

theorem baseline_unchart_zero (p : PreparedFamily c z q β) (hq : q ≠ 0) (v : ℂ) :
    q * (p.unchart c v - z) = v := by rw [p.unchart_zero hq]; exact baseline_inverse hq v

/-- Uniform outgoing matching for a fixed compact set in the moving normalized plane. -/
theorem normalized_outgoing_uniform (p : PreparedFamily c z q β) (hq : q ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hside : ∀ v ∈ K, 0 < v.re)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 c, ∀ v ∈ K,
      ‖p.normalizedOutgoing a v - baseOutgoing β (q * (p.unchart a v - z))‖ < ε := by
  apply eventually_uniform_small_of_compact hK _ _ hε
  · intro v hv
    apply (p.normalizedOutgoing_cont hq (hside v hv)).sub
    apply (continuousAt_baseOutgoing β (hside v hv)).comp_of_eq
      (f := fun x : ℂ × ℂ => q * (p.unchart x.1 x.2 - z)) (p.baseline_unchart_cont hq v)
    exact p.baseline_unchart_zero hq v
  · intro v hv
    rw [p.normalizedOutgoing_zero (hside v hv), p.baseline_unchart_zero hq, sub_self]

/-- The strict outgoing sector also persists uniformly on a compact terminal tube. -/
theorem normalized_sector_uniform (p : PreparedFamily c z q β) (hq : q ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hside : ∀ v ∈ K, 0 < v.re)
    (hsector : ∀ v ∈ K, 1 + |(-1 / v).im| < -(-1 / v).re) :
    ∀ᶠ a in 𝓝 c, ∀ v ∈ K,
      1 + |(-1 / (q * (p.unchart a v - z))).im| <
        -(-1 / (q * (p.unchart a v - z))).re := by
  apply hK.eventually_forall_of_forall_eventually
  intro v hv
  have hv0 : v ≠ 0 := by intro he; simpa [he] using hside v hv
  have hc : ContinuousAt (fun x : ℂ × ℂ => -1 / (q * (p.unchart x.1 x.2 - z))) (c, v) :=
    continuousAt_const.div (p.baseline_unchart_cont hq v) (by rwa [p.baseline_unchart_zero hq])
  apply (continuousAt_const.add (Complex.continuous_im.continuousAt.comp hc).abs).eventually_lt
    (Complex.continuous_re.continuousAt.comp hc).neg
  change 1 + |(-1 / (q * (p.unchart c v - z))).im| < -(-1 / (q * (p.unchart c v - z))).re
  rw [p.baseline_unchart_zero hq]
  exact hsector v hv

/-- A positive height tending to zero makes the real transit length arbitrarily large. -/
theorem eventually_phase_large (p : PreparedFamily c z q β) (hq : q ≠ 0) (B : ℝ) :
    ∀ᶠ a in 𝓝 c, 0 < p.height a → B < Real.pi / p.height a := by
  have he := (p.height_cont hq).eventually_lt continuousAt_const
    (show p.height c < Real.pi / (|B| + 1) by rw [p.height_zero]; positivity)
  filter_upwards [he] with a ha hh
  apply (lt_div_iff₀ hh).mpr
  have hmul := (lt_div_iff₀ (by positivity : 0 < |B| + 1)).mp ha
  have hB : B < |B| + 1 := by linarith only [le_abs_self B]
  have hb := mul_lt_mul_of_pos_right hB hh
  nlinarith only [hmul, hb]


theorem normalizedOutgoing_axis_cont (p : PreparedFamily c z q β) (hq : q ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun a => (p.normalizedOutgoing a (x : ℂ)).re) c := by
  exact Complex.continuous_re.continuousAt.comp
    ((p.normalizedOutgoing_cont hq (by simpa using hx)).comp
      (f := fun a : ℂ => (a, (x : ℂ))) (x := c) (continuousAt_id.prodMk continuousAt_const))

theorem model_outgoing_re (p : PreparedFamily c z q β) {a v : ℂ}
    (hh : 0 < p.height a) (hv : 0 < v.re) :
    (modelCoordinate (p.residue a) (p.height a) v).re =
      (p.normalizedOutgoing a v).re + Real.pi / p.height a := by
  have he := congrArg Complex.re (modelCoordinate_outgoing (p.residue a) hh.ne' hv)
  simp only [Complex.sub_re, ← Complex.ofReal_div, Complex.ofReal_re] at he
  change (modelCoordinate (p.residue a) (p.height a) v).re - Real.pi / p.height a =
    (p.normalizedOutgoing a v).re at he
  linarith only [he]

end Submission.Obl.transit_gate_passage.PreparedFamily
