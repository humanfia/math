import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Obl.Clifford__localGraphStep.Ball
import Submission.Obl.Clifford__localGraphStep.Sphere
import Submission.Obl.Clifford__roundTube
import Submission.Obl.Clifford__roundOperator
import Submission.Obl.Clifford__roundDescent

/-! # Local continuation of the forced graph equation

Use the chart to transfer the kernel test, then solve on its round lift.
The descent factor c is common to all solutions in the sphere ball.
The edge normalization may depend on the individual kernel field.
-/

open Filter Set Submission.Lib.CliffordRound Submission.Lib.CliffordGauge
open Submission.Obl.Clifford__localGraphStep
open scoped Topology
set_option autoImplicit false

theorem Submission.Clifford.localGraphStep : ∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordProfile.Solves 0 H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᶠ k in Filter.atTop, ∀ e : ℝ, e = Real.sqrt (Submission.Lib.CliffordProfile.scale k) → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V → Submission.Lib.CliffordGauge.OnPath H (e^2) t (H + e • V) → Submission.Lib.CliffordGauge.StrictBall V → (∀ W : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ W → ¬ Submission.Lib.CliffordGauge.StrictBall W → Submission.Lib.CliffordGauge.Detected H (e^2) t (H + e • V) W) → ∀ᶠ r in nhds t, r ∈ Set.Icc (0 : ℝ) 1 → ∃ V' : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V' ∧ Submission.Lib.CliffordGauge.OnPath H (e^2) r (H + e • V') := by
  intro H hH htH _
  filter_upwards [Submission.Clifford.roundTube H hH htH] with δ hδ
  obtain ⟨J,hJ⟩ := hδ
  filter_upwards [eventually_ge_atTop 2,
    Submission.Clifford.roundOperator H δ J hH htH hJ] with k hk hop
  intro e he t ht V hv hz hstrict hdetect
  obtain ⟨⟨c,hc,hext⟩,hedge⟩ := Submission.Clifford.roundDescent H δ J hH htH hJ k hk
  obtain ⟨Q,hQ,hker,hpath⟩ := hop e he t ht V hv hz
  have hinj : ∀ v : Fn k, Edge v → ¬ ∀ p ∈ shell k, linear Q 0 0 v p = 0 := by
    intro v hvedge hnull
    obtain ⟨W,d,hd,hw,hbd,htrace⟩ := hedge v hvedge
    exact hker v hvedge hnull W d hd hw htrace (hdetect W hw hbd)
  have hscale : Tendsto (fun a : ℝ => a / c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_right
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const c
  have hsmall := hscale.eventually (ball_perturb hv hstrict)
  obtain ⟨a,ha,hmargin,htransfer,hsol⟩ :=
    (eventually_mem_nhdsWithin.and (hsmall.and (hpath.and (solve_round hk hQ hinj)))).exists
  have hpos : 0 < a := ha
  refine Metric.eventually_nhds_iff.mpr ⟨a*a, mul_pos hpos hpos, ?_⟩
  intro r hr _
  let b := (r - t) / a
  have hb : |b| ≤ a := by
    rw [Real.dist_eq] at hr
    rw [show b = _ from rfl, abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr hr.le
  have her : t + a*b = r := by
    rw [show a*b = r - t from mul_div_cancel₀ _ hpos.ne']
    ring
  obtain ⟨u,hu,hzero⟩ := hsol b hb
  obtain ⟨W,hw,htrace⟩ := hext u hu
  have hw' := hmargin W hw
  refine ⟨V + (a/c) • W,hw',?_⟩
  rw [← her]
  apply htransfer b hb u hu hzero _ hw'
  intro p hp
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,htrace p hp,← mul_assoc,div_mul_cancel₀ _ hc.ne']
