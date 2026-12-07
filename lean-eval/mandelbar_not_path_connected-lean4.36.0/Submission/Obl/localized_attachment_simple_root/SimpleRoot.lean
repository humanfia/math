import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_simple_root.MarkedUniformEnd
import Submission.Obl.attachment_periodic_access_height.CycleBounds
import Submission.Obl.attachment_periodic_access_height.RelativeNeutrality
import Submission.Obl.localized_attachment_simple_root.CuspExclusion
import Submission.Obl.attachment_periodic_access_height.ParabolicCycleData
import Submission.Obl.localized_attachment_simple_root.LocalizedAttachment
import Submission.Obl.attachment_periodic_access_height.CharacteristicOddPeriod
import Submission.Obl.attachment_periodic_access_height.RayCycleLanding
import Submission.Obl.attachment_periodic_access_height.BottcherRays
import Submission.Obl.attachment_periodic_access_height.CycleMultiplier
import Submission.Obl.attachment_periodic_access_height.RelativeWake

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Simplicity and marked attachment at a localized relative attachment point

At a relative attachment point `c` of the common-landing locus (`c ∈ M`, `c ∈ L`,
`c ∈ closure (M \ L)`) with `‖c - cW‖ ≤ 1/100`, carrying a neutral fifth-return fixed point `z`
(`f^5 z = z`, `F' z = 1`):

* the ray `371/1023` lands at a point `p` with `F p = p`, `F' p = 1`
  (`relative_common_landing_parabolic`);
* uniqueness of the neutral cycle identifies `p` with a phase of `z`, so `f^5 p = p`
  (`neutral_points_same_cycle`, accepted o111);
* the marked ray disks bound the moduli of `p, f p, f^2 p, f^3 p` from below, so the product formula
  for the multiplier puts `f^4 p` in `closedBall 0 (3/20)` (`small_phase_of_five`), and the accepted
  estimate `nonrepelling_small` (o065) shrinks this to `9/250`;
* the cusp exclusion gives `F''(p) ≠ 0` (`simple_of_small_phase`), neutral-cycle uniqueness
  transports simplicity to `z`, and the localized fold of o065 puts `c` on the frontier of the
  marked component (`simple_root_core`).

`frozen_common_locus_eq` identifies the locus `L` of the frozen statement, written with an arbitrary
Böttcher coordinate, with `commonLandingLocus` of the accepted o111.

This is the proof of x0322 (o106 branch `x0322`, `SimpleAttachment.lean`), which assembled the
parent's (o064) results of x0217, x0239, x0277, x0314 and x0316; here the localization
`‖c - cW‖ ≤ 1/100` is a hypothesis, so no global parameter cover is needed. The shared ray,
neutrality, and parabolic dynamics results are imported from accepted o111.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.localized_attachment_simple_root

/-! ### Cycle bookkeeping (from the parent's `CuspInput` and `AttachmentNoChar`) -/

/-- The multiplier `1` of an `F`-fixed point moves along its `f`-orbit. -/
lemma neutral_orbit {c p : ℂ} (hp : (Tantibar c)^[10] p = p)
    (hd : deriv ((Tantibar c)^[10]) p = 1) (i : ℕ) :
    (Tantibar c)^[10] ((Tantibar c)^[i] p) = (Tantibar c)^[i] p ∧ (Tantibar c)^[i] p ≠ 0 ∧
      deriv ((Tantibar c)^[10]) ((Tantibar c)^[i] p) = 1 := by
  have hne : ∀ q : ℂ, deriv ((Tantibar c)^[10]) q = 1 → q ≠ 0 := by
    intro q hq h0
    rw [h0, deriv_iterate_ten_zero] at hq
    exact zero_ne_one hq
  induction i with
  | zero => exact ⟨hp, hne p hd, hd⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hF : (Tantibar c)^[10] ((Tantibar c)^[i + 1] p) = (Tantibar c)^[i + 1] p := by
      rw [← iterate_add_apply, add_comm, iterate_add_apply, hp]
    have hd' : deriv ((Tantibar c)^[10]) ((Tantibar c)^[i + 1] p) = 1 := by
      rw [iterate_succ_apply', deriv_iterate_ten_tantibar_apply h1 h2, h3, map_one]
    exact ⟨hF, hne _ hd', hd'⟩

lemma dvd_portraitNumerator_pair {k : ℕ} (hk : k ≤ 10) :
    (1023 : ℤ) ∣ portraitNumerator 404 k + 32 * portraitNumerator 371 k := by
  interval_cases k <;> decide

/-- The partner ray of `portraitNumerator 371 i` under `f^5` is `portraitNumerator 404 i`. -/
lemma ray_neg32_portrait (b : OpenPartialHomeomorph ℂ ℂ) {i : ℕ} (hi : i ≤ 10) :
    ray b (-32 * portraitNumerator 371 i) = ray b (portraitNumerator 404 i) := by
  rw [← ray_emod b (-32 * portraitNumerator 371 i)]
  congr 1
  have h := dvd_portraitNumerator_pair hi
  have hmod : -32 * portraitNumerator 371 i ≡ portraitNumerator 404 i [ZMOD 1023] := by
    apply Int.modEq_iff_dvd.mpr
    have e : portraitNumerator 404 i - -32 * portraitNumerator 371 i =
        portraitNumerator 404 i + 32 * portraitNumerator 371 i := by ring
    rw [e]
    exact h
  rw [hmod]
  unfold portraitNumerator
  exact Int.emod_emod_of_dvd _ (dvd_refl _)

/-- **Transfer of common landing along the cycle.** -/
theorem commonLanding_of_cycle_pair {a P : ℂ} (haM : a ∈ Mandelbar) {j : ℕ} (hj : j ≤ 10)
    (h1 : Tendsto (ray (bchart a) (portraitNumerator 371 j)) atBot (𝓝 P))
    (h2 : Tendsto (ray (bchart a) (portraitNumerator 404 j)) atBot (𝓝 P)) :
    CharacteristicCommonLanding a := by
  have hb := bchart_bottcher haM
  obtain ⟨q, hq, hlq⟩ := hb.ray_lands 371
  obtain ⟨q', hq', hlq'⟩ := hb.ray_lands 404
  have hf := tantibar_ray_of_mem haM
  have e1 := tendsto_nhds_unique (ray_landing_orbit_of_forward 371 hf hlq j) h1
  have e2 := tendsto_nhds_unique (ray_landing_orbit_of_forward 404 hf hlq' j) h2
  have hback : ∀ {x : ℂ}, (Tantibar a)^[10] x = x →
      x = (Tantibar a)^[10 - j] ((Tantibar a)^[j] x) := by
    intro x hx
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, hx]
  have hqq : q = q' := by
    rw [hback hq, hback hq', e1, e2]
  exact ⟨q, hlq, hqq ▸ hlq'⟩

/-! ### The small phase -/

/-- The landing points along the `371` cycle lie in the marked cycle disks. -/
lemma marked_orbit_mem {c p : ℂ} (hc : c ∈ Mandelbar) (hcB : ‖c - cW‖ ≤ 1 / 100)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p)) (j : Fin 10) :
    ‖(Tantibar c)^[j.val] p - (markedCycleDisks j).center‖ ≤
      ((markedCycleDisks j).radius : ℝ) := by
  apply marked_uniform_landing_mem hc hcB j
  have he : ((traceNumerator j : ℕ) : ℤ) = portraitNumerator 371 j.val := by
    fin_cases j <;> norm_num [traceNumerator, portraitNumerator]
  rw [he]
  exact ray_landing_orbit_of_forward 371 (tantibar_ray_of_mem hc) hl j.val

private lemma re_le_of_norm_sub_le {w v : ℂ} {r : ℝ} (h : ‖w - v‖ ≤ r) : w.re ≤ v.re + r := by
  have h1 := abs_re_le_norm (w - v)
  rw [sub_re] at h1
  linarith [le_abs_self (w.re - v.re)]

private lemma re_ge_of_norm_sub_le {w v : ℂ} {r : ℝ} (h : ‖w - v‖ ≤ r) : v.re - r ≤ w.re := by
  have h1 := abs_re_le_norm (w - v)
  rw [sub_re] at h1
  linarith [neg_abs_le (w.re - v.re)]

private lemma im_ge_of_norm_sub_le {w v : ℂ} {r : ℝ} (h : ‖w - v‖ ≤ r) : v.im - r ≤ w.im := by
  have h1 := abs_im_le_norm (w - v)
  rw [sub_im] at h1
  linarith [neg_abs_le (w.im - v.im)]

/-- **Small phase.** If the landing point `p` of the ray `371/1023` is a parabolic fifth-return
fixed point of a localized parameter, then `‖f^4 p‖ ≤ 3/20`: the marked disks bound the other four
moduli of the cycle from below and the multiplier is `(32 ‖f^4 p‖ ‖p‖ ‖f p‖ ‖f^2 p‖ ‖f^3 p‖)^2`. -/
theorem small_phase_of_five {c p : ℂ} (hc : c ∈ Mandelbar) (hcB : ‖c - cW‖ ≤ 1 / 100)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hp5 : (Tantibar c)^[5] p = p) (hpd : deriv ((Tantibar c)^[10]) p = 1) :
    ‖(Tantibar c)^[4] p‖ ≤ 3 / 20 := by
  have hp10 : (Tantibar c)^[10] p = p := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, hp5, hp5]
  set q := (Tantibar c)^[4] p with hq
  have hq5 : (Tantibar c)^[5] q = q := by
    rw [hq, ← iterate_add_apply, add_comm, iterate_add_apply, hp5]
  obtain ⟨-, -, hqd⟩ := neutral_orbit hp10 hpd 4
  have hnorm := Submission.Obl.simple_parabolic_five_component_gate.Param.norm_deriv_ten_eq hq5
  rw [hqd, norm_one] at hnorm
  have hshift : ∀ j : ℕ, (Tantibar c)^[j + 1] q = (Tantibar c)^[j] p := by
    intro j
    rw [hq, ← iterate_add_apply, show j + 1 + 4 = j + 5 by ring, iterate_add_apply, hp5]
  have hN : Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c q =
      ‖(Tantibar c)^[0] p‖ * ‖(Tantibar c)^[1] p‖ * ‖(Tantibar c)^[2] p‖ *
        ‖(Tantibar c)^[3] p‖ := by
    unfold Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod
    rw [hshift 0, hshift 1, hshift 2, hshift 3]
  -- lower bounds from the marked disks
  have h0 : ‖(Tantibar c)^[0] p - (markedCycleDisks 0).center‖ ≤
      ((markedCycleDisks 0).radius : ℝ) := marked_orbit_mem hc hcB hl 0
  have h1 : ‖(Tantibar c)^[1] p - (markedCycleDisks 1).center‖ ≤
      ((markedCycleDisks 1).radius : ℝ) := marked_orbit_mem hc hcB hl 1
  have h2 : ‖(Tantibar c)^[2] p - (markedCycleDisks 2).center‖ ≤
      ((markedCycleDisks 2).radius : ℝ) := marked_orbit_mem hc hcB hl 2
  have h3 : ‖(Tantibar c)^[3] p - (markedCycleDisks 3).center‖ ≤
      ((markedCycleDisks 3).radius : ℝ) := marked_orbit_mem hc hcB hl 3
  have k0 : (markedCycleDisks 0).center.re + ((markedCycleDisks 0).radius : ℝ) ≤ -1 := by
    norm_num [markedCycleDisks, RationalRayDisk.center]
  have k1 : 2 / 5 ≤ (markedCycleDisks 1).center.im - ((markedCycleDisks 1).radius : ℝ) := by
    norm_num [markedCycleDisks, RationalRayDisk.center]
  have k2 : (markedCycleDisks 2).center.re + ((markedCycleDisks 2).radius : ℝ) ≤ -13 / 10 := by
    norm_num [markedCycleDisks, RationalRayDisk.center, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have k3 : 3 / 5 ≤ (markedCycleDisks 3).center.re - ((markedCycleDisks 3).radius : ℝ) := by
    norm_num [markedCycleDisks, RationalRayDisk.center, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  have e0 := re_le_of_norm_sub_le h0
  have e1 := im_ge_of_norm_sub_le h1
  have e2 := re_le_of_norm_sub_le h2
  have e3 := re_ge_of_norm_sub_le h3
  have l0 : 1 ≤ ‖(Tantibar c)^[0] p‖ := by
    have := neg_abs_le ((Tantibar c)^[0] p).re
    have := abs_re_le_norm ((Tantibar c)^[0] p)
    linarith
  have l1 : 2 / 5 ≤ ‖(Tantibar c)^[1] p‖ := by
    have := le_abs_self ((Tantibar c)^[1] p).im
    have := abs_im_le_norm ((Tantibar c)^[1] p)
    linarith
  have l2 : 13 / 10 ≤ ‖(Tantibar c)^[2] p‖ := by
    have := neg_abs_le ((Tantibar c)^[2] p).re
    have := abs_re_le_norm ((Tantibar c)^[2] p)
    linarith
  have l3 : 3 / 5 ≤ ‖(Tantibar c)^[3] p‖ := by
    have := le_abs_self ((Tantibar c)^[3] p).re
    have := abs_re_le_norm ((Tantibar c)^[3] p)
    linarith
  have hprod : 39 / 125 ≤ Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c q := by
    rw [hN]
    have a01 : 2 / 5 ≤ ‖(Tantibar c)^[0] p‖ * ‖(Tantibar c)^[1] p‖ := by
      nlinarith [norm_nonneg ((Tantibar c)^[0] p), norm_nonneg ((Tantibar c)^[1] p)]
    have a012 : 13 / 25 ≤ ‖(Tantibar c)^[0] p‖ * ‖(Tantibar c)^[1] p‖ *
        ‖(Tantibar c)^[2] p‖ := by
      nlinarith [norm_nonneg ((Tantibar c)^[2] p)]
    nlinarith [norm_nonneg ((Tantibar c)^[3] p)]
  have hNn := Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod_nonneg c q
  have hx : 32 * (‖q‖ * Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c q) = 1 := by
    have h0' : 0 ≤ 32 * (‖q‖ * Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c q) := by
      have := norm_nonneg q
      positivity
    nlinarith
  nlinarith [norm_nonneg q]

/-! ### Cusp exclusion and attachment -/

/-- **Cusp exclusion at one point.** The pointwise form of the parent's `hsimple_of_small_phase`. -/
theorem simple_of_small_phase {c p : ℂ} (hcM : c ∈ Mandelbar)
    (hcN : c ∈ closure (Mandelbar \ commonLandingLocus)) (hcB : ‖c - cW‖ ≤ 1 / 100)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hp5 : (Tantibar c)^[5] p = p) (hpd : deriv ((Tantibar c)^[10]) p = 1)
    {i₀ : ℕ} (hi₀ : ‖(Tantibar c)^[i₀] p‖ ≤ 1 / 27) :
    deriv (deriv ((Tantibar c)^[10])) p ≠ 0 := by
  have hp10 : (Tantibar c)^[10] p = p := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, hp5, hp5]
  set i := i₀ % 10 with hidef
  have hi10 : i < 10 := Nat.mod_lt _ (by norm_num)
  have hper : IsPeriodicPt (Tantibar c) 10 p := hp10
  have hzi : (Tantibar c)^[i] p = (Tantibar c)^[i₀] p := hper.iterate_mod_apply i₀
  set z := (Tantibar c)^[i] p with hzdef
  have hz : ‖z‖ ≤ 1 / 27 := by rw [hzi]; exact hi₀
  obtain ⟨hz10, -, hzd1⟩ := neutral_orbit hp10 hpd i
  have hzfix : (Tantibar c)^[5] z = z := by
    rw [hzdef, ← iterate_add_apply, add_comm, iterate_add_apply, hp5]
  have hcommon : CharacteristicCommonLanding c := (characteristic_common_iff_five hcM hl).mpr hp5
  have hl404 : Tendsto (ray (bchart c) 404) atBot (𝓝 p) := by
    obtain ⟨q, hq1, hq2⟩ := hcommon
    rwa [tendsto_nhds_unique hl hq1]
  have hl₁ : Tendsto (ray (bchart c) (portraitNumerator 371 i)) atBot (𝓝 z) :=
    ray_landing_orbit_of_forward 371 (tantibar_ray_of_mem hcM) hl i
  have hl₂ : Tendsto (ray (bchart c) (-32 * portraitNumerator 371 i)) atBot (𝓝 z) := by
    rw [ray_neg32_portrait _ hi10.le]
    exact ray_landing_orbit_of_forward 404 (tantibar_ray_of_mem hcM) hl404 i
  have hL : ∀ a ∈ Mandelbar, (∃ q : ℂ, Tendsto (ray (bchart a) (portraitNumerator 371 i)) atBot
      (𝓝 q) ∧ Tendsto (ray (bchart a) (-32 * portraitNumerator 371 i)) atBot (𝓝 q)) →
      a ∈ commonLandingLocus := by
    rintro a haM ⟨q, h1, h2⟩
    rw [ray_neg32_portrait _ hi10.le] at h2
    exact subset_closure ⟨haM, commonLanding_of_cycle_pair haM hi10.le h1 h2⟩
  have hzd2 := neutral_simple_of_attachment (portraitNumerator 371 i) hL hcM hcB hz hzfix hzd1
    hl₁ hl₂ hcN
  obtain ⟨-, -, -, hpd2⟩ := parabolic_data_iterate hz10 hzd1 hzd2 (10 - i)
  have hback : (Tantibar c)^[10 - i] z = p := by
    rw [hzdef, ← iterate_add_apply, show 10 - i + i = 10 by omega, hp10]
  rwa [hback] at hpd2

/-- **Simplicity and marked attachment** at a localized relative attachment point with a neutral
fifth-return fixed point `z`. -/
theorem simple_root_core {c z : ℂ} (hcM : c ∈ Mandelbar)
    (hcL : c ∈ commonLandingLocus) (hcN : c ∈ closure (Mandelbar \ commonLandingLocus))
    (hcB : ‖c - cW‖ ≤ 1 / 100)
    (hz5 : (Tantibar c)^[5] z = z) (hzd : deriv ((Tantibar c)^[10]) z = 1) :
    deriv (deriv ((Tantibar c)^[10])) z ≠ 0 ∧
      c ∈ frontier (connectedComponentIn
        Submission.Obl.simple_parabolic_five_component_gate.attractingFive cW) := by
  obtain ⟨p, hl, hp10, hpd⟩ := relative_common_landing_parabolic hcM hcL hcN
  have hz10 : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, hz5, hz5]
  obtain ⟨j, -, hpz⟩ := neutral_points_same_cycle hz10 hp10 hzd hpd
  have hp5 : (Tantibar c)^[5] p = p := by
    rw [hpz, ← iterate_add_apply, add_comm, iterate_add_apply, hz5]
  have h4 := small_phase_of_five hcM hcB hl hp5 hpd
  have hq5 : (Tantibar c)^[5] ((Tantibar c)^[4] p) = (Tantibar c)^[4] p := by
    rw [← iterate_add_apply, add_comm, iterate_add_apply, hp5]
  have hqd : ‖deriv ((Tantibar c)^[10]) ((Tantibar c)^[4] p)‖ ≤ 1 := by
    rw [(neutral_orbit hp10 hpd 4).2.2, norm_one]
  have h4' : ‖(Tantibar c)^[4] p‖ ≤ 9 / 250 :=
    Submission.Obl.simple_parabolic_five_component_gate.nonrepelling_small hcB h4 hq5 hqd
  have hd2p := simple_of_small_phase hcM hcN hcB hl hp5 hpd (i₀ := 4) (h4'.trans (by norm_num))
  obtain ⟨k, -, hzk⟩ := neutral_points_same_cycle hp10 hz10 hpd hzd
  obtain ⟨-, -, -, hzd2⟩ := parabolic_data_iterate hp10 hpd hd2p k
  rw [← hzk] at hzd2
  refine ⟨hzd2, ?_⟩
  have hpk : (Tantibar c)^[10 * k] p = p := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hp10 k
  have horb : (Tantibar c)^[4 + (10 * k - k)] z = (Tantibar c)^[4] p := by
    rw [hzk, ← Function.iterate_add_apply, show 4 + (10 * k - k) + k = 4 + 10 * k by omega,
      Function.iterate_add_apply, hpk]
  exact mem_frontier_component_of_small_phase hcB hz5 hzd hzd2
    (i := 4 + (10 * k - k)) (by rw [horb]; exact h4)

/-! ### The common-landing locus of the frozen statement -/

/-- The Böttcher condition `D` of the frozen statement. -/
def FrozenBottcher (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (Tantibar c) n w‖ ≤ M)} ∧
    b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧
    AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧
    (∀ w : ℂ, w ∈ b.source → b (Nat.iterate (Tantibar c) 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧
    Tendsto (fun w : ℂ => b w / w) (cocompact ℂ) (𝓝 (1 : ℂ))

/-- The ray parametrization `r` of the frozen statement. -/
noncomputable def frozenRay (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) : ℂ :=
  b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) +
    Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))

lemma frozenRay_eq_ray (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) : frozenRay b k = ray b k := rfl

lemma frozenBottcher_iff {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} :
    FrozenBottcher c b ↔ Bottcher c b := Iff.rfl

/-- The locus `L` of the frozen statement is `commonLandingLocus`. -/
theorem frozen_common_locus_eq :
    closure {c : ℂ | c ∈ Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, FrozenBottcher c b ∧
      ∃ p : ℂ, Tendsto (frozenRay b 371) atBot (𝓝 p) ∧ Tendsto (frozenRay b 404) atBot (𝓝 p)} =
      commonLandingLocus := by
  unfold commonLandingLocus
  congr 1
  ext a
  constructor
  · rintro ⟨haM, b, hb, p, h1, h2⟩
    rw [frozenRay_eq_ray, ray_eq_bchart_ray haM (frozenBottcher_iff.mp hb)] at h1 h2
    exact ⟨haM, p, h1, h2⟩
  · rintro ⟨haM, p, h1, h2⟩
    exact ⟨haM, bchart a, frozenBottcher_iff.mpr (bchart_bottcher haM), p, h1, h2⟩

/-- The frozen statement in named form. -/
theorem simple_root_frozen (L H : Set ℂ) (c z : ℂ)
    (hL : L = closure {c : ℂ | c ∈ Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ,
      FrozenBottcher c b ∧ ∃ p : ℂ, Tendsto (frozenRay b 371) atBot (𝓝 p) ∧
        Tendsto (frozenRay b 404) atBot (𝓝 p)})
    (hH : H = connectedComponentIn
      Submission.Obl.simple_parabolic_five_component_gate.attractingFive cW)
    (hcM : c ∈ Mandelbar) (hcA : c ∈ L ∩ closure (Mandelbar \ L))
    (hcB : ‖c - cW‖ ≤ 1 / 100)
    (hz5 : (Tantibar c)^[5] z = z) (hzd : deriv ((Tantibar c)^[10]) z = 1)
    (_hzlim : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    deriv (deriv ((Tantibar c)^[10])) z ≠ 0 ∧ c ∈ frontier H := by
  rw [frozen_common_locus_eq] at hL
  subst hL hH
  exact simple_root_core hcM hcA.1 hcA.2 hcB hz5 hzd

end Submission.Obl.localized_attachment_simple_root
