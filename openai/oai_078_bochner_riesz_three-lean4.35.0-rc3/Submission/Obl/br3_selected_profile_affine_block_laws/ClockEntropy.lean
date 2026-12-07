/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ClockEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/ClockEntropy.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Lib.BR3Transport
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical
open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- Only the physical clock separation enters this window bound; the
number of samples and the other observation labels are unrestricted. -/
theorem separated_clock_window_card {F : Type*} [Fintype F]
    (v : F → ℝ) (hinj : Function.Injective v) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (hsep : ∀ f g, v f ≠ v g → δ ≤ |v f - v g|) (c : ℝ) :
    ((univ.filter (fun f => |v f - c| ≤ R)).card : ℝ) ≤ 2 * R / δ + 1 := by
  classical
  let menu := univ.filter (fun f => |v f - c| ≤ R)
  let shift := fun f => v f - (c - R)
  let S := menu.image shift
  have hshift : Function.Injective shift := by
    intro f g h
    apply hinj
    dsimp only [shift] at h
    linarith
  have hcard : (menu.card : ℝ) = S.card := by
    rw [show S.card = menu.card from card_image_of_injective _ hshift]
  have hb := Submission.Lib.BR3Transport.separated_interval_card_le S hδ (by positivity : 0 ≤ 2 * R)
    (fun x hx => by
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
      have hh := abs_le.mp ((mem_filter.mp hf).2)
      dsimp only [shift]
      constructor <;> linarith)
    (fun x hx y hy hxy => by
      obtain ⟨f, _, rfl⟩ := mem_image.mp hx
      obtain ⟨g, _, rfl⟩ := mem_image.mp hy
      have hfg : v f ≠ v g := by
        intro heq
        apply hxy
        simp only [shift, heq]
      simpa only [shift, sub_sub_sub_cancel_right] using hsep f g hfg)
  exact hcard ▸ hb

/-- For two physical clocks differing by at most the coarse resolution,
the fine conditional entropy exceeds the coarse one by at most the
logarithm of the separated time window. This holds after any change of
sample law that preserves the stated positive support. -/
theorem conditional_clock_gap {N n kf kc : ℕ} {ρ r t : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hrt : r ≤ t)
    (p : Fin N → ℝ) (T : Fin N → Fin n)
    (fine : Fin N → Fin kf) (coarse : Fin N → Fin kc)
    (τf : Fin kf → ℝ) (τc : Fin kc → ℝ) (hinj : Function.Injective τf)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hsep : ∀ f g, τf f ≠ τf g → ρ ^ t ≤ |τf f - τf g|)
    (hshift : ∀ ω, 0 < p ω → |τf (fine ω) - τc (coarse ω)| ≤ ρ ^ r) :
    conditional (tableMeasure p) fine T / Real.log (1 / ρ) -
      conditional (tableMeasure p) coarse T / Real.log (1 / ρ) ≤
        t - r + Real.log 4 / Real.log (1 / ρ) := by
  have : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  let x := ρ ^ (r - t)
  let K := ⌈3 * x⌉₊
  have hx : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (sub_nonpos.mpr hrt)
  have hK : 0 < K := Nat.ceil_pos.mpr (by dsimp only [x]; positivity)
  have hKle : (K : ℝ) ≤ 4 * x := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 3 * x by positivity)
    dsimp only [K]
    linarith
  have hpow : ρ ^ r / ρ ^ t = x := (Real.rpow_sub hρ r t).symm
  let menu (ct : Fin kc × Fin n) := univ.filter (fun f => |τf f - τc ct.1| ≤ ρ ^ r)
  have hcard (ct : Fin kc × Fin n) : (menu ct).card ≤ K := by
    have hb := separated_clock_window_card τf hinj (Real.rpow_pos_of_pos hρ t)
      (Real.rpow_nonneg hρ.le r) hsep (τc ct.1)
    have hceil := Nat.le_ceil (3 * x)
    have hrw : 2 * ρ ^ r / ρ ^ t = 2 * x := by rw [mul_div_assoc, hpow]
    rw [hrw] at hb
    have hcast : ((menu ct).card : ℝ) ≤ K := by dsimp only [menu]; linarith
    exact_mod_cast hcast
  have hmem : ∀ᵐ ω ∂tableMeasure p, fine ω ∈ menu (coarse ω, T ω) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    simpa only [menu, mem_filter, mem_univ, true_and] using hshift ω hω
  have : Nonempty (Fin N) := nonempty_of_isProbabilityMeasure (tableMeasure p)
  have : Nonempty (Fin kf) := Nonempty.map fine inferInstance
  have hcond := conditional_le_log_of_ae_lists (tableMeasure p) fine
    (fun ω => (coarse ω, T ω)) menu hK hmem hcard
  have htri := conditional_triangle (tableMeasure p)
    (Measurable.of_discrete : Measurable fine) (Measurable.of_discrete : Measurable coarse)
    (Measurable.of_discrete : Measurable T)
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hlog : Real.log (K : ℝ) ≤ (t - r) * Real.log (1 / ρ) + Real.log 4 := by
    have hh := Real.log_le_log (by exact_mod_cast hK) hKle
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hxpos.ne',
      show Real.log x = (r - t) * Real.log ρ from Real.log_rpow hρ (r - t)] at hh
    rw [one_div, Real.log_inv]
    nlinarith only [hh]
  have hh : conditional (tableMeasure p) fine T - conditional (tableMeasure p) coarse T ≤
      (t - r) * Real.log (1 / ρ) + Real.log 4 := by linarith
  have hdivide := div_le_div_of_nonneg_right hh hell.le
  rw [sub_div, add_div, mul_div_cancel_right₀ _ hell.ne'] at hdivide
  exact hdivide

end Submission.Obl.br3_selected_profile_affine_block_laws
