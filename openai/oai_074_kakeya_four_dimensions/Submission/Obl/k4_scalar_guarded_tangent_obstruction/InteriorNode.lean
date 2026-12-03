import Submission.Obl.k4_scalar_guarded_tangent_obstruction.Critical
import Submission.Obl.k4_scalar_linear_critical_extremizers.Profile

set_option maxHeartbeats 800000

namespace Submission.Obl.k4_scalar_guarded_tangent_obstruction

open Set Filter
open scoped Topology

/-- An actual interior normalization has nearly the critical time cost,
retains the full-prior transport, and leaves a nearly maximizing remainder.
All depths and costs remain in the original exponent units. -/
theorem CriticalSequence.eventually_interior_node (c : CriticalSequence)
    {r τ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hτ : 0 < τ) :
    ∀ᶠ i in atTop, ∃ (s h : ℝ) (q : RawData),
      0 < s ∧ s ≤ r ∧ r - τ ≤ s ∧ 0 ≤ h ∧ Exact q ∧
      q.L = 1 - s ∧ q.d = c.D₀ i ∧ q.S = c.S₀ ∧ q.U = c.η * q.L ∧
      Known (c.p i) s s h ∧ Refinement (c.p i) q s s h ∧
      h ≤ c.κ * s + τ ∧ c.κ * (1 - s) - τ ≤ Horizon q ∧
      Horizon q ≤ c.b i * (1 - s) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ q.L →
        q.profile t - q.profile 0 = (c.p i).profile (s + t) - (c.p i).profile s) := by
  let e := min (r / 4) (τ / 4)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have her : e ≤ r / 4 := min_le_left _ _
  have heτ : e ≤ τ / 4 := min_le_right _ _
  have hb : ∀ᶠ i in atTop, c.b i < c.κ + τ / 4 :=
    c.b_tendsto.eventually (Iio_mem_nhds (by linarith))
  have hH : ∀ᶠ i in atTop, c.κ - τ / 4 < Horizon (c.p i) :=
    c.horizon_tendsto.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [c.profile_error e he, hb, hH] with i hprofile hbi hHi
  have hp := c.exact i
  have hL := c.length_eq_one i
  have hgap : 0 < c.D₀ i - c.d₀ := sub_pos.mpr (c.stage i).2.2.2.2.2.1
  have hD0 : 0 ≤ c.D₀ i := c.d₀_nonneg.trans (sub_pos.mp hgap).le
  have hD1 : c.D₀ i < 1 := (c.stage i).2.2.2.2.2.2.1
  have hcont : ContinuousOn (c.p i).profile (Icc 0 r) := by
    apply (Submission.Obl.k4_scalar_linear_critical_extremizers.profile_lipschitzOn
      (fun a b ha hab hb => hp.profile_increment ha hab hb)).continuousOn.mono
    exact Icc_subset_Icc le_rfl (by simpa only [hL] using hr1.le)
  obtain ⟨s, hs, hmin, hcap⟩ :=
    Submission.Obl.k4_scalar_linear_critical_extremizers.exists_tilted_profile_minimum
      hr.le hcont (c.D₀ i)
  have hs1 : s < 1 := hs.2.trans_lt hr1
  have hsL : s < (c.p i).L := by rwa [hL]
  have hleft := (abs_le.mp (hprofile s hs.1 hs1.le)).1
  have hright := (abs_le.mp (hprofile r hr.le hr1.le)).2
  have hmin' : (c.p i).profile s - (c.d₀ + (c.D₀ i - c.d₀)) * s ≤
      (c.p i).profile r - (c.d₀ + (c.D₀ i - c.d₀)) * r := by
    convert hmin r ⟨hr.le, le_rfl⟩ using 1 <;> ring
  have hnear :=
    Submission.Obl.k4_scalar_linear_critical_extremizers.tilted_profile_minimum_near_endpoint
      hgap hleft hright hmin'
  have hcancel : 2 * (e * (c.D₀ i - c.d₀)) / (c.D₀ i - c.d₀) = 2 * e := by
    field_simp [hgap.ne']
  rw [hcancel] at hnear
  have hspos : 0 < s := by linarith
  have hsr : r - τ ≤ s := by linarith
  obtain ⟨a, ha, haL, had, haS, haU, haprofile, halift⟩ :=
    calculus.2.1 (c.p i) s (c.D₀ i) hp hspos hsL
      hD0 hD1 (fun t ht hts => hcap t ⟨ht, hts⟩)
  change RawData.L a = s at haL
  change RawData.d a = c.D₀ i at had
  change RawData.S a = (c.p i).S at haS
  change RawData.U a = (c.p i).U * s / (c.p i).L at haU
  have haS' : RawData.S a = c.S₀ := haS.trans (c.stage i).2.2.1
  have haU' : RawData.U a = c.η * RawData.L a := by
    rw [haU, haL, hL, (c.stage i).2.2.2.1, div_one]
  have haBound : Horizon a ≤ c.b i * s := by
    have hb := c.extremal i a ha had.le haS' haU'
    simpa only [haL] using hb
  obtain ⟨h, hhcost, hhnear⟩ := exists_cost_near ha (show 0 < τ / 4 by linarith)
  have hh : h < c.b i * s + τ / 4 := hhnear.trans_le (by linarith only [haBound])
  have hknown : Known (c.p i) s s h := halift h hhcost
  obtain ⟨q, hq, hqL, hqd, hqS, hqU, hRef, hcomp, hqcap, hqprofile⟩ :=
    calculus.2.2 (c.p i) s s h (c.D₀ i) hp hspos.le
      hsL le_rfl hsL.le
      hD0 hD1 (fun t hst htL =>
        (hp.terminal_cap (hspos.le.trans hst) htL).trans
          (mul_le_mul_of_nonneg_right (c.cap_le i) (sub_nonneg.mpr htL))) hknown
  change RawData.L q = (c.p i).L - s at hqL
  rw [hL] at hqL
  change RawData.d q = c.D₀ i at hqd
  change RawData.S q = (c.p i).S at hqS
  change RawData.U q = (c.p i).U * ((c.p i).L - s) / (c.p i).L at hqU
  change Horizon (c.p i) ≤ h + Horizon q at hcomp
  have hqS' : RawData.S q = c.S₀ := hqS.trans (c.stage i).2.2.1
  have hqU' : RawData.U q = c.η * RawData.L q := by
    rw [hqU, hqL, hL, (c.stage i).2.2.2.1, div_one]
  have hqBound : Horizon q ≤ c.b i * (1 - s) := by
    have hb := c.extremal i q hq hqd.le hqS' hqU'
    simpa only [hqL] using hb
  have hmul := mul_le_mul_of_nonneg_right hbi.le hspos.le
  have htime : h ≤ c.κ * s + τ := by nlinarith only [hh, hmul, hs1, hτ]
  have hrem : c.κ * (1 - s) - τ ≤ Horizon q := by
    nlinarith only [hh, hmul, hHi, hcomp, hs1, hτ]
  exact ⟨s, h, q, hspos, hs.2, hsr, hhcost.1, hq, hqL, hqd, hqS', hqU',
    hknown, hRef, htime, hrem, hqBound, hqprofile rfl⟩

end Submission.Obl.k4_scalar_guarded_tangent_obstruction
