import Submission.Obl.k4_scalar_guarded_tangent_obstruction.Critical

namespace Submission.Obl.k4_scalar_guarded_tangent_obstruction

open Filter
open scoped Topology

/-- The composition bound also holds for any genuine remaining problem
in the stage's angular class, before tangent rescaling or sampling. -/
theorem CriticalSequence.known_budget_in_class (c : CriticalSequence) (i : ℕ)
    {p : RawData} (hp : Exact p) (hpd : p.d ≤ c.D₀ i)
    (hpS : p.S = c.S₀) (hpU : p.U = c.η * p.L)
    {r b h : ℝ} (hr : 0 ≤ r) (hrL : r < p.L) (hrb : r ≤ b) (hbL : b ≤ p.L)
    (hknown : Known p r b h) :
    Horizon p ≤ h + c.b i * (p.L - r) := by
  obtain ⟨q, hq, hL, hd, hS, hU, hRef, hcomp, hprof, heq⟩ :=
    calculus.2.2 p r b h p.d hp hr hrL hrb hbL hp.cap_nonneg hp.cap_lt_one
      (fun s hrs hsL => hp.terminal_cap (hr.trans hrs) hsL) hknown
  change RawData.L q = p.L - r at hL
  change RawData.d q = p.d at hd
  change RawData.S q = p.S at hS
  change RawData.U q = p.U * (p.L - r) / p.L at hU
  have hcap : RawData.d q ≤ c.D₀ i := by rw [hd]; exact hpd
  have hU' : RawData.U q = c.η * RawData.L q := by
    rw [hU, hL, hpU]
    field_simp [hp.length_pos.ne']
  have hbound := c.extremal i q hq hcap (hS.trans hpS) hU'
  rw [hL] at hbound
  calc
    Horizon p ≤ h + Horizon q := hcomp
    _ ≤ h + c.b i * (p.L - r) := by linarith only [hbound]

/-- Normalizing a terminal-known atlas leaves a competitor in the same
extremal cap class. Its remaining length is charged at the stage's rate. -/
theorem CriticalSequence.horizon_le_known_budget (c : CriticalSequence) (i : ℕ)
    {r h : ℝ} (hr : 0 ≤ r) (hrL : r < (c.p i).L)
    (hknown : Known (c.p i) r (c.p i).L h) :
    Horizon (c.p i) ≤ h + c.b i * ((c.p i).L - r) := by
  apply c.known_budget_in_class i (c.exact i) (c.cap_le i) (c.stage i).2.2.1
    ?_ hr hrL hrL.le le_rfl hknown
  rw [c.length_eq_one i, mul_one]
  exact (c.stage i).2.2.2.1

theorem CriticalSequence.known_cost_lower_bound (c : CriticalSequence) (i : ℕ)
    {r h : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hknown : Known (c.p i) r 1 h) :
    Horizon (c.p i) - c.b i * (1 - r) ≤ h := by
  have heq := c.length_eq_one i
  have hbudget := c.horizon_le_known_budget i hr (heq ▸ hr1) (heq ▸ hknown)
  rw [heq] at hbudget
  linarith

/-- The original exact-sequence exclusion, uniform over all interior depths
and all terminal-known atlases. -/
theorem CriticalSequence.eventually_known_cost_gt (c : CriticalSequence)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ r h : ℝ, 0 ≤ r → r < 1 →
      Known (c.p i) r 1 h → c.κ * r - δ < h := by
  have hH : ∀ᶠ i in atTop, c.κ - δ / 4 < Horizon (c.p i) :=
    c.horizon_tendsto.eventually (Ioi_mem_nhds (by linarith))
  have hb : ∀ᶠ i in atTop, c.b i < c.κ + δ / 4 :=
    c.b_tendsto.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hH, hb] with i hHi hbi r h hr hr1 hknown
  have hlower := c.known_cost_lower_bound i hr hr1 hknown
  have hmul := mul_le_mul_of_nonneg_right hbi.le (by linarith : 0 ≤ 1 - r)
  nlinarith

/-- A uniformly positive thickness gain at half the critical time cost is
excluded on every sufficiently late member of the maximizing sequence. -/
theorem CriticalSequence.eventually_no_gain (c : CriticalSequence)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ r Δ h : ℝ, 0 ≤ r → a ≤ Δ → r + Δ < 1 →
      h ≤ c.κ * r + c.κ * Δ / 2 → ¬Known (c.p i) (r + Δ) 1 h := by
  have hδ : 0 < c.κ * a / 4 := div_pos (mul_pos c.κ_pos ha) (by norm_num)
  filter_upwards [c.eventually_known_cost_gt hδ] with i hi r Δ h hr hΔ hrΔ hh hk
  have hnonneg : 0 ≤ r + Δ := by linarith
  have hcost := hi (r + Δ) h hnonneg hrΔ hk
  have hgain := mul_le_mul_of_nonneg_left hΔ c.κ_pos.le
  nlinarith

end Submission.Obl.k4_scalar_guarded_tangent_obstruction
