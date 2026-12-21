import Submission.Obl.k4_scalar_guarded_tangent_obstruction.Horizon

namespace Submission.Obl.k4_scalar_guarded_tangent_obstruction

open Filter
open scoped Topology

/-- The certificate in the frozen statement, with its witnesses named. -/
structure CriticalSequence where
  S₀ : ℝ
  η : ℝ
  d₀ : ℝ
  κ : ℝ
  p : ℕ → RawData
  D₀ : ℕ → ℝ
  b : ℕ → ℝ
  S₀_pos : 0 < S₀
  η_pos : 0 < η
  d₀_nonneg : 0 ≤ d₀
  d₀_lt_one : d₀ < 1
  κ_pos : 0 < κ
  κ_le_one : κ ≤ 1
  stage : ∀ i, Exact (p i) ∧ (p i).L = 1 ∧ (p i).S = S₀ ∧ (p i).U = η ∧
    (p i).d ≤ D₀ i ∧ d₀ < D₀ i ∧ D₀ i < 1 ∧ 0 ≤ b i ∧ b i ≤ 1
  cap_tendsto : Tendsto (fun i => (p i).d) atTop (𝓝 d₀)
  D₀_tendsto : Tendsto D₀ atTop (𝓝 d₀)
  b_tendsto : Tendsto b atTop (𝓝 κ)
  horizon_tendsto : Tendsto (fun i => Horizon (p i)) atTop (𝓝 κ)
  extremal : ∀ (i : ℕ) (q : RawData), Exact q → q.d ≤ D₀ i → q.S = S₀ → q.U = η * q.L →
    Horizon q ≤ b i * q.L
  profile_error : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    |(p i).profile r - (p i).profile 0 - d₀ * r| ≤ ε * (D₀ i - d₀)

theorem critical_iff_nonempty_sequence : Critical ↔ Nonempty CriticalSequence := by
  constructor
  · rintro ⟨S₀, η, d₀, κ, p, D₀, b, hS₀, hη, hd₀, hd₀1, hκ, hκ1,
      hstage, hcap, hD₀, hb, hH, hext, hprofile⟩
    exact ⟨⟨S₀, η, d₀, κ, p, D₀, b, hS₀, hη, hd₀, hd₀1, hκ, hκ1,
      hstage, hcap, hD₀, hb, hH, hext, hprofile⟩⟩
  · rintro ⟨c⟩
    exact ⟨c.S₀, c.η, c.d₀, c.κ, c.p, c.D₀, c.b, c.S₀_pos, c.η_pos,
      c.d₀_nonneg, c.d₀_lt_one, c.κ_pos, c.κ_le_one, c.stage,
      c.cap_tendsto, c.D₀_tendsto, c.b_tendsto, c.horizon_tendsto,
      c.extremal, c.profile_error⟩

theorem CriticalSequence.exact (c : CriticalSequence) (i : ℕ) : Exact (c.p i) :=
  (c.stage i).1

theorem CriticalSequence.length_eq_one (c : CriticalSequence) (i : ℕ) :
    (c.p i).L = 1 :=
  (c.stage i).2.1

theorem CriticalSequence.cap_le (c : CriticalSequence) (i : ℕ) :
    (c.p i).d ≤ c.D₀ i :=
  (c.stage i).2.2.2.2.1

end Submission.Obl.k4_scalar_guarded_tangent_obstruction
