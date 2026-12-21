import Submission.Obl.k4_scalar_guarded_tangent_obstruction.FiniteGuard
import Submission.Lib.K4MeshListRecovery.MassDiagonal

namespace Submission.Obl.k4_scalar_guarded_tangent_obstruction

open Filter
open scoped Topology

theorem Exact.resolution_tendsto {p : RawData} (hp : Exact p) :
    Tendsto p.N atTop atTop := hp.1.2.1

/-- Any predeclared subpower slack eventually fits the finite-sample
exclusion. The slack is taken in original exponent units. -/
theorem CriticalSequence.eventually_subpower_guard (c : CriticalSequence)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ B : ℕ, 1 ≤ B → ∀ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) →
      ∀ᶠ k in atTop, ∀ r h : ℝ, 0 ≤ r → r < 1 → h ≤ c.κ * r - δ →
        ¬Chart (c.p i) B r 1 h (ε k) false k := by
  filter_upwards [c.eventually_finite_guard hδ] with i hi B hB ε hε
  obtain ⟨η, hη, hk⟩ := hi B hB
  filter_upwards [hk, hε.eventually (Iio_mem_nhds hη)] with k hk hεk r h hr hr1 hh hc
  exact hk r h hr hr1 hh
    (hc.relax_false ((c.exact i).resolution_ge_one k) le_rfl le_rfl hεk.le)

/-- Actual fixed powers of path factors and logarithms fit the exclusion
without selecting a new original resolution after seeing a candidate. -/
theorem CriticalSequence.eventually_logarithmic_guard (c : CriticalSequence)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ B : ℕ, 1 ≤ B → ∀ K : ℕ → ℝ,
      (∀ k, 1 ≤ K k) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ (c.p i).N k ^ ε) →
      ∀ n : ℕ, ∀ᶠ k in atTop, ∀ r h : ℝ, 0 ≤ r → r < 1 →
        h ≤ c.κ * r - δ →
        ¬Chart (c.p i) B r 1 h
          (Real.log ((K k * Real.log ((c.p i).N k)) ^ n) /
            Real.log ((c.p i).N k)) false k := by
  filter_upwards [c.eventually_subpower_guard hδ] with i hi B hB K hK hsub n
  apply hi B hB
  simpa only [one_mul] using
    Submission.Lib.K4MeshListRecovery.subpower_path_slack_tendsto_zero
      (c.p i).N K (c.exact i).resolution_tendsto hK hsub n 1 zero_lt_one

/-- The same actual-slack guard inside a genuine normalized remaining
problem. All parameters and complexity bounds are fixed before sampling. -/
theorem CriticalSequence.logarithmic_guard_in_class (c : CriticalSequence) (i : ℕ)
    {p : RawData} (hp : Exact p) (hpd : p.d ≤ c.D₀ i)
    (hpS : p.S = c.S₀) (hpU : p.U = c.η * p.L)
    {δ : ℝ} (hδ : 0 < δ) (hb : 0 < c.b i)
    (hgap : c.b i * p.L - δ / 4 < Horizon p) (B : ℕ) (hB : 1 ≤ B)
    (K : ℕ → ℝ) (hK : ∀ k, 1 ≤ K k)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ p.N k ^ ε) (n : ℕ) :
    ∀ᶠ k in atTop, ∀ r h : ℝ, 0 ≤ r → r < p.L → h ≤ c.b i * r - δ →
      ¬Chart p B r p.L h
        (Real.log ((K k * Real.log (p.N k)) ^ n) / Real.log (p.N k)) false k := by
  obtain ⟨ε, hε, hcut⟩ := c.finite_guard_in_class i hp hpd hpS hpU hδ hb hgap B hB
  have hslack : Tendsto
      (fun k => Real.log ((K k * Real.log (p.N k)) ^ n) / Real.log (p.N k))
      atTop (𝓝 0) := by
    simpa only [one_mul] using
      Submission.Lib.K4MeshListRecovery.subpower_path_slack_tendsto_zero
        p.N K hp.resolution_tendsto hK hsub n 1 zero_lt_one
  filter_upwards [hcut, hslack.eventually (Iio_mem_nhds hε)] with k hk hs r h hr hrL hh hc
  exact hk r h hr hrL hh
    (hc.relax_false (hp.resolution_ge_one k) le_rfl le_rfl hs.le)

/-- Intersect the already declared original-sample exclusion with all
finite-stage mass/slack requirements and an arbitrary further eventual
preparation condition. The stage and all bounds precede this choice. -/
theorem select_original_sample {p : RawData} (hp : Exact p)
    (P : ℕ → Prop) (hP : ∀ᶠ k in atTop, P k)
    (K : ℕ → ℝ) (hK : ∀ k, 1 ≤ K k)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ p.N k ^ ε)
    (G : ℝ) (n : ℕ) (scale τ : ℝ) (hscale : 0 < scale) (hτ : 0 < τ) (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ P k ∧
      G / Real.log (p.N k) ≤ τ ∧ K k * Real.log (p.N k) / p.N k ≤ τ ∧
      Real.log ((K k * Real.log (p.N k)) ^ n) / (scale * Real.log (p.N k)) ≤ τ := by
  have hrequirements :=
    Submission.Lib.K4MeshListRecovery.eventually_path_diagonal_requirements
      p.N K hp.resolution_tendsto hK hsub G n scale τ hscale hτ
  obtain ⟨k, hkm, hkP, hkreq⟩ :=
    ((eventually_ge_atTop m).and (hP.and hrequirements)).exists
  exact ⟨k, hkm, hkP, hkreq⟩

end Submission.Obl.k4_scalar_guarded_tangent_obstruction
