/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/NarrowUnitNormalization.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.BaseChange
import Submission.Obl.k4_finite_width_path_realization.Toolkit.Reindex

/-! Positive-power normalization also transports narrow-terminal systems, with
both exponents multiplied by the actual fixed length. -/

namespace Submission.Obl.k4_finite_width_path_realization

open Filter

/-- The same physical charts and original floors work in the original base.
Both the time and width exponents scale by the fixed power. -/
theorem NarrowTerminalAt.of_rebase {p : Data} {a : ℝ} (ha : 0 < a) {M M' D k : ℕ}
    {h w ε : ℝ} (hN : 0 < p.N k) (hbudget : (p.N k ^ a) ^ M ≤ p.N k ^ M')
    (ht : NarrowTerminalAt (p.rebase a) M D h w (ε / a) k) :
    NarrowTerminalAt p M' D (a * h) (a * w) ε k := by
  rcases ht with ⟨⟨κ, T, C, γ, j, c, u, Q, R, A, F⟩, hκ, hK, hε, hT,
    hwide, hC, hsep, hcharts, hmass⟩
  have hcancel : a * (p.L / a) = p.L := by field_simp
  have hwidth : δ (p.N k ^ a) (p.L / a) = δ (p.N k) p.L := by
    rw [δ_rebase hN, hcancel]
  have hf : (p.N k ^ a) ^ (-(p.f (a * (p.L / a)) / a)) = p.N k ^ (-p.f p.L) := by
    rw [hcancel]
    simpa only [neg_div, add_zero, mul_zero] using
      rpow_rebase_div hN.le ha.ne' (-p.f p.L) 0
  have he : (p.N k ^ a) ^ (ε / a) = p.N k ^ ε := by
    simpa only [add_zero, mul_zero] using rpow_rebase_div hN.le ha.ne' ε 0
  have htime : (p.N k ^ a) ^ (h + ε / a) = p.N k ^ (a * h + ε) := by
    rw [← Real.rpow_mul hN.le]
    congr 1
    field_simp
  have hwidthpow : (p.N k ^ a) ^ (-w + ε / a) = p.N k ^ (-(a * w) + ε) := by
    rw [← Real.rpow_mul hN.le]
    congr 1
    field_simp
  refine ⟨⟨κ, T, C, γ, j, c, u, Q, R, A, F⟩, hκ, hK, ?_, ?_, ?_,
    hC.trans hbudget, hsep, ?_, hmass⟩
  · simpa only [Data.rebase, he] using hε
  · simpa only [Data.rebase, htime] using hT
  · intro b
    simpa only [Data.rebase, hwidthpow] using hwide b
  · intro b
    have hc := (hcharts b).change_base hbudget hwidth
    simpa only [Data.rebase, hf] using hc

theorem NarrowTerminal.of_rebase {p : Data} (hp : p.Valid) {a : ℝ} (ha : 0 < a)
    {h w : ℝ} (ht : NarrowTerminal (p.rebase a) h w) :
    NarrowTerminal p (a * h) (a * w) := by
  obtain ⟨M, D, hs⟩ := ht
  obtain ⟨M', hM⟩ := exists_nat_ge (a * (M : ℝ))
  refine ⟨M', D, fun ε hε => (hs (ε / a) (div_pos hε ha)).mono fun k hk => ?_⟩
  have hN : 0 < p.N k := lt_of_lt_of_le (by norm_num) (hp.N_ge k)
  have hb : (p.N k ^ a) ^ M ≤ p.N k ^ M' := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (le_trans (by norm_num) (hp.N_ge k)) hM
    simpa only [Real.rpow_mul hN.le, Real.rpow_natCast] using h
  exact hk.of_rebase ha hN hb

/-- One entire unit-length problem, preserving d,S,eta, bounds the original
relative horizon from below and lifts every NT competitor back with actual
length factors. The initial tail only increases the horizon. -/
theorem exists_unit_problem_with_narrow_lift (hi : InitialHorizon)
    {p : Data} (hp : p.Valid) :
    ∃ q : Data, q.Valid ∧ q.L = 1 ∧ q.d = p.d ∧ q.S = p.S ∧ q.η = p.η ∧
      horizon p / p.L ≤ horizon q ∧
      ∀ h w : ℝ, NarrowTerminal q h w → NarrowTerminal p (p.L * h) (p.L * w) := by
  have hL := hp.L_pos
  have ht : Tendsto (fun k => p.N k ^ p.L) atTop atTop :=
    (tendsto_rpow_atTop hL).comp hp.2.1
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 2))
  let φ : ℕ → ℕ := fun k => k₀ + k
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_left hij k₀
  let q₀ := p.reindex φ
  have hq₀ : q₀.Valid := hp.reindex hφ.tendsto_atTop
  have hbase (k : ℕ) : 2 ≤ q₀.N k ^ p.L := hk₀ (φ k) (by dsimp [φ]; omega)
  let q := q₀.rebase p.L
  have hq : q.Valid := hq₀.rebase hL hbase
  refine ⟨q, hq, div_self hL.ne', rfl, rfl, rfl, ?_, ?_⟩
  · have h₁ := div_le_div_of_nonneg_right
      (horizon_le_reindex hi hp hφ.tendsto_atTop) hL.le
    exact h₁.trans (horizon_div_le_rebase hi hq₀ hL hbase)
  · intro h w hn
    exact (hn.of_rebase hq₀ hL).of_reindex hφ.tendsto_atTop

/-- Uniform narrowness for near-maximizers of length one extends to every
positive length. No complexity or tolerance is moved across an exact problem. -/
theorem UniformNarrowness.for_all_lengths {ds rate S η w : ℝ}
    (hi : InitialHorizon)
    (hu : UniformNarrowness (NearMaximizer ds rate S η)
      (fun p h w => NarrowTerminal p.1 h w) rate w) :
    ∀ margin : ℝ, 0 < margin → ∃ t : ℝ, 0 < t ∧
      ∀ p : ExactProblem, p.1.S = S → p.1.η = η → p.1.d < ds + t →
        (rate - t) * p.1.L < horizon p.1 →
          NarrowTerminal p.1 ((rate + margin) * p.1.L) (w * p.1.L) := by
  intro margin hmargin
  obtain ⟨t, ht, hall⟩ := hu margin hmargin
  refine ⟨t, ht, fun p hS hη hd hH => ?_⟩
  obtain ⟨q, hq, hqL, hqd, hqS, hqη, hratio, hlift⟩ :=
    exists_unit_problem_with_narrow_lift hi p.2
  have hn : NearMaximizer ds rate S η t ⟨q, hq⟩ :=
    ⟨hqL, hqS.trans hS, hqη.trans hη, by simpa only [hqd] using hd,
      lt_of_lt_of_le ((lt_div_iff₀ p.2.L_pos).mpr hH) hratio⟩
  simpa only [mul_comm] using hlift (rate + margin) w (hall ⟨q, hq⟩ hn)

end Submission.Obl.k4_finite_width_path_realization
