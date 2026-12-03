/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/ForcedCriterion.lean.
Earlier source attribution, where present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Metrics
import Submission.Obl.br3_critical_packet_forced_root_reduction.ForcedNormalization

/-!
A finite formulation of the forced-root alternative. The window and gap
are fixed across all outer accuracies. Each accuracy may have its own
analytic class, which remains fixed as the precision tends to zero.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open Filter

/-- One row of canonical, duration-one, near-saturating physical tests. -/
structure CanonicalUnitRow (γ β η : ℝ) where
  bounds : ClassBounds
  bounds_valid : bounds.Valid
  tests : ℕ → ScoreTest
  valid : ∀ n, (tests n).Valid bounds γ
  precision : Tendsto (fun n => (tests n).system.ε) atTop (nhds 0)
  duration : ∀ n, (tests n).system.t = 1
  canonical : ∀ n, (tests n).rootBound = (PacketSystem.rootLevel (tests n).system) γ
  saturated : ∀ n, (tests n).deficit γ β ≤ η

def CanonicalUnitRow.RootGap {γ β η : ℝ} (row : CanonicalUnitRow γ β η)
    (α κ : ℝ) : Prop :=
  ∀ n, κ ≤ (PacketSystem.rootLevel (row.tests n).system) γ -
    (PacketSystem.rootWideLevel (row.tests n).system) γ α

/-- A fixed positive root window and gap persist at every outer accuracy. -/
def ForcedSaturation (γ β : ℝ) : Prop :=
  ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧
    ∀ η : ℝ, 0 < η → ∃ row : CanonicalUnitRow γ β η, row.RootGap α κ

theorem exists_canonicalUnitRow {γ β η : ℝ} (hγ : 0 ≤ γ)
    (hG : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ)) (hη : 0 < η) :
    Nonempty (CanonicalUnitRow γ β η) := by
  obtain ⟨B, hB, tests, hlim, htests⟩ :=
    exists_canonical_unit_saturation_row hγ hG hfail hη
  refine ⟨⟨B, hB, tests, fun n => (htests n).1, hlim,
    fun n => (htests n).2.1, fun n => (htests n).2.2.1, ?_⟩⟩
  intro n
  have hd := ScoreTest.deficit_lt_of_lt_score
    (PacketSystem.ℓ_pos_of_inClass (htests n).1.1) (htests n).2.2.2.1
  rw [(htests n).2.1, mul_one] at hd
  exact hd.le

/-- Finite witnesses at every precision produce an actual fixed-class row. -/
theorem canonicalUnitRow_of_small_precision {γ β η α κ : ℝ} {B : ClassBounds}
    (hB : B.Valid)
    (hwitness : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
      T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = 1 ∧
        T.rootBound = (PacketSystem.rootLevel T.system) γ ∧ T.deficit γ β ≤ η ∧
        κ ≤ (PacketSystem.rootLevel T.system) γ - (PacketSystem.rootWideLevel T.system) γ α) :
    ∃ row : CanonicalUnitRow γ β η, row.RootGap α κ := by
  classical
  have hex (n : ℕ) := hwitness (1 / ((n : ℝ) + 1)) (by positivity)
  choose tests htests using hex
  refine ⟨⟨B, hB, tests, fun n => (htests n).1, ?_,
    fun n => (htests n).2.2.1, fun n => (htests n).2.2.2.1,
    fun n => (htests n).2.2.2.2.1⟩, fun n => (htests n).2.2.2.2.2⟩
  exact squeeze_zero (fun n => (htests n).1.1.1.le)
    (fun n => (htests n).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- If no forced array exists, the accuracy excluding each fixed root gap
is independent of the class. The precision threshold may depend on the class. -/
theorem no_forced_root_gap_threshold {γ β : ℝ} (hnot : ¬ ForcedSaturation γ β)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ClassBounds, B.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
        T.Valid B γ → T.system.ε < ε₀ → T.system.t = 1 →
        T.rootBound = (PacketSystem.rootLevel T.system) γ → T.deficit γ β ≤ η →
        (PacketSystem.rootLevel T.system) γ - (PacketSystem.rootWideLevel T.system) γ α < κ := by
  classical
  by_contra h
  push_neg at h
  apply hnot
  refine ⟨α, κ, hα, hκ, ?_⟩
  intro η hη
  obtain ⟨B, hB, hBfail⟩ := h η hη
  apply canonicalUnitRow_of_small_precision hB
  intro ε₀ hε₀
  obtain ⟨T, hT, hε, ht, hcan, hdef, hgap⟩ := hBfail ε₀ hε₀
  exact ⟨T, hT, hε, ht, hcan, hdef, hgap⟩

/-- Normalize an entire fixed-class row with varying durations. A common
upper duration bound gives one positive gap and window for the whole row. -/
theorem canonicalUnitRow_of_bounded_durations
    {γ β η α κ D : ℝ} {B : ClassBounds} (hB : B.Valid) (hγ : 0 ≤ γ)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (tests : ℕ → ScoreTest) (hvalid : ∀ n, (tests n).Valid B γ)
    (hlim : Tendsto (fun n => (tests n).system.ε) atTop (nhds 0))
    (hdur : ∀ n, (tests n).system.t ≤ D)
    (hcan : ∀ n, (tests n).rootBound = (PacketSystem.rootLevel (tests n).system) γ)
    (hsat : ∀ n, (tests n).deficit γ β ≤ η * (tests n).system.t)
    (hgap : ∀ n, κ ≤ (PacketSystem.rootLevel (tests n).system) γ -
      (PacketSystem.rootWideLevel (tests n).system) γ α) :
    ∃ row : CanonicalUnitRow γ β η, row.RootGap (α / D) (κ / D) := by
  refine ⟨⟨(ClassBounds.unitDuration B), ClassBounds.valid_unitDuration hB,
    fun n => (ScoreTest.unitDuration (tests n)),
    fun n => ScoreTest.valid_unitDuration hB (hvalid n),
    ScoreTest.precision_tendsto_unitDuration hB tests hvalid hlim,
    fun n => ScoreTest.duration_unitDuration hB (hvalid n), ?_, ?_⟩, ?_⟩
  · intro n
    change (tests n).rootBound / (tests n).system.t =
      (PacketSystem.rootLevel (PacketSystem.reclock (tests n).system (tests n).system.t)) γ
    rw [hcan n, PacketSystem.rootLevel_reclock (tests n).system (hvalid n).1.1
      (PacketSystem.t_pos_of_inClass hB (hvalid n).1) hγ
      (PacketSystem.ℓ_pos_of_inClass (hvalid n).1)]
  · intro n
    rw [ScoreTest.deficit_unitDuration hB (hvalid n)]
    exact (div_le_iff₀ (PacketSystem.t_pos_of_inClass hB (hvalid n).1)).mpr (hsat n)
  · intro n
    exact ScoreTest.root_gap_unitDuration_uniform hB (hvalid n) hγ hα hκ (hdur n) (hgap n)

/-- The same fixed outer accuracy excludes a root gap for all durations
in a common bounded interval. Each class supplies its own lower duration. -/
theorem no_forced_root_gap_threshold_bounded_duration {γ β : ℝ}
    (hnot : ¬ ForcedSaturation γ β) (hγ : 0 ≤ γ)
    {α κ D : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hD : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ClassBounds, B.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
        T.Valid B γ → T.system.ε < ε₀ → T.system.t ≤ D →
        T.rootBound = (PacketSystem.rootLevel T.system) γ → T.deficit γ β ≤ η * T.system.t →
        (PacketSystem.rootLevel T.system) γ - (PacketSystem.rootWideLevel T.system) γ α < κ := by
  classical
  by_contra h
  push_neg at h
  apply hnot
  refine ⟨α / D, κ / D, div_pos hα hD, div_pos hκ hD, ?_⟩
  intro η hη
  obtain ⟨B, hB, hBfail⟩ := h η hη
  have hex (n : ℕ) := hBfail (1 / ((n : ℝ) + 1)) (by positivity)
  choose tests htests using hex
  apply canonicalUnitRow_of_bounded_durations hB hγ hα.le hκ.le tests
    (fun n => (htests n).1)
    (squeeze_zero (fun n => (htests n).1.1.1.le)
      (fun n => (htests n).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
    (fun n => (htests n).2.2.1) (fun n => (htests n).2.2.2.1)
    (fun n => (htests n).2.2.2.2.1) (fun n => (htests n).2.2.2.2.2)

/-- Valid growth supplies the lower saturation comparison within each
fixed row, even though no analytic bound is common to different rows. -/
theorem CanonicalUnitRow.eventually_deficit_ge {γ β η : ℝ}
    (row : CanonicalUnitRow γ β η) (hG : PacketGrowth γ β)
    {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ n in atTop, -ν ≤ (row.tests n).deficit γ β := by
  obtain ⟨ε₀, hε₀, hlower⟩ := PacketGrowth.deficit_ge hG row.bounds_valid hν
  have he : ∀ᶠ n in atTop, (row.tests n).system.ε < ε₀ :=
    row.precision.eventually (Iio_mem_nhds hε₀)
  filter_upwards [he] with n hn
  have h := hlower (row.tests n) (row.valid n) hn
  simpa only [row.duration n, mul_one] using h

/-- The forced-array alternative has an equivalent formulation using
only finite tests at every precision. The positive window and gap remain
fixed before every outer accuracy and its analytic class. -/
theorem forcedSaturation_iff_finite_witnesses (γ β : ℝ) :
    ForcedSaturation γ β ↔
      ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ η : ℝ, 0 < η →
        ∃ B : ClassBounds, B.Valid ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
          T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = 1 ∧
          T.rootBound = PacketSystem.rootLevel T.system γ ∧ T.deficit γ β ≤ η ∧
          κ ≤ PacketSystem.rootLevel T.system γ - PacketSystem.rootWideLevel T.system γ α := by
  constructor
  · rintro ⟨α, κ, hα, hκ, hrows⟩
    refine ⟨α, κ, hα, hκ, ?_⟩
    intro η hη
    obtain ⟨row, hgap⟩ := hrows η hη
    refine ⟨row.bounds, row.bounds_valid, ?_⟩
    intro ε₀ hε₀
    obtain ⟨n, hn⟩ := (row.precision.eventually (Iio_mem_nhds hε₀)).exists
    exact ⟨row.tests n, row.valid n, hn, row.duration n, row.canonical n,
      row.saturated n, hgap n⟩
  · rintro ⟨α, κ, hα, hκ, hwitnesses⟩
    refine ⟨α, κ, hα, hκ, ?_⟩
    intro η hη
    obtain ⟨B, hB, htests⟩ := hwitnesses η hη
    exact canonicalUnitRow_of_small_precision hB htests

end Submission.Obl.br3_critical_packet_forced_root_reduction
