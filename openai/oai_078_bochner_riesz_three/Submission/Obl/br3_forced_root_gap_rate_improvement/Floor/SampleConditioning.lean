/-
Adapted from this LOT tree, obligation o060, session x0568, branch x0568 at
c3daf35, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/SampleConditioning.lean.
Only the namespace and the module paths were changed.
-/
import Submission.Obl.br3_forced_root_gap_rate_improvement.Floor.Floor
import Submission.Lib.BR3ApertureCoherence.FiniteConditioning
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Obl.br3_packet_preliminary_rate.TableBridge

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Floor

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ApertureCoherence
open Submission.Obl.br3_packet_preliminary_rate

/- The following two finite partition calculations are adapted from this
LOT tree, o149 session x0543, PartitionScore.lean on branch x0543 at
749eaf3dd21603ab35cc93e08f4135d8494ff705. The entropy disintegration is
imported from the accepted BR3ApertureCoherence.FiniteConditioning. -/

theorem sample_partition_expectation {Ω J : Type*} [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (f : Ω → ℝ) :
    (∑ j, π j * ∑ ω, q j ω * f ω) = ∑ ω, p ω * f ω := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← hjoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp

/-- The finite partition may depend on every old stochastic sample label. -/
theorem sample_partition_score_le {Ω J O D : Type*}
    [Fintype Ω] [Fintype J] [Fintype O] [Fintype D]
    [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace O] [MeasurableSpace D]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
    [MeasurableSingletonClass O] [MeasurableSingletonClass D]
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hq : ∀ j ω, 0 ≤ q j ω) (hqprob : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (X : Ω → O) (Y : Ω → D) (m : O → ℝ) (w : D → ℝ) (ell : ℝ) :
    frozenScore (FiniteObservations.table p X Y) m w ell ≤
      entropy (tableMeasure p) tag +
      (1 / 2 : ℝ) * conditional (tableMeasure p) tag Y +
      ∑ j, π j * frozenScore (FiniteObservations.table (q j) X Y) m w ell := by
  let μ := tableMeasure p
  have : IsProbabilityMeasure μ := tableMeasure_probability p hp hprob
  have hHX := entropy_comp_le μ
    (Measurable.of_discrete : Measurable (fun ω => (tag ω, X ω))) Prod.snd
  change entropy μ X ≤ entropy μ (fun ω => (tag ω, X ω)) at hHX
  rw [entropy_partition_joint p tag π q hp hprob hq hqprob hjoint] at hHX
  have hHY := conditional_triangle μ
    (Measurable.of_discrete : Measurable X)
    (Measurable.of_discrete : Measurable tag)
    (Measurable.of_discrete : Measurable Y)
  rw [conditional_partition_average p tag π q hp hprob hq hqprob hjoint] at hHY
  rw [frozenScore_jointTable p hp hprob X Y]
  simp_rw [frozenScore_jointTable (q _) (hq _) (hqprob _), mul_add,
    Finset.sum_add_distrib, mul_left_comm (π _), ← Finset.mul_sum]
  rw [sample_partition_expectation p tag π q hjoint (fun ω => Real.log (m (X ω))),
    sample_partition_expectation p tag π q hjoint (fun ω => w (Y ω))]
  change entropy μ X + _ + _ + _ ≤ entropy μ tag + _ + _
  linarith

/-- Every positive part of a full-sample disintegration is a literal
endpoint law on the original physical system. -/
theorem endpointLaw_sample_partition {Ω J : Type*} [Fintype Ω] [Fintype J]
    {S : PacketSystem} {k : ℕ} (D : Fin k → Aperture)
    (p : Ω → ℝ) (site : Ω → Fin S.m) (label : Ω → Fin k)
    (hp : ∀ ω, 0 ≤ p ω) (hphysical : S.EndpointLaw (FiniteObservations.table p site label) D)
    (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (hq : ∀ j ω, 0 ≤ q j ω) (hqprob : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    {j : J} (hj : 0 < π j) :
    S.EndpointLaw (FiniteObservations.table (q j) site label) D := by
  refine ⟨FiniteObservations.table_nonneg (hq j) site label, ?_, ?_⟩
  · rw [FiniteObservations.table_total, hqprob j]
  · apply FiniteObservations.table_property_of_support (hq j) site label
    intro ω hω
    have hpos : 0 < if tag ω = j then p ω else 0 := by
      rw [hjoint]
      exact mul_pos hj hω
    have hpω : 0 < p ω := by
      split_ifs at hpos
      · exact hpos
      · exact (lt_irrefl 0 hpos).elim
    exact hphysical.2.2 (site ω) (label ω)
      ((FiniteObservations.table_pos_iff hp site label _ _).mpr ⟨ω, rfl, rfl, hpω⟩)

/-- Any full-sample event of probability at least 1/4 preserves physical
near saturation. The system, root certificate, sites and aperture labels
are unchanged. One precision works before all finite sample spaces and
all events, even those using auxiliary incoming randomness. -/
theorem exists_saturated_sample_event_restriction {γ β δ : ℝ}
    (hG : PacketGrowth γ β) (hδ : 0 < δ) (B : ClassBounds) (hB : B.Valid) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K → ∀ (k : ℕ) (D : Fin k → Aperture)
      (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (site : Ω → Fin S.m) (label : Ω → Fin k),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
      S.EndpointLaw (FiniteObservations.table p site label) D →
      (K + β * S.t) * S.ℓ - δ * S.t * S.ℓ ≤
        S.scoreNat γ (FiniteObservations.table p site label) D →
      ∀ E : Ω → Prop, (1 / 4 : ℝ) ≤ (∑ ω, if E ω then p ω else 0) →
      ∃ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω = (if E ω then p ω else 0) / (∑ ω, if E ω then p ω else 0)) ∧
        S.EndpointLaw (FiniteObservations.table q site label) D ∧
        (K + β * S.t) * S.ℓ - 12 * δ * S.t * S.ℓ ≤
          S.scoreNat γ (FiniteObservations.table q site label) D := by
  obtain ⟨eg, heg, Hgrowth⟩ := hG B hB δ hδ
  obtain ⟨ec, hec, Hcost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (3 / 2 : ℝ) * Real.log 2) (κ := δ * B.tlo) (mul_pos hδ hB.2.1)
  refine ⟨min eg ec, lt_min heg hec, ?_⟩
  intro S hS hε K hK k D Ω _ p site label hp hprob hphysical hsat E hE
  let : MeasurableSpace Ω := ⊤
  let tag : Ω → Bool := fun ω => decide (E ω)
  let π := fiberMass p tag
  obtain ⟨q, hq, hqprob, hjoint⟩ := exists_normalized_partition_laws p tag hp hprob
  have hπ : ∀ j, 0 ≤ π j := fun j => Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact hp ω
    · exact le_rfl
  have hπsum : π false + π true = 1 := by
    have h := fiber_sum_mul p tag (fun _ => (1 : ℝ))
    simpa only [mul_one, hprob, Fintype.sum_bool, add_comm] using h
  have hπtrue : π true = ∑ ω, if E ω then p ω else 0 := by
    simp only [π, fiberMass, tag, decide_eq_true_eq]
  have hπlower : (1 / 4 : ℝ) ≤ π true := by simpa only [hπtrue] using hE
  have hπpos : 0 < π true := lt_of_lt_of_le (by norm_num) hπlower
  have htrue := endpointLaw_sample_partition D p site label hp hphysical
    tag π q hq hqprob hjoint hπpos
  have hformula : ∀ ω, q true ω =
      (if E ω then p ω else 0) / (∑ ω, if E ω then p ω else 0) := by
    intro ω
    rw [← hπtrue, eq_div_iff hπpos.ne']
    simpa only [tag, decide_eq_true_eq, mul_comm] using (hjoint ω true).symm
  have hell := S.ell_pos hS
  have ht : 0 < S.t := hB.2.1.trans_le hS.2.2.2.2.2.1
  let R := (K + β * S.t) * S.ℓ
  let tol := δ * S.t * S.ℓ
  have htol : 0 ≤ tol := by dsimp [tol]; positivity
  have hcost : (3 / 2 : ℝ) * Real.log 2 ≤ tol := by
    have h := (div_lt_iff₀ hell).mp
      (Hcost S.ε hS.1 (lt_min (hε.trans_le (min_le_right _ _)) hS.2.1))
    have hlo := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS.2.2.2.2.2.1 hδ.le) hell.le
    dsimp only [tol]
    linarith
  have hcomp : π false * S.scoreNat γ (FiniteObservations.table (q false) site label) D ≤
      π false * (R + tol) := by
    rcases (hπ false).eq_or_lt with hz | hpos
    · rw [← hz, zero_mul, zero_mul]
    · apply mul_le_mul_of_nonneg_left _ hpos.le
      have hfalse := endpointLaw_sample_partition D p site label hp hphysical
        tag π q hq hqprob hjoint hpos
      have h := Hgrowth S hS (hε.trans_le (min_le_left _ _)) K hK k
        (FiniteObservations.table (q false) site label) D hfalse
      dsimp only [R, tol]
      nlinarith only [h]
  have hsplit := sample_partition_score_le p tag π q hp hprob hq hqprob hjoint
    site label S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ
  simp only [← S.scoreNat_eq_frozenScore, Fintype.sum_bool] at hsplit
  have : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  have hent := entropy_le_log_card (tableMeasure p) tag
  have hcond := conditional_le_entropy (tableMeasure p)
    (Measurable.of_discrete : Measurable tag) (Measurable.of_discrete : Measurable label)
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hent
  have hdef : π true * (R - S.scoreNat γ (FiniteObservations.table (q true) site label) D) ≤
      3 * tol := by
    have hfalse : π false = 1 - π true := by linarith only [hπsum]
    have htolpart := mul_nonneg hπpos.le htol
    change R - tol ≤ _ at hsat
    rw [hfalse] at hsplit hcomp
    nlinarith only [hsplit, hcomp, hsat, hent, hcond, hcost, htolpart]
  refine ⟨q true, hq true, hqprob true, hformula, htrue, ?_⟩
  suffices R - 12 * tol ≤ S.scoreNat γ (FiniteObservations.table (q true) site label) D by
    dsimp only [R, tol] at this
    nlinarith only [this]
  by_cases hhigh : R ≤ S.scoreNat γ (FiniteObservations.table (q true) site label) D
  · linarith
  have hscale := mul_le_mul_of_nonneg_right hπlower
    (show 0 ≤ R - S.scoreNat γ (FiniteObservations.table (q true) site label) D by linarith)
  nlinarith only [hscale, hdef]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Floor
