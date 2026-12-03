-- Adapted from this LOT tree, obligation o139, session x0595, commit 80f43d279b65212ec0426bee00268e9c54e404ad
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SampleClassicalTransport.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.SamplePushforward
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.DoubledTransport

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit

-- The sample pushforward and entropy conversion below adapt this LOT
-- tree, o150, session x0547, revision b97671ab61901163e4e0b733ef68ebdabf9bd2ac,
-- Submission/Obl/br3_critical_packet_forced_root_reduction/Cell/Classical.lean,
-- localizer_classical_bound. Here the source carriers are the actual
-- packet indices, the original root anchor is retained, and the physical
-- geometry is in doubled rectangles with all cover losses absorbed.

/-- Classical transport on a FULL stochastic sample law in the exact
entropy form needed by repayment. Literal retained source cap counts
bound the biased source marginal; the actual sample-to-table pushforward
and both entropy conversions are derived. -/
theorem exists_sample_classical_bound_doubled (htransport : PositiveTransport)
    (γ η K τ D : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hτ : 0 < τ) (hτK : τ ≤ K) (hD : 1 ≤ D) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ n m : ℕ,
      ∀ {Ω C : Type} [Fintype Ω] [Fintype C]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace C] [MeasurableSingletonClass C]
        (q : Ω → ℝ) (atom : Ω → Fin n) (label : Ω → Fin m)
        (clock : Fin m → C) (time : C → ℝ),
      (∀ ω, 0 ≤ q ω) → (∑ ω, q ω) = 1 → Function.Injective time →
      ∀ (V X : Fin n → ℂ) (b a rtime : Fin m → ℝ) (r z w : Fin m → ℂ)
        (cls : Finset (Fin n)) (g c₀ : ℝ),
      (∀ j, rtime j = time (clock j)) →
      c₀ ∈ Set.Icc (0 : ℝ) 1 → (∀ i, ‖V i‖ ≤ D ∧ ‖X i - c₀ • V i‖ ≤ D) →
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ rtime j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
      (∀ j k, rtime j ≠ rtime k → ε ^ t ≤ |rtime j - rtime k|) →
      (∀ ω, 0 < q ω → atom ω ∈ cls) →
      (∀ ω, 0 < q ω →
        InRectangle (V (atom ω)) (z (label ω)) (r (label ω))
          (2 * ε ^ b (label ω)) (2 * ε ^ a (label ω)) ∧
        InRectangle (X (atom ω) - c₀ • V (atom ω) + rtime (label ω) • V (atom ω))
          (w (label ω)) (r (label ω))
          (2 * ε ^ (b (label ω) + t)) (2 * ε ^ (a (label ω) + t))) →
      (∀ b₀ a₀ : ℝ, 0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ L → ∀ r₀ z₀ w₀ : ℂ, ‖r₀‖ = 1 →
        (((rootCap ε V X b₀ a₀ r₀ z₀ w₀).filter (fun i => i ∈ cls)).card : ℝ) ≤
          (1 / ε) ^ (g - apertureWeight γ b₀ a₀)) →
      (∑ ω, q ω * apertureWeight γ (b (label ω)) (a (label ω))) +
        (conditional (tableMeasure q) atom label +
          2 * conditional (tableMeasure q) (fun ω => clock (label ω)) atom) / Real.log (1 / ε) ≤
        g + γ * t + η := by
  classical
  obtain ⟨ε₀, hε₀, hbound⟩ := anchored_faithful_classical_bound_doubled htransport
    γ η K τ D hγ hγ1 hη hτ hτK hD
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall t L ht htL hLK n m Ω C _ _ _ _ _ _
    q atom label clock time hq hsum hinj V X b a rtime r z w cls g c₀ htime hc₀ hdom
    hshape hsep hcls hgeometry hcounts
  let P := Cut.samplePairTable q atom label
  let p : Fin n → Fin m → ℝ := fun i j => P (i, j)
  have hp (i : Fin n) (j : Fin m) : 0 ≤ p i j := Cut.samplePairTable_nonneg q hq atom label (i, j)
  have hPsum : ∑ x, P x = 1 := by
    have hh := Cut.sum_samplePairTable q atom label (fun _ => 1)
    simp only [mul_one] at hh
    rw [hh, hsum]
  have hprob : (∑ i, ∑ j, p i j) = 1 := by rw [← hPsum, Fintype.sum_prod_type]
  have hsample (i : Fin n) (j : Fin m) (hij : 0 < p i j) :
      ∃ ω, 0 < q ω ∧ atom ω = i ∧ label ω = j := by
    dsimp only [p, P, Cut.samplePairTable, Submission.Lib.BR3PacketFinite.Information.fiberMass] at hij
    obtain ⟨ω, -, hω⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun ω _ => by split_ifs; exact hq ω; exact le_rfl)).mp hij
    split_ifs at hω with hh
    · exact ⟨ω, hω, (Prod.mk.inj hh).1, (Prod.mk.inj hh).2⟩
    · exact False.elim (lt_irrefl 0 hω)
  have hrowpos (i : Fin n) (hi : 0 < ∑ j, p i j) : ∃ ω, 0 < q ω ∧ atom ω = i := by
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := fun j => p i j) (by simpa using hi)
    obtain ⟨ω, hω, hT, -⟩ := hsample i j hj
    exact ⟨ω, hω, hT⟩
  have hmain := hbound ε hε hsmall t L ht htL hLK n m p
    (fun i => ∑ j, p i j) (fun j => ∑ i, p i j) V X b a rtime r z w g c₀
    hp hprob (fun _ => rfl) (fun _ => rfl) hc₀ hdom hshape hsep
    (fun i j hij => by
      obtain ⟨ω, hω, hT, hG⟩ := hsample i j hij
      simpa only [hT, hG] using hgeometry ω hω)
    (fun b₀ a₀ hb hba ha r₀ z₀ w₀ hr => by
      refine le_trans ?_ (hcounts b₀ a₀ hb hba ha r₀ z₀ w₀ hr)
      exact_mod_cast Finset.card_le_card (fun i hi => by
        obtain ⟨hcap, hμ⟩ := Finset.mem_filter.mp hi
        obtain ⟨ω, hω, hT⟩ := hrowpos i hμ
        exact Finset.mem_filter.mpr ⟨hcap, by rw [← hT]; exact hcls ω hω⟩))
  have htimeScore : transportScore ε (fun j => apertureWeight γ (b j) (a j)) p
      (fun i => ∑ j, p i j) rtime =
      transportScore ε (fun j => apertureWeight γ (b j) (a j)) p
        (fun i => ∑ j, p i j) clock := by
    rw [show rtime = time ∘ clock from funext htime]
    exact Submission.Lib.BR3PacketAssembly.Information.transportScore_time_comp_injective
      p _ ε _ clock time hinj
  rw [htimeScore] at hmain
  have hent := Submission.Lib.BR3PacketAssembly.Information.transportScore_add_particle_entropy
    p hp hprob ε (fun j => apertureWeight γ (b j) (a j)) clock
  dsimp only at hent
  rw [hent] at hmain
  have hw : (∑ i, ∑ j, p i j * apertureWeight γ (b j) (a j)) =
      ∑ ω, q ω * apertureWeight γ (b (label ω)) (a (label ω)) := by
    rw [← Fintype.sum_prod_type (f := fun x : Fin n × Fin m => p x.1 x.2 *
      apertureWeight γ (b x.2) (a x.2))]
    exact Cut.sum_samplePairTable q atom label (fun x => apertureWeight γ (b x.2) (a x.2))
  have hμ : tableMeasure (fun x : Fin n × Fin m => p x.1 x.2) = tableMeasure P := rfl
  have hc1 : conditional (tableMeasure (fun x : Fin n × Fin m => p x.1 x.2)) Prod.fst Prod.snd =
      conditional (tableMeasure q) atom label := by
    rw [hμ]
    unfold conditional
    rw [← Cut.entropy_samplePairTable q hq atom label (fun x => (x.1, x.2)),
      ← Cut.entropy_samplePairTable q hq atom label Prod.snd]
  have hc2 : conditional (tableMeasure (fun x : Fin n × Fin m => p x.1 x.2))
      (fun x => clock x.2) Prod.fst = conditional (tableMeasure q) (fun ω => clock (label ω)) atom := by
    rw [hμ]
    unfold conditional
    rw [← Cut.entropy_samplePairTable q hq atom label (fun x => (clock x.2, x.1)),
      ← Cut.entropy_samplePairTable q hq atom label Prod.fst]
  rwa [hw, hc1, hc2] at hmain

end Submission.Obl.br3_forced_root_gap_rate_improvement
