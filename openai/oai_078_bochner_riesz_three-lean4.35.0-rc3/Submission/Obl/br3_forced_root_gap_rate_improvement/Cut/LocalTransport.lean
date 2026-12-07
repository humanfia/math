-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/LocalTransport.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.DoubledTransport
import Submission.Lib.BR3ApertureCoherence.FiniteLawScores
import Submission.Lib.BR3PacketScore.TransportGrowth

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit
open Submission.Lib.BR3PacketScore

/-- Every positive entry of the actual uniform contributor marginal has
an original positive endpoint sample and a literal candidate witness. -/
theorem contributorTable_positive_support {n m k : ℕ} {Z : Type} [Fintype Z]
    [DecidableEq Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : Fin m → Fin k → ℝ) (hp : ∀ o d, 0 ≤ p o d)
    (ζ : Fin m → Z) (cand : Z → Finset (Fin n)) {i : Fin n} {d : Fin k}
    (hpos : 0 < contributorTable p ζ cand i d) :
    ∃ o : Fin m, 0 < p o d ∧ i ∈ cand (ζ o) := by
  classical
  let ν := contributorLaw p ζ cand
  have hν : ∀ x, 0 ≤ ν x := by
    intro x
    dsimp [ν, contributorLaw, uniformCandidateLaw, pairTable]
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun o _ => hp o _) (Nat.cast_nonneg _)
    · exact le_rfl
  change 0 < ∑ x, if (x.2, x.1.2) = (i, d) then ν x else 0 at hpos
  obtain ⟨x, -, hx⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun x _ => by split_ifs; exact hν x; exact le_rfl)).mp hpos
  split_ifs at hx with heq
  · rcases x with ⟨⟨z, d'⟩, i'⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hmem : i' ∈ cand z := by
      by_contra hn
      simp [ν, contributorLaw, uniformCandidateLaw, hn] at hx
    have hcard : (0 : ℝ) < (cand z).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
    have hpz : 0 < coarsenTable ζ p z d' :=
      (div_pos_iff_of_pos_right hcard).mp
        (by simpa only [ν, contributorLaw, uniformCandidateLaw, pairTable, ite_eq_left hmem] using hx)
    obtain ⟨o, ho, hpo⟩ := (Finset.sum_pos_iff_of_nonneg (fun o _ => hp o d')).mp hpz
    have hζ : ζ o = z := (Finset.mem_filter.mp ho).2
    exact ⟨o, hpo, by simpa only [hζ] using hmem⟩
  · exact (lt_irrefl 0 hx).elim

/-- The classical part of the local off-boundary estimate. The actual
uniform contributor table is constructed from the current endpoint law.
Its marginal is allowed to be biased; packet-anchor cap counts and faithful
line rectangles imply the needed stochastic classical bound. All physical
mass, support and finite prediction inputs are displayed explicitly. -/
theorem local_packet_transport_bound (htransport : PositiveTransport)
    (γ η K τ D : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hτ : 0 < τ) (hτK : τ ≤ K) (hD : 1 ≤ D) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K →
      ∀ n m k : ℕ, ∀ (Z C : Type) [Fintype Z] [Fintype C]
        [DecidableEq Z] [DecidableEq C] [MeasurableSpace Z] [MeasurableSpace C]
        [MeasurableSingletonClass Z] [MeasurableSingletonClass C],
      ∀ (p : Fin m → Fin k → ℝ) (mass : Fin m → ℝ) (ζ : Fin m → Z)
        (cand : Z → Finset (Fin n)) (Ct : Z → C) (Dt : Fin k → C)
        (time : C → ℝ) (V X : Fin n → ℂ) (b a : Fin k → ℝ)
        (r z w : Fin k → ℂ) (cls : Finset (Fin n)) (zlist : Fin n → C → Finset (Z))
        (N Λ : ℕ) (massBound g c₀ : ℝ),
        (∀ o d, 0 ≤ p o d) → (∑ o, ∑ d, p o d) = 1 →
        (∀ o, 0 ≤ mass o) → (∀ o d, 0 < p o d → 0 < mass o) →
        0 < massBound →
        (∀ o d, 0 < p o d → (cand (ζ o)).Nonempty ∧
          coarsenMass ζ mass (ζ o) ≤ massBound * (cand (ζ o)).card) →
        (∀ o d, 0 < p o d → Ct (ζ o) = Dt d) →
        cls.card ≤ N → (∀ z, cand z ⊆ cls) →
        (∀ i c, (zlist i c).card ≤ Λ) →
        (∀ o d i, 0 < p o d → i ∈ cand (ζ o) → ζ o ∈ zlist i (Ct (ζ o))) →
        Function.Injective time → c₀ ∈ Set.Icc (0 : ℝ) 1 →
        (∀ i, ‖V i‖ ≤ D ∧ ‖X i - c₀ • V i‖ ≤ D) →
        (∀ d, 0 ≤ b d ∧ b d ≤ a d ∧ a d + t ≤ L ∧
          time (Dt d) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r d‖ = 1) →
        (∀ d d', time (Dt d) ≠ time (Dt d') → e ^ t ≤ |time (Dt d) - time (Dt d')|) →
        (∀ i d, 0 < contributorTable p ζ cand i d →
          InRectangle (V i) (z d) (r d) (2 * e ^ b d) (2 * e ^ a d) ∧
          InRectangle (X i - c₀ • V i + time (Dt d) • V i) (w d) (r d)
            (2 * e ^ (b d + t)) (2 * e ^ (a d + t))) →
        (∀ b₀ a₀ : ℝ, 0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ L → ∀ r₀ z₀ w₀ : ℂ, ‖r₀‖ = 1 →
          (((rootCap e V X b₀ a₀ r₀ z₀ w₀).filter
            (fun i => 0 < ∑ d, contributorTable p ζ cand i d)).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight γ b₀ a₀)) →
        packetScoreNat p mass (fun d => apertureWeight γ (b d) (a d)) (Real.log (1 / e)) ≤
          Real.log N + (3 / 2 : ℝ) * Real.log massBound +
            Real.log (1 / e) * (g + γ * t + η) / 2 + (3 / 2 : ℝ) * Real.log Λ := by
  classical
  obtain ⟨ε₀, hε₀, hfaith⟩ := anchored_faithful_classical_bound_doubled htransport γ η K τ D
    hγ hγ1 hη hτ hτK hD
  refine ⟨ε₀, hε₀, ?_⟩
  intro e he hes t L ht htL hLK n m k Z C _ _ _ _ _ _ _ _ p mass ζ cand Ct Dt time V X b a r z w
    cls zlist N Λ massBound g c₀ hp hprob hm hpos hmassBound hmass htime
    hN hcls hΛ hz hinj hc₀ hbound hshape hsep hcompat hcount
  let pZ := coarsenTable ζ p
  let pi : Z × Fin k → ℝ := pairTable pZ
  let extended := contributorLaw p ζ cand
  have hpZ : ∀ j d, 0 ≤ pZ j d := fun j d => Finset.sum_nonneg fun o _ => hp o d
  have hpZsum : ∑ j, ∑ d, pZ j d = 1 := by
    have hh := sum_table_mul_comp ζ p (fun _ _ => (1 : ℝ))
    simp only [mul_one] at hh
    rw [← hh, hprob]
  have hpi : ∀ x, 0 ≤ pi x := fun x => hpZ x.1 x.2
  have hpisum : ∑ x, pi x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hpZsum
  have hne : ∀ x, 0 < pi x → (cand x.1).Nonempty := by
    intro x hx
    dsimp only [pi, pZ, pairTable, coarsenTable] at hx
    obtain ⟨o, ho, hpo⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun o _ => hp o x.2)).mp hx
    have hζo : ζ o = x.1 := (Finset.mem_filter.mp ho).2
    simpa only [hζo] using (hmass o x.2 hpo).1
  obtain ⟨henn, -, hesum, -, -⟩ := uniformCandidateLaw_spec pi Prod.fst cand hpi hpisum hne
  have hext : ∀ x, 0 ≤ extended x := fun x => henn x.1 x.2
  have hextsum : ∑ x, extended x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hesum
  let q := contributorTable p ζ cand
  have hq : ∀ i d, 0 ≤ q i d := fun i d =>
    pushTable_nonneg hext (fun x => (x.2, x.1.2)) (i, d)
  have hqsum : ∑ i, ∑ d, q i d = 1 := by
    have hh := pushTable_sum extended (fun x => (x.2, x.1.2))
    rw [Fintype.sum_prod_type] at hh
    exact hh.trans hextsum
  let μ := fun i => ∑ d, q i d
  let ν := fun d => ∑ i, q i d
  have hscore := hfaith e he hes t L ht htL hLK n k q μ ν V X b a
    (fun d => time (Dt d)) r z w g c₀ hq hqsum (fun _ => rfl) (fun _ => rfl)
    hc₀ hbound hshape hsep hcompat hcount
  have hembed := Submission.Lib.BR3ApertureCoherence.transportScore_time_embedding
    e (fun d => apertureWeight γ (b d) (a d)) q μ Dt time hinj
  change transportScore e (fun d => apertureWeight γ (b d) (a d)) q μ
    (fun d => time (Dt d)) = _ at hembed
  rw [hembed] at hscore
  have hell : 0 < Real.log (1 / e) :=
    Real.log_pos ((one_lt_div he).mpr (hes.trans_le (min_le_right _ _)))
  have hPT : Real.log (1 / e) * transportScore e
      (fun d => apertureWeight γ (b d) (a d)) q μ Dt + massEntropy μ ≤
      Real.log (1 / e) * (g + γ * t + η) := by
    have hh := mul_le_mul_of_nonneg_left hscore hell.le
    rw [mul_add, mul_div_cancel₀ _ hell.ne'] at hh
    exact hh
  exact packet_transport_growth_bound p hp hprob mass hm hpos
    (fun d => apertureWeight γ (b d) (a d)) ζ cand hmassBound hmass Ct Dt htime
    cls hN hcls zlist hΛ hz he (hes.trans_le (min_le_right _ _)) hPT

end Submission.Obl.br3_forced_root_gap_rate_improvement
