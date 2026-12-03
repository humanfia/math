-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/AnchoredTransport.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Lib.BR3ApertureCoherence.RootPullback
import Submission.Lib.BR3PacketAssembly.SupportTransport

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit
open Submission.Lib.BR3RootSupremum

/-- Moving a root position at an anchor in `[0,1]` to its line intercept
costs only a fixed rectangle cover. The same arbitrary particle marginal
is retained throughout the stochastic root test. -/
theorem rootBound_at_intercept {n : ℕ} {e γ L h c₀ : ℝ}
    {μ : Fin n → ℝ} {V X : Fin n → ℂ}
    (he : 0 < e) (he1 : e < 1) (hμ : ∑ i, μ i = 1)
    (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) (hroot : RootBound e γ L μ V X h) :
    RootBound e γ L μ V (fun i => X i - c₀ • V i)
      (h + Real.log 16 / Real.log (1 / e)) := by
  intro k q b a r z w hq hrow hshape hcompat
  let O : RootObservation e γ L μ V (fun i => X i - c₀ • V i) :=
    ⟨k, q, b, a, r, z, w, hq, hrow, hshape, hcompat⟩
  have hpull := Submission.Lib.BR3ApertureCoherence.rootObservation_score_le_of_doubled_pullback
    (gain := 0) he he1 hμ hroot O b a r z (fun j => w j + c₀ • z j) hshape
    (by intro j; simp only [O, add_zero]; exact le_rfl) ?_
  · change O.score ≤ _
    simpa only [sub_zero] using hpull
  · intro i j hij
    obtain ⟨hv, hx⟩ := hcompat i j hij
    have hneg : InRectangle (-V i) (-z j) (r j) (e ^ b j) (e ^ a j) := by
      have hid : (-V i - -z j) * r j = -((V i - z j) * r j) := by ring
      simpa only [InRectangle, hid, Complex.neg_re, Complex.neg_im, abs_neg] using hv
    have hback := transport_rectangle_to_root (A := X i) (P := 1) hc₀ le_rfl hneg
      (by simpa only [smul_neg, sub_eq_add_neg, mul_one] using hx)
    have hv' : InRectangle (V i) (z j) (r j) (2 * e ^ b j) (2 * e ^ a j) :=
      ⟨hv.1.trans (by linarith [Real.rpow_pos_of_pos he (b j)]),
        hv.2.trans (by linarith [Real.rpow_pos_of_pos he (a j)])⟩
    refine ⟨hv', ?_⟩
    simpa only [smul_neg, sub_neg_eq_add] using hback

/-- Exact positive transport applied to a root bound, in the reusable
transport-score convention. Both finite populations are chosen after the
uniform precision threshold. -/
theorem positive_transport_score_bound (htransport : PositiveTransport)
    (γ κ K τ D : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hκ : 0 < κ)
    (hτ : 0 < τ) (hτK : τ ≤ K) (hD : 1 ≤ D) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K →
      ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ)
        (V A : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ),
        (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
        (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) →
        (∀ i, ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) →
        (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
          c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
        (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) →
        (∀ i j, 0 < p i j → InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
          InRectangle (A i + c j • V i) (w j) (r j) (e ^ (b j + t)) (e ^ (a j + t))) →
        RootBound e γ L μ V A h →
        transportScore e (fun j => apertureWeight γ (b j) (a j)) p μ c ≤ h + γ * t + κ := by
  obtain ⟨e₀, he₀, htr⟩ := htransport γ κ K τ D hγ hγ1 hκ hτ hτK hD
  refine ⟨e₀, he₀, ?_⟩
  intro e he hes t L ht htL hLK n m p μ ν V A b a c r z w h
    hp hprob hrow hcol hbound hshape hsep hcompat hroot
  have hs := htr e he hes t L ht htL hLK n m p μ ν V A b a c r z w h
    hp hprob hrow hcol hbound hshape hsep
    (fun i j hij => by simpa only [InRectangle, and_assoc] using hcompat i j hij)
    (by
      intro k q b₀ a₀ r₀ z₀ w₀ hq hqrow hqshape hqcompat
      exact hroot k q b₀ a₀ r₀ z₀ w₀ hq hqrow hqshape
        (fun i j hij => by simpa only [InRectangle, and_assoc] using hqcompat i j hij))
  have hweight : (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) =
      ∑ i, ∑ j, p i j * apertureWeight γ (b j) (a j) := by
    simp_rw [hcol]
    rw [Finset.sum_comm]
    simp only [apertureWeight, Finset.sum_mul]
  have hinfo : tableInformation p = ∑ i, ∑ j, p i j * Real.log (p i j / (μ i * ν j)) := by
    rw [tableInformation_eq_sum p hp]
    simp_rw [hrow, hcol]
  have hsum : (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
      2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) =
      tableInformation p + 2 * ∑ i, ∑ j, p i j * Real.log (fiberMass (p i) c (c j) / μ i) := by
    rw [hinfo]
    simp only [fiberMass, mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
  rw [hweight, hsum, add_div] at hs
  unfold transportScore
  simp only [mul_div_assoc] at hs ⊢
  linarith

/-- Root-cap counts at the packet anchor control faithful classical
transport for every biased candidate marginal. Neither an intercept-cap
count nor a separate stochastic root bound is an additional hypothesis.
The fixed cover loss is absorbed before the finite populations are chosen. -/
theorem anchored_faithful_classical_bound (htransport : PositiveTransport)
    (γ η K τ D : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hτ : 0 < τ) (hτK : τ ≤ K) (hD : 1 ≤ D) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K →
      ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ)
        (V X : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (g c₀ : ℝ),
        (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
        (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) →
        c₀ ∈ Set.Icc (0 : ℝ) 1 → (∀ i, ‖V i‖ ≤ D ∧ ‖X i - c₀ • V i‖ ≤ D) →
        (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
          c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
        (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) →
        (∀ i j, 0 < p i j → InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
          InRectangle (X i - c₀ • V i + c j • V i) (w j) (r j)
            (e ^ (b j + t)) (e ^ (a j + t))) →
        (∀ b₀ a₀ : ℝ, 0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ L → ∀ r₀ z₀ w₀ : ℂ, ‖r₀‖ = 1 →
          (((rootCap e V X b₀ a₀ r₀ z₀ w₀).filter (fun i => 0 < μ i)).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight γ b₀ a₀)) →
        transportScore e (fun j => apertureWeight γ (b j) (a j)) p μ c +
          massEntropy μ / Real.log (1 / e) ≤ g + γ * t + η := by
  obtain ⟨εT, hεT, htr⟩ := positive_transport_score_bound htransport γ (η / 2) K τ D
    hγ hγ1 (by positivity) hτ hτK hD
  obtain ⟨εL, hεL, hlog⟩ := exists_precision_threshold (C := Real.log 16)
    (show 0 < η / 2 by positivity)
  refine ⟨min εT εL, lt_min hεT hεL, ?_⟩
  intro e he hes t L ht htL hLK n m p μ ν V X b a c r z w g c₀
    hp hprob hrow hcol hc₀ hbound hshape hsep hcompat hcount
  have he1 : e < 1 := hes.trans_le (min_le_right _ _)
  have hesT : e < min εT 1 := lt_min
    (hes.trans_le ((min_le_left _ _).trans (min_le_left _ _))) he1
  have hesL : e < min εL 1 := lt_min
    (hes.trans_le ((min_le_left _ _).trans (min_le_right _ _))) he1
  have hμ : ∑ i, μ i = 1 := by simp_rw [hrow]; exact hprob
  have hroot := Submission.Lib.BR3PacketAssembly.rootBound_of_positive_support_counts
    μ V X he he1 hμ hcount
  have hrootA := rootBound_at_intercept he he1 hμ hc₀ hroot
  have hscore := htr e he hesT t L ht htL hLK n m p μ ν V
    (fun i => X i - c₀ • V i) b a c r z w
    (g - massEntropy μ / Real.log (1 / e) + Real.log 16 / Real.log (1 / e))
    hp hprob hrow hcol hbound hshape hsep hcompat hrootA
  have hcost := hlog e he hesL
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
