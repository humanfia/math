-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/DoubledTransport.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.AnchoredTransport

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit
open Submission.Lib.BR3RootSupremum

/-- A faithful law in doubled endpoint rectangles is reduced to exact
rectangles by a literal sixteen-valued tag. The refinement preserves the
particle marginal, every actual-time fiber and both depth exponents.
Both fixed cover losses are absorbed uniformly before the populations. -/
theorem anchored_faithful_classical_bound_doubled (htransport : PositiveTransport)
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
        (∀ i j, 0 < p i j →
          InRectangle (V i) (z j) (r j) (2 * e ^ b j) (2 * e ^ a j) ∧
          InRectangle (X i - c₀ • V i + c j • V i) (w j) (r j)
            (2 * e ^ (b j + t)) (2 * e ^ (a j + t))) →
        (∀ b₀ a₀ : ℝ, 0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ L → ∀ r₀ z₀ w₀ : ℂ, ‖r₀‖ = 1 →
          (((rootCap e V X b₀ a₀ r₀ z₀ w₀).filter (fun i => 0 < μ i)).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight γ b₀ a₀)) →
        transportScore e (fun j => apertureWeight γ (b j) (a j)) p μ c +
          massEntropy μ / Real.log (1 / e) ≤ g + γ * t + η := by
  classical
  obtain ⟨εT, hεT, hfaith⟩ := anchored_faithful_classical_bound htransport γ (η / 2) K τ D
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
  let shift (j : Fin m) (s : Bool × Bool) (offset : ℝ) : ℂ :=
    Complex.mk (if s.1 then e ^ (b j + offset) else -(e ^ (b j + offset)))
      (if s.2 then e ^ (a j + offset) else -(e ^ (a j + offset))) / r j
  have hcover (i : Fin n) (j : Fin m) :
      ∃ s : (Bool × Bool) × (Bool × Bool), 0 < p i j →
        InRectangle (V i) (z j + shift j s.1 0) (r j) (e ^ b j) (e ^ a j) ∧
        InRectangle (X i - c₀ • V i + c j • V i) (w j + shift j s.2 t) (r j)
          (e ^ (b j + t)) (e ^ (a j + t)) := by
    by_cases hij : 0 < p i j
    · have hr : r j ≠ 0 := by
        intro hh
        have hnorm := (hshape j).2.2.2.2
        simp [hh] at hnorm
      obtain ⟨s, hs⟩ := rectangle_four_cover hr (hcompat i j hij).1
      obtain ⟨s', hs'⟩ := rectangle_four_cover hr (hcompat i j hij).2
      exact ⟨(s, s'), fun _ => ⟨by simpa only [shift, add_zero] using hs, hs'⟩⟩
    · exact ⟨((false, false), (false, false)), fun hh => (hij hh).elim⟩
  choose tag htag using hcover
  let Label := Fin m × ((Bool × Bool) × (Bool × Bool))
  let q := refineTable p tag
  have hq : ∀ i j, 0 ≤ q i j := refineTable_nonneg p tag hp
  have hqrow (i : Fin n) : ∑ j, q i j = μ i := by
    rw [sum_refineTable_row]
    exact (hrow i).symm
  have hμsum : ∑ i, μ i = 1 := by simp_rw [hrow]; exact hprob
  have hqsum : ∑ i, ∑ j, q i j = 1 := by simp_rw [hqrow]; exact hμsum
  let enc : Fin (Fintype.card Label) ≃ Label := (Fintype.equivFin Label).symm
  let qf : Fin n → Fin (Fintype.card Label) → ℝ := fun i j => q i (enc j)
  let νf : Fin (Fintype.card Label) → ℝ := fun j => ∑ i, qf i j
  have hqfrow (i : Fin n) : μ i = ∑ j, qf i j := by
    dsimp [qf]
    rw [enc.sum_comp]
    exact (hqrow i).symm
  have hqfsum : ∑ i, ∑ j, qf i j = 1 := by simp_rw [← hqfrow]; exact hμsum
  have hqcompat (i : Fin n) (j : Fin (Fintype.card Label)) (hij : 0 < qf i j) :
      InRectangle (V i) (z (enc j).1 + shift (enc j).1 (enc j).2.1 0)
        (r (enc j).1) (e ^ b (enc j).1) (e ^ a (enc j).1) ∧
      InRectangle (X i - c₀ • V i + c (enc j).1 • V i)
        (w (enc j).1 + shift (enc j).1 (enc j).2.2 t) (r (enc j).1)
        (e ^ (b (enc j).1 + t)) (e ^ (a (enc j).1 + t)) := by
    have heq : tag i (enc j).1 = (enc j).2 := by
      by_contra hn
      simp [qf, q, refineTable, hn] at hij
    have hpij : 0 < p i (enc j).1 := by simpa only [qf, q, refineTable, heq, ite_true] using hij
    simpa only [heq] using htag i (enc j).1 hpij
  have hscore := hfaith e he hesT t L ht htL hLK n (Fintype.card Label) qf μ νf V X
    (fun j => b (enc j).1) (fun j => a (enc j).1) (fun j => c (enc j).1)
    (fun j => r (enc j).1)
    (fun j => z (enc j).1 + shift (enc j).1 (enc j).2.1 0)
    (fun j => w (enc j).1 + shift (enc j).1 (enc j).2.2 t) g c₀
    (fun i j => hq i (enc j)) hqfsum hqfrow (fun _ => rfl) hc₀ hbound
    (fun j => hshape (enc j).1) (fun j j' hh => hsep (enc j).1 (enc j').1 hh)
    hqcompat hcount
  have hrecode := transportScore_comp_equiv enc e
    (fun j : Label => apertureWeight γ (b j.1) (a j.1)) q μ (fun j => c j.1)
  change transportScore e (fun j => apertureWeight γ (b (enc j).1) (a (enc j).1))
    qf μ (fun j => c (enc j).1) = _ at hrecode
  rw [hrecode] at hscore
  have hrefine := transportScore_refineTable_le p tag μ c
    (fun j => apertureWeight γ (b j) (a j)) he he1 hp
  rw [hprob, one_mul] at hrefine
  have hcard : (Fintype.card ((Bool × Bool) × (Bool × Bool)) : ℝ) = 16 := by norm_num
  rw [hcard] at hrefine
  have hcost := hlog e he hesL
  change transportScore e _ p μ c ≤ transportScore e _ q μ _ + _ at hrefine
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
