import Submission.Obl.k4_scalar_true_terminal_lifting.FiniteInterface

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Set
open scoped ENNReal BigOperators
open k4_scalar_linear_critical_extremizers.Split

/-- Deleting every chart of a bad world loses at most the full weighted mass
of those worlds. No overlap estimate between charts is needed. -/
theorem whole_world_pruning_mass
    {X ι Γ : Type*} [MeasurableSpace X] [Fintype Γ]
    (μ : Γ → Measure X) (w : Γ → ℝ≥0∞) (γ : ι → Γ) (C : ι → Set X)
    (bad : Γ → Prop) [DecidablePred bad] :
    (∑ a, w a * μ a {z | ∃ i, γ i = a ∧ z ∈ C i}) ≤
      (∑ a, w a * μ a {z | ∃ i, ¬ bad (γ i) ∧ γ i = a ∧ z ∈ C i}) +
        ∑ a, if bad a then w a * μ a univ else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : bad a
  · rw [ite_eq_left ha]
    exact (mul_le_mul' le_rfl (measure_mono (subset_univ _))).trans
      (le_add_left le_rfl)
  · rw [ite_eq_right ha, add_zero]
    apply mul_le_mul' le_rfl
    apply measure_mono
    rintro z ⟨i, hi, hz⟩
    exact ⟨i, by simpa only [hi] using ha, hi, hz⟩

/-- The half-mass loss is absorbed by doubling the small exponent. -/
theorem power_mass_after_half_loss {N ε : ℝ} (hN : 0 < N)
    (hlarge : 2 ≤ N ^ ε) {m b : ℝ≥0∞}
    (hm : ENNReal.ofReal (N ^ (-ε)) ≤ m + b)
    (hb : b ≤ ENNReal.ofReal (N ^ (-ε) / 2)) :
    ENNReal.ofReal (N ^ (-(2 * ε))) ≤ m := by
  have hpos : 0 ≤ N ^ (-ε) / 2 := by positivity
  have hsplit : ENNReal.ofReal (N ^ (-ε)) =
      ENNReal.ofReal (N ^ (-ε) / 2) + ENNReal.ofReal (N ^ (-ε) / 2) := by
    rw [← ENNReal.ofReal_add hpos hpos]
    congr 1
    ring
  have hhalf : ENNReal.ofReal (N ^ (-ε) / 2) ≤ m := by
    apply ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
    rw [← hsplit]
    exact hm.trans (add_le_add le_rfl hb)
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hhalf
  calc
    N ^ (-(2 * ε)) = N ^ (-ε) / N ^ ε := by
      rw [← Real.rpow_sub hN]
      congr 1
      ring
    _ ≤ N ^ (-ε) / 2 :=
      div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hN _).le (by norm_num) hlarge

/-- Retain precisely the chart indices whose world is good. The chart data
and its formats are unchanged; only the allowed small loss is enlarged. -/
theorem raw_chart_prune_worlds {p : Code} {B : ℕ} {r b h ε : ℝ}
    {isTrue : Bool} {k T n : ℕ} {γ : Fin n → Fin (W p k)}
    {j : Fin n → Fin (2 ^ T)} {A : Fin n → Set (ℕ × (Fin 5 → ℝ))}
    {C : Fin n → Set ((ℕ × (Fin 5 → ℝ)) × ℝ)} {u v J : Fin n → ℝ}
    {P : Fin n → MvPolynomial (Fin 2) ℝ}
    (hN : 1 ≤ N p k) (hε : 0 ≤ ε) (hlarge : 2 ≤ N p k ^ ε)
    (hd : RawChartData p B r b h ε isTrue k T n γ j A C u v J P)
    (bad : Fin (W p k) → Prop) [DecidablePred bad]
    (hbad : (∑ a, if bad a then ENNReal.ofReal (ω p k a) * mu p k a univ else 0) ≤
      ENNReal.ofReal (N p k ^ (-ε) / 2)) :
    ∃ (n' : ℕ) (e : Fin n' → Fin n),
      Function.Injective e ∧ (∀ i, ¬ bad (γ (e i))) ∧
      (∀ i, ¬ bad (γ i) → ∃ i', e i' = i) ∧
      RawChartData p B r b h (2 * ε) isTrue k T n'
        (γ ∘ e) (j ∘ e) (A ∘ e) (C ∘ e) (u ∘ e) (v ∘ e) (J ∘ e) (P ∘ e) := by
  classical
  let G := {i : Fin n // ¬ bad (γ i)}
  let e₀ : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let e : Fin (Fintype.card G) → Fin n := fun i => (e₀ i).val
  have he : Function.Injective e := Subtype.val_injective.comp e₀.injective
  have hgood : ∀ i, ¬ bad (γ (e i)) := fun i => (e₀ i).property
  have hsurj : ∀ i, ¬ bad (γ i) → ∃ i', e i' = i := by
    intro i hi
    obtain ⟨i', he'⟩ := e₀.surjective (⟨i, hi⟩ : G)
    exact ⟨i', congrArg Subtype.val he'⟩
  have hmass := whole_world_pruning_mass (mu p k) (fun a => ENNReal.ofReal (ω p k a))
    γ C bad
  have hnew : ENNReal.ofReal (N p k ^ (-(2 * ε))) ≤
      ∑ a, ENNReal.ofReal (ω p k a) *
        mu p k a {z | ∃ i, ¬ bad (γ i) ∧ γ i = a ∧ z ∈ C i} :=
    power_mass_after_half_loss (zero_lt_one.trans_le hN) hlarge (hd.2.2.2.2.2.2.trans hmass) hbad
  have hwide := hd.mono hN le_rfl le_rfl (show ε ≤ 2 * ε by linarith)
  rcases hwide with ⟨hT, hn, hm, hdisj, hsub, hchart, _⟩
  refine ⟨Fintype.card G, e, he, hgood, hsurj, hT, ?_,
    fun i => hm (e i), ?_, fun i => hsub (e i), fun i => hchart (e i), ?_⟩
  · apply le_trans _ hn
    have hc : Fintype.card G ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e he
    exact_mod_cast hc
  · intro i i' hne hγ hj
    exact hdisj (e i) (e i') (fun h => hne (he h)) hγ hj
  · change ENNReal.ofReal (N p k ^ (-(2 * ε))) ≤
      ∑ a, ENNReal.ofReal (ω p k a) * mu p k a {z | ∃ i, γ (e i) = a ∧ z ∈ C (e i)}
    refine hnew.trans_eq ?_
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    ext z
    constructor
    · rintro ⟨i, hi, hγ, hz⟩
      obtain ⟨i', rfl⟩ := hsurj i hi
      exact ⟨i', hγ, hz⟩
    · rintro ⟨i, hi, hz⟩
      exact ⟨e i, hgood i, hi, hz⟩

end Submission.Obl.k4_scalar_true_terminal_lifting
