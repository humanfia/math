import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasReplacement
import Submission.Obl.k4_clean_cover_graph_atlas.CleanCaps

/-! Coarsening only the positive fit exponent preserves the literal
original atlas and all its terminal/deeper-packet lists. This permits
one common fit exponent for different intermediate quadratic exits. -/

noncomputable section

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e e' : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- All data and all source measures stay exactly the same when the
fit exponent is decreased. -/
theorem AtlasData.Valid.mono_fit
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w) (he : e' ≤ e) :
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e' C lev γ j R A F H := by
  have hN1 : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  have hclock : 0 ≤ Real.log ((2 : ℝ)^T d.i)/Real.log Nk :=
    div_nonneg (Real.log_nonneg (one_le_pow₀ (by norm_num))) (Real.log_pos (by linarith)).le
  have hδ : δ Nk (r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) ≤
      δ Nk (r d.i+e'*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) :=
    Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN1
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hclock))
  have hcharts := hd.2.2.2.2.2.2.2.2.1
  apply hd.map_models hN1 hκ hB le_rfl le_rfl le_rfl d.P₂
  · intro b; exact (hcharts b).2.2.2.2.2.2.1
  · intro b; exact (hcharts b).2.2.2.2.2.2.2.1
  · intro b l hl t ht
    exact ((hcharts b).2.2.2.2.2.2.2.2 l hl t ht).trans
      (mul_le_mul_of_nonneg_left hδ (Real.rpow_nonneg hN0.le _))

/-- The frozen atlas predicate has the same fit monotonicity. -/
theorem atlas_fit_mono (hN : 2 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (he : e' ≤ e)
    (h : Δ Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H) :
    Δ Nk L W ω ν E B m s r T nw gain κ Mf Df q α e' C lev γ j R A F H := by
  obtain ⟨d,hd⟩ := (atlas_iff_exists_data Nk L W ω ν E B m s r T nw gain κ Mf Df q α e
    C lev γ j R A F H).mp h
  exact (atlas_iff_exists_data Nk L W ω ν E B m s r T nw gain κ Mf Df q α e'
    C lev γ j R A F H).mpr ⟨d,hd.mono_fit hN hκ hB he⟩

end Submission.Obl.k4_profile_adapted_degree_reduction
