import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPathScale
import Submission.Obl.k4_finite_affine_parent_sources.SourceDepth

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory

noncomputable section

/-- A nearby deeper ORIGINAL grid level lies in a bounded nominal window.
The rounding cost is one original grid step. -/
theorem exists_nearby_original_level {m i : ℕ} {s : ℕ → ℝ} {κ₁ gain : ℝ}
    (hm : 0 < m) (hi : i < m) (hκ : 0 < κ₁) (hg : 0 < gain)
    (hgκ : gain ≤ κ₁/100) (hsi : s i ≤ 1/2)
    (hs : ∀ a, s a = ((a : ℝ)+1)/(m : ℝ)) (hlast : s (m-1) = 1)
    (hstep : 1/(m : ℝ) ≤ gain/κ₁) :
    ∃ j, j < m ∧ i < j ∧ 4*gain/κ₁ ≤ s j-s i ∧ s j-s i ≤ 5*gain/κ₁ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hratio : 0 < gain/κ₁ := div_pos hg hκ
  have hratioSmall : gain/κ₁ ≤ 1/100 := (div_le_iff₀ hκ).mpr (by linarith)
  let target := s i+5*(gain/κ₁)
  let j := Submission.Obl.k4_finite_affine_parent_sources.gridDepth m s target
  have hmesh : ∀ a, a+1 < m → s (a+1)-s a ≤ gain/κ₁ := by
    intro a ha
    rw [hs (a+1), hs a]
    have he : (((a+1 : ℕ) : ℝ)+1)/(m : ℝ)-((a : ℝ)+1)/(m : ℝ) = 1/(m : ℝ) := by
      push_cast
      ring
    rw [he]
    exact hstep
  have hj : j < m := Submission.Obl.k4_finite_affine_parent_sources.gridDepth_lt hm s target
  have htarget : s i ≤ target := by dsimp only [target]; linarith
  have hhi : s j ≤ target :=
    Submission.Obl.k4_finite_affine_parent_sources.gridDepth_le_target hi htarget
  have hlo : target ≤ s j+gain/κ₁ :=
    Submission.Obl.k4_finite_affine_parent_sources.target_le_gridDepth hratio.le hmesh hm
      (by rw [hlast]; dsimp only [target]; linarith)
  have hdiff : 4*gain/κ₁ ≤ s j-s i := by
    have hh : 4*(gain/κ₁) ≤ s j-s i := by dsimp only [target] at hlo; linarith
    convert hh using 1 <;> ring
  have hij : i < j := by
    by_contra hn
    have hji : j ≤ i := le_of_not_gt hn
    have hsji : s j ≤ s i := by
      rw [hs j, hs i]
      apply div_le_div_of_nonneg_right _ hmR.le
      exact_mod_cast Nat.add_le_add_right hji 1
    have hp : 0 < 4*gain/κ₁ := by positivity
    linarith
  refine ⟨j, hj, hij, hdiff, ?_⟩
  have hh : s j-s i ≤ 5*(gain/κ₁) := by dsimp only [target] at hhi; linarith
  convert hh using 1 <;> ring

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- The chosen original level satisfies the LITERAL deep-packet threshold
of the atlas, with no rebased chart, time block or reference assignment. -/
theorem AtlasData.Valid.exists_deep_original_level
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hm : 0 < m) (hκ : 0 < κ₁) (hg : 0 < gain)
    (hgκ : gain ≤ κ₁/100) (hδg : δ₀ ≤ gain/100) (hαg : α ≤ gain*L/100)
    (hs : ∀ a, s a = ((a : ℝ)+1)/(m : ℝ)) (hlast : s (m-1) = 1)
    (hstep : 1/(m : ℝ) ≤ gain/κ₁) :
    ∃ iFine, iFine < m ∧ d.i < iFine ∧
      4*gain/κ₁ ≤ s iFine-s d.i ∧ s iFine-s d.i ≤ 5*gain/κ₁ ∧
      (2 : ℝ)^T d.i * Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine := by
  obtain ⟨iFine, hf, hif, hgap, hgap'⟩ :=
    exists_nearby_original_level hm hd.1 hκ hg hgκ hd.2.2.1 hs hlast hstep
  have hi := hpath.2.2.2.2.1 d.i hd.1
  have hfacts := hpath.2.2.2.2.1 iFine hf
  have hnw : |nw d.i| ≤ δ₀*L := by simpa only [zero_mul, sub_zero] using hi.2.2.2.2.1
  have hβ : d.β ≤ gain := hd.2.2.2.2.1
  have hgaps : 4*gain ≤ (s iFine-s d.i)*κ₁ := (div_le_iff₀ hκ).mp hgap
  have hgapL := mul_le_mul_of_nonneg_right hgaps hL
  have hβL := mul_le_mul_of_nonneg_right hβ hL
  have hδL := mul_le_mul_of_nonneg_right hδg hL
  refine ⟨iFine, hf, hif, hgap, hgap', ?_⟩
  calc
    _ ≤ Nk^((κ₁*s d.i+δ₀)*L)*Nk^(d.β*L+|nw d.i|+4*α) :=
      mul_le_mul_of_nonneg_right hi.2.2.2.1 (by positivity)
    _ = Nk^((κ₁*s d.i+δ₀)*L+(d.β*L+|nw d.i|+4*α)) :=
      (Real.rpow_add (zero_lt_one.trans_le hN) _ _).symm
    _ ≤ Nk^((κ₁*s iFine-δ₀)*L) := by
      apply Real.rpow_le_rpow_of_exponent_le hN
      nlinarith
    _ ≤ _ := hfacts.2.2.1

end
end Submission.Obl.k4_profile_adapted_degree_reduction
