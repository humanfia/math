import Submission.Obl.k4_profile_adapted_degree_reduction.DeepOriginalLevel
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeCapPowers
import Submission.Obl.k4_clean_cover_graph_atlas.ChartMass

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory

noncomputable section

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

/-- Saturation of a true original packet gives its full original prior floor. -/
theorem original_path_prior_floor
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hN : 0 < Nk) (hκ : 0 < κ) (b : Fin C) :
    ENNReal.ofReal (Nk^(-f (r (lev b)))*|Matrix.det (Q b)|/κ) ≤ ν (γ b) (A b) := by
  have hc := (hpath.2.2.2.2.2.2.2 b).2.2
  have hc0 := hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩ := hc0
  exact Submission.Obl.k4_clean_cover_graph_atlas.chart_prior_floor (ν (γ b)) hN hκ hc hex.1

set_option maxHeartbeats 1000000 in
/-- The actual atlas and nearby original packet Jacobians compare by a
gain-sized power. This uses determinant and time bands, not ambient formats. -/
theorem AtlasData.Valid.native_jacobian_to_original
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hκ₁ : 0 < κ₁) (hδg : δ₀ ≤ gain/100)
    {iFine : ℕ} (hiFine : iFine < m) (hgap : s iFine-s d.i ≤ 5*gain/κ₁)
    (a : Fin d.C₂) (b : Fin C) (hb : lev b = iFine) :
    ((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)| ≤
      Nk^(19*(gain*L))*(((2 : ℝ)^T iFine)⁻¹*|Matrix.det (Q b)|) := by
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hi := hpath.2.2.2.2.1 d.i hd.1
  have hf := hpath.2.2.2.2.1 iFine hiFine
  have hwi : |nw d.i| ≤ δ₀*L := by simpa only [zero_mul, sub_zero] using hi.2.2.2.2.1
  have hwf : |nw iFine| ≤ δ₀*L := by simpa only [zero_mul, sub_zero] using hf.2.2.2.2.1
  have hδL := mul_le_mul_of_nonneg_right hδg hL
  have hgapκ : (s iFine-s d.i)*κ₁ ≤ 5*gain := (le_div_iff₀ hκ₁).mp hgap
  have hgapL := mul_le_mul_of_nonneg_right hgapκ hL
  have hgL : 0 ≤ gain*L :=
    mul_nonneg (hd.2.2.2.1.le.trans hd.2.2.2.2.1) hL
  have htime : (2 : ℝ)^T iFine/(2 : ℝ)^T d.i ≤ Nk^(6*(gain*L)) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^T d.i)).mpr
    calc
      _ ≤ Nk^((κ₁*s iFine+δ₀)*L) := hf.2.2.2.1
      _ ≤ Nk^(6*(gain*L)+(κ₁*s d.i-δ₀)*L) := by
        apply Real.rpow_le_rpow_of_exponent_le hN
        nlinarith
      _ = Nk^(6*(gain*L))*Nk^((κ₁*s d.i-δ₀)*L) := Real.rpow_add hN0 _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hi.2.2.1 (by positivity)
  have hβ : 0 ≤ d.β := hd.2.2.2.1.le
  have hda : |Matrix.det (d.Q₂ a)| * (4 : ℝ)^T d.i ≤ Nk^(δ₀*L) := by
    apply (hd.2.2.2.2.2.2.2.2.1 a).2.2.2.2.2.1.trans
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [(abs_le.mp hwi).1, mul_nonneg hβ hL]
  have hc := (hpath.2.2.2.2.2.2.2 b).2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩ := hc
  have hdb : Nk^(-2*(δ₀*L)) ≤ |Matrix.det (Q b)| * (4 : ℝ)^T iFine := by
    have hh := hex.2.2.1
    rw [hb] at hh
    apply le_trans _ hh
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [(abs_le.mp hwf).2]
  have hfour (t : ℕ) : (4 : ℝ)^t = ((2 : ℝ)^t)^2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow]
    ring
  rw [hfour] at hda hdb
  exact native_jacobian_ratio hN (by positivity) (by positivity) (by nlinarith)
    htime hda hdb

/-- The original Lipschitz profile controls the pure-density change from
the fixed coarse grid depth to the nearby fine original depth. -/
theorem AtlasData.Valid.original_fine_profile_gap
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hL : 0 ≤ L) (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1) (hg : 0 < gain)
    (hgκ : gain ≤ κ₁/100) (hδ : 0 ≤ δ₀) (hδg : δ₀ ≤ gain/100)
    (hprofile : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L →
      0 ≤ f b-f a ∧ f b-f a ≤ b-a)
    {iFine : ℕ} (hiFine : iFine < m)
    (hgap : 4*gain/κ₁ ≤ s iFine-s d.i) (hgap' : s iFine-s d.i ≤ 5*gain/κ₁) :
    f (r iFine)-f (s d.i*L) ≤ (5/κ₁+1)*(gain*L) := by
  have hf := hpath.2.2.2.2.1 iFine hiFine
  have hr := (abs_le.mp hf.1).2
  have hratio : gain/κ₁ ≤ 1/100 := (div_le_iff₀ hκ₁).mpr (by linarith)
  have hδ1 : δ₀ ≤ 1/100 := by nlinarith
  have hsj : s iFine ≤ 3/4 := by
    have hh : s iFine-s d.i ≤ 5*(gain/κ₁) := by convert hgap' using 1 <;> ring
    nlinarith [hd.2.2.1]
  have hcoarse0 : 0 ≤ s d.i*L := mul_nonneg (by linarith [hd.2.1]) hL
  have hcoarseL : s d.i*L ≤ L := by nlinarith [mul_le_mul_of_nonneg_right hd.2.2.1 hL]
  have hFineL : r iFine ≤ L := by
    have hsjL := mul_le_mul_of_nonneg_right hsj hL
    have hδL := mul_le_mul_of_nonneg_right hδ1 hL
    nlinarith
  have hdiff0 : 0 ≤ s iFine-s d.i+δ₀ := by
    have hp : 0 < 4*gain/κ₁ := by positivity
    linarith
  have hdiff : f (r iFine)-f (s d.i*L) ≤ (s iFine-s d.i+δ₀)*L := by
    by_cases horder : s d.i*L ≤ r iFine
    · have hh := (hprofile _ _ hcoarse0 horder hFineL).2
      nlinarith
    · have hh := (hprofile _ _ hf.2.1.le (le_of_not_ge horder) hcoarseL).1
      have hnonneg := mul_nonneg hdiff0 hL
      linarith
  have hgapL := mul_le_mul_of_nonneg_right hgap' hL
  have he : (5*gain/κ₁)*L = (5/κ₁)*(gain*L) := by ring
  rw [he] at hgapL
  have hδL := mul_le_mul_of_nonneg_right hδg hL
  nlinarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction
