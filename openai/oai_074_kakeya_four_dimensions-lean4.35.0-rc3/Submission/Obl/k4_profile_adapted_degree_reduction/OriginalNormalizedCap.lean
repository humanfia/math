import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalBaseCaps
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPathRatios
import Submission.Obl.k4_finite_affine_parent_sources.SourceWindowGeometry

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

/-- Rounding an original depth to its fixed grid only enlarges the actual
chart slack by its depth error and one small positive-power reserve. -/
theorem original_grid_slack {N α ξ r base : ℝ} (hN : 1 ≤ N) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hlarge : 2 ≤ N^α) (hr : |r-base| ≤ ξ) :
    N^α ≤ N^(2*α+ξ) ∧ N^α*δ N r ≤ N^(2*α+ξ)*δ N base := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hδ : 0 < δ N base := by dsimp only [δ]; positivity
  have hh := Submission.Obl.k4_finite_affine_parent_sources.delta_ratio_le_power
    (a := base) (b := r) (unit := 1) (L := 1) (R := -ξ) hN
    (by nlinarith [(abs_le.mp hr).1])
  simp only [one_mul, Real.rpow_one, neg_neg] at hh
  have hratio := (div_le_iff₀ hδ).mp hh
  refine ⟨Real.rpow_le_rpow_of_exponent_le hN (by linarith), ?_⟩
  calc
    _ ≤ N^α*(2*N^ξ*δ N base) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ N^α*(N^α*N^ξ*δ N base) := by gcongr
    _ = _ := by
      have he : N^α*N^α*N^ξ = N^(2*α+ξ) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        ring
      calc
        _ = (N^α*N^α*N^ξ)*δ N base := by ring
        _ = _ := by rw [he]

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

set_option maxHeartbeats 1600000 in
/-- A source dense in a true deep packet has an actual normalized native
base cap of gain-sized power. Every determinant, time and prior factor
is the ORIGINAL supplied one; no ambient format exponent is spent. -/
theorem AtlasData.Valid.relative_original_native_base_cap
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 < L) (hα : 0 ≤ α) (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hg : 0 < gain) (hgκ : gain ≤ κ₁/100) (hδ : 0 ≤ δ₀) (hδg : δ₀ ≤ gain/100)
    (hαg : α ≤ gain*L/100) (hκ : 0 < κ) (hκcap : κ ≤ Nk^α) (hlarge : 32 ≤ Nk^α)
    {S ζ : ℝ} (hζ : ζ ≤ S*(gain*L))
    (hprofile : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L →
      0 ≤ f b-f a ∧ f b-f a ≤ b-a)
    {iFine : ℕ} (hiFine : iFine < m)
    (hgap : 4*gain/κ₁ ≤ s iFine-s d.i) (hgap' : s iFine-s d.i ≤ 5*gain/κ₁)
    (a : Fin d.C₂) (b : Fin C) (hb : lev b = iFine) (hw : γ (d.Χ a) = γ b)
    (hB : 0 < B (γ (d.Χ a)))
    (density : Ob → ENNReal) (hdensity : Measurable density)
    (hmap : (originalLaw ν E (γ (d.Χ a))).map (obs (B (γ (d.Χ a))) (δ Nk (s d.i*L))) =
      (volume.prod Measure.count).withDensity density)
    (U : Set Ev) (hUm : MeasurableSet U) (hUF : U ⊆ d.F₂ a)
    (hcut : ∀ p ∈ U, density (obs (B (γ (d.Χ a))) (δ Nk (s d.i*L)) p) ≤
      ENNReal.ofReal (Nk^(-f (s d.i*L)+ζ)))
    (hmass : ENNReal.ofReal (Nk^(-6*α)) *
      (ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ b) (A b)) ≤
        ((ν (γ b)).prod volume) U) :
    ((originalLaw ν E (γ (d.Χ a))).restrict U).map (d.nativeBasePoint T j a) ≤
      (ENNReal.ofReal (Nk^((30+10/κ₁+S)*(gain*L)))*
        originalLaw ν E (γ (d.Χ a)) U) • volume := by
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hξ : 0 ≤ δ₀*L := mul_nonneg hδ hL.le
  have hr := (hpath.2.2.2.2.1 d.i hd.1).1
  have hslack := original_grid_slack hN hα hξ (by linarith) hr
  have hcap0 := hd.original_source_native_base_cap hN0 a hB
    (show 0 < δ Nk (s d.i*L) by dsimp only [δ]; positivity)
    hslack.1 hslack.2 density hdensity hmap U hUF
    (ENNReal.ofReal (Nk^(-f (s d.i*L)+ζ))) hcut
  have hprior := original_path_prior_floor hpath hN0 hκ b
  rw [hb] at hprior
  have hfloor : ENNReal.ofReal (Nk^(-6*α)*
      (Nk^(-f (r iFine))*(((2 : ℝ)^T iFine)⁻¹*|Matrix.det (Q b)|)/κ)) ≤
      originalLaw ν E (γ (d.Χ a)) U := by
    have he : Nk^(-6*α)*(Nk^(-f (r iFine))*
        (((2 : ℝ)^T iFine)⁻¹*|Matrix.det (Q b)|)/κ) =
        Nk^(-6*α)*(((2 : ℝ)^T iFine)⁻¹*(Nk^(-f (r iFine))*|Matrix.det (Q b)|/κ)) := by ring
    rw [he]
    have hh : ENNReal.ofReal (Nk^(-6*α)*(((2 : ℝ)^T iFine)⁻¹*
        (Nk^(-f (r iFine))*|Matrix.det (Q b)|/κ))) ≤ ((ν (γ b)).prod volume) U := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Nk^(-6*α)),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ)^T iFine)⁻¹)]
      exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl hprior)).trans hmass
    have hUE : U ⊆ E (γ (d.Χ a)) := by
      have hc := (hd.2.2.2.2.2.2.2.2.1 a).2.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hF, _⟩ := hc
      exact fun p hp => (hF p (hUF hp)).1
    rw [originalLaw, Measure.restrict_apply hUm, inter_eq_left.mpr hUE]
    simpa only [hw] using hh
  have hJ := hd.native_jacobian_to_original hpath hN hL.le hκ₁ hδg hiFine hgap' a b hb
  have hf := hd.original_fine_profile_gap hpath hL.le hκ₁ hκ₁1 hg hgκ hδ hδg hprofile hiFine hgap hgap'
  have hξg : δ₀*L ≤ gain*L/100 := by
    nlinarith [mul_le_mul_of_nonneg_right hδg hL.le]
  have hreal := native_cap_relative_power hN hα (mul_pos hg hL)
    hξ hαg hξg hζ hκ₁ hκ hκcap hlarge
    (by positivity : 0 ≤ ((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|)
    (by positivity : 0 ≤ ((2 : ℝ)^T iFine)⁻¹*|Matrix.det (Q b)|) hJ hf
  have hcoef : (ENNReal.ofReal (Nk^(-f (s d.i*L)+ζ))*
      ENNReal.ofReal (16*(1+(Nk^(2*α+δ₀*L))^2)))*
      ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|) ≤
      ENNReal.ofReal (Nk^((30+10/κ₁+S)*(gain*L)))*originalLaw ν E (γ (d.Χ a)) U := by
    have hh := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Nk^((30+10/κ₁+S)*(gain*L)))] at hh
    apply le_trans _ (hh.trans (mul_le_mul' le_rfl hfloor))
    simp (disch := positivity) only [ENNReal.ofReal_mul, le_refl]
  apply hcap0.trans
  apply Measure.le_iff.mpr
  intro Z hZ
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' hcoef le_rfl

end
end Submission.Obl.k4_profile_adapted_degree_reduction
