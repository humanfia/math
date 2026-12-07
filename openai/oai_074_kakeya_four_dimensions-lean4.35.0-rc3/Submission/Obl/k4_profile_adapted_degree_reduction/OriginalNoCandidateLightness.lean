import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalRestorationReturn
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAncestry

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial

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

/-- If the literal original candidate exit fails, every original fine
packet is light for any actual source portion with a global quadratic
line test and its own pointwise hidden-derivative floors. Positive
original overlap supplies WHOLE-block ancestry; no capacity or original
reference floor is assumed here. -/
theorem AtlasData.Valid.original_no_candidate_lightness
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w)
    (a : Fin d.C₂) (Source : Set Ev) (hSF : Source ⊆ d.F₂ a ∩ H (γ (d.Χ a)))
    (Lines : Set Ln) (hLm : MeasurableSet Lines) (hSL : Source ⊆ Prod.fst ⁻¹' Lines)
    (Test : Po) (hdeg : Test.totalDegree ≤ 2)
    {Mc cc J D : ℕ} {Cr width d₁ ρ τ ag : ℝ}
    (hcoef : ∀ e, |Test.coeff e| ≤ Nk^Mc) (hCr : 0 < Cr) (hw : 0 < width)
    (hwhole : ∀ l ∈ Lines, ∀ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
      |eval (xp l t) Test| ≤ Cr*width ∧
      |eval (xp l t) (pderiv (3 : Fin 4) Test)| ≤ Cr*B (γ (d.Χ a)) ∧
      |eval (xp l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) Test))| ≤ Cr*(B (γ (d.Χ a)))^2/width)
    (hregular : ∀ p ∈ Source, B (γ (d.Χ a))/Cr ≤ |eval (xp p.1 p.2) (pderiv (3 : Fin 4) Test)|)
    (iFine : ℕ) (hiFine : d.i ≤ iFine)
    (hgain : gain ≤ ag) (hag : ag ≤ 1/8) (hroom : r iFine+2*ag*L ≤ L)
    (hwidthLo : δ Nk (r iFine+ag*L) ≤ width) (hwidthHi : width ≤ 2*δ Nk (r iFine+ag*L))
    (hsmall : 2*Cr ≤ Nk^(ρ*gain*L+τ))
    (hNo : ¬cd cc J D Nk L W ν B Mc d₁ ρ gain τ r T C lev γ j A H)
    (b : Fin C) (hb : lev b = iFine) (hworld : γ b = γ (d.Χ a)) :
    ((ν (γ (d.Χ a))).prod volume) (Source ∩ F b) ≤
      ENNReal.ofReal (Nk^(-((d₁*ag+ρ*gain)*L)-τ)/(2 : ℝ)^T iFine)*ν (γ (d.Χ a)) (A b) := by
  classical
  let world := γ (d.Χ a)
  let μ : Measure Ev := (ν world).prod volume
  apply le_of_not_gt
  intro hbig
  have hpos : μ (Source ∩ F b) ≠ 0 := ne_of_gt (lt_of_le_of_lt (by positivity) hbig)
  have hposB : ((ν (γ b)).prod volume) (Source ∩ F b) ≠ 0 := by simpa only [hworld] using hpos
  have hinside : Source ∩ F b ⊆ d.F₂ a ∩ F b := fun p hp => ⟨(hSF hp.1).1,hp.2⟩
  have hblock := (hd.whole_original_packet_in_parent hpath a b (by simpa only [hb] using hiFine)
    hworld (Source ∩ F b) hinside hposB).2.2
  let Anew := Lines ∩ A b
  have hAb : MeasurableSet (A b) := (hpath.2.2.2.2.2.2.2 b).2.2.2.2.2.2.2.2.1
  have hCrSmall : Cr ≤ Nk^(ρ*gain*L+τ) := by linarith
  have hdelta : 0 < δ Nk (r iFine+ag*L) := by
    have hN0 : 0 < Nk := zero_lt_one.trans_le hN
    dsimp [δ]
    positivity
  have hvalue : Cr*width ≤ Nk^(ρ*gain*L+τ)*δ Nk (r iFine+ag*L) := by
    have hh := mul_le_mul_of_nonneg_left hwidthHi hCr.le
    nlinarith [mul_le_mul_of_nonneg_right hsmall hdelta.le]
  have hcurv : Cr*(B world)^2/width ≤ Nk^(ρ*gain*L+τ)*(B world)^2/δ Nk (r iFine+ag*L) := by
    calc
      _ ≤ Cr*(B world)^2/δ Nk (r iFine+ag*L) := div_le_div_of_nonneg_left (by positivity) hdelta hwidthLo
      _ ≤ _ := by gcongr
  apply hNo
  apply Or.inl
  refine ⟨b,ag,hgain,hag,(by simpa only [hb] using hroom),Test,Anew,hdeg,hcoef,
    hLm.inter hAb,inter_subset_right,?_,?_⟩
  · intro l hl t ht
    have hh := hwhole l hl.1 t (hblock ht)
    refine ⟨hh.1.trans ?_,hh.2.1.trans ?_,hh.2.2.trans ?_⟩
    · simpa only [hb] using hvalue
    · simpa only [hworld] using mul_le_mul_of_nonneg_right hCrSmall (hB world).le
    · simpa only [hworld,hb] using hcurv
  · have htarget : ENNReal.ofReal (Nk^(-((d₁*ag+ρ*gain)*L)-τ)/(2 : ℝ)^T (lev b))*ν (γ b) (A b) ≤
        ((ν (γ b)).prod volume) (Source ∩ F b) := by
      simpa only [hb,hworld] using hbig.le
    apply htarget.trans
    apply measure_mono
    intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hInc,_⟩ := (hpath.2.2.2.2.2.2.2 b).2.2
    have hpF := hInc p hp.2
    have hpH : p ∈ H (γ b) := by rw [hworld]; exact (hSF hp.1).2
    refine ⟨hpH,⟨hSL hp.1,hpF.2.1⟩,hpF.2.2.1,?_⟩
    have hh := (div_le_div_of_nonneg_left (hB world).le hCr hCrSmall).trans (hregular p hp.1)
    simpa only [hworld] using hh

end
end Submission.Obl.k4_profile_adapted_degree_reduction
