import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasFamily

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4XInterface

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

open Classical in
/-- Refined actual charts inherit the SAME physical potential, its original
parent, and its original whole-block own-intercept fit. Only geometric
refinement/list/mass estimates remain to be supplied. -/
theorem AtlasData.Valid.refine_of_original_family
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    {ι : Type} [Fintype ι] (old : ι → Fin d.C₂)
    (c₂ u₂ : ι → P2) (Q₂ : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (A₂ : ι → Set Ln) (F₂ : ι → Set Ev)
    {Mf' Df' : ℕ} {α' β' : ℝ}
    (hN : 1 ≤ Nk) (hM : Mf ≤ Mf') (hα : α ≤ α') (hβ : 0 < β') (hβ' : β' ≤ gain)
    (hcard : (Fintype.card ι : ℝ) ≤ Nk^Mf')
    (hdisj : ∀ b b', b ≠ b' → γ (d.Χ (old b)) = γ (d.Χ (old b')) →
      j (d.Χ (old b)) = j (d.Χ (old b')) → Disjoint (A₂ b) (A₂ b'))
    (hlist : ∀ w o, ((Finset.univ.filter fun b => γ (d.Χ (old b)) = w ∧
      ∃ p ∈ F₂ b, obs (B w) (δ Nk L) p = o).card : ℝ) ≤ Nk^α')
    (hchart : ∀ b, gchart Nk Mf' Df' (Nk^α') (T d.i) (j (d.Χ (old b)) : ℝ) (r d.i)
      (B (γ (d.Χ (old b)))) (E (γ (d.Χ (old b)))) (c₂ b) (u₂ b) (Q₂ b)
      (R (d.Χ (old b))) (A₂ b) (F₂ b) True)
    (hA : ∀ b, A₂ b ⊆ d.A₂ (old b)) (hF : ∀ b, F₂ b ⊆ d.F₂ (old b))
    (hdet : ∀ b, Nk^(-(nw d.i+β'*L+α')) ≤ |(Q₂ b).det| * (4 : ℝ)^T d.i ∧
      |(Q₂ b).det| * (4 : ℝ)^T d.i ≤ Nk^(-(nw d.i+β'*L)))
    (hdeep : ∀ b : Fin C, d.i < lev b →
      (2 : ℝ)^T d.i*Nk^(β'*L+|nw d.i|+4*α') ≤ (2 : ℝ)^T (lev b) →
      (({a : ι | γ (d.Χ (old a)) = γ b ∧ (F₂ a ∩ F b).Nonempty}).ncard : ℝ) ≤ Nk^α')
    (hmass : ENNReal.ofReal (Nk^(-α')*κ⁻¹/16) ≤
      ∑ b, ENNReal.ofReal (ω (γ (d.Χ (old b))))*
        ((ν (γ (d.Χ (old b)))).prod volume) (F₂ b ∩ H (γ (d.Χ (old b))))) :
    (AtlasData.ofFamily d.i β' (d.Χ ∘ old) γ c₂ u₂ Q₂ A₂ F₂ (d.P₂ ∘ old) B Nk L).Valid
      Nk L W ω ν E B m s r T nw gain κ Mf' Df' q α' e C lev γ j R A F H := by
  have hcharts := hd.2.2.2.2.2.2.2.2.1
  apply AtlasData.ofFamily_valid d.i β' (d.Χ ∘ old) c₂ u₂ Q₂ A₂ F₂ (d.P₂ ∘ old)
    hd.1 hd.2.1 hd.2.2.1 hβ hβ' hcard hdisj hlist
    (fun b => (hcharts (old b)).1) hchart
  · intro b
    exact (hA b).trans (hcharts (old b)).2.2.1
  · intro b
    exact (hF b).trans (hcharts (old b)).2.2.2.1
  · exact hdet
  · intro b
    refine ⟨(hcharts (old b)).2.2.2.2.2.2.1, ?_⟩
    intro a
    exact ((hcharts (old b)).2.2.2.2.2.2.2.1 a).trans (pow_le_pow_right₀ hN hM)
  · intro b l hl t ht
    exact ((hcharts (old b)).2.2.2.2.2.2.2.2 l (hA b hl) t ht).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN hα) (by dsimp only [δ]; positivity))
  · exact hdeep
  · exact hmass

end
end Submission.Obl.k4_profile_adapted_degree_reduction
