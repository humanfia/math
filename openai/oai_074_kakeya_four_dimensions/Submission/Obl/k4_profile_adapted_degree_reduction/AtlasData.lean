import Submission.Obl.k4_profile_adapted_degree_reduction.Defs

namespace Submission.Obl.k4_profile_adapted_degree_reduction

noncomputable section

/-- The witnesses of a potential atlas, including its original parent map. -/
structure AtlasData (W C : ℕ) where
  i : ℕ
  β : ℝ
  C₂ : ℕ
  Χ : Fin C₂ → Fin C
  c₂ : Fin C₂ → P2
  u₂ : Fin C₂ → P2
  Q₂ : Fin C₂ → Matrix (Fin 2) (Fin 2) ℝ
  A₂ : Fin C₂ → Set Ln
  F₂ : Fin C₂ → Set Ev
  P₂ : Fin C₂ → MvPolynomial (Fin 3) ℝ
  lst₂ : Fin W → Ob → Finset (Fin C₂)

/-- Exactly the conjunction in the frozen atlas assertion. -/
def AtlasData.Valid (Nk L:ℝ) (W:ℕ) (ω:Fin W→ ℝ) (ν:Fin W→ MeasureTheory.Measure Ln) (E:Fin W→ Set Ev) (B:Fin W→ ℝ) (m:ℕ) (s r:ℕ→ ℝ) (T:ℕ→ ℕ) (nw:ℕ→ ℝ) (Ξ κ:ℝ) (Mf Df q:ℕ) (α e:ℝ) (C:ℕ) (lev:Fin C→ ℕ) (γ:Fin C→ Fin W) (j:Fin C→ ℕ) (R:Fin C→ Po) (A:Fin C→ Set Ln) (F:Fin C→ Set Ev) (H:Fin W→ Set Ev) (d : AtlasData W C) : Prop :=
  d.i< m∧ 1/4≤ s d.i∧ s d.i≤ 1/2∧ 0< d.β∧ d.β≤ Ξ∧ (d.C₂:ℝ)≤ Nk^ Mf∧ (∀ b b',b≠ b'→ γ (d.Χ b)= γ (d.Χ b')→ j (d.Χ b)= j (d.Χ b')→ Disjoint (d.A₂ b) (d.A₂ b'))∧ (∀ w o,((d.lst₂ w o).card:ℝ)≤ Nk^ α)∧ (∀ b,lev (d.Χ b)= d.i∧ ch Nk Mf Df (Nk^ α) (T d.i) (j (d.Χ b):ℝ) (r d.i) (B (γ (d.Χ b))) (E (γ (d.Χ b))) (d.c₂ b) (d.u₂ b) (d.Q₂ b) (R (d.Χ b)) (d.A₂ b) (d.F₂ b) (∀ p∈ d.F₂ b,b∈ d.lst₂ (γ (d.Χ b)) (obs (B (γ (d.Χ b))) (δ Nk L) p))∧ d.A₂ b⊆ A (d.Χ b)∧ d.F₂ b⊆ F (d.Χ b)∧ Nk^ (-(nw d.i+ d.β*L+ α))≤|Matrix.det (d.Q₂ b)| * (4:ℝ)^ T d.i∧|Matrix.det (d.Q₂ b)| * (4:ℝ)^ T d.i≤ Nk^ (-(nw d.i+ d.β*L))∧ (d.P₂ b).totalDegree≤ q∧ (∀ a,|(d.P₂ b).coeff a|≤ Nk^ Mf)∧ ∀ l∈ d.A₂ b,∀ t∈ Set.Icc ((j (d.Χ b):ℝ)/(2:ℝ)^T d.i) (((j (d.Χ b):ℝ)+1)/(2:ℝ)^T d.i),|(MvPolynomial.eval (xp l t) (R (d.Χ b))- MvPolynomial.eval (fun a:Fin 3=>(xp l t) a.castSucc) (d.P₂ b))- (MvPolynomial.eval (xp l ((j (d.Χ b):ℝ)/(2:ℝ)^T d.i)) (R (d.Χ b))- MvPolynomial.eval (fun a:Fin 3=>(xp l ((j (d.Χ b):ℝ)/(2:ℝ)^T d.i)) a.castSucc) (d.P₂ b))|≤ Nk^ α* δ Nk (r d.i+ e* (Real.log ((2:ℝ)^T d.i)/Real.log Nk)))∧ (∀ b:Fin C,d.i< lev b→ (2:ℝ)^T d.i* Nk^(d.β*L+|nw d.i| + 4*α)≤ (2:ℝ)^T (lev b)→ (({a:Fin d.C₂| γ (d.Χ a)= γ b∧ (d.F₂ a∩ F b).Nonempty}).ncard:ℝ)≤ Nk^α)∧ ENNReal.ofReal (Nk^(-α)*κ⁻¹/16)≤ ∑ b,ENNReal.ofReal (ω (γ (d.Χ b)))* ((ν (γ (d.Χ b))).prod MeasureTheory.volume) (d.F₂ b∩ H (γ (d.Χ b)))

/-- The record presentation changes only the packaging of the frozen atlas. -/
theorem atlas_iff_exists_data (Nk L:ℝ) (W:ℕ) (ω:Fin W→ ℝ) (ν:Fin W→ MeasureTheory.Measure Ln) (E:Fin W→ Set Ev) (B:Fin W→ ℝ) (m:ℕ) (s r:ℕ→ ℝ) (T:ℕ→ ℕ) (nw:ℕ→ ℝ) (Ξ κ:ℝ) (Mf Df q:ℕ) (α e:ℝ) (C:ℕ) (lev:Fin C→ ℕ) (γ:Fin C→ Fin W) (j:Fin C→ ℕ) (R:Fin C→ Po) (A:Fin C→ Set Ln) (F:Fin C→ Set Ev) (H:Fin W→ Set Ev) :
    Δ Nk L W ω ν E B m s r T nw Ξ κ Mf Df q α e C lev γ j R A F H ↔
      ∃ d : AtlasData W C,
        d.Valid Nk L W ω ν E B m s r T nw Ξ κ Mf Df q α e C lev γ j R A F H := by
  constructor
  · rintro ⟨i, β, hi, hsi, hsi', hβ, hβ', C₂, Χ, c₂, u₂, Q₂, A₂, F₂, P₂, lst₂, hrest⟩
    exact ⟨⟨i, β, C₂, Χ, c₂, u₂, Q₂, A₂, F₂, P₂, lst₂⟩,
      hi, hsi, hsi', hβ, hβ', hrest⟩
  · rintro ⟨⟨i, β, C₂, Χ, c₂, u₂, Q₂, A₂, F₂, P₂, lst₂⟩,
      hi, hsi, hsi', hβ, hβ', hrest⟩
    exact ⟨i, β, hi, hsi, hsi', hβ, hβ', C₂, Χ, c₂, u₂, Q₂, A₂, F₂, P₂, lst₂, hrest⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
