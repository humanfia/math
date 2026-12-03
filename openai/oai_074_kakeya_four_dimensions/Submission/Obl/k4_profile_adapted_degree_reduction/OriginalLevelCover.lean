import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Obl.k4_fixed_menu_density_pruning.ParentIncidences

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set
open Submission.Obl.k4_finite_forest_width_selection

noncomputable section

/-- Every retained terminal incidence is an incidence of an original chart at
any prescribed earlier level, in the same original world. -/
theorem original_level_cover
    {Nk L κ₁ δ₀ σ κ : ℝ} {W m Mp Dp C : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ}
    {s r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {lev : Fin C → ℕ} {par : Fin C → Fin C} {γ : Fin C → Fin W}
    {j : Fin C → ℕ} {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    {H : Fin W → Set Ev}
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m - 1 ∧ γ b = w ∧ p ∈ F b})
    {i : ℕ} (hi : i < m) {w : Fin W} {p : Ev} (hp : p ∈ H w) :
    ∃ b : Fin C, lev b = i ∧ γ b = w ∧ p ∈ F b := by
  obtain ⟨b, hb, hw, hpb⟩ := hH w hp
  have hparent (a : Fin C) (ha : 0 < lev a) :
      lev (par a) + 1 = lev a ∧ γ (par a) = γ a ∧ A a ⊆ A (par a) ∧
        F a ⊆ F (par a) ∧
        (j (par a) : ℝ) / (2 : ℝ)^T (lev (par a)) ≤ (j a : ℝ) / (2 : ℝ)^T (lev a) ∧
        ((j a : ℝ) + 1) / (2 : ℝ)^T (lev a) ≤
          ((j (par a) : ℝ) + 1) / (2 : ℝ)^T (lev (par a)) := by
    obtain ⟨_, _, _, _, _, _, _, hcharts⟩ := hpath
    have hch := (hcharts a).2.2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩ := hch
    exact hex.2.2.2.2.2 ha
  have hib : i ≤ lev b := by omega
  have hlev := forestAncestor_level (fun a ha => (hparent a ha).1) b i hib
  obtain ⟨hworld, hsubset⟩ :=
    Submission.Obl.k4_fixed_menu_density_pruning.forestAncestor_incidence_subset
      lev par γ F (fun a ha => (hparent a ha).1)
      (fun a ha => (hparent a ha).2.1) (fun a ha => (hparent a ha).2.2.2.1) b i hib
  exact ⟨forestAncestor lev par b i, hlev, hworld.trans hw, hsubset hpb⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
