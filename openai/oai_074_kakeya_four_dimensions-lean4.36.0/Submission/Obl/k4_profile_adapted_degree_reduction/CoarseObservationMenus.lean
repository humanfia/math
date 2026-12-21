import Submission.Obl.k4_profile_adapted_degree_reduction.DeepSourceSelection
import Submission.Lib.K4ObservedSourceShares

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

open Classical in
/-- A genuine deeper original entry has only the current atlas labels
allowed by the literal deeper-packet menu. -/
def AtlasData.originalEntryMenu {W C : ℕ} (d : AtlasData W C)
    (γ : Fin C → Fin W) (F : Fin C → Set Ev) (b : Fin C) : Finset (Fin d.C₂) :=
  Finset.univ.filter (fun a => γ (d.Χ a) = γ b ∧ (d.F₂ a ∩ F b).Nonempty)

open Classical in
/-- Read current atlas labels from a coarser ORIGINAL observation by
first reading its actual original entry and then its actual atlas menu. -/
def AtlasData.coarseObservationMenu {W C : ℕ} (d : AtlasData W C)
    (γ : Fin C → Fin W) (lev : Fin C → ℕ) (F : Fin C → Set Ev)
    (lst : ℕ → Fin W → Ob → Finset (Fin C)) (iFine : ℕ) (w : Fin W) (o : Ob) : Finset (Fin d.C₂) :=
  (lst iFine w o).biUnion (fun b => if lev b = iFine then d.originalEntryMenu γ F b else ∅)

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

/-- Coarse-query multiplicity comes from the ORIGINAL path and the
actual deep menu, independently of the number of atlas fragments. -/
theorem AtlasData.Valid.coarse_observation_menu_card
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 ≤ Nk) {iFine : ℕ} (hideep : d.i < iFine)
    (hdepth : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine)
    (w : Fin W) (o : Ob) :
    ((d.coarseObservationMenu γ lev F lst iFine w o).card : ℝ) ≤ κ*Nk^α := by
  classical
  have hentryR b : ((if lev b = iFine then d.originalEntryMenu γ F b else ∅).card : ℝ) ≤ Nk^α := by
    split_ifs with hb
    · have hh := hd.2.2.2.2.2.2.2.2.2.1 b (by simpa only [hb] using hideep)
        (by simpa only [hb] using hdepth)
      have heq : (↑(d.originalEntryMenu γ F b) : Set (Fin d.C₂)) =
          {a | γ (d.Χ a) = γ b ∧ (d.F₂ a ∩ F b).Nonempty} := by
        ext a
        simp [AtlasData.originalEntryMenu]
      rwa [← heq,Set.ncard_coe_finset] at hh
    · simpa only [Finset.card_empty,Nat.cast_zero] using (Real.rpow_nonneg hN α)
  calc
    _ ≤ ∑ b ∈ lst iFine w o, ((if lev b = iFine then d.originalEntryMenu γ F b else ∅).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ lst iFine w o, Nk^α := Finset.sum_le_sum (fun b _ => hentryR b)
    _ = ((lst iFine w o).card : ℝ)*Nk^α := by simp
    _ ≤ κ*Nk^α := mul_le_mul_of_nonneg_right (hpath.2.2.2.2.2.1 iFine w o) (by positivity)

/-- Every selected event is genuinely decoded at the coarser query. -/
theorem AtlasData.Valid.coarse_observation_menu_known
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b})
    {iFine : ℕ} (hiFine : iFine < m) (a : Fin d.C₂) (p : Ev)
    (hp : p ∈ d.F₂ a ∩ H (γ (d.Χ a))) :
    a ∈ d.coarseObservationMenu γ lev F lst iFine (γ (d.Χ a))
      (obs (B (γ (d.Χ a))) (δ Nk (r iFine)) p) := by
  classical
  obtain ⟨b,hb,hw,hpb⟩ := original_level_cover hpath hH hiFine hp.2
  apply Finset.mem_biUnion.mpr
  refine ⟨b,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hex⟩ := (hpath.2.2.2.2.2.2.2 b).2.2
    have hknown := hex.2.2.2.2.1 p hpb
    simpa only [hb,hw] using hknown
  · rw [ite_eq_left hb]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw.symm,p,hp.1,hpb⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
