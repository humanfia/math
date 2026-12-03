import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateTerminalLists
import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateWidth
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowStateCertificates

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4ChartLifting

noncomputable section

def templateMenuConstant (q : ℕ) (hq : 2 ≤ q) : ℝ :=
  Classical.choose (template_terminal_list_card_of_nonempty q hq)

theorem templateMenuConstant_pos (q : ℕ) (hq : 2 ≤ q) :
    0 < templateMenuConstant q hq :=
  (Classical.choose_spec (template_terminal_list_card_of_nonempty q hq)).1

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The actual original atlas gives all geometric, polynomial-degree and
terminal-list inputs of the nonempty-aware global menu bound. -/
theorem AtlasData.Valid.native_template_list_bound
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) {n : ℕ} (hn : 0 < n)
    {K : ℝ} (hK : 1 ≤ K) (hK4 : 4*Nk^α ≤ K)
    (ε : Fin d.C₂ → ℝ) (hε : ∀ b, 0 ≤ ε b)
    (hlarge : ∀ b, (d.F₂ b).Nonempty →
      templateMenuConstant q hq*K^(2*q*(q+1))*(1+2*Nk^α)^(2*q*(q+1))*ε b <
        d.higherMass T j b) :
    ∀ w o, ((templateTerminalList (d.stripParent T γ j R hj) (d.nativePotential T j)
      q (FiniteSlopePalette.slope n) (fun b _ => ε b) K
      (FiniteSlopePalette.codeRange K (2*Nk^α)) B (δ Nk L) w o).card : ℝ) ≤
        Nk^α*(18*(q : ℝ)) := by
  have hmenu := (Classical.choose_spec (template_terminal_list_card_of_nonempty q hq)).2
    (α := Fin d.C₂) (W := W) (T := T d.i) (m := 2*n+1) (M := Mf) (D := Df)
    (N := Nk) (κ := Nk^α) (depth := r d.i) (aL := δ Nk L) (B := B) (E := E)
  have hdeg : ∀ b i, (d.nativePotential T j b i).totalDegree ≤ q := by
    intro b i
    exact (NormalizedPotentialTests.normPotential_degree _ _).trans
      ((hd.2.2.2.2.2.2.2.2.1 b).2.2.2.2.2.2.1)
  intro w o
  have hh := hmenu (d.stripParent T γ j R hj) (hd.stripParent_valid hj)
    (Real.one_le_rpow hN hα) (d.nativePotential T j) hdeg
    (FiniteSlopePalette.slope n) (FiniteSlopePalette.slope_abs_le_one hn)
    (fun b _ => ε b) K (FiniteSlopePalette.codeRange K (2*Nk^α)) hK hK4
    (fun b _ => hε b) (fun b hb i => by
      rw [d.higherMass_gauge T j b i]
      exact hlarge b hb)
    d.lst₂ (hd.stripParent_known hj) w o
  calc
    _ ≤ (d.lst₂ w o).card*(18*(q : ℝ)) := by exact_mod_cast hh
    _ ≤ Nk^α*(18*(q : ℝ)) := mul_le_mul_of_nonneg_right
      (hd.2.2.2.2.2.2.2.1 w o) (by positivity)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
