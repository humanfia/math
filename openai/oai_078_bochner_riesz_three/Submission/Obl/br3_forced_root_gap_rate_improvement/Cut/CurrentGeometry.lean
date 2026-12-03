import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentIsotropic
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.SourceCaps

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

/-- A positive component sample is an actual original current sample. -/
theorem laws_support (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < fiberMass x.probability (F.jointWinnerTag x W.win) j)
    (ω : Ω) (hω : 0 < W.laws j ω) :
    F.jointWinnerTag x W.win ω = j ∧ 0 < x.probability ω := by
  have hh := W.joint ω j
  have hp : 0 < if F.jointWinnerTag x W.win ω = j then x.probability ω else 0 := by
    rw [hh]
    exact mul_pos hj hω
  split_ifs at hp with heq
  · exact ⟨heq, hp⟩
  · exact (lt_irrefl 0 hp).elim

/-- Fixed current depth bounds pass to every occupied local aperture,
with the exact nominal subtraction of `bstar`. -/
theorem localTest_aperture_depth
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < fiberMass x.probability (F.jointWinnerTag x W.win) j)
    {astar err : ℝ}
    (hshape : ∀ ω, 0 < x.probability ω → (D (x.label ω)).a ≤ astar + err) :
    ∀ O a, 0 < (W.localTest M tag j).law O a →
      ((W.localTest M tag j).aperture a).a ≤ astar - bstar + err := by
  apply FiniteObservations.table_property_of_support (W.nonneg j)
    (fun ω => geometricSite S r bstar j.1 (x.site ω)) (R.label j.1)
    (fun _ a => (R.aperture j.1 a).a ≤ astar - bstar + err)
  intro ω hω
  rw [(R.shape j.1 (R.label j.1 ω)).2.1, R.parent]
  linarith [hshape ω (W.laws_support j hj ω hω).2]

/-- Literal retained winning coefficients satisfy the original whole
cap counts, including the two mesh losses from the greedy construction. -/
theorem localTest_activeRootCap_le
    {γ ξ : ℝ} {nm ng : ℕ} (hS : S.InClass B)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ : 0 < ξ)
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (j : GeometricIndex S r bstar × Fin q)
    (b a : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ (F.localSystem j.1).HP / 2)
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) :
    ((Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.activeRootCap
      (W.localTest M tag j).system U z w b a).card : ℝ) ≤
      (1 / S.ε) ^ (((tag j).2.val : ℝ) * ξ + 2 * ξ - apWeight γ b a) := by
  have hsubset : Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.activeRootCap
      (W.localTest M tag j).system U z w b a ⊆
      FiniteCut.capAtoms (F.localSystem j.1).V (F.localSystem j.1).X
        ((M j.1).whole (tag j)) U z w (S.ε ^ b) (S.ε ^ a) := by
    intro i hi
    obtain ⟨_, hco, hv, hx⟩ := Finset.mem_filter.mp hi
    have hret : i ∈ W.retained j := by
      by_contra hn
      apply hco
      change (winningSystem (F.localSystem j.1) (prep j.1) j.2).co i = 0
      rw [winningSystem_co (F.localSystem j.1) (prep j.1) j.2 i]
      split_ifs with hmem
      · exact (hn hmem).elim
      · rfl
    exact Finset.mem_filter.mpr ⟨hsub j hret, hv, hx⟩
  have hc := (M j.1).cap_count hS.1 hS.2.1 hξ hγ hγ1
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS) (tag j)
    U z w hb hba ha
  have hrpow : Real.exp ((((tag j).2.val : ℝ) * ξ + 2 * ξ - apWeight γ b a) * S.ℓ) =
      (1 / S.ε) ^ (((tag j).2.val : ℝ) * ξ + 2 * ξ - apWeight γ b a) := by
    rw [Real.rpow_def_of_pos (one_div_pos.mpr hS.1)]
    unfold PacketSystem.ℓ
    congr 1
    ring
  rw [hrpow] at hc
  exact (show (_ : ℝ) ≤ _ from by exact_mod_cast Finset.card_le_card hsubset).trans hc

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
