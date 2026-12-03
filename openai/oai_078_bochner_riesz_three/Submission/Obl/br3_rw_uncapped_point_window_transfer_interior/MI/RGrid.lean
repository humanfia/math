/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/RGrid.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.FrozenR

/-!
# Common constants of the frozen R family on a finite dimension grid

The R windows of a joined decomposition have point dimensions in the finite grid
`min (c + ε j) (2 - s)`, `j < K`. At one output loss `α`, the frozen R family has
one common tolerance, threshold and coefficient on the whole grid.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane)

/-- A smaller tolerance gives a stronger configuration hypothesis. -/
theorem cfrozen_mono_eta {ρ η η' s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η' ≤ η)
    (h : CFrozen ρ η' s d P m T) : CFrozen ρ η s d P m T := by
  obtain ⟨hne, hbox, hsep, hnc, hm, hT⟩ := h
  have hpow : ρ ^ (-η') ≤ ρ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  refine ⟨hne, hbox, hsep, fun z r hr hr1 => (hnc z r hr hr1).trans ?_, hm, fun x hx => ?_⟩
  · have hrd : 0 ≤ r ^ d := Real.rpow_nonneg (hρ.le.trans hr) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hrd) (Nat.cast_nonneg _)
  · obtain ⟨hc, hb, hs, hn, hi⟩ := hT x hx
    refine ⟨hc, hb, hs, fun z r hr hr1 => (hn z r hr hr1).trans ?_, hi⟩
    have hrs : 0 ≤ r ^ s := Real.rpow_nonneg (hρ.le.trans hr) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hrs) (Nat.cast_nonneg _)

/-- Common constants of finitely many frozen R estimates at one output loss. -/
theorem exists_common_R_constants {α : ℝ} (hα : 0 < α) (K : ℕ)
    (s : ℝ) (v b : ℕ → ℝ) (hR : ∀ j < K, RFrozen s (v j) (b j)) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ D ≤ 1 ∧ 0 < c ∧
      ∀ j < K, ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset Plane) (m : ℕ)
        (T : Plane → Finset Plane), CFrozen ρ η s (v j) P m T →
          c * ρ ^ (-b j + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  induction K with
  | zero =>
    exact ⟨1, 1, 1, one_pos, one_pos, le_rfl, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨η₁, D₁, c₁, hη₁, hD₁, hD₁1, hc₁, h₁⟩ := ih (fun j hj => hR j (by omega))
    obtain ⟨η₂, D₂, c₂, hη₂, hD₂, hc₂, h₂⟩ := hR K (by omega) α hα
    refine ⟨min η₁ η₂, min (min D₁ D₂) 1, min c₁ c₂, lt_min hη₁ hη₂,
      lt_min (lt_min hD₁ hD₂) one_pos, min_le_right _ _, lt_min hc₁ hc₂, ?_⟩
    intro j hj ρ hρ hρD P m T hcfg
    have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_right _ _)).le
    have hρD₁ : ρ < D₁ := hρD.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hρD₂ : ρ < D₂ := hρD.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hcoef : ∀ c' : ℝ, min c₁ c₂ ≤ c' → min c₁ c₂ * ρ ^ (-b j + α) * m ≤
        c' * ρ ^ (-b j + α) * m := fun c' hc' =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc'
        (Real.rpow_pos_of_pos hρ _).le) (Nat.cast_nonneg _)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjK | hjK
    · exact (hcoef c₁ (min_le_left _ _)).trans (h₁ j hjK ρ hρ hρD₁ P m T
        (cfrozen_mono_eta hρ hρ1 (min_le_left _ _) hcfg))
    · subst hjK
      exact (hcoef c₂ (min_le_right _ _)).trans (h₂ ρ hρ hρD₂ P m T
        (cfrozen_mono_eta hρ hρ1 (min_le_right _ _) hcfg))

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
