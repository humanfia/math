/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/WindowB.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.FrozenR
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledB

/-!
# The controlled B estimate on admissible window configurations

The controlled form of the intermediate B estimate (x0647's `B.controlled_estimate`:
no sparsity and no exact regularity, binary point prefixes controlled) applies at
scale `8σ` to thinned window configurations; binary prefix control is inherited by
subsets, so it serves as the hereditary condition `Extra` of `MI.bad_mass_le`.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior (Cfg BinaryPrefixes)

/-- Admissible configurations with incidence constant one satisfy `Cfg`. -/
theorem cfg_of_adm {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : Adm ρ η 1 s d P m T) : Cfg ρ η s d P m T := by
  obtain ⟨hne, hbox, hsep, hnc, hm, hT⟩ := h
  refine ⟨hne, hbox, hsep, hnc, hm, fun x hx => ?_⟩
  obtain ⟨hc, hb, hs, hn, hi⟩ := hT x hx
  exact ⟨hc, hb, hs, hn, fun l hl => by simpa using hi l hl⟩

/-- Binary prefix control passes to subsets. -/
theorem binaryPrefixes_mono {ρ ψ d : ℝ} {A B : Finset Plane} (hAB : A ⊆ B)
    (h : BinaryPrefixes ρ ψ d B) : BinaryPrefixes ρ ψ d A := by
  classical
  intro j
  refine le_trans ?_ (h j)
  exact_mod_cast Finset.card_le_card (Finset.image_subset_image hAB)

/-- The controlled B bound at scale `8σ` gives the admissible bound at window
scale `σ` with incidence constant `8` and hereditary binary prefix control. -/
theorem window_bound_of_controlledB {s d b ψ η D c σ η' ζ : ℝ}
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane), Cfg ρ η s d P m T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-b + ζ) * m ≤ ((P.biUnion T).card : ℝ))
    (hc : 0 ≤ c) (hσ : 0 < σ) (hσD : 8 * σ < D) (hσ1 : 8 * σ < 1)
    (hloss : (17 : ℝ) ^ 2 * σ ^ (-η') ≤ (8 * σ) ^ (-η)) :
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Adm σ η' 8 s d P m T → BinaryPrefixes (8 * σ) ψ d P →
        c * (8 * σ) ^ (-b + ζ) / (17 : ℝ) ^ 2 * m ≤ ((P.biUnion T).card : ℝ) := by
  have h := adm_bound_of_thin (ρ := σ) (η := η') (η₀ := η) (K := 8) (s := s) (d := d)
    (c := c) (b := b) (α := ζ) (M := 17) (BinaryPrefixes (8 * σ) ψ d)
    (fun A B hAB hB' => binaryPrefixes_mono hAB hB') hσ (by norm_num)
    (by push_cast; linarith) (by norm_num) hc
    (fun P m T hadm hex => hB (8 * σ) (by positivity) hσD hσ1 P m T (cfg_of_adm hadm) hex)
    (by exact_mod_cast hloss)
  intro P m T hadm hex
  have := h P m T hadm hex
  exact_mod_cast this

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
