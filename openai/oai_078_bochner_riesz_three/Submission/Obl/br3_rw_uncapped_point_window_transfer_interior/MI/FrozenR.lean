/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/FrozenR.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Thin

/-!
# The frozen incidence predicate on admissible window configurations

`CFrozen` and `RFrozen` are the configuration and incidence predicates `C` and `R`
of the frozen statement, specialised to the plane with coordinates `x i`. An
admissible configuration with incidence constant one is a frozen configuration,
so the frozen `R` bound applies at scale `K * σ` to configurations at scale `σ`
whose incidences are `Kσ`-accurate (`MI.adm_bound_of_thin`).
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- The configuration predicate `C` of the frozen statement. -/
def CFrozen (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop :=
  P.Nonempty ∧ (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
    (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) ∧ 0 < m ∧
    (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))

/-- The incidence predicate `R` of the frozen statement. -/
def RFrozen (s d b : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), CFrozen ρ η s d P m T →
      c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

/-- Nonconcentration does not depend on the decidability instance of the filter. -/
theorem nonconcentrated_iff (ρ d C : ℝ) (P : Finset Plane) :
    Nonconcentrated ρ d C P ↔ ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * r ^ d * P.card := by
  unfold Nonconcentrated
  constructor
  · intro h z r hr hr1
    convert h z r hr hr1 using 4
  · intro h z r hr hr1
    convert h z r hr hr1 using 4

/-- An admissible configuration with incidence constant one is frozen. -/
theorem cfrozen_of_adm {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : Adm ρ η 1 s d P m T) : CFrozen ρ η s d P m T := by
  obtain ⟨hne, hbox, hsep, hnc, hm, hT⟩ := h
  refine ⟨hne, hbox, hsep, (nonconcentrated_iff _ _ _ _).mp hnc, hm, fun x hx => ?_⟩
  obtain ⟨hc, hb, hs, hn, hi⟩ := hT x hx
  refine ⟨hc, hb, hs, ?_, fun l hl => by simpa using hi l hl⟩
  have := (nonconcentrated_iff _ _ _ _).mp hn
  intro z r hr hr1
  rw [hc]
  have h' := this z r hr hr1
  rw [hc] at h'
  exact h'

/-- The frozen bound at scale `8σ` gives the admissible bound at window scale `σ`
with incidence constant `8`. -/
theorem window_bound_of_RFrozen {s d b α η D c σ η' : ℝ}
    (hR : ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane), CFrozen ρ η s d P m T →
        c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hc : 0 ≤ c) (hσ : 0 < σ) (hσD : 8 * σ < D)
    (hloss : (17 : ℝ) ^ 2 * σ ^ (-η') ≤ (8 * σ) ^ (-η))
    (Extra : Finset Plane → Prop) (hmono : ∀ A B, A ⊆ B → Extra B → Extra A) :
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Adm σ η' 8 s d P m T → Extra P →
        c * (8 * σ) ^ (-b + α) / (17 : ℝ) ^ 2 * m ≤ ((P.biUnion T).card : ℝ) := by
  have h := adm_bound_of_thin (ρ := σ) (η := η') (η₀ := η) (K := 8) (s := s) (d := d) (c := c)
    (b := b) (α := α) (M := 17) Extra hmono hσ (by norm_num) (by push_cast; linarith)
    (by norm_num) hc
    (fun P m T hadm _ => hR (8 * σ) (by positivity) hσD P m T (cfrozen_of_adm hadm))
    (by exact_mod_cast hloss)
  intro P m T hadm hex
  have := h P m T hadm hex
  exact_mod_cast this

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
