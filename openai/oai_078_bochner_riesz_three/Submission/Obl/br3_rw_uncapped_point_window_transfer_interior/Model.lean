/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/Model.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Lib.BR3Incidence
import Submission.Lib.BR3AffineGain.Affine.DimensionStability

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane Nonconcentrated Configuration)

/-- The exact common-cardinality configuration in the frozen statement. -/
def Cfg (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop := by
  classical
  exact P.Nonempty ∧
    (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
    Nonconcentrated ρ d (ρ ^ (-η)) P ∧ 0 < m ∧
    (∀ x ∈ P, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (ρ ^ (-η)) (T x) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))

theorem Cfg.configuration {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Cfg ρ η s d P m T) :
    Configuration ρ η s d m P T := by
  classical
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact le_of_eq (by exact_mod_cast (h.2.2.2.2.2 x hx).1.symm)
  · intro x hx
    have heq : ((T x).card : ℝ) = m := by exact_mod_cast (h.2.2.2.2.2 x hx).1
    rw [heq]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.2.2

/-- Reserve part of the input loss for changing both dimensions. -/
theorem Cfg.shift_dimensions {ρ η η' s d s' d' : ℝ} {P : Finset Plane}
    {m : ℕ} {T : Plane → Finset Plane} (h : Cfg ρ η s d P m T)
    (hρ : 0 < ρ) (hη : η ≤ η') (hs : s' ≤ s + (η' - η))
    (hd : d' ≤ d + (η' - η)) : Cfg ρ η' s' d' P m T := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, ?_⟩
  · exact Submission.Lib.BR3AffineGain.Affine.NormalChart.nonconcentrated_dimension_with_loss
      hρ hη hd h.2.2.2.1
  · intro x hx
    obtain ⟨hc, hb, hsep, hnc, hi⟩ := h.2.2.2.2.2 x hx
    exact ⟨hc, hb, hsep,
      Submission.Lib.BR3AffineGain.Affine.NormalChart.nonconcentrated_dimension_with_loss
        hρ hη hs hnc, hi⟩

/-- All non-geometric hypotheses of the intermediate B estimate. -/
def ProfileInput (ρ ψ η s d : ℝ) (N n : ℕ)
    (q : ℕ → Plane → Fin 2 → ℤ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop := by
  classical
  exact Cfg ρ η s d P m T ∧
    (P.card : ℝ) ≤ ρ ^ (-d - η) ∧
    (m : ℝ) ≤ ρ ^ (-s - η) ∧
    (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q k z = q k x)).card =
        (P.filter (fun z => q k z = q k y)).card) ∧
    (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => q k z = q k l)).card =
        ((T y).filter (fun z => q k z = q k l')).card) ∧
    (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
      ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d)

/-- B with its allowance, tolerance, threshold and coefficient displayed. -/
def BAt (s d b ψ η : ℝ) (N : ℕ) (D c : ℝ) : Prop := by
  classical
  exact ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
      ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
    ∀ q : ℕ → Plane → Fin 2 → ℤ,
      (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      ProfileInput ρ ψ η s d N n q P m T →
      c * ρ ^ (-b) * m ≤ ((P.biUnion T).card : ℝ)

/-- The quantifier order of B: its allowance and tolerance precede N. -/
def B (s d b : ℝ) : Prop :=
  ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ BAt s d b ψ η N D c

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
