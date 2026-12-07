/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/FrozenConclusion.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Conclusion

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)
open scoped Classical

/-- Currying the hypotheses gives the literal conclusion of o164. -/
def RawWindowTransfer (s d θ γ : ℝ) : Prop :=
  ∃ τ e η : ℝ, 0 < τ ∧ τ ≤ min θ γ / 100 ∧ 0 < e ∧ 0 < η ∧
    ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
        (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        MI.CFrozen ρ η s d P m T →
        (P.card : ℝ) ≤ ρ ^ (-d - η) →
        (m : ℝ) ≤ ρ ^ (-s - η) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => q k z = q k x)).card =
            (P.filter (fun z => q k z = q k y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => q k z = q k l)).card =
            ((T y).filter (fun z => q k z = q k l')).card) →
        (∃ k : ℕ, k ≤ n ∧ ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ d <
          ((P.image (q k)).card : ℝ)) →
        (∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P,
          ((P.image (q b)).card : ℝ) * (((T x).image (q (b - a))).card : ℝ) ≤
            ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
              ((P.image (q a)).card : ℝ) * (((T x).image (q 0)).card : ℝ)) →
        (∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P,
          ((P.image (q a)).card : ℝ) * (((T x).image (q (b - a))).card : ℝ) ≤
            ρ ^ (-τ) * ((P.image (q b)).card : ℝ) *
              (((T x).image (q 0)).card : ℝ)) →
          c * ρ ^ (-((d + s) / 2 - γ + e)) * m ≤ ((P.biUnion T).card : ℝ)

theorem windowTransfer_iff_raw {s d θ γ : ℝ} :
    WindowTransfer s d θ γ ↔ RawWindowTransfer s d θ γ := by
  simp only [WindowTransfer, RawWindowTransfer, UncappedInput, and_imp]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
