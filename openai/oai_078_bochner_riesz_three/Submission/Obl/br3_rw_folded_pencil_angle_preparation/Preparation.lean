/-
Adapted from this LOT tree, o162, branch x0587, commit b6738e8.
Source: Submission/Obl/br3_rw_small_slope_preprojection_extraction/Preparation.lean.
Module paths and namespaces changed for the frozen o171 child.
-/
import Submission.Obl.br3_rw_folded_pencil_angle_preparation.Interface

namespace Submission.Obl.br3_rw_folded_pencil_angle_preparation

open Finset

noncomputable section

/-- The sign is chosen on the retained incidence relation. -/
def signedPoint (σ : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![(σ * x 0 + 1) / 2, (x 1 + 1) / 2]

/-- Both source signs use the same original direction law. -/
def foldedTag (δ : ℝ) (l : Plane) : ℕ := (⌊|l 0| / δ⌋ : ℤ).toNat

def tagSlope (δ : ℝ) (k : ℕ) : ℝ := δ * k

def PreparedPoints (d ε r σ : ℝ) (P Q : Finset Plane) : Prop := by
  classical
  exact Q ⊆ P ∧ (99 / 100 : ℝ) * P.card ≤ (Q.card : ℝ) ∧
    (∀ (z : Plane) (R : ℝ), r ≤ R → R ≤ 1 →
      ((Q.filter (fun x => dist (signedPoint σ x) z ≤ R)).card : ℝ) ≤
        (r * r) ^ (-ε) * R ^ d * Q.card) ∧
    (∀ (i : Fin 2 → ℤ) (z : Plane) (R : ℝ), r * r ≤ R → R ≤ r →
      ((Q.filter (fun x => (fun j => ⌊(signedPoint σ x) j / r⌋) = i ∧
        dist (signedPoint σ x) z ≤ R)).card : ℝ) ≤
        (r * r) ^ (-ε) * (R / r) ^ d *
          (Q.filter (fun x => (fun j => ⌊(signedPoint σ x) j / r⌋) = i)).card)

def PreparedPencil (s ε r : ℝ) (T V : Finset Plane) : Prop := by
  classical
  let a : Plane → ℝ := fun l => tagSlope (r * r) (foldedTag (r * r) l)
  exact V ⊆ T ∧ (99 / 100 : ℝ) * T.card ≤ (V.card : ℝ) ∧
    (∀ z R : ℝ, r ≤ R → R ≤ 1 →
      ((V.filter (fun l => |a l - z| ≤ R)).card : ℝ) ≤
        (r * r) ^ (-ε) * R ^ s * V.card) ∧
    (∀ (i : ℤ) (z R : ℝ), r * r ≤ R → R ≤ r →
      ((V.filter (fun l => ⌊a l / r⌋ = i ∧ |a l - z| ≤ R)).card : ℝ) ≤
        (r * r) ^ (-ε) * (R / r) ^ s *
          (V.filter (fun l => ⌊a l / r⌋ = i)).card)

def PreparedLines (b ε r : ℝ) (P : Finset Plane) (m : ℕ)
    (T W : Plane → Finset Plane) : Prop := by
  classical
  exact (∀ x ∈ P, W x ⊆ T x) ∧
    (1 / 2 : ℝ) * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
    ∀ l ∈ P.biUnion W, ∀ z R : ℝ, r ≤ R → R ≤ 1 →
      ((P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ R)).card : ℝ) ≤
        (r * r) ^ (-ε) * R ^ b * (P.filter (fun x => l ∈ W x)).card

end

end Submission.Obl.br3_rw_folded_pencil_angle_preparation
