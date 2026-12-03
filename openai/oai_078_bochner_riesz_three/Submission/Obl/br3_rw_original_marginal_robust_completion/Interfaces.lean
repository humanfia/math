import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def proj (r w : ℝ) (x : Plane) : ℤ := ⌊(x 1 - w * x 0) / r⌋

noncomputable def cell (r : ℝ) (x : Plane) : Fin 2 → ℤ := fun j => ⌊x j / r⌋

def ProjectionBound (s d a α η r : ℝ) : Prop :=
  ∀ (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (ν w : ℕ → ℝ)
    (H : Finset (Plane × ℕ)) (M : ℕ),
  (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
  (∑ x ∈ X, μ x) = 1 →
  (∀ j ∈ B, 0 ≤ ν j ∧ |w j| ≤ 1) → (∑ j ∈ B, ν j) = 1 →
  (∀ z R, r ≤ R → R ≤ 1 →
    ∑ x ∈ X.filter (fun x => dist x z ≤ R), μ x ≤ r ^ (-η) * R ^ d) →
  (∀ z R, r ≤ R → R ≤ 1 →
    ∑ j ∈ B.filter (fun j => |w j - z| ≤ R), ν j ≤ r ^ (-η) * R ^ s) →
  r ^ η ≤ ∑ p ∈ H.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2 →
  (∀ j ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ X, (x, j) ∈ H →
    ∃ c ∈ S, |x 1 - w j * x 0 - c| ≤ r) →
  r ^ (-a + α) ≤ (M : ℝ)

def Weighted (s d a : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
  ∀ r : ℝ, 0 < r → r < D → ProjectionBound s d a α η r

def Chart (a b g h θ r : ℝ) (X : Finset Plane) (μ : Plane → ℝ)
    (B : Finset ℕ) (w ω : ℕ → ℝ) (F : ℕ → Finset Plane) : Prop :=
  (∀ x ∈ X, 0 ≤ μ x ∧ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1) ∧
  (∑ x ∈ X, μ x) = 1 ∧
  (∀ k ∈ B, 0 ≤ ω k ∧ w k ∈ Set.Icc 0 1 ∧ F k ⊆ X) ∧
  (∑ k ∈ B, ω k) = 1 ∧
  (r * r) ^ θ ≤ ∑ k ∈ B, ω k * (∑ x ∈ F k, μ x) ∧
  (∀ k ∈ B, 0 < ω k → ((F k |>.image (proj (r * r) (w k))).card : ℝ) ≤
    (r * r) ^ (-a - θ)) ∧
  (∀ k ∈ B, 0 < ω k → ∀ (i : ℤ) (z R : ℝ), r ≤ R → R ≤ 1 →
    ∑ x ∈ (F k).filter (fun x => proj r (w k) x = i ∧ |x 0 - z| ≤ R), μ x ≤
      (r * r) ^ (-h) * R ^ b *
        (∑ x ∈ (F k).filter (fun x => proj r (w k) x = i), μ x)) ∧
  (∀ (i : ℤ) (z R : ℝ), r * r ≤ R → R ≤ r →
    ∑ k ∈ B.filter (fun k => ⌊w k / r⌋ = i ∧ |w k - z| ≤ R), ω k ≤
      (r * r) ^ (-h) * (R / r) ^ g *
        (∑ k ∈ B.filter (fun k => ⌊w k / r⌋ = i), ω k))

def NC (s d θ r : ℝ) (X : Finset Plane) (μ : Plane → ℝ)
    (B : Finset ℕ) (w ω : ℕ → ℝ) : Prop :=
  (∀ z R, r ≤ R → R ≤ 1 →
    ∑ x ∈ X.filter (fun x => dist x z ≤ R), μ x ≤ (r * r) ^ (-θ) * R ^ d) ∧
  (∀ i z R, r * r ≤ R → R ≤ r →
    ∑ x ∈ X.filter (fun x => cell r x = i ∧ dist x z ≤ R), μ x ≤
      (r * r) ^ (-θ) * (R / r) ^ d *
        (∑ x ∈ X.filter (fun x => cell r x = i), μ x)) ∧
  (∀ z R, r ≤ R → R ≤ 1 →
    ∑ k ∈ B.filter (fun k => |w k - z| ≤ R), ω k ≤ (r * r) ^ (-θ) * R ^ s)

def Robust (a h ζ r : ℝ) (X : Finset Plane) (μ : Plane → ℝ)
    (B : Finset ℕ) (w ω : ℕ → ℝ) (F : ℕ → Finset Plane) : Prop :=
  (∀ k ∈ B, 0 < ω k → ∀ Q : Finset Plane, Q ⊆ F k →
    (r * r) ^ ζ ≤ ∑ x ∈ Q, μ x → r ^ (-a + h) ≤ ((Q.image (proj r (w k))).card : ℝ)) ∧
  (∀ k ∈ B, 0 < ω k → ∀ i, 0 < ∑ x ∈ X.filter (fun x => cell r x = i), μ x →
    ∀ Q : Finset Plane, Q ⊆ (F k).filter (fun x => cell r x = i) →
    (r * r) ^ ζ * (∑ x ∈ X.filter (fun x => cell r x = i), μ x) ≤ ∑ x ∈ Q, μ x →
    r ^ (-a + h) ≤ ((Q.image (proj (r * r) (w k))).card : ℝ))

end Submission.Obl.br3_rw_original_marginal_robust_completion
