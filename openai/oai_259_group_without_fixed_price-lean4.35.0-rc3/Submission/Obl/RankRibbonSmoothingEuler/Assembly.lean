import Submission.Obl.RankRibbonSmoothingEuler.Counts
import Submission.Obl.RankRibbonSmoothingEuler.Hypermap
import Submission.Obl.RankRibbonSmoothingEuler.TrackReturn

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSmoothingEuler

open Equiv Submission.Lib.RibbonPermutation

/-- The exact return property of a permutation on an embedded finite subset. -/
def ExactReturn {D d : ℕ} (σ : Perm (Fin D)) (e : Fin d ↪ Fin D)
    (r : Perm (Fin d)) : Prop :=
  ∀ i : Fin d, ∃ m : ℕ, 0 < m ∧ (σ ^ m) (e i) = e (r i) ∧
    ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j : Fin d, e j = (σ ^ t) (e i)

/-- The required Euler conclusion from the generic simultaneous-return principle. -/
theorem conclusion_of_return_principle
    (restriction : ∀ (D d : ℕ) (A B : Perm (Fin D)) (e : Fin d ↪ Fin D)
      (a b : Perm (Fin d)), Spherical A B → ExactReturn A e a → ExactReturn B e b →
        Spherical a b)
    (D d K : ℕ) (β τ : Perm (Fin D)) (e : Fin d ↪ Fin D)
    (q : Fin d → Option (Fin K)) (p : Option (Fin K) → List (Fin d))
    (ρ α : Perm (Fin d))
    (hβ : ∀ x, β (β x) = x) (hβfree : ∀ x, β x ≠ x)
    (hnβ : ∀ i j, ¬ (i < j ∧ j < β i ∧ β i < β j))
    (hτ : ∀ x, τ (τ x) = x)
    (hfixed : ∀ x, τ x = x ↔ ∃ i, e i = x)
    (hnτ : ∀ i j, ¬ (i < j ∧ j < τ i ∧ τ i < τ j))
    (hp : ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
      (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v)
    (hα : ∀ i, α (α i) = i) (hαfree : ∀ i, α i ≠ i)
    (hpath : ∀ i, Relation.EqvGen
      (fun x y : Fin D => y = β x ∨ y = τ x) (e i) (e (α i)))
    (hreturn : ExactReturn (τ * finRotate D) e ρ) :
    ∃ E : ℕ, d = 2 * E ∧ K + 1 + Nat.card (CycleClasses (α * ρ)) =
      E + 2 * Nat.card (Components α ρ) := by
  have htracks : ExactReturn (β * τ) e α :=
    track_first_return D d β τ e α hβ hβfree hτ hfixed hαfree hpath
  have hs := restriction D d (β * τ) (τ * finRotate D) e α ρ
    (spherical_noncrossing_hypermap β τ hβ hτ hnβ hnτ) htracks hreturn
  exact euler_of_spherical ρ α q p hp hα hαfree hs

end Submission.Obl.RankRibbonSmoothingEuler
