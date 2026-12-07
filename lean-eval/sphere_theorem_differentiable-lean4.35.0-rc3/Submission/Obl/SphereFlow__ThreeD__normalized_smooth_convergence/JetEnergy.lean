import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedCovariant

/-! Squared norm evolution at every covariant derivative order. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem abs_jetMetric_variation_le
    (dt : Derivation ℝ R R) (φ : R →ₐ[ℝ] ℝ) (P : ι → ι → R) (G : κ → κ → R)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdP : ∀ i j, |φ (dt (P i j))| ≤ B) (hdG : ∀ a b, |φ (dt (G a b))| ≤ C) :
    ∀ k p q, |φ (dt (jetMetric P G k p q))| ≤ C + k*B := by
  intro k
  induction k with
  | zero =>
    intro p q
    simpa only [jetMetric, Nat.cast_zero, zero_mul, add_zero] using hdG p q
  | succ k ih =>
    intro p q
    have hh := abs_prolongedMetric_variation_le dt φ P (jetMetric P G k) hP
      (jetMetric_eval_identity φ P G hP hG k) hB (by positivity) hdP ih p q
    simpa only [jetMetric, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_assoc, add_comm, add_left_comm] using hh

theorem jetSquare_evolution_at
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R) (G : κ → κ → R)
    (hPs : ∀ i j, P i j = P j i) (hGs : ∀ a b, G a b = G b a)
    (hPd : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hGd : ∀ m a b, d m (G a b) = ∑ c, (A m c a * G c b + G a c * A m c b))
    (u : κ → R) (φ : R →ₐ[ℝ] ℝ)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0) (k : ℕ) :
    φ (dt (jetSquare d A Γ P G u k)) - φ (scalarLap d Γ P (jetSquare d A Γ P G u k)) =
      2 * (∑ a, φ (jetReaction d dt A Γ P u k a) * φ (jetSection d A Γ u k a)) +
        bundlePair (fun a b => φ (dt (jetMetric P G k a b)))
          (φ ∘ jetSection d A Γ u k) (φ ∘ jetSection d A Γ u k) -
        2 * φ (jetSquare d A Γ P G u (k+1)) := by
  have hh := bundleNorm_evolution_at d dt (jetConnection A Γ k) Γ P hPs
    (jetMetric P G k) (jetMetric_symm P G hPs hGs k)
    (jetMetric_compatible d A Γ P G hPd hGd k) (jetSection d A Γ u k) φ hP
    (jetMetric_eval_identity φ P G hP hG k)
  rw [← jetSquare_succ_eval d A Γ P G u φ hP hG k] at hh
  simpa only [jetSquare, jetReaction, map_sub] using hh

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
