import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.NonorthogonalHigherVariation
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndpointJetBounds

/-! Integrable coordinate bounds for every covariant derivative of the connection variation. -/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R] {X : Type*}

set_option maxHeartbeats 800000 in
theorem connection_variation_power_of_tracefree_coordinate_decay
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc : Fin 3 → Fin 3 → R) (S : R) (hg : ∀ i j, g i j = g j i)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (hBianchi : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (φ : ℝ → X → R →ₐ[ℝ] ℝ) (T : ℝ) (K : Set X)
    (hmetric : ∃ G Q : ℝ, 0 ≤ G ∧ 0 ≤ Q ∧
      ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∀ i j,
        |φ t x (g i j)| ≤ G*(T-t) ∧ |φ t x (P i j)| ≤ Q/(T-t))
    (htracefree : ∀ n : ℕ, ∃ B α : ℝ, 0 ≤ B ∧ 0 < α ∧
      ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∀ p,
        |φ t x (jetSection d (covTwoConnection Γ) Γ
          (Function.uncurry (tracefreeTensor g Rc S)) (1+n) p)| ≤ B*(T-t)^α) :
    ∀ n : ℕ, EndpointJet.PowerBound T K
      (fun t x p => φ t x (jetSection d
        (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 1) Γ
        (variationSection dt (fun m a b => Γ a m b)) n p)) := by
  obtain ⟨G,Q,hG,hQ,hmetric⟩ := hmetric
  intro n
  obtain ⟨B,α,hB,hα,htracefree⟩ := htracefree n
  refine ⟨9*Q*(1+18*G*Q)*B,α,by positivity,hα,?_⟩
  filter_upwards [hmetric,htracefree,self_mem_nhdsWithin] with t hmetric htracefree ht x hx
  have hr : 0 < T-t := sub_pos.mpr ht
  have hcg : 0 ≤ G*(T-t) := mul_nonneg hG hr.le
  have hcp : 0 ≤ Q/(T-t) := div_nonneg hQ hr.le
  have hcb : 0 ≤ B*(T-t)^α := mul_nonneg hB (Real.rpow_nonneg hr.le _)
  have hrc := higher_ricci_coordinate_bound d Γ g P Rc S hPg hmet hP hBianchi
    (φ t x) hcg hcp hcb (fun i j => (hmetric x hx i j).1)
    (fun i j => (hmetric x hx i j).2) n (htracefree x hx)
  have hv := higher_connection_variation_coordinate_bound d dt hdt g P Rc hg hPg Γ hΓ hmet hP hflow
    (φ t x) hcp (mul_nonneg (by positivity) hcb) (fun i j => (hmetric x hx i j).2) n hrc
  have hbound : 0 ≤ (9*Q*(1+18*G*Q)*B)*(T-t)^(α-1) := by positivity
  apply (pi_norm_le_iff_of_nonneg hbound).mpr
  intro p
  rw [Real.norm_eq_abs]
  have hp := hv p
  rw [connection_coordinate_power_scaling hr] at hp
  exact hp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
