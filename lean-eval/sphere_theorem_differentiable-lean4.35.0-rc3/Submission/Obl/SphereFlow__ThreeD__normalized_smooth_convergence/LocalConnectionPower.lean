import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.NonorthogonalHigherVariation
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalArrayCalculus

/-! Integrable variation bounds for the actual arrays of a local smooth algebra. -/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a T : ℝ} {U K : Set E}


set_option maxHeartbeats 800000 in
theorem local_connection_variation_power_of_tracefree
    (d : Fin 3 → Derivation ℝ (LocAlg.smoothAlg (Ioo a T ×ˢ U)) (LocAlg.smoothAlg (Ioo a T ×ˢ U))) (dt : Derivation ℝ (LocAlg.smoothAlg (Ioo a T ×ˢ U)) (LocAlg.smoothAlg (Ioo a T ×ˢ U)))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc : Fin 3 → Fin 3 → (LocAlg.smoothAlg (Ioo a T ×ˢ U))) (S : (LocAlg.smoothAlg (Ioo a T ×ˢ U))) (hg : ∀ i j, g i j = g j i)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : Fin 3 → Fin 3 → Fin 3 → (LocAlg.smoothAlg (Ioo a T ×ˢ U))) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (hBianchi : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (ha : a < T) (hKU : K ⊆ U)
    (hmetric : ∃ G Q : ℝ, 0 ≤ G ∧ 0 ≤ Q ∧
      ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∀ i j,
        |localArray (Function.uncurry g) (t,x) (i,j)| ≤ G*(T-t) ∧ |localArray (Function.uncurry P) (t,x) (i,j)| ≤ Q/(T-t))
    (htracefree : ∀ n : ℕ, ∃ B α : ℝ, 0 ≤ B ∧ 0 < α ∧
      ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∀ p,
        |localArray (jetSection d (covTwoConnection Γ) Γ
          (Function.uncurry (tracefreeTensor g Rc S)) (1+n)) (t,x) p| ≤ B*(T-t)^α) :
    ∀ n : ℕ, EndpointJet.PowerBound T K
      (fun t x => localArray (jetSection d
        (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 1) Γ
        (variationSection dt (fun m a b => Γ a m b)) n) (t,x)) := by
  obtain ⟨G,Q,hG,hQ,hmetric⟩ := hmetric
  intro n
  obtain ⟨B,α,hB,hα,htracefree⟩ := htracefree n
  refine ⟨9*Q*(1+18*G*Q)*B,α,by positivity,hα,?_⟩
  filter_upwards [hmetric,htracefree,Ioo_mem_nhdsLT ha] with t hmetric htracefree ht x hx
  let w : Ioo a T ×ˢ U := ⟨(t,x),ht,hKU hx⟩
  let φ := ScalarChart.evalAt (Ioo a T ×ˢ U) w
  have heval {η : Type} [Fintype η] (F : η → LocAlg.smoothAlg (Ioo a T ×ˢ U)) (p : η) :
      localArray F (t,x) p = φ (F p) := localArray_eval F w p
  have hm (i j : Fin 3) : |φ (g i j)| ≤ G*(T-t) ∧ |φ (P i j)| ≤ Q/(T-t) := by
    exact ⟨(congrArg abs (heval (Function.uncurry g) (i,j))).symm.trans_le (hmetric x hx i j).1,
      (congrArg abs (heval (Function.uncurry P) (i,j))).symm.trans_le (hmetric x hx i j).2⟩
  have htr (p) : |φ (jetSection d (covTwoConnection Γ) Γ
      (Function.uncurry (tracefreeTensor g Rc S)) (1+n) p)| ≤ B*(T-t)^α := by
    exact (congrArg abs (heval _ p)).symm.trans_le (htracefree x hx p)
  have hr : 0 < T-t := sub_pos.mpr ht.2
  have hcg : 0 ≤ G*(T-t) := mul_nonneg hG hr.le
  have hcp : 0 ≤ Q/(T-t) := div_nonneg hQ hr.le
  have hcb : 0 ≤ B*(T-t)^α := mul_nonneg hB (Real.rpow_nonneg hr.le _)
  have hrc := higher_ricci_coordinate_bound d Γ g P Rc S hPg hmet hP hBianchi
    φ hcg hcp hcb (fun i j => (hm i j).1)
    (fun i j => (hm i j).2) n htr
  have hv := higher_connection_variation_coordinate_bound d dt hdt g P Rc hg hPg Γ hΓ hmet hP hflow
    φ hcp (mul_nonneg (by positivity) hcb) (fun i j => (hm i j).2) n hrc
  have hbound : 0 ≤ (9*Q*(1+18*G*Q)*B)*(T-t)^(α-1) := by positivity
  apply (pi_norm_le_iff_of_nonneg hbound).mpr
  intro p
  rw [Real.norm_eq_abs]
  have hp := hv p
  rw [connection_coordinate_power_scaling hr] at hp
  exact (congrArg abs (heval _ p)).trans_le hp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
