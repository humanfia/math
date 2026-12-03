/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/PairingLinearity.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.Interface
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.PairingLinearity

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay

theorem atom_eq_packet (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ)
    (V X : E2) (η : E2 → ℂ) :
    atom Φ lam s V X η = Packet.packet Φ lam (1 / 2) s V X (fun z => star (η z)) := by
  funext v
  simp [atom, Packet.packet, mul_assoc]

theorem continuous_atom {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam s : ℝ) (V X : E2) {η : E2 → ℂ} (hη : Continuous η) :
    Continuous (atom Φ lam s V X η) := by
  rw [atom_eq_packet]
  exact Packet.continuous_packet (by constructor <;> norm_num) hgrad lam s V X hη.star

theorem hasCompactSupport_atom {Φ : ℝ → E2 → E2 → ℝ} (lam : ℝ)
    {s : ℝ} (hs : 0 < s) (V X : E2) {η : E2 → ℂ} {r₀ : ℝ}
    (hsupp : ∀ z, η z ≠ 0 → ‖z‖ ≤ r₀) : HasCompactSupport (atom Φ lam s V X η) := by
  rw [atom_eq_packet]
  apply Packet.hasCompactSupport_packet hs V X
  intro z hz
  apply hsupp z
  intro he
  exact hz (by simp [he])

theorem continuous_test_kernel {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (lam rho : ℝ) (W Y : E2) {ψ : E2 → ℂ} (hψ : Continuous ψ) :
    Continuous (fun v => Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) *
      ψ (rho⁻¹ • (v - W))) := by
  have hΦ : Continuous (Φ c Y) := Packet.continuous_phase hc hgrad Y
  fun_prop

/-- Finite linearity is used only after verifying integrability of every
packet pairing. -/
theorem test_sum {ι : Type*} (F : Finset ι) (g : ι → E2 → ℂ) (co : ι → ℂ)
    (Φ : ℝ → E2 → E2 → ℝ) (lam c rho : ℝ) (W Y : E2) (ψ : E2 → ℂ)
    (hK : Continuous (fun v => Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) *
      ψ (rho⁻¹ • (v - W))))
    (hg : ∀ i ∈ F, Continuous (g i)) (hsupp : ∀ i ∈ F, HasCompactSupport (g i)) :
    test Φ lam c rho W Y ψ (fun v => ∑ i ∈ F, co i * g i v) =
      ∑ i ∈ F, co i * test Φ lam c rho W Y ψ (g i) := by
  classical
  let K : E2 → ℂ := fun v =>
    Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ (rho⁻¹ • (v - W))
  have hint (i : ι) (hi : i ∈ F) : Integrable (fun v => K v * (co i * g i v)) volume := by
    have hs₁ : HasCompactSupport (fun v => co i * g i v) := (hsupp i hi).mul_left
    have hs₂ : HasCompactSupport (fun v => K v * (co i * g i v)) := hs₁.mul_left
    exact (hK.mul (continuous_const.mul (hg i hi))).integrable_of_hasCompactSupport hs₂
  have hfun : (fun v => K v * ∑ i ∈ F, co i * g i v) =
      fun v => ∑ i ∈ F, K v * (co i * g i v) := by
    funext v
    rw [Finset.mul_sum]
  change ((rho⁻¹ : ℝ) : ℂ) * (∫ v, K v * ∑ i ∈ F, co i * g i v) =
    ∑ i ∈ F, co i * (((rho⁻¹ : ℝ) : ℂ) * ∫ v, K v * g i v)
  rw [hfun, integral_finset_sum F hint, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have heq : (fun v => K v * (co i * g i v)) = fun v => co i * (K v * g i v) := by
    funext v
    ring
  rw [heq, integral_const_mul]
  ring

end Submission.Obl.br3_mixed_packet_decay_and_tails.PairingLinearity
