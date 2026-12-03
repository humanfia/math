import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.Assembly

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory Finset
open scoped BigOperators ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds
open br3_restricted_root_packet_bounds.GramDecay

noncomputable def endpointKernel (Φ : ℝ → Plane → Plane → ℝ)
    (lam c : ℝ) (Y : Plane) (ψ : Plane → ℂ) (v : Plane) : ℂ :=
  Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v

theorem endpointKernel_continuous
    {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) (Y : Plane)
    {ψ : Plane → ℂ} (hψ : Continuous ψ) :
    Continuous (endpointKernel Φ lam c Y ψ) := by
  have hp : Continuous (Φ c Y) := Packet.continuous_phase hc hgrad Y
  unfold endpointKernel
  fun_prop

theorem endpointKernel_hasCompactSupport
    (Φ : ℝ → Plane → Plane → ℝ) (lam c : ℝ) (Y : Plane)
    {ψ : Plane → ℂ} {R : ℝ} (hψ : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) :
    HasCompactSupport (endpointKernel Φ lam c Y ψ) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) R)
  intro v hv
  have hz : ψ v = 0 := by
    by_contra hn
    exact hv (by simpa only [Metric.mem_closedBall, dist_zero_right] using hψ v hn)
  simp [endpointKernel, hz]

theorem integrable_endpoint_input
    {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) (Y : Plane)
    {ψ f : Plane → ℂ} {R : ℝ} (hψ : Continuous ψ)
    (hsupp : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) (hf : MemLp f 2 volume) :
    Integrable (fun v => endpointKernel Φ lam c Y ψ v * f v) := by
  have hk : MemLp (endpointKernel Φ lam c Y ψ) 2 volume :=
    (endpointKernel_continuous hgrad hc lam Y hψ).memLp_of_hasCompactSupport
      (endpointKernel_hasCompactSupport Φ lam c Y hsupp)
  exact memLp_one_iff_integrable.mp (hk.mul hf)

theorem integrable_kernel_modelAtom
    {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (V X : Plane)
    {R : ℝ} {M : ℕ → ℝ} {η : Plane → ℂ} (hη : IsModelWindow R M η)
    {K : Plane → ℂ} (hK : Continuous K) :
    Integrable (fun v => K v * modelAtom Φ lam (1 / 2) ρ V X η v) := by
  have hc : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have ha : Continuous (modelAtom Φ lam (1 / 2) ρ V X η) := by
    rw [modelAtom_eq_packet]
    exact Packet.continuous_packet hc hgrad lam ρ V X hη.conj.1.continuous
  have hs : HasCompactSupport (modelAtom Φ lam (1 / 2) ρ V X η) := by
    rw [modelAtom_eq_packet]
    exact Packet.hasCompactSupport_packet hρ V X hη.conj.2.1
  exact (hK.mul ha).integrable_of_hasCompactSupport hs.mul_left

theorem integral_kernel_finset_sum {n : ℕ} (K : Plane → ℂ)
    (atom : Fin n → Plane → ℂ) (u : Fin n → ℂ) (F : Finset (Fin n))
    (hi : ∀ i, Integrable (fun v => K v * atom i v)) :
    (∫ v, K v * ∑ i ∈ F, u i * atom i v) =
      ∑ i ∈ F, u i * ∫ v, K v * atom i v := by
  calc
    _ = ∫ v, ∑ i ∈ F, u i * (K v * atom i v) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro v
      dsimp only
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ i ∈ F, ∫ v, u i * (K v * atom i v) :=
      integral_finsetSum _ (fun i _ => (hi i).const_mul (u i))
    _ = _ := sum_congr rfl (fun i _ => integral_const_mul _ _)

theorem norm_cube_le_four_of_error (a b : ℂ) (e : ℝ)
    (he : 0 ≤ e) (h : ‖a - b‖ ≤ e) :
    ‖a‖ ^ 3 ≤ 4 * ‖b‖ ^ 3 + 4 * e ^ 3 := by
  have hnorm : ‖a‖ ≤ ‖b‖ + e := by
    have ha := norm_add_le b (a - b)
    rw [add_sub_cancel] at ha
    linarith
  have hcube := pow_le_pow_left₀ (norm_nonneg a) hnorm 3
  have hs := mul_nonneg (add_nonneg (norm_nonneg b) he) (sq_nonneg (‖b‖ - e))
  nlinarith

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
