-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/TestPartition.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalCutError

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

/-- The actual packet integral commutes with a finite sum of L2 inputs. -/
theorem packetTest_finset_sum {I : Type*} (F : Finset I) (f : I → E2 → ℂ)
    {Φ : ℝ → E2 → E2 → ℝ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (lam c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (W Y : E2)
    {R : ℝ} {M : ℕ → ℝ} {ψ : E2 → ℂ} (hψ : PacketWindow R M ψ)
    (hf : ∀ i ∈ F, MemLp (f i) 2 volume) :
    packetTest lam Φ c ρ W Y ψ (fun v => ∑ i ∈ F, f i v) =
      ∑ i ∈ F, packetTest lam Φ c ρ W Y ψ (f i) := by
  have hk := Submission.Obl.br3_finite_gevrey_packet_frame.normalized_testKernel_memLp
    hΦ lam c hρ W Y hψ
  change Submission.Obl.br3_finite_gevrey_packet_frame.test Φ lam c ρ W Y ψ _ =
    ∑ i ∈ F, Submission.Obl.br3_finite_gevrey_packet_frame.test Φ lam c ρ W Y ψ (f i)
  simp_rw [← Submission.Obl.br3_finite_gevrey_packet_frame.integral_testKernel]
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum F (fun i hi => hk.integrable_mul (hf i hi))

/-- Partitioning the coefficients gives an exact finite decomposition of
the physical output, before any winning class is chosen. -/
theorem packetTest_partition {I K : Type*} [Fintype K] [DecidableEq K]
    (F : Finset I) (tag : I → K) (f : I → E2 → ℂ)
    {Φ : ℝ → E2 → E2 → ℝ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (lam c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (W Y : E2)
    {R : ℝ} {M : ℕ → ℝ} {ψ : E2 → ℂ} (hψ : PacketWindow R M ψ)
    (hf : ∀ i ∈ F, MemLp (f i) 2 volume) :
    packetTest lam Φ c ρ W Y ψ (fun v => ∑ i ∈ F, f i v) =
      ∑ k, packetTest lam Φ c ρ W Y ψ (fun v =>
        ∑ i ∈ F.filter (fun i => tag i = k), f i v) := by
  classical
  have hsum : (fun v => ∑ i ∈ F, f i v) = fun v =>
      ∑ k : K, ∑ i ∈ F.filter (fun i => tag i = k), f i v := by
    funext v
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  rw [hsum]
  apply packetTest_finset_sum Finset.univ _ hΦ lam c hρ W Y hψ
  intro k _
  exact memLp_finsetSum _ (fun i hi => hf i (Finset.mem_filter.mp hi).1)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
