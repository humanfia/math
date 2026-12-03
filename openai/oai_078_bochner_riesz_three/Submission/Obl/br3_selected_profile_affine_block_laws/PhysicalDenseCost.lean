/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalDenseCost.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DensePhysicalApprox
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open scoped Classical

noncomputable def denseTestError (m : ℝ) (kp kc k : ℕ) : ℝ :=
  (4 * (5 + m) * (kp : ℝ) + 2 * (5 + m) * (kc : ℝ) + 1) * denseApproxWidth k

theorem denseTestError_tendsto (m : ℝ) (kp kc : ℕ) :
    Tendsto (denseTestError m kp kc) atTop (𝓝 0) := by
  simpa only [denseTestError, mul_zero] using! denseApproxWidth_tendsto.const_mul
    (4 * (5 + m) * (kp : ℝ) + 2 * (5 + m) * (kc : ℝ) + 1)

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)] {N : ℕ → ℕ}

/-- The dense-to-real surprise cost is uniform over every current finite
probability law, including laws selected after the real test is fixed. -/
theorem physical_dense_l1_cost {m : ℝ} (hm : 0 ≤ m)
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (hD : DenseRange D)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (particle : ∀ n, Ω n → Fin (N n)) (V A : ∀ n, Fin (N n) → ℂ)
    (time normal : ∀ n, Ω n → ℝ) {kp kc : ℕ} (flag : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (Qc : Fin kc → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) :
    ∀ k, ∀ᶠ n in atTop,
      (∑ ω, p n ω * |surprise (ρ n) (p n)
          (physicalParentAt (ρ n) m flag (fun j => (Qp j).val) (time n) (normal n) (particle n) (V n) (A n))
          (physicalTupleAt (ρ n) m (fun j => (Qc j).val) (time n) (normal n) (particle n) (V n) (A n)) ω -
        surprise (ρ n) (p n)
          (physicalParentAt (ρ n) m flag (testPoint D (denseTupleApprox D hD Qp k))
            (time n) (normal n) (particle n) (V n) (A n))
          (physicalTupleAt (ρ n) m (testPoint D (denseTupleApprox D hD Qc k))
            (time n) (normal n) (particle n) (V n) (A n)) ω|) ≤ denseTestError m kp kc k := by
  have hlog := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  have hcover : Tendsto (fun n =>
      (4 * (kp : ℝ) + 2 * (kc : ℝ)) * physicalRecoveryConstant / Real.log (1 / ρ n))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  intro k
  have hevent := hcover.eventually (gt_mem_nhds (denseApproxWidth_pos k))
  filter_upwards [hevent] with n hn
  have hh := physical_tuple_surprise_comparison (p n) (hp n) (hp1 n)
    (fun ω => if flag then some (particle n ω) else none)
    (particle n) (V n) (A n) (hρ n) (hρ1 n) hm (time n) (normal n)
    (fun j => (Qp j).val) (testPoint D (denseTupleApprox D hD Qp k))
    (fun j => (Qc j).val) (testPoint D (denseTupleApprox D hD Qc k))
    (fun j => (Qp j).property) (fun j => (D _).property)
    (fun j => (Qc j).property) (fun j => (D _).property)
  have hpm := mul_le_mul_of_nonneg_left (denseTupleApprox_sum_dist D hD Qp k)
    (show 0 ≤ 4 * (5 + m) by linarith only [hm])
  have hcm := mul_le_mul_of_nonneg_left (denseTupleApprox_sum_dist D hD Qc k)
    (show 0 ≤ 2 * (5 + m) by linarith only [hm])
  dsimp only at hh
  dsimp only [physicalParentAt, denseTestError]
  dsimp only [testPoint] at hh
  linear_combination (norm := ring_nf) hh + hpm + hcm + hn.le <;> norm_num

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
