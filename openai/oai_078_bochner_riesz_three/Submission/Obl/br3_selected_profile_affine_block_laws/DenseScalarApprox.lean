/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DenseScalarApprox.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedScalarInheritance
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarTupleRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open scoped Classical

noncomputable def denseScalarApprox (E : ℕ → ℝ) (hE : DenseRange E) (d : ℝ) (k : ℕ) : ℕ :=
  Classical.choose (hE.exists_dist_lt d (denseApproxWidth_pos k))

theorem denseScalarApprox_abs (E : ℕ → ℝ) (hE : DenseRange E) (d : ℝ) (k : ℕ) :
    |d - E (denseScalarApprox E hE d k)| < denseApproxWidth k := by
  simpa only [Real.dist_eq, denseScalarApprox] using Classical.choose_spec (hE.exists_dist_lt d (denseApproxWidth_pos k))

noncomputable def scalarDenseError (m : ℝ) (kp k : ℕ) : ℝ :=
  (4 * (5 + m) * (kp : ℝ) + 3) * denseApproxWidth k

theorem scalarDenseError_tendsto (m : ℝ) (kp : ℕ) :
    Tendsto (scalarDenseError m kp) atTop (𝓝 0) := by
  simpa only [scalarDenseError, mul_zero] using! denseApproxWidth_tendsto.const_mul
    (4 * (5 + m) * (kp : ℝ) + 3)

noncomputable def realScalarCenters {m : ℝ}
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (hD : DenseRange D)
    (E : ℕ → ℝ) (hE : DenseRange E) (profile : ℕ → ℝ) {kp : ℕ} (flag kind : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (d : ℝ) (k : ℕ) : ℝ :=
  profile (Encodable.encode (scalarMixedTest (denseTupleApprox D hD Qp k) flag kind
    (denseScalarApprox E hE d k)))

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)] {N : ℕ → ℕ}

/-- Real physical parents and a real independent scalar depth have a
uniform dense approximation cost. The approximation never depends on
the current laws, their supports, or later density restrictions. -/
theorem scalar_dense_l1_cost {m : ℝ} (hm : 0 ≤ m)
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (hD : DenseRange D)
    (E : ℕ → ℝ) (hE : DenseRange E)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (particle : ∀ n, Ω n → Fin (N n)) (V A : ∀ n, Fin (N n) → ℂ)
    (time normal : ∀ n, Ω n → ℝ) {kp : ℕ} (flag kind : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (d : ℝ) :
    ∀ k, ∀ᶠ n in atTop,
      (∑ ω, p n ω * |surprise (ρ n) (p n)
          (physicalParentAt (ρ n) m flag (fun j => (Qp j).val) (time n) (normal n) (particle n) (V n) (A n))
          (scalarGridObservation (ρ n) d (if kind then normal n else time n)) ω -
        surprise (ρ n) (p n)
          (physicalParentAt (ρ n) m flag (testPoint D (denseTupleApprox D hD Qp k))
            (time n) (normal n) (particle n) (V n) (A n))
          (scalarGridObservation (ρ n) (E (denseScalarApprox E hE d k))
            (if kind then normal n else time n)) ω|) ≤ scalarDenseError m kp k := by
  have hlog := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  have hcover : Tendsto (fun n =>
      (4 * (kp : ℝ) * physicalRecoveryConstant + 2 * Real.log 2) / Real.log (1 / ρ n))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  intro k
  have hevent := hcover.eventually (gt_mem_nhds (denseApproxWidth_pos k))
  filter_upwards [hevent] with n hn
  have hh := physical_scalar_surprise_comparison (p n) (hp n) (hp1 n)
    (fun ω => if flag then some (particle n ω) else none)
    (particle n) (V n) (A n) (hρ n) (hρ1 n) hm (time n) (normal n)
    (if kind then normal n else time n)
    (fun j => (Qp j).val) (testPoint D (denseTupleApprox D hD Qp k))
    (fun j => (Qp j).property) (fun j => (D _).property) d (E (denseScalarApprox E hE d k))
  have hpm := mul_le_mul_of_nonneg_left (denseTupleApprox_sum_dist D hD Qp k)
    (show 0 ≤ 4 * (5 + m) by linarith only [hm])
  have hcm := (denseScalarApprox_abs E hE d k).le
  dsimp only at hh
  dsimp only [physicalParentAt, scalarDenseError]
  dsimp only [testPoint] at hh
  linear_combination (norm := ring_nf) hh + hpm + 2 * hcm + hn.le <;> norm_num

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
