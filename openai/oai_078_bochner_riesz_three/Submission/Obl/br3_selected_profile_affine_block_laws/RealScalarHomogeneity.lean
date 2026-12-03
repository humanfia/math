/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RealScalarHomogeneity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DenseScalarApprox
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousCompletion

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

variable {m : ℝ} {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
  [∀ n, Nonempty (Ω n)] [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  {N : ℕ → ℕ} (hm : 0 ≤ m)
  (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (hD : DenseRange D)
  (E : ℕ → ℝ) (hE : DenseRange E)
  (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
  (hρlim : Tendsto ρ atTop (𝓝 0))
  (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
  (particle : ∀ n, Ω n → Fin (N n)) (V A : ∀ n, Fin (N n) → ℂ)
  (time normal : ∀ n, Ω n → ℝ) (profile : ℕ → ℝ)
  (H : DenseScalarHomogeneity ρ D E p particle V A time normal profile)
  {kp : ℕ} (flag kind : Bool)
  (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (d : ℝ)

include hp hp1 hρ hρ1 H

private theorem scalar_approximation_l1 (k : ℕ) :
    Tendsto (fun n => ∑ ω, p n ω *
      |surprise (ρ n) (p n)
        (physicalParentAt (ρ n) m flag (testPoint D (denseTupleApprox D hD Qp k))
          (time n) (normal n) (particle n) (V n) (A n))
        (scalarGridObservation (ρ n) (E (denseScalarApprox E hE d k))
          (if kind then normal n else time n)) ω -
        realScalarCenters D hD E hE profile flag kind Qp d k|) atTop (𝓝 0) := by
  have hh := (homogeneous_iff_l1 _ _ _ _ hp hp1 hρ hρ1 _).mp
    (H kp (denseTupleApprox D hD Qp k) flag kind (denseScalarApprox E hE d k))
  simpa only [realScalarCenters] using! hh

include hm hρlim

/-- A real independent time/normal child and every real physical parent
use the SAME limit of the initially selected dense centers on every
process that inherits those centers. No law or precision is reselected. -/
theorem scalar_real_of_dense_centers {a : ℝ}
    (ha : Tendsto (realScalarCenters D hD E hE profile flag kind Qp d) atTop (𝓝 a)) :
    Homogeneous ρ p
      (fun n => physicalParentAt (ρ n) m flag (fun j => (Qp j).val)
        (time n) (normal n) (particle n) (V n) (A n))
      (fun n => scalarGridObservation (ρ n) d (if kind then normal n else time n)) a := by
  apply (homogeneous_iff_l1 _ _ _ _ hp hp1 hρ hρ1 a).mpr
  apply finite_l1_of_approximations p
    (fun n => surprise (ρ n) (p n)
      (physicalParentAt (ρ n) m flag (fun j => (Qp j).val)
        (time n) (normal n) (particle n) (V n) (A n))
      (scalarGridObservation (ρ n) d (if kind then normal n else time n)))
    (fun k n => surprise (ρ n) (p n)
      (physicalParentAt (ρ n) m flag (testPoint D (denseTupleApprox D hD Qp k))
        (time n) (normal n) (particle n) (V n) (A n))
      (scalarGridObservation (ρ n) (E (denseScalarApprox E hE d k))
        (if kind then normal n else time n)))
    hp hp1 (realScalarCenters D hD E hE profile flag kind Qp d) (scalarDenseError m kp)
    ha (scalarDenseError_tendsto m kp)
  · exact scalar_approximation_l1 D hD E hE ρ hρ hρ1 p hp hp1 particle V A time normal profile H flag kind Qp d
  · exact scalar_dense_l1_cost hm D hD E hE ρ hρ hρ1 hρlim p hp hp1 particle V A time normal flag kind Qp d

/-- The real scalar exponent exists before any future dominated law or
retained mesh is chosen. Its center convergence is available for all of
those later processes. -/
theorem exists_scalar_real_dense_limit :
    ∃ a : ℝ, Tendsto (realScalarCenters D hD E hE profile flag kind Qp d) atTop (𝓝 a) ∧
      Homogeneous ρ p
        (fun n => physicalParentAt (ρ n) m flag (fun j => (Qp j).val)
          (time n) (normal n) (particle n) (V n) (A n))
        (fun n => scalarGridObservation (ρ n) d (if kind then normal n else time n)) a := by
  let g := fun k n => surprise (ρ n) (p n)
    (physicalParentAt (ρ n) m flag (testPoint D (denseTupleApprox D hD Qp k))
      (time n) (normal n) (particle n) (V n) (A n))
    (scalarGridObservation (ρ n) (E (denseScalarApprox E hE d k))
      (if kind then normal n else time n))
  have hL1 := scalar_approximation_l1 D hD E hE ρ hρ hρ1 p hp hp1 particle V A time normal profile H flag kind Qp d
  have hmean (k : ℕ) : Tendsto (fun n => ∑ ω, p n ω * g k n ω) atTop
      (𝓝 (realScalarCenters D hD E hE profile flag kind Qp d k)) :=
    (finite_mean_and_probability_of_l1 p (g k) hp hp1 (hL1 k)).1
  have hcost := scalar_dense_l1_cost hm D hD E hE ρ hρ hρ1 hρlim p hp hp1 particle V A time normal flag kind Qp d
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchy_profile_of_common_approximations p
      (fun n => surprise (ρ n) (p n)
        (physicalParentAt (ρ n) m flag (fun j => (Qp j).val)
          (time n) (normal n) (particle n) (V n) (A n))
        (scalarGridObservation (ρ n) d (if kind then normal n else time n)))
      g hp (realScalarCenters D hD E hE profile flag kind Qp d) (scalarDenseError m kp)
      (scalarDenseError_tendsto m kp) hmean hcost)
  exact ⟨a, ha, scalar_real_of_dense_centers hm D hD E hE ρ hρ hρ1 hρlim
    p hp hp1 particle V A time normal profile H flag kind Qp d ha⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
