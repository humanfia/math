/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RealPhysicalHomogeneity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalDenseCost
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousCompletion

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

variable {m : ℝ}

noncomputable abbrev testParentAt {Ω : Type*} [Fintype Ω] {n : ℕ}
    (ρ : ℝ) (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (T : DensePhysicalTest)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) :=
  physicalParentAt ρ m T.particle (testPoint D T.parent) time normal particle V A

noncomputable abbrev testChildAt {Ω : Type*} [Fintype Ω] {n : ℕ}
    (ρ : ℝ) (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (T : DensePhysicalTest)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) :=
  physicalTupleAt ρ m (testPoint D T.child) time normal particle V A

noncomputable def realTestCenters (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (hD : DenseRange D) (profile : ℕ → ℝ) {kp kc : ℕ} (flag : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (Qc : Fin kc → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (k : ℕ) : ℝ :=
  profile (Encodable.encode (denseApproxTest D hD flag Qp Qc k))

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {N : ℕ → ℕ}

/-- All finite dense tests for one process and one fixed set of exponents.
The exact particle appears in the parent only when the test requests it. -/
def DensePhysicalHomogeneity (ρ : ℕ → ℝ)
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (p : ∀ n, Ω n → ℝ) (particle : ∀ n, Ω n → Fin (N n)) (V A : ∀ n, Fin (N n) → ℂ)
    (time normal : ∀ n, Ω n → ℝ) (profile : ℕ → ℝ) : Prop :=
  ∀ T : DensePhysicalTest, Homogeneous ρ p
    (fun n => testParentAt (ρ n) D T (time n) (normal n) (particle n) (V n) (A n))
    (fun n => testChildAt (ρ n) D T (time n) (normal n) (particle n) (V n) (A n))
    (profile (Encodable.encode T))

variable [∀ n, Nonempty (Ω n)] [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (hm : 0 ≤ m)
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (hD : DenseRange D)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (particle : ∀ n, Ω n → Fin (N n)) (V A : ∀ n, Fin (N n) → ℂ)
    (time normal : ∀ n, Ω n → ℝ) (profile : ℕ → ℝ)
    (H : DensePhysicalHomogeneity ρ D p particle V A time normal profile)
    {kp kc : ℕ} (flag : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (Qc : Fin kc → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})

include hp hp1 hρ hρ1 H

private theorem dense_approximation_l1 (k : ℕ) :
    Tendsto (fun n => ∑ ω, p n ω *
      |surprise (ρ n) (p n)
        (physicalParentAt (ρ n) m flag (testPoint D (denseTupleApprox D hD Qp k))
          (time n) (normal n) (particle n) (V n) (A n))
        (physicalTupleAt (ρ n) m (testPoint D (denseTupleApprox D hD Qc k))
          (time n) (normal n) (particle n) (V n) (A n)) ω -
        realTestCenters D hD profile flag Qp Qc k|) atTop (𝓝 0) := by
  have hh := (homogeneous_iff_l1 _ _ _ _ hp hp1 hρ hρ1 _).mp (H (denseApproxTest D hD flag Qp Qc k))
  simpa only [testParentAt, testChildAt, denseApproxTest, DensePhysicalTest.parent,
    DensePhysicalTest.child, DensePhysicalTest.particle, DensePhysicalTest.parentSize,
    DensePhysicalTest.childSize, realTestCenters] using! hh

include hm hρlim

/-- A real test's exponent is determined by the already selected dense
exponents. Any current law with those dense exponents has the SAME real
homogeneous limit; no precision or law is reselected. -/
theorem physical_real_of_dense_centers {a : ℝ}
    (ha : Tendsto (realTestCenters D hD profile flag Qp Qc) atTop (𝓝 a)) :
    Homogeneous ρ p
      (fun n => physicalParentAt (ρ n) m flag (fun j => (Qp j).val)
        (time n) (normal n) (particle n) (V n) (A n))
      (fun n => physicalTupleAt (ρ n) m (fun j => (Qc j).val)
        (time n) (normal n) (particle n) (V n) (A n)) a := by
  apply (homogeneous_iff_l1 _ _ _ _ hp hp1 hρ hρ1 a).mpr
  apply finite_l1_of_approximations p
    (fun n => surprise (ρ n) (p n)
      (physicalParentAt (ρ n) m flag (fun j => (Qp j).val) (time n) (normal n) (particle n) (V n) (A n))
      (physicalTupleAt (ρ n) m (fun j => (Qc j).val) (time n) (normal n) (particle n) (V n) (A n)))
    (fun k n => surprise (ρ n) (p n)
      (physicalParentAt (ρ n) m flag (testPoint D (denseTupleApprox D hD Qp k))
        (time n) (normal n) (particle n) (V n) (A n))
      (physicalTupleAt (ρ n) m (testPoint D (denseTupleApprox D hD Qc k))
        (time n) (normal n) (particle n) (V n) (A n)))
    hp hp1 (realTestCenters D hD profile flag Qp Qc) (denseTestError m kp kc)
    ha (denseTestError_tendsto m kp kc)
  · exact dense_approximation_l1 D hD ρ hρ hρ1 p hp hp1 particle V A time normal profile H flag Qp Qc
  · exact physical_dense_l1_cost hm D hD ρ hρ hρ1 hρlim p hp hp1 particle V A time normal flag Qp Qc

/-- Construct the real homogeneous exponent from one dense homogeneous
process. Its convergence statement is retained for every later process
carrying the same countable exponents. -/
theorem exists_physical_real_dense_limit :
    ∃ a : ℝ, Tendsto (realTestCenters D hD profile flag Qp Qc) atTop (𝓝 a) ∧
      Homogeneous ρ p
        (fun n => physicalParentAt (ρ n) m flag (fun j => (Qp j).val)
          (time n) (normal n) (particle n) (V n) (A n))
        (fun n => physicalTupleAt (ρ n) m (fun j => (Qc j).val)
          (time n) (normal n) (particle n) (V n) (A n)) a := by
  let g := fun k n => surprise (ρ n) (p n)
    (physicalParentAt (ρ n) m flag (testPoint D (denseTupleApprox D hD Qp k))
      (time n) (normal n) (particle n) (V n) (A n))
    (physicalTupleAt (ρ n) m (testPoint D (denseTupleApprox D hD Qc k))
      (time n) (normal n) (particle n) (V n) (A n))
  have hL1 := dense_approximation_l1 D hD ρ hρ hρ1 p hp hp1 particle V A time normal profile H flag Qp Qc
  have hmean (k : ℕ) : Tendsto (fun n => ∑ ω, p n ω * g k n ω) atTop
      (𝓝 (realTestCenters D hD profile flag Qp Qc k)) :=
    (finite_mean_and_probability_of_l1 p (g k) hp hp1 (hL1 k)).1
  have hcost := physical_dense_l1_cost hm D hD ρ hρ hρ1 hρlim p hp hp1 particle V A time normal flag Qp Qc
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchy_profile_of_common_approximations p
      (fun n => surprise (ρ n) (p n)
        (physicalParentAt (ρ n) m flag (fun j => (Qp j).val) (time n) (normal n) (particle n) (V n) (A n))
        (physicalTupleAt (ρ n) m (fun j => (Qc j).val) (time n) (normal n) (particle n) (V n) (A n)))
      g hp (realTestCenters D hD profile flag Qp Qc) (denseTestError m kp kc)
      (denseTestError_tendsto m kp kc) hmean hcost)
  exact ⟨a, ha, physical_real_of_dense_centers hm D hD ρ hρ hρ1 hρlim
    p hp hp1 particle V A time normal profile H flag Qp Qc ha⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
