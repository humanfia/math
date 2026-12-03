/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DensePhysicalTests.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalPhysicalHomogeneity
import Mathlib.Topology.Separation.Basic

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open scoped Classical

/-- The closed physical depth domain has a dense sequence, including all
of its boundary faces by relative approximation. -/
theorem exists_dense_physical_depths (m : ℝ) :
    ∃ D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}, DenseRange D := by
  letI : Nonempty {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m} :=
    ⟨⟨0, zero_mem_matchedProfileDomain m⟩⟩
  exact TopologicalSpace.exists_dense_seq _

/-- A finite parent/child tuple test, optionally conditional on the exact
particle. Only the child observations require bounded alphabets. -/
abbrev DensePhysicalTest := Σ kp : ℕ, Σ kc : ℕ, (Fin kp → ℕ) × (Fin kc → ℕ) × Bool

namespace DensePhysicalTest

def parentSize (T : DensePhysicalTest) : ℕ := T.1
def childSize (T : DensePhysicalTest) : ℕ := T.2.1
def parent (T : DensePhysicalTest) : Fin T.parentSize → ℕ := T.2.2.1
def child (T : DensePhysicalTest) : Fin T.childSize → ℕ := T.2.2.2.1
def particle (T : DensePhysicalTest) : Bool := T.2.2.2.2

end DensePhysicalTest

noncomputable def densePhysicalTest (n : ℕ) : DensePhysicalTest :=
  (Encodable.decode (α := DensePhysicalTest) n).getD default

theorem densePhysicalTest_encode (T : DensePhysicalTest) :
    densePhysicalTest (Encodable.encode T) = T := by
  simp only [densePhysicalTest, Encodable.encodek, Option.getD_some]

variable {m : ℝ} (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})

/-- The real depth tuple associated with an index in a test list. -/
def testPoint {k : ℕ} (T : Fin k → ℕ) (j : Fin k) : Fin 5 → ℝ := (D (T j)).val

noncomputable def testCap {k : ℕ} (T : Fin k → ℕ) : ℝ :=
  1 + ∑ j : Fin k, (1 + m) * ‖testPoint D T j‖

theorem testCap_bounds (hm : 0 ≤ m) {k : ℕ} (T : Fin k → ℕ) :
    0 ≤ testCap D T ∧
      ∀ j : Fin k,
        (∀ k : Fin 4, testPoint D T j k.castSucc ≤ testCap D T) ∧
        testPoint D T j (Fin.last 4) ≤ testCap D T ∧
        m * testPoint D T j (Fin.last 4) ≤ testCap D T := by
  have hsum : 0 ≤ ∑ j : Fin k, (1 + m) * ‖testPoint D T j‖ :=
    sum_nonneg fun _ _ => mul_nonneg (by linarith only [hm]) (norm_nonneg _)
  refine ⟨by unfold testCap; linarith only [hsum], ?_⟩
  intro j
  have hsingle : (1 + m) * ‖testPoint D T j‖ ≤ testCap D T := by
    have hh := single_le_sum
      (s := univ) (f := fun j : Fin k => (1 + m) * ‖testPoint D T j‖)
      (fun _ _ => mul_nonneg (by linarith only [hm]) (norm_nonneg _)) (mem_univ j)
    unfold testCap
    linarith only [hh]
  have hnorm : ‖testPoint D T j‖ ≤ (1 + m) * ‖testPoint D T j‖ := by
    nlinarith only [mul_nonneg hm (norm_nonneg (testPoint D T j))]
  have hcoord (k : Fin 5) : testPoint D T j k ≤ ‖testPoint D T j‖ := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (testPoint D T j) k)
  refine ⟨fun k => (hcoord k.castSucc).trans (hnorm.trans hsingle),
    (hcoord (Fin.last 4)).trans (hnorm.trans hsingle), ?_⟩
  have hh := mul_le_mul_of_nonneg_left (hcoord (Fin.last 4)) hm
  have hmnorm : m * ‖testPoint D T j‖ ≤ (1 + m) * ‖testPoint D T j‖ := by
    nlinarith only [norm_nonneg (testPoint D T j)]
  exact hh.trans (hmnorm.trans hsingle)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
