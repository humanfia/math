/-
Adapted from: here:o139
Variable candidate alphabets on one finite probability law.
Own proofs from session x0595, commit 1b059864, file
Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SigmaCandidates.lean.
The finite entropy identities import the accepted probability libraries.
-/

import Submission.Lib.BR3SigmaCandidates.Mixture
import Submission.Lib.BR3Homogenization.FiniteObservations

namespace Submission.Lib.BR3SigmaCandidates

open MeasureTheory
open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization

section Construction

variable {Ω J : Type*} [Fintype Ω] [Fintype J] {T : J → Type*}
  [∀ j, Fintype (T j)]
  (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
  (pc : ∀ j, Ω × T j → ℝ)
  (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
  (hrow : ∀ j ω, ∑ t, pc j (ω, t) = q j ω)

include hjoint hrow

omit [Fintype Ω] [Fintype J] in
/-- Each candidate extension has exactly the original joint `(Omega,J)`
row after mixing. The old sample can already carry arbitrary randomness. -/
theorem sigmaCandidate_row (ω : Ω) (j : J) :
    (∑ t, sigmaMixture π pc ⟨j, (ω, t)⟩) = if tag ω = j then p ω else 0 := by
  simpa only [sigmaMixture, ← Finset.mul_sum, hrow] using (hjoint ω j).symm

/-- Every old stochastic observable has exactly its original expectation
under the actual varying-alphabet candidate augmentation. -/
theorem sigmaCandidate_expectation_old (g : Ω → ℝ) :
    (∑ z : Σ j, Ω × T j, sigmaMixture π pc z * g z.2.1) = ∑ ω, p ω * g ω := by
  calc
    _ = ∑ j, ∑ ω, (∑ t, sigmaMixture π pc ⟨j, (ω, t)⟩) * g ω := by
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_mul]
    _ = ∑ ω, ∑ j, (if tag ω = j then p ω else 0) * g ω := by
      rw [Finset.sum_comm]
      simp_rw [sigmaCandidate_row p tag π q pc hjoint hrow]
    _ = ∑ ω, p ω * g ω := by
      apply Finset.sum_congr rfl
      intro ω _
      simp only [ite_mul, zero_mul]
      simp

/-- The original sample marginal is retained even if local candidate
alphabets have different cardinalities. -/
theorem sigmaCandidate_fiberMass_old {A : Type*} (a : Ω → A) (v : A) :
    fiberMass (sigmaMixture π pc) (fun z : Σ j, Ω × T j => a z.2.1) v =
      fiberMass p a v := by
  have hh := sigmaCandidate_expectation_old p tag π q pc hjoint hrow
    (fun ω => if a ω = v then (1 : ℝ) else 0)
  simpa only [mul_ite, mul_one, mul_zero, fiberMass] using hh

/-- All joint laws of old metadata survive, including incoming key/fine
labels and the original physical site/aperture marginal. -/
theorem sigmaCandidate_old_table {A B : Type*} [Fintype A] [Fintype B]
    (a : Ω → A) (b : Ω → B) :
    FiniteObservations.table (sigmaMixture π pc)
      (fun z : Σ j, Ω × T j => a z.2.1) (fun z => b z.2.1) =
        FiniteObservations.table p a b := by
  funext x y
  exact sigmaCandidate_fiberMass_old p tag π q pc hjoint hrow (fun ω => (a ω, b ω)) (x, y)

/-- The sigma candidate law is normalized directly from the preserved
old marginal. No lower bound on class probabilities is required. -/
theorem sigmaCandidate_total (hsum : ∑ ω, p ω = 1) :
    ∑ z : Σ j, Ω × T j, sigmaMixture π pc z = 1 := by
  have hh := sigmaCandidate_expectation_old p tag π q pc hjoint hrow (fun _ => 1)
  simpa only [mul_one, hsum] using hh

omit [Fintype Ω] [Fintype J] in
/-- Positive augmented samples keep the original current localizer and
old support, as well as their actual local candidate probability. -/
theorem sigmaCandidate_support (hπ : ∀ j, 0 ≤ π j) (hpc : ∀ j z, 0 ≤ pc j z)
    (z : Σ j, Ω × T j) (hz : 0 < sigmaMixture π pc z) :
    0 < p z.2.1 ∧ tag z.2.1 = z.1 ∧ 0 < pc z.1 z.2 := by
  have hπz : 0 < π z.1 := pos_of_mul_pos_left hz (hpc z.1 z.2)
  have hpcz : 0 < pc z.1 z.2 := pos_of_mul_pos_right hz (hπ z.1)
  have hqz : 0 < q z.1 z.2.1 := by
    rw [← hrow]
    exact hpcz.trans_le (Finset.single_le_sum (fun t _ => hpc z.1 (z.2.1, t))
      (Finset.mem_univ z.2.2))
  have hh := hjoint z.2.1 z.1
  by_cases ht : tag z.2.1 = z.1
  · rw [ite_eq_left ht] at hh
    exact ⟨hh ▸ mul_pos hπz hqz, ht, hpcz⟩
  · rw [ite_eq_right ht] at hh
    exact False.elim ((mul_pos hπz hqz).ne' hh.symm)

/-- The original incoming pointwise credit survives the augmentation
exactly, on the whole sigma law rather than separately within classes. -/
theorem sigmaCandidate_pointwise_credit {P W : Type*}
    (hπ : ∀ j, 0 ≤ π j) (hpc : ∀ j z, 0 ≤ pc j z)
    (coarse : Ω → P) (fine : Ω → W) (c : ℝ)
    (hcredit : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (fine v, coarse v)) (fine ω, coarse ω) ≤
        c * fiberMass p coarse (coarse ω)) :
    ∀ z : Σ j, Ω × T j, 0 < sigmaMixture π pc z →
      fiberMass (sigmaMixture π pc) (fun v : Σ j, Ω × T j => (fine v.2.1, coarse v.2.1))
          (fine z.2.1, coarse z.2.1) ≤
        c * fiberMass (sigmaMixture π pc) (fun v : Σ j, Ω × T j => coarse v.2.1) (coarse z.2.1) := by
  intro z hz
  rw [sigmaCandidate_fiberMass_old p tag π q pc hjoint hrow (fun ω => (fine ω, coarse ω)),
    sigmaCandidate_fiberMass_old p tag π q pc hjoint hrow coarse]
  exact hcredit z.2.1 (sigmaCandidate_support p tag π q pc hjoint hrow hπ hpc z hz).1

end Construction

section OldEntropy

variable {Ω J : Type*} [Fintype Ω] [Fintype J] {T : J → Type*}
  [∀ j, Fintype (T j)] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSingletonClass (T j)]
  (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
  (pc : ∀ j, Ω × T j → ℝ)
  (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
  (hπ : ∀ j, 0 ≤ π j) (hpc : ∀ j z, 0 ≤ pc j z)
  (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
  (hrow : ∀ j ω, ∑ t, pc j (ω, t) = q j ω)

include hp hsum hπ hpc hjoint hrow

/-- Every entropy of old metadata agrees with its original full law. -/
theorem entropy_sigmaCandidate_old {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (a : Ω → A) :
    entropy (tableMeasure (sigmaMixture π pc)) (fun z : Σ j, Ω × T j => a z.2.1) =
      entropy (tableMeasure p) a := by
  rw [Submission.Lib.BR3ApertureCoherence.entropy_table_eq_massEntropy
      _ (sigmaMixture_nonneg hπ hpc) (sigmaCandidate_total p tag π q pc hjoint hrow hsum),
    Submission.Lib.BR3ApertureCoherence.entropy_table_eq_massEntropy p hp hsum]
  congr 1
  funext v
  exact sigmaCandidate_fiberMass_old p tag π q pc hjoint hrow a v

/-- In particular, conditioning on old physical or stochastic labels is
unchanged by adjoining variable-alphabet candidates. -/
theorem conditional_sigmaCandidate_old {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] (a : Ω → A) (b : Ω → B) :
    conditional (tableMeasure (sigmaMixture π pc)) (fun z : Σ j, Ω × T j => a z.2.1)
      (fun z => b z.2.1) = conditional (tableMeasure p) a b := by
  unfold conditional
  dsimp only
  rw [entropy_sigmaCandidate_old p tag π q pc hp hsum hπ hpc hjoint hrow (fun ω => (a ω, b ω)),
    entropy_sigmaCandidate_old p tag π q pc hp hsum hπ hpc hjoint hrow b]

/-- The actual sigma component tag is the old current localizer on
positive support, so its entropy is exactly the old tag entropy. -/
theorem entropy_sigmaCandidate_tag [MeasurableSpace J] [MeasurableSingletonClass J] :
    entropy (tableMeasure (sigmaMixture π pc)) Sigma.fst = entropy (tableMeasure p) tag := by
  have ht : (Sigma.fst : (Σ j, Ω × T j) → J) =ᵐ[tableMeasure (sigmaMixture π pc)]
      (fun z => tag z.2.1) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive
      (sigmaMixture π pc) (sigmaMixture_nonneg hπ hpc)] with z hz
    exact (sigmaCandidate_support p tag π q pc hjoint hrow hπ hpc z hz).2.1.symm
  rw [entropy_congr_ae _ ht]
  exact entropy_sigmaCandidate_old p tag π q pc hp hsum hπ hpc hjoint hrow tag

end OldEntropy

end Submission.Lib.BR3SigmaCandidates
