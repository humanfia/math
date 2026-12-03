/-
Adapted from: here:o023

Finite packet-score algebra and Hilbert/measure bounds, developed on branch x0075.
-/

import Mathlib
import LeanPool.LowWeightPauliDynamics.SchurCore

/-!
The finite Hilbert-space part of Lemma 9.2. The matrix Schur estimate is imported
from the pinned lean-pool module; the analytic packet Gram decay is a separate input.
-/

open scoped InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace Submission.Lib.BR3Packet

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The synthesis operator of a finite packet family. -/
noncomputable def packetSynthesis (g : I → H) : EuclideanSpace ℂ I →L[ℂ] H :=
  ∑ i, (EuclideanSpace.proj i).smulRight (g i)

theorem packetSynthesis_apply (g : I → H) (c : EuclideanSpace ℂ I) :
    packetSynthesis g c = ∑ i, c i • g i := by
  simp [packetSynthesis]

variable [CompleteSpace H]

/-- The adjoint synthesis operator records the analysis pairings. -/
theorem packetSynthesis_adjoint_apply (g : I → H) (f : H) (i : I) :
    (ContinuousLinearMap.adjoint (packetSynthesis g) f) i = inner ℂ (g i) f := by
  classical
  have hi := ContinuousLinearMap.adjoint_inner_right (packetSynthesis g)
    (EuclideanSpace.single i 1) f
  simpa [EuclideanSpace.inner_single_left, packetSynthesis_apply,
    PiLp.single_apply] using hi

/-- The composition of analysis and synthesis is the Gram matrix. -/
theorem packetSynthesis_adjoint_comp [DecidableEq I] (g : I → H) :
    (ContinuousLinearMap.adjoint (packetSynthesis g)).comp (packetSynthesis g) =
      Lean4LPD.clm (Matrix.gram ℂ g) := by
  classical
  ext c i
  rw [ContinuousLinearMap.comp_apply, packetSynthesis_adjoint_apply, packetSynthesis_apply]
  change inner ℂ (g i) (∑ j, c j • g j) = ∑ j, inner ℂ (g i) (g j) * c j
  simp [mul_comm]

/-- Gram row sums bound the square of the synthesis operator norm. -/
theorem packetSynthesis_norm_sq_le (g : I → H) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, ‖inner ℂ (g i) (g j)‖ ≤ C) :
    ‖packetSynthesis g‖ ^ 2 ≤ C := by
  classical
  have hcol (j : I) : ∑ i, ‖inner ℂ (g i) (g j)‖ ≤ C := by
    simpa only [norm_inner_symm] using hrow j
  have h := Lean4LPD.l2_opNorm_le_of_row_col_bound (Matrix.gram ℂ g) hC hrow hcol
  rw [Matrix.l2_opNorm_def] at h
  change ‖Lean4LPD.clm (Matrix.gram ℂ g)‖ ≤ C at h
  rw [← packetSynthesis_adjoint_comp, ContinuousLinearMap.norm_adjoint_comp_self] at h
  simpa only [pow_two] using h

/-- Synthesis Bessel bound from the packet Gram row-sum estimate. -/
theorem packet_synthesis_bessel (g : I → H) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, ‖inner ℂ (g i) (g j)‖ ≤ C) (c : EuclideanSpace ℂ I) :
    ‖∑ i, c i • g i‖ ^ 2 ≤ C * ∑ i, ‖c i‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg (packetSynthesis g c))
    ((packetSynthesis g).le_opNorm c) 2
  rw [mul_pow] at h1
  have h2 := mul_le_mul_of_nonneg_right (packetSynthesis_norm_sq_le g hC hrow)
    (sq_nonneg ‖c‖)
  rw [EuclideanSpace.norm_sq_eq] at h1 h2
  simpa only [packetSynthesis_apply] using h1.trans h2

/-- Analysis Bessel bound from the same Gram estimate. -/
theorem packet_analysis_bessel (g : I → H) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, ‖inner ℂ (g i) (g j)‖ ≤ C) (f : H) :
    (∑ i, ‖inner ℂ (g i) f‖ ^ 2) ≤ C * ‖f‖ ^ 2 := by
  have h1 := pow_le_pow_left₀
    (norm_nonneg (ContinuousLinearMap.adjoint (packetSynthesis g) f))
    ((ContinuousLinearMap.adjoint (packetSynthesis g)).le_opNorm f) 2
  rw [mul_pow, LinearIsometryEquiv.norm_map] at h1
  have h2 := mul_le_mul_of_nonneg_right (packetSynthesis_norm_sq_le g hC hrow)
    (sq_nonneg ‖f‖)
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa only [packetSynthesis_adjoint_apply] using h1.trans h2

/-- Finite sums commute with the supremum of a jointly directed family. -/
private theorem finite_sum_iSup_of_directed {J K : Type*} (s : Finset J)
    (a : K → J → ℝ≥0∞)
    (hdir : ∀ u v, ∃ w, ∀ j, a u j ≤ a w j ∧ a v j ≤ a w j) :
    (∑ j ∈ s, ⨆ u, a u j) = ⨆ u, ∑ j ∈ s, a u j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    rw [ih]
    apply ENNReal.iSup_add_iSup
    intro u v
    obtain ⟨w, hw⟩ := hdir u v
    exact ⟨w, add_le_add (hw j).1 (Finset.sum_le_sum fun k _ => (hw k).2)⟩

/-- The supremum masses in canonical analysis can be selected independently at
each site, because the same Gram bound holds simultaneously for every selection. -/
theorem packet_supremum_analysis_bessel
    (Choice : I → Type*) [∀ i, Nonempty (Choice i)] (g : ∀ i, Choice i → H)
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ choice : ∀ i, Choice i, ∀ i,
      (∑ j, ‖inner ℂ (g i (choice i)) (g j (choice j))‖) ≤ C) (f : H) :
    (∑ i, ⨆ c : Choice i, ENNReal.ofReal (‖inner ℂ (g i c) f‖ ^ 2)) ≤
      ENNReal.ofReal (C * ‖f‖ ^ 2) := by
  classical
  let value : (∀ i, Choice i) → I → ℝ≥0∞ := fun choice i =>
    ENNReal.ofReal (‖inner ℂ (g i (choice i)) f‖ ^ 2)
  have hsup (i : I) : (⨆ c : Choice i, ENNReal.ofReal (‖inner ℂ (g i c) f‖ ^ 2)) =
      ⨆ choice : ∀ i, Choice i, value choice i := by
    apply le_antisymm
    · apply iSup_le
      intro c
      apply le_iSup_of_le (Function.update (fun j => Classical.arbitrary (Choice j)) i c)
      simp [value]
    · apply iSup_le
      intro choice
      exact le_iSup (fun c => ENNReal.ofReal (‖inner ℂ (g i c) f‖ ^ 2)) (choice i)
  simp_rw [hsup]
  have hdir : ∀ u v, ∃ w, ∀ i, value u i ≤ value w i ∧ value v i ≤ value w i := by
    intro u v
    refine ⟨fun i => if value u i ≤ value v i then v i else u i, ?_⟩
    intro i
    by_cases hi : value u i ≤ value v i
    · simp only [value, ite_eq_left hi]
      exact ⟨hi, le_rfl⟩
    · simp only [value, ite_eq_right hi]
      exact ⟨le_rfl, le_of_not_ge hi⟩
  rw [finite_sum_iSup_of_directed Finset.univ value hdir]
  apply iSup_le
  intro choice
  change (∑ i, ENNReal.ofReal (‖inner ℂ (g i (choice i)) f‖ ^ 2)) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (packet_analysis_bessel
    (fun i => g i (choice i)) hC (hrow choice) f)

end Submission.Lib.BR3Packet
