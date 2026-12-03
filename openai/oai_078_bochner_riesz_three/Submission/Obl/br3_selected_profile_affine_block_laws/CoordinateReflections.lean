/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/CoordinateReflections.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CoordinateReflections.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/CoordinateReflections.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.NegatedGridRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {d : ℕ}

/-- Reflect any chosen coordinates, keeping the other coordinates and
an arbitrary common parent. Boundary atoms cost at most one integer
ambiguity per coordinate, including for the time-normal pair. -/
theorem selectivelyNegatedGrid_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (R : Ω → Fin d → ℝ) (mask : Finset (Fin d)) :
    let pos := finiteGridTag (fun ω j => (⌊R ω j⌋ : ℤ))
    let neg := finiteGridTag (fun ω j => (⌊if j ∈ mask then -R ω j else R ω j⌋ : ℤ))
    conditional μ (fun ω => (parent ω, neg ω)) (fun ω => (parent ω, pos ω)) ≤
        (d : ℝ) * Real.log 3 ∧
      conditional μ (fun ω => (parent ω, pos ω)) (fun ω => (parent ω, neg ω)) ≤
        (d : ℝ) * Real.log 3 := by
  intro pos neg
  haveI : Nonempty (P × (Finset.univ.image (fun ω j => (⌊R ω j⌋ : ℤ)))) :=
    ⟨(parent (Classical.choice inferInstance), pos (Classical.choice inferInstance))⟩
  haveI : Nonempty (P × (Finset.univ.image
      (fun ω j => (⌊if j ∈ mask then -R ω j else R ω j⌋ : ℤ)))) :=
    ⟨(parent (Classical.choice inferInstance), neg (Classical.choice inferInstance))⟩
  have hinj {F : Ω → Fin d → ℤ} :
      Function.Injective (fun q : P × (Finset.univ.image F) => (q.1, q.2.val)) := by
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  constructor
  · apply (Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label μ
      (fun ω => (parent ω, neg ω)) (fun ω => (parent ω, pos ω))
      (fun q => q.2.val) Prod.fst Prod.fst hinj (Filter.Eventually.of_forall (fun _ => rfl))
      (fun q j => if j ∈ mask then -q.2.val j else q.2.val j) 1 ?_).trans_eq
      (by norm_num only [Fintype.card_fin])
    apply Filter.Eventually.of_forall
    intro ω j
    change |⌊if j ∈ mask then -R ω j else R ω j⌋ -
      (if j ∈ mask then -⌊R ω j⌋ else ⌊R ω j⌋)| ≤ (1 : ℤ)
    by_cases hj : j ∈ mask
    · simpa only [ite_eq_left hj, sub_neg_eq_add] using floor_neg_add_floor_abs (R ω j)
    · simp only [ite_eq_right hj, sub_self, abs_zero, zero_le_one]
  · apply (Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label μ
      (fun ω => (parent ω, pos ω)) (fun ω => (parent ω, neg ω))
      (fun q => q.2.val) Prod.fst Prod.fst hinj (Filter.Eventually.of_forall (fun _ => rfl))
      (fun q j => if j ∈ mask then -q.2.val j else q.2.val j) 1 ?_).trans_eq
      (by norm_num only [Fintype.card_fin])
    apply Filter.Eventually.of_forall
    intro ω j
    change |⌊R ω j⌋ - (if j ∈ mask then
      -⌊if j ∈ mask then -R ω j else R ω j⌋ else
        ⌊if j ∈ mask then -R ω j else R ω j⌋)| ≤ (1 : ℤ)
    by_cases hj : j ∈ mask
    · simpa only [ite_eq_left hj, sub_neg_eq_add, add_comm] using floor_neg_add_floor_abs (R ω j)
    · simp only [ite_eq_right hj, sub_self, abs_zero, zero_le_one]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
