/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/NegatedGridRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1f58462985d4b9d2b58c676ecedd552b60e057fd.
Source: Submission/Obl/br3_transport_of_cap_bounds/NegatedGridRecovery.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AffineGridRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

lemma floor_neg_add_floor_abs (x : ℝ) : |⌊-x⌋ + ⌊x⌋| ≤ (1 : ℤ) := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  have hnlo := Int.floor_le (-x)
  have hnhi := Int.lt_floor_add_one (-x)
  have hupper : (⌊-x⌋ + ⌊x⌋ : ℤ) ≤ 0 := by
    exact_mod_cast (show (⌊-x⌋ : ℝ) + (⌊x⌋ : ℝ) ≤ 0 by linarith only [hlo, hnlo])
  have hlower : (-2 : ℤ) < ⌊-x⌋ + ⌊x⌋ := by
    exact_mod_cast (show (-2 : ℝ) < (⌊-x⌋ : ℝ) + (⌊x⌋ : ℝ) by linarith only [hhi, hnhi])
  rw [abs_le]
  constructor <;> omega

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {d : ℕ}

/-- Reversing the signs of real grid coordinates costs a constant
conditional ambiguity, including all boundary samples and any common
parent. This permits the normal parameter's required minus sign. -/
theorem negatedGrid_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (R : Ω → Fin d → ℝ) :
    let pos := finiteGridTag (fun ω j => (⌊R ω j⌋ : ℤ))
    let neg := finiteGridTag (fun ω j => (⌊-R ω j⌋ : ℤ))
    conditional μ (fun ω => (parent ω, neg ω)) (fun ω => (parent ω, pos ω)) ≤ (d : ℝ) * Real.log 3 ∧
      conditional μ (fun ω => (parent ω, pos ω)) (fun ω => (parent ω, neg ω)) ≤ (d : ℝ) * Real.log 3 := by
  intro pos neg
  letI : Nonempty (P × (Finset.univ.image (fun ω j => (⌊R ω j⌋ : ℤ)))) :=
    ⟨(parent (Classical.choice inferInstance), pos (Classical.choice inferInstance))⟩
  letI : Nonempty (P × (Finset.univ.image (fun ω j => (⌊-R ω j⌋ : ℤ)))) :=
    ⟨(parent (Classical.choice inferInstance), neg (Classical.choice inferInstance))⟩
  have hinj {F : Ω → Fin d → ℤ} :
      Function.Injective (fun q : P × (Finset.univ.image F) => (q.1, q.2.val)) := by
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  constructor
  · apply (Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label μ
      (fun ω => (parent ω, neg ω)) (fun ω => (parent ω, pos ω))
      (fun q => q.2.val) Prod.fst Prod.fst hinj (Filter.Eventually.of_forall (fun _ => rfl))
      (fun q j => -q.2.val j) 1 ?_).trans_eq (by norm_num only [Fintype.card_fin])
    apply Filter.Eventually.of_forall
    intro ω j
    change |⌊-R ω j⌋ - -⌊R ω j⌋| ≤ (1 : ℤ)
    simpa only [sub_neg_eq_add] using floor_neg_add_floor_abs (R ω j)
  · apply (Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label μ
      (fun ω => (parent ω, pos ω)) (fun ω => (parent ω, neg ω))
      (fun q => q.2.val) Prod.fst Prod.fst hinj (Filter.Eventually.of_forall (fun _ => rfl))
      (fun q j => -q.2.val j) 1 ?_).trans_eq (by norm_num only [Fintype.card_fin])
    apply Filter.Eventually.of_forall
    intro ω j
    change |⌊R ω j⌋ - -⌊-R ω j⌋| ≤ (1 : ℤ)
    simpa only [sub_neg_eq_add, add_comm] using floor_neg_add_floor_abs (R ω j)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
