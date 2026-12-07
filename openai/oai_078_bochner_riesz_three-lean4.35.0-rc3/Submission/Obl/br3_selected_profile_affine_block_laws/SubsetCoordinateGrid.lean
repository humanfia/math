/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SubsetCoordinateGrid.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Generalized from this LOT tree, obligation o040, branch x0145, commit
c67ac4257b90ac17d75fb5199f29147169897530,
Submission/Obl/br3_transport_of_cap_bounds/PartialCoordinateGrid.lean.
The original proof retains one coordinate. This version retains any
subset, including the JOINT middle pair in the tied-clock case.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PartialCoordinateGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

noncomputable def subsetMixedGrid {Ω : Type*} {d : ℕ} (ρ : ℝ)
    (Q : Ω → Fin d → ℝ) (J : Finset (Fin d)) (ω : Ω) (k : Fin d) : ℤ :=
  if k ∈ J then ⌊Q ω k / ρ⌋ else ⌊Q ω k⌋

noncomputable def subsetSelectedGrid {Ω : Type*} {d : ℕ} (ρ : ℝ)
    (Q : Ω → Fin d → ℝ) (J : Finset (Fin d)) (ω : Ω) (k : Fin d) : ℤ :=
  if k ∈ J then ⌊Q ω k / ρ⌋ else 0

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {d : ℕ}

/-- All omitted coordinates are bounded zero-depth symbols. Recovering
them has a fixed entropy cost under ANY common parent and current law;
the selected coordinates, including a middle pair, remain joint. -/
theorem subsetCoordinateGrid_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin d → ℝ) (J : Finset (Fin d))
    (hQ : ∀ ω k, |Q ω k| ≤ 1) :
    let mixed := finiteGridTag (subsetMixedGrid ρ Q J)
    let selected := finiteGridTag (subsetSelectedGrid ρ Q J)
    conditional μ (fun ω => (parent ω, mixed ω)) (fun ω => (parent ω, selected ω)) ≤
        (d : ℝ) * Real.log 3 ∧
      conditional μ (fun ω => (parent ω, selected ω)) (fun ω => (parent ω, mixed ω)) = 0 := by
  intro mixed selected
  let S := univ.image (subsetMixedGrid ρ Q J)
  let known := fun q : P × S => (q.1, fun k => if k ∈ J then q.2.val k else (0 : ℤ))
  let index := fun q : P × S => fun k => if k ∈ J then (0 : ℤ) else q.2.val k
  letI : Nonempty (P × S) :=
    ⟨(parent (Classical.choice inferInstance), mixed (Classical.choice inferInstance))⟩
  have hinj : Function.Injective (fun q : P × S => (known q, index q)) := by
    intro a b h
    have hp : a.1 = b.1 := congrArg (fun q => q.1.1) h
    have hknown := congrArg (fun q => q.1.2) h
    have hindex := congrArg Prod.snd h
    apply Prod.ext hp
    apply Subtype.ext
    funext k
    by_cases hk : k ∈ J
    · simpa only [known, hk, ite_true] using congrFun hknown k
    · simpa only [index, hk, ite_false] using congrFun hindex k
  constructor
  · apply (Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label μ
      (fun ω => (parent ω, mixed ω)) (fun ω => (parent ω, selected ω))
      index known (fun q => (q.1, q.2.val)) hinj ?_ (fun _ _ => 0) 1 ?_).trans_eq
      (by norm_num only [Fintype.card_fin, Nat.cast_ofNat])
    · apply Filter.Eventually.of_forall
      intro ω
      apply Prod.ext
      · rfl
      · funext k
        by_cases hk : k ∈ J <;> simp only [known, mixed, selected, finiteGridTag,
          subsetMixedGrid, subsetSelectedGrid, hk, ite_true, ite_false]
    · apply Filter.Eventually.of_forall
      intro ω k
      change |(if k ∈ J then 0 else subsetMixedGrid ρ Q J ω k) - 0| ≤ (1 : ℤ)
      by_cases hk : k ∈ J
      · simp only [hk, ite_true, sub_self, abs_zero, zero_le_one]
      · simpa only [hk, ite_false, subsetMixedGrid, sub_zero] using floor_abs_le_one (hQ ω k)
  · let T := univ.image (subsetSelectedGrid ρ Q J)
    letI : Nonempty (P × T) :=
      ⟨(parent (Classical.choice inferInstance), selected (Classical.choice inferInstance))⟩
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨hp, hcode⟩ := Prod.mk.inj h
    apply Prod.ext hp
    apply Subtype.ext
    funext k
    have hraw := congrFun (congrArg Subtype.val hcode) k
    by_cases hk : k ∈ J
    · simpa only [mixed, selected, finiteGridTag, subsetSelectedGrid, subsetMixedGrid, hk, ite_true] using hraw
    · simp only [selected, finiteGridTag, subsetSelectedGrid, hk, ite_false]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
