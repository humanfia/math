/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/PartialCoordinateGrid.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit c67ac4257b90ac17d75fb5199f29147169897530.
Source: Submission/Obl/br3_transport_of_cap_bounds/PartialCoordinateGrid.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CanonicalPrefixSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.RawObservationSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalEntropyIncrements

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

noncomputable def partialCoordinateGrid {Ω : Type*} (ρ : ℝ) (Q : Ω → Fin 4 → ℝ)
    (j : Fin 4) (ω : Ω) (k : Fin 4) : ℤ :=
  if k = j then ⌊Q ω k / ρ⌋ else ⌊Q ω k⌋

lemma floor_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : |⌊x⌋| ≤ (1 : ℤ) := by
  have hlo := Int.floor_mono (abs_le.mp hx).1
  have hhi := Int.floor_mono (abs_le.mp hx).2
  norm_num at hlo hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- The three unrefined bounded coordinates cost only a fixed logarithm
when passing from one scalar symbol to a four-coordinate mixed tuple.
Every common parent remains observed without an alphabet-size cost. -/
theorem partialCoordinateGrid_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) (j : Fin 4)
    (hQ : ∀ ω k, |Q ω k| ≤ 1) :
    let mixed := finiteGridTag (partialCoordinateGrid ρ Q j)
    let single := rawObservationCode (fun ω => (⌊Q ω j / ρ⌋ : ℤ))
    conditional μ (fun ω => (parent ω, mixed ω)) (fun ω => (parent ω, single ω)) ≤ 4 * Real.log 3 ∧
      conditional μ (fun ω => (parent ω, single ω)) (fun ω => (parent ω, mixed ω)) = 0 := by
  intro mixed single
  let F := partialCoordinateGrid ρ Q j
  let S := Finset.univ.image F
  let known := fun q : P × S => (q.1, q.2.val j)
  let index := fun q : P × S => fun k => if k = j then (0 : ℤ) else q.2.val k
  letI : Nonempty (P × S) :=
    ⟨(parent (Classical.choice inferInstance), mixed (Classical.choice inferInstance))⟩
  have hinj : Function.Injective (fun q : P × S => (known q, index q)) := by
    intro a b h
    have hp : a.1 = b.1 := congrArg (fun q => q.1.1) h
    have hj : a.2.val j = b.2.val j := congrArg (fun q => q.1.2) h
    have hm := congrArg Prod.snd h
    apply Prod.ext hp
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      exact hj
    · have h := congrFun hm k
      simpa only [index, if_neg hk] using h
  constructor
  · apply (Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label μ
      (fun ω => (parent ω, mixed ω)) (fun ω => (parent ω, single ω))
      index known (fun q => (q.1, q.2.val)) hinj ?_ (fun _ _ => 0) 1 ?_).trans_eq
      (by norm_num only [Fintype.card_fin, Nat.cast_ofNat])
    · apply Filter.Eventually.of_forall
      intro ω
      change (parent ω, partialCoordinateGrid ρ Q j ω j) = (parent ω, ⌊Q ω j / ρ⌋)
      simp only [partialCoordinateGrid, if_pos rfl, ite_true]
    · apply Filter.Eventually.of_forall
      intro ω k
      change |(if k = j then 0 else partialCoordinateGrid ρ Q j ω k) - 0| ≤ (1 : ℤ)
      by_cases hk : k = j
      · simp only [hk, ite_true, sub_self, abs_zero, zero_le_one]
      · simpa only [if_neg hk, partialCoordinateGrid, sub_zero] using floor_abs_le_one (hQ ω k)
  · letI : Nonempty (P × FiniteCoreCoordinateCode (fun _ : Fin 1 => fun ω => (⌊Q ω j / ρ⌋ : ℤ))) :=
      ⟨(parent (Classical.choice inferInstance), single (Classical.choice inferInstance))⟩
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨hp, hcode⟩ := Prod.mk.inj h
    apply Prod.ext hp
    apply Subtype.ext
    have hj := congrFun (congrArg Subtype.val hcode) j
    change (⌊Q ω j / ρ⌋ : ℤ) = ⌊Q ω' j / ρ⌋
    change partialCoordinateGrid ρ Q j ω j = partialCoordinateGrid ρ Q j ω' j at hj
    simpa only [partialCoordinateGrid, if_pos rfl, ite_true] using hj

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
