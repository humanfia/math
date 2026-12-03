/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AffineGridRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AffineGridRecovery.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, commit 37ddd2fec19599754657153d7dff734bcc25bd10.
Source: Submission/Obl/br3_transport_of_cap_bounds/AffineGridRecovery.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AffineGridGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationInformation
import Submission.Lib.BR3PacketCut.IntersectionEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {d : ℕ}

/-- Centered, rescaled grids recover one another while retaining an
arbitrary common parent. Its alphabet and entropy do not enter the cost. -/
theorem affineGrid_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (origin : P → Fin d → ℝ) (x y : Ω → Fin d → ℝ)
    (s t w : Fin d → ℝ) (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hw : ∀ j, 0 < w j) (E C : ℕ)
    (herror : ∀ ω j, |y ω j - (x ω j - origin (parent ω) j) / w j| ≤ (E : ℝ) * t j)
    (hlower : ∀ j, s j ≤ w j * t j) (hupper : ∀ j, w j * t j ≤ (C : ℝ) * s j) :
    let f := fun ω j => (⌊x ω j / s j⌋ : ℤ)
    let g := fun ω j => (⌊y ω j / t j⌋ : ℤ)
    conditional μ (fun ω => (parent ω, finiteGridTag g ω))
        (fun ω => (parent ω, finiteGridTag f ω)) ≤ (d : ℝ) * Real.log (2 * (E + 1) + 1 : ℕ) ∧
      conditional μ (fun ω => (parent ω, finiteGridTag f ω))
        (fun ω => (parent ω, finiteGridTag g ω)) ≤
        (d : ℝ) * Real.log (2 * ((E + 1) * C) + 1 : ℕ) := by
  intro f g
  letI : Nonempty (P × (Finset.univ.image f)) :=
    ⟨(parent (Classical.choice inferInstance), finiteGridTag f (Classical.choice inferInstance))⟩
  letI : Nonempty (P × (Finset.univ.image g)) :=
    ⟨(parent (Classical.choice inferInstance), finiteGridTag g (Classical.choice inferInstance))⟩
  have hinj {F : Ω → Fin d → ℤ} :
      Function.Injective (fun q : P × (Finset.univ.image F) => (q.1, q.2.val)) := by
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  constructor
  · apply (Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label
      μ (fun ω => (parent ω, finiteGridTag g ω)) (fun ω => (parent ω, finiteGridTag f ω))
      (fun q => q.2.val) Prod.fst Prod.fst hinj
      (Filter.Eventually.of_forall (fun _ => rfl))
      (fun q j => ⌊((s j * (q.2.val j : ℝ) - origin q.1 j) / w j) / t j⌋) (E + 1) ?_).trans_eq
      (by simp only [Fintype.card_fin])
    apply Filter.Eventually.of_forall
    intro ω j
    exact (affineGrid_floor_predictions (hs j) (ht j) (hw j) E C
      (herror ω j) (hlower j) (hupper j)).1
  · apply (Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label
      μ (fun ω => (parent ω, finiteGridTag f ω)) (fun ω => (parent ω, finiteGridTag g ω))
      (fun q => q.2.val) Prod.fst Prod.fst hinj
      (Filter.Eventually.of_forall (fun _ => rfl))
      (fun q j => ⌊(origin q.1 j + w j * t j * (q.2.val j : ℝ)) / s j⌋) ((E + 1) * C) ?_).trans_eq
      (by simp only [Fintype.card_fin])
    apply Filter.Eventually.of_forall
    intro ω j
    exact (affineGrid_floor_predictions (hs j) (ht j) (hw j) E C
      (herror ω j) (hlower j) (hupper j)).2

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
