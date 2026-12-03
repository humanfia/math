-- Adapted from: here:o166
-- Source: session x0611, commit 026b779, Submission/Obl/hs304_concrete_character_measures/CollapseTopology.lean.
import Submission.Lib.HS304TestTopology.FiniteRegion
import Submission.Lib.HS304TestTopology.OpenRestriction
import Mathlib.Topology.Compactification.OnePoint.Basic

set_option autoImplicit false

namespace Submission.Lib.HS304OpenCoefficientTransport

open Set

variable {E S : Type} [TopologicalSpace E] [TopologicalSpace S]
  (e : OnePoint E ≃ₜ S) (W : Set E)

def chartInclusion : C(W, S) :=
  ⟨fun w => e (OnePoint.some w.val),
    e.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)⟩

theorem chartInclusion_isOpenEmbedding (hW : IsOpen W) :
    Topology.IsOpenEmbedding (chartInclusion e W) :=
  e.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp hW.isOpenEmbedding_subtypeVal)

variable (c : C(S, OnePoint W))
  (hinside : ∀ w : W, c (e (OnePoint.some w.val)) = OnePoint.some w)
  (houtside : ∀ x : E, x ∉ W → c (e (OnePoint.some x)) = OnePoint.infty)
  (hinfty : c (e OnePoint.infty) = OnePoint.infty)

include hinside houtside hinfty in
theorem collapse_fiber_some (s : S) (w : W) :
    c s = OnePoint.some w ↔ s = chartInclusion e W w := by
  constructor
  · intro hs
    obtain ⟨y, rfl⟩ := e.surjective s
    induction y using OnePoint.rec with
    | infty =>
      rw [hinfty] at hs
      exact (OnePoint.infty_ne_coe w hs).elim
    | coe x =>
      by_cases hx : x ∈ W
      · rw [hinside ⟨x, hx⟩] at hs
        have hw : (⟨x, hx⟩ : W) = w := OnePoint.coe_injective hs
        exact congrArg (fun z : W => e (OnePoint.some z.val)) hw
      · rw [houtside x hx] at hs
        exact (OnePoint.infty_ne_coe w hs).elim
  · intro hs
    rw [hs]
    exact hinside w

/-- On every region avoiding the collapsed point, the collapse is an
actual homeomorphism to its target region. No regularity of that region is needed. -/
noncomputable def collapsePreimageHomeomorph
    (V : Set (OnePoint W)) (hV : OnePoint.infty ∉ V) :
    {s : S | c s ∈ V} ≃ₜ V := by
  let ef := Submission.Lib.HS304TestTopology.finitePartRegionHomeomorph id V hV
  have hef (v : V) : OnePoint.some (ef.symm v).val = v.val :=
    congrArg Subtype.val (ef.apply_symm_apply v)
  have hinv (v : V) : c (chartInclusion e W (ef.symm v).val) ∈ V := by
    change c (e (OnePoint.some (ef.symm v).val.val)) ∈ V
    rw [hinside, hef]
    exact v.property
  refine
    { toFun := fun s => ⟨c s.val, s.property⟩
      invFun := fun v => ⟨chartInclusion e W (ef.symm v).val, hinv v⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (c.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ?_ }
  · intro s
    apply Subtype.ext
    apply ((collapse_fiber_some e W c hinside houtside hinfty s.val (ef.symm ⟨c s.val, s.property⟩).val).mp ?_).symm
    exact (hef ⟨c s.val, s.property⟩).symm
  · intro v
    apply Subtype.ext
    change c (e (OnePoint.some (ef.symm v).val.val)) = v.val
    rw [hinside, hef]
  · exact ((chartInclusion e W).continuous.comp
      (continuous_subtype_val.comp ef.symm.continuous)).subtype_mk _

theorem collapsePreimageHomeomorph_apply
    (V : Set (OnePoint W)) (hV : OnePoint.infty ∉ V)
    (s : {s : S | c s ∈ V}) :
    (collapsePreimageHomeomorph e W c hinside houtside hinfty V hV s).val = c s.val := rfl

include e hinside houtside hinfty in
/-- The standard open-restriction projection is the homeomorphism itself. -/
theorem collapse_restrictedProjection_isIso
    (V : TopologicalSpace.Opens (TopCat.of (OnePoint W)))
    (hV : OnePoint.infty ∉ V) :
    CategoryTheory.IsIso (Submission.Lib.HS304TestTopology.restrictedProjection
      (TopCat.ofHom c) V) := by
  let eh := collapsePreimageHomeomorph e W c hinside houtside hinfty (V : Set (OnePoint W)) hV
  let ei : TopCat.of (c ⁻¹' (V : Set (OnePoint W))) ≅ TopCat.of V := TopCat.isoOfHomeo eh
  change CategoryTheory.IsIso ei.hom
  infer_instance

end Submission.Lib.HS304OpenCoefficientTransport
