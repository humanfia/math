import Mathlib
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.CollaredShellHomotopicEndsPi1Bijective.Pullback

noncomputable section

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_double_cover_sections_iff_mod_two_homology_zero
open Set Function Topology
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_collared_shell_homotopic_ends_pi1_bijective
namespace DoubleCoverPullback
variable {X Y Z I : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace I]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverPullback.trivialization, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverPullback.lean:18-63, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverPullback.lean.
--   where it stands there: section | namespace Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero | open Set Function Topology | open Submission.Obl.hs_collared_shell_homotopic_ends_pi1_bijective | namespace DoubleCoverPullback | variable {X Y Z I : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace I]
/-- Pull back an evenly covered neighborhood without choosing any sheets. -/
def trivialization (f : C(X, Y)) (p : C(Z, Y)) (U : Set Y)
    (H : p ⁻¹' U ≃ₜ U × I) (hH : ∀ z, (H z).1.val = p z) :
    ((pullbackFst f p) ⁻¹' (f ⁻¹' U)) ≃ₜ (f ⁻¹' U) × I := by
  let zOf (a : (pullbackFst f p) ⁻¹' (f ⁻¹' U)) : p ⁻¹' U :=
    ⟨a.val.val.2, by
      change p a.val.val.2 ∈ U
      rw [← a.val.property]
      exact a.property⟩
  have hzOf : Continuous zOf :=
    ((continuous_subtype_val.comp continuous_subtype_val).snd).subtype_mk _
  refine
    { toFun := fun a => (⟨a.val.val.1, a.property⟩, (H (zOf a)).2)
      invFun := fun v =>
        ⟨⟨(v.1.val, (H.symm (⟨f v.1, v.1.property⟩, v.2)).val), ?_⟩, v.1.property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · simpa only [Homeomorph.apply_symm_apply] using
      hH (H.symm (⟨f v.1, v.1.property⟩, v.2))
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    have he : (⟨f a.val.val.1, a.property⟩, (H (zOf a)).2) = H (zOf a) := by
      apply Prod.ext
      · apply Subtype.ext
        exact a.val.property.trans (hH (zOf a)).symm
      · rfl
    change (H.symm (⟨f a.val.val.1, a.property⟩, (H (zOf a)).2)).val = a.val.val.2
    rw [he, H.symm_apply_apply]
  · intro v
    apply Prod.ext
    · rfl
    · change (H (H.symm (⟨f v.1, v.1.property⟩, v.2))).2 = v.2
      rw [H.apply_symm_apply]
  · exact (((continuous_subtype_val.comp continuous_subtype_val).fst).subtype_mk _).prodMk
      (H.continuous.comp hzOf).snd
  · have hz : Continuous (fun v : (f ⁻¹' U) × I =>
        (H.symm (⟨f v.1, v.1.property⟩, v.2)).val) :=
      continuous_subtype_val.comp (H.symm.continuous.comp
        (((f.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
          continuous_snd))
    exact (((continuous_subtype_val.comp continuous_fst).prodMk hz).subtype_mk _).subtype_mk _

end DoubleCoverPullback
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_double_cover_sections_iff_mod_two_homology_zero
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_double_cover_sections_iff_mod_two_homology_zero
open Set Function Topology
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_collared_shell_homotopic_ends_pi1_bijective
namespace DoubleCoverPullback
variable {X Y Z I : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace I]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverPullback.isCoveringMap, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverPullback.lean:65-73, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverPullback.lean.
--   where it stands there: section | namespace Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero | open Set Function Topology | open Submission.Obl.hs_collared_shell_homotopic_ends_pi1_bijective | namespace DoubleCoverPullback | variable {X Y Z I : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace I]
/-- Covering maps remain covering maps after pullback along a continuous map. -/
theorem isCoveringMap (f : C(X, Y)) (p : C(Z, Y)) (hp : IsCoveringMap p) :
    IsCoveringMap (pullbackFst f p) := by
  intro x
  obtain ⟨hdisc, U, hx, hU, hpU, H, hH⟩ := hp (f x)
  exact (show IsEvenlyCovered (pullbackFst f p) x (p ⁻¹' {f x}) from
    ⟨hdisc, f ⁻¹' U, hx, hU.preimage f.continuous,
      (hU.preimage f.continuous).preimage (pullbackFst f p).continuous,
      trivialization f p U H hH, fun _ => rfl⟩).to_isEvenlyCovered_preimage

end DoubleCoverPullback
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_double_cover_sections_iff_mod_two_homology_zero
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_double_cover_sections_iff_mod_two_homology_zero
open Set Function Topology
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_collared_shell_homotopic_ends_pi1_bijective
namespace DoubleCoverPullback
variable {X Y Z I : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace I]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverPullback.fiberEquiv, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverPullback.lean:75-87, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverPullback.lean.
--   where it stands there: section | namespace Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero | open Set Function Topology | open Submission.Obl.hs_collared_shell_homotopic_ends_pi1_bijective | namespace DoubleCoverPullback | variable {X Y Z I : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace I]
/-- Pullback preserves the cardinality of the fiber. -/
def fiberEquiv (f : C(X, Y)) (p : C(Z, Y)) (x : X) :
    ((pullbackFst f p) ⁻¹' {x}) ≃ (p ⁻¹' {f x}) where
  toFun a := ⟨a.val.val.2, by
    change p a.val.val.2 = f x
    rw [← a.val.property]
    exact congrArg f a.property⟩
  invFun z := ⟨⟨(x, z.val), z.property.symm⟩, rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext a.property.symm rfl
  right_inv _ := rfl

end DoubleCoverPullback
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_double_cover_sections_iff_mod_two_homology_zero
end

end
