-- Adapted from the same LOT tree, o003 session x0032, commit 02d593858f04.
-- Source: Submission/Obl/dsol_m_cw_comparison/AttachmentCollar.lean.
import Submission.Obl.dsol_m_singular_cell_attachment_excision.AttachmentCover
import Submission.Obl.dsol_m_singular_cell_attachment_excision.AttachmentRadial

noncomputable section

open Topology TopologicalSpace Set Metric CategoryTheory CategoryTheory.Limits
open scoped unitInterval
open Submission.Lib.CellAttachment

namespace Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry

variable (s : Square) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)

lemma attachmentClamp_mem_base_of_outer {x : s.space} (hx : x ∈ attachmentOuter s r) :
    attachmentClamp s r hr hr₁ x ∈ range s.inclusion := by
  rcases hx with ⟨b, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [attachmentClamp_left]
    exact ⟨b, rfl⟩
  · rw [attachmentClamp_right]
    exact (characteristic_mem_base_range_iff s _).mpr (radialDiskClamp_mem_sphere s.dim r hr d hd)

lemma attachmentClampHomotopy_preserves_outer (t : I) {x : s.space}
    (hx : x ∈ attachmentOuter s r) :
    attachmentClampHomotopy s r hr hr₁ (t, x) ∈ attachmentOuter s r := by
  rcases hx with ⟨b, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [attachmentClampHomotopy_left]
    exact Or.inl ⟨b, rfl⟩
  · rw [attachmentClampHomotopy_right]
    exact Or.inr ⟨radialDiskHomotopy s.dim r hr (t, d),
      hd.trans (radialDiskHomotopy_norm_le s.dim r hr hr₁ t d), rfl⟩

/-- The radial retraction from the closed collar onto the base. -/
def collarRetraction : C(attachmentOuter s r, s.base) where
  toFun x := (attachment_base_closedEmbedding s).isEmbedding.toHomeomorph.symm
    ⟨attachmentClamp s r hr hr₁ x.1, attachmentClamp_mem_base_of_outer s r hr hr₁ x.2⟩
  continuous_toFun := (attachment_base_closedEmbedding s).isEmbedding.toHomeomorph.symm.continuous.comp
    (((attachmentClamp s r hr hr₁).continuous.comp continuous_subtype_val).subtype_mk _)

def collarBaseInclusion : C(s.base, attachmentOuter s r) where
  toFun b := ⟨s.inclusion b, Or.inl ⟨b, rfl⟩⟩
  continuous_toFun := s.inclusion.hom.continuous.subtype_mk _

lemma inclusion_collarRetraction (x : attachmentOuter s r) :
    s.inclusion (collarRetraction s r hr hr₁ x) = attachmentClamp s r hr hr₁ x.1 := by
  exact congrArg Subtype.val ((attachment_base_closedEmbedding s).isEmbedding.toHomeomorph.apply_symm_apply
    ⟨attachmentClamp s r hr hr₁ x.1, attachmentClamp_mem_base_of_outer s r hr hr₁ x.2⟩)

lemma collarRetraction_base (b : s.base) :
    collarRetraction s r hr hr₁ (collarBaseInclusion s r b) = b := by
  apply (attachment_base_closedEmbedding s).injective
  rw [inclusion_collarRetraction]
  exact attachmentClamp_left s r hr hr₁ b

/-- The radial homotopy restricts to the collar and fixes its base. -/
def collarDeformation : ContinuousMap.Homotopy
    (ContinuousMap.id (attachmentOuter s r))
    ((collarBaseInclusion s r).comp (collarRetraction s r hr hr₁)) where
  toFun p := ⟨attachmentClampHomotopy s r hr hr₁ (p.1, p.2.1),
    attachmentClampHomotopy_preserves_outer s r hr hr₁ p.1 p.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (attachmentClampHomotopy s r hr hr₁).continuous_toFun.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left x := by
    apply Subtype.ext
    exact (attachmentClampHomotopy s r hr hr₁).apply_zero x.1
  map_one_left x := by
    apply Subtype.ext
    exact ((attachmentClampHomotopy s r hr hr₁).apply_one x.1).trans
      (inclusion_collarRetraction s r hr hr₁ x).symm

def collarHomotopyEquiv : ContinuousMap.HomotopyEquiv (attachmentOuter s r) s.base where
  toFun := collarRetraction s r hr hr₁
  invFun := collarBaseInclusion s r
  left_inv := ⟨(collarDeformation s r hr hr₁).symm⟩
  right_inv := by
    have he : (collarRetraction s r hr hr₁).comp (collarBaseInclusion s r) =
        ContinuousMap.id s.base := by
      ext b
      exact collarRetraction_base s r hr hr₁ b
    rw [he]

end Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry
