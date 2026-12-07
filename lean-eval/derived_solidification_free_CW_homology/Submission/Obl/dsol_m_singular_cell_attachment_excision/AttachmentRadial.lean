-- Adapted from the same LOT tree, o003 session x0032, commit 02d593858f04.
-- Source: Submission/Obl/dsol_m_cw_comparison/AttachmentRadial.lean.
import Submission.Obl.dsol_m_singular_cell_attachment_excision.AttachmentTopology
import Submission.Obl.dsol_m_singular_cell_attachment_excision.Radial

noncomputable section

open Topology TopologicalSpace Set Metric CategoryTheory CategoryTheory.Limits
open scoped unitInterval
open Submission.Lib.CellAttachment

namespace Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry

variable (s : Square) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)

include hr₁ in
lemma attachmentClamp_comm : s.attaching ≫ s.inclusion =
    boundaryInclusion s.dim ≫ TopCat.ofHom
      (s.characteristic.hom.comp (radialDiskClamp s.dim r hr)) := by
  ext a
  change s.inclusion (s.attaching a) = s.characteristic
    (radialDiskClamp s.dim r hr (boundaryInclusion s.dim a))
  rw [radialDiskClamp_boundary s.dim r hr hr₁]
  exact ConcreteCategory.congr_hom s.isPushout.w a

/-- The radial clamp on the attached disk, extended by the identity on the base. -/
def attachmentClamp : C(s.space, s.space) :=
  (s.isPushout.desc s.inclusion
    (TopCat.ofHom (s.characteristic.hom.comp (radialDiskClamp s.dim r hr)))
    (attachmentClamp_comm s r hr hr₁)).hom

lemma attachmentClamp_left (b : s.base) :
    attachmentClamp s r hr hr₁ (s.inclusion b) = s.inclusion b :=
  ConcreteCategory.congr_hom (s.isPushout.inl_desc _ _ _) b

lemma attachmentClamp_right (d : disk s.dim) :
    attachmentClamp s r hr hr₁ (s.characteristic d) =
      s.characteristic (radialDiskClamp s.dim r hr d) :=
  ConcreteCategory.congr_hom (s.isPushout.inr_desc _ _ _) d

def radialFamilyLeft : C(I × s.base, s.space) :=
  ⟨fun p => s.inclusion p.2, s.inclusion.hom.continuous.comp continuous_snd⟩

def radialFamilyRight : C(I × disk s.dim, s.space) :=
  s.characteristic.hom.comp (radialDiskHomotopy s.dim r hr).toContinuousMap

include hr₁ in
lemma radialFamily_comm (t : I) (a : boundary s.dim) :
    radialFamilyLeft s (t, s.attaching a) =
      radialFamilyRight s r hr (t, boundaryInclusion s.dim a) := by
  change s.inclusion (s.attaching a) = s.characteristic
    (radialDiskHomotopy s.dim r hr (t, boundaryInclusion s.dim a))
  rw [radialDiskHomotopy_boundary s.dim r hr hr₁]
  exact ConcreteCategory.congr_hom s.isPushout.w a

/-- The radial disk deformation descends to a continuous homotopy on the glued space. -/
def attachmentClampHomotopy : ContinuousMap.Homotopy
    (ContinuousMap.id s.space) (attachmentClamp s r hr hr₁) where
  toFun := attachmentFamilyDesc s (radialFamilyLeft s) (radialFamilyRight s r hr)
    (radialFamily_comm s r hr hr₁)
  continuous_toFun := continuous_attachmentFamilyDesc s _ _ _
  map_zero_left x := by
    obtain ⟨b, rfl⟩ | ⟨d, rfl⟩ := attachment_jointly_surjective s x
    · exact attachmentFamilyDesc_left s _ _ _ 0 b
    · rw [attachmentFamilyDesc_right]
      change s.characteristic (radialDiskHomotopy s.dim r hr (0, d)) = s.characteristic d
      exact congrArg s.characteristic ((radialDiskHomotopy s.dim r hr).map_zero_left d)
  map_one_left x := by
    obtain ⟨b, rfl⟩ | ⟨d, rfl⟩ := attachment_jointly_surjective s x
    · rw [attachmentFamilyDesc_left, attachmentClamp_left]
      rfl
    · rw [attachmentFamilyDesc_right, attachmentClamp_right]
      change s.characteristic (radialDiskHomotopy s.dim r hr (1, d)) = _
      exact congrArg s.characteristic ((radialDiskHomotopy s.dim r hr).map_one_left d)

lemma attachmentClampHomotopy_left (t : I) (b : s.base) :
    attachmentClampHomotopy s r hr hr₁ (t, s.inclusion b) = s.inclusion b :=
  attachmentFamilyDesc_left s _ _ (radialFamily_comm s r hr hr₁) t b

lemma attachmentClampHomotopy_right (t : I) (d : disk s.dim) :
    attachmentClampHomotopy s r hr hr₁ (t, s.characteristic d) =
      s.characteristic (radialDiskHomotopy s.dim r hr (t, d)) :=
  attachmentFamilyDesc_right s _ _ (radialFamily_comm s r hr hr₁) t d

/-- The extended clamp is a homotopy equivalence, with the identity as inverse. -/
def attachmentClampHomotopyEquiv : ContinuousMap.HomotopyEquiv s.space s.space where
  toFun := attachmentClamp s r hr hr₁
  invFun := ContinuousMap.id _
  left_inv := ⟨(attachmentClampHomotopy s r hr hr₁).symm⟩
  right_inv := ⟨(attachmentClampHomotopy s r hr hr₁).symm⟩

end Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry
