-- Adapted from the same LOT tree, o003 session x0032, commit 7e187fc2d60f.
-- Source: Submission/Obl/dsol_m_cw_comparison/AttachmentImages.lean.
import Submission.Obl.dsol_m_singular_cell_attachment_excision.AttachmentCover

noncomputable section

open Topology TopologicalSpace Set Metric CategoryTheory CategoryTheory.Limits
open Submission.Lib.CellAttachment

namespace Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry

variable (s : Square)

local instance : T2Space s.space := s.t2_space

def characteristicSubset (K : Set (Fin s.dim → ℝ))
    (hK : K ⊆ closedBall 0 1) : C(K, s.space) :=
  s.characteristic.hom.comp ⟨fun x => ⟨x.1, hK x.2⟩, continuous_subtype_val.subtype_mk _⟩

lemma characteristicSubset_closedEmbedding (K : Set (Fin s.dim → ℝ))
    (hK : K ⊆ closedBall 0 1) (hcompact : IsCompact K)
    (hsmall : ∀ x ∈ K, ‖x‖ < 1) : IsClosedEmbedding (characteristicSubset s K hK) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  apply (characteristicSubset s K hK).continuous.isClosedEmbedding
  intro x y hxy
  apply Subtype.ext
  have hne : x.1 ∉ sphere (0 : Fin s.dim → ℝ) 1 := by
    intro hx
    exact (hsmall x.1 x.2).ne (mem_sphere_zero_iff_norm.mp hx)
  have he := (characteristic_eq_iff_of_nonboundary s (d := ⟨x.1, hK x.2⟩)
    (e := ⟨y.1, hK y.2⟩) hne).mp hxy
  exact congrArg (fun d : disk s.dim => d.1) he

def innerDiskMap (R : ℝ) (hR : R ≤ 1) : C(closedBall (0 : Fin s.dim → ℝ) R, s.space) :=
  characteristicSubset s _ (closedBall_subset_closedBall hR)

lemma range_innerDiskMap (R : ℝ) (hR : R ≤ 1) :
    range (innerDiskMap s R hR) = attachmentInner s R := by
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨⟨d.1, closedBall_subset_closedBall hR d.2⟩,
      mem_closedBall_zero_iff.mp d.2, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨d.1, mem_closedBall_zero_iff.mpr hd⟩, rfl⟩

/-- The characteristic map identifies the inner disk with its image in the attachment. -/
def innerDiskHomeomorph (R : ℝ) (hR : R < 1) :
    closedBall (0 : Fin s.dim → ℝ) R ≃ₜ attachmentInner s R :=
  (characteristicSubset_closedEmbedding s _ (closedBall_subset_closedBall hR.le)
    (isCompact_closedBall _ _) (fun x hx => (mem_closedBall_zero_iff.mp hx).trans_lt hR)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_innerDiskMap s R hR.le))

lemma innerDiskHomeomorph_apply (R : ℝ) (hR : R < 1)
    (d : closedBall (0 : Fin s.dim → ℝ) R) :
    (innerDiskHomeomorph s R hR d).1 =
      s.characteristic ⟨d.1, closedBall_subset_closedBall hR.le d.2⟩ := rfl

lemma innerDiskHomeomorph_symm_characteristic (R : ℝ) (hR : R < 1)
    (x : attachmentInner s R) :
    s.characteristic ⟨((innerDiskHomeomorph s R hR).symm x).1,
      closedBall_subset_closedBall hR.le ((innerDiskHomeomorph s R hR).symm x).2⟩ = x.1 :=
  congrArg Subtype.val ((innerDiskHomeomorph s R hR).apply_symm_apply x)

def closedAnnulus (n : ℕ) (r R : ℝ) : Set (Fin n → ℝ) :=
  {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}

lemma closedAnnulus_compact (n : ℕ) (r R : ℝ) : IsCompact (closedAnnulus n r R) :=
  (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)

def annulusMap (r R : ℝ) (hR : R ≤ 1) : C(closedAnnulus s.dim r R, s.space) :=
  characteristicSubset s _ (fun _ hx => mem_closedBall_zero_iff.mpr (hx.2.trans hR))

lemma range_annulusMap (r R : ℝ) (hr : r ≤ 1) (hR : R < 1) :
    range (annulusMap s r R hR.le) = attachmentOuter s r ∩ attachmentInner s R := by
  rw [outer_inter_inner s hr hR]
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨⟨d.1, mem_closedBall_zero_iff.mpr (d.2.2.trans hR.le)⟩, d.2, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨d.1, hd⟩, rfl⟩

/-- The overlap of the collar and inner disk is exactly a standard closed annulus. -/
def annulusOverlapHomeomorph (r R : ℝ) (hr : r ≤ 1) (hR : R < 1) :
    closedAnnulus s.dim r R ≃ₜ (attachmentOuter s r ∩ attachmentInner s R : Set s.space) :=
  (characteristicSubset_closedEmbedding s (closedAnnulus s.dim r R)
    (fun _ hx => mem_closedBall_zero_iff.mpr (hx.2.trans hR.le))
    (closedAnnulus_compact s.dim r R) (fun _ hx => hx.2.trans_lt hR)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_annulusMap s r R hr hR))

lemma annulusOverlapHomeomorph_apply (r R : ℝ) (hr : r ≤ 1) (hR : R < 1)
    (d : closedAnnulus s.dim r R) :
    (annulusOverlapHomeomorph s r R hr hR d).1 =
      s.characteristic ⟨d.1, mem_closedBall_zero_iff.mpr (d.2.2.trans hR.le)⟩ := rfl

end Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry
