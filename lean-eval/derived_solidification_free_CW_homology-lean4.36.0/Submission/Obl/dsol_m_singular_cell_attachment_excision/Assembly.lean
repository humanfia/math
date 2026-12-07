import Submission.Obl.dsol_m_singular_cell_attachment_excision.CollarComparison
import Submission.Obl.dsol_m_singular_cell_attachment_excision.RadialModels
import Submission.Obl.dsol_m_singular_cell_attachment_excision.AttachmentCollar

noncomputable section
namespace Submission.Obl.dsol_m_singular_cell_attachment_excision

open CategoryTheory CategoryTheory.Limits Submission.Lib.CellAttachment
open scoped ContinuousMap
open Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry

abbrev innerDisk (n : ℕ) := Metric.closedBall (0 : Fin n → ℝ) (3 / 4 : ℝ)

/-- The inner disk as a subdisk of the standard unit disk. -/
def innerToUnit (n : ℕ) : C(innerDisk n, disk n) where
  toFun x := ⟨x.val, mem_closedBall_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp x.property).trans (by norm_num))⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def annulusToUnit (n : ℕ) : C(closedAnnulus (Fin n → ℝ), disk n) where
  toFun x := ⟨x.val, mem_closedBall_zero_iff.mpr (x.property.2.trans (by norm_num))⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

local instance innerDisk_contractible (n : ℕ) : ContractibleSpace (innerDisk n) :=
  Metric.contractibleSpace_closedBall (by norm_num)

local instance disk_contractible (n : ℕ) : ContractibleSpace (disk n) :=
  Metric.contractibleSpace_closedBall (by norm_num)

/-- The particular clamping map of the inner disk is a homotopy equivalence. -/
def innerClampEquiv (n : ℕ) : innerDisk n ≃ₕ disk n :=
  homotopyEquivOfContractible
    ((radialDiskClamp n (1 / 2) (by norm_num)).comp (innerToUnit n))

lemma clamp_annulus (n : ℕ) (a : closedAnnulus (Fin n → ℝ)) :
    radialDiskClamp n (1 / 2) (by norm_num) (annulusToUnit n a) =
      boundaryInclusion n (annulusNormalize (Fin n → ℝ) a) := by
  apply Subtype.ext
  change (max (1 / 2 : ℝ) ‖a.val‖)⁻¹ • a.val = ‖a.val‖⁻¹ • a.val
  rw [max_eq_right a.property.1]

/-- The only chart information required by the collar comparison. -/
structure CollarCharts (s : Square) where
  inner : innerDisk s.dim ≃ₜ attachmentInner s (3 / 4)
  overlap : closedAnnulus (Fin s.dim → ℝ) ≃ₜ
    (attachmentOuter s (1 / 2) ∩ attachmentInner s (3 / 4) : Set s.space)
  inner_apply : ∀ d, (inner d).val = s.characteristic (innerToUnit s.dim d)
  overlap_apply : ∀ a, (overlap a).val = s.characteristic (annulusToUnit s.dim a)

lemma CollarCharts.inner_val {s : Square} (c : CollarCharts s)
    (v : attachmentInner s (3 / 4)) :
    v.val = s.characteristic (innerToUnit s.dim (c.inner.symm v)) := by
  rw [← c.inner_apply]
  exact (congrArg Subtype.val (c.inner.apply_symm_apply v)).symm

lemma CollarCharts.overlap_val {s : Square} (c : CollarCharts s)
    (v : (attachmentOuter s (1 / 2) ∩ attachmentInner s (3 / 4) : Set s.space)) :
    v.val = s.characteristic (annulusToUnit s.dim (c.overlap.symm v)) := by
  rw [← c.overlap_apply]
  exact (congrArg Subtype.val (c.overlap.apply_symm_apply v)).symm

lemma CollarCharts.coordinates {s : Square} (c : CollarCharts s)
    (v : (attachmentOuter s (1 / 2) ∩ attachmentInner s (3 / 4) : Set s.space)) :
    innerToUnit s.dim (c.inner.symm ⟨v.val, v.property.2⟩) =
      annulusToUnit s.dim (c.overlap.symm v) := by
  apply (characteristic_eq_iff_of_nonboundary s (d :=
    innerToUnit s.dim (c.inner.symm ⟨v.val, v.property.2⟩)) ?_).mp
  · exact (c.inner_val ⟨v.val, v.property.2⟩).symm.trans (c.overlap_val v)
  · intro h
    have hn := mem_sphere_zero_iff_norm.mp h
    have hle := mem_closedBall_zero_iff.mp
      (c.inner.symm ⟨v.val, v.property.2⟩).property
    change ‖(c.inner.symm ⟨v.val, v.property.2⟩).val‖ = 1 at hn
    linarith

/-- Assemble the chart maps and descended radial deformations into the strict
comparison required by singular attachment excision. -/
def CollarCharts.excisionData {s : Square} (c : CollarCharts s) : ExcisionData s where
  U := attachmentOuter s (1 / 2)
  V := attachmentInner s (3 / 4)
  cover := attachment_interiors_cover s (by norm_num) (by norm_num)
  boundaryEquiv := c.overlap.symm.toHomotopyEquiv.trans (annulusSphereEquiv (Fin s.dim → ℝ))
  baseEquiv := collarHomotopyEquiv s (1 / 2) (by norm_num) (by norm_num)
  diskEquiv := c.inner.symm.toHomotopyEquiv.trans (innerClampEquiv s.dim)
  spaceEquiv := attachmentClampHomotopyEquiv s (1 / 2) (by norm_num) (by norm_num)
  attaching_comm := by
    ext x
    change collarRetraction s (1 / 2) (by norm_num) (by norm_num) ⟨x.val, x.property.1⟩ =
      s.attaching (annulusNormalize (Fin s.dim → ℝ) (c.overlap.symm x))
    apply (attachment_base_closedEmbedding s).injective
    rw [inclusion_collarRetraction]
    change attachmentClamp s (1 / 2) (by norm_num) (by norm_num) x.val = _
    rw [c.overlap_val x, attachmentClamp_right, clamp_annulus]
    exact (ConcreteCategory.congr_hom s.isPushout.w _).symm
  boundary_comm := by
    apply ConcreteCategory.hom_ext
    intro x
    change radialDiskClamp s.dim (1 / 2) (by norm_num)
      (innerToUnit s.dim (c.inner.symm ⟨x.val, x.property.2⟩)) =
      boundaryInclusion s.dim (annulusNormalize (Fin s.dim → ℝ) (c.overlap.symm x))
    rw [c.coordinates x, clamp_annulus]
  inclusion_comm := by
    ext x
    exact (inclusion_collarRetraction s (1 / 2) (by norm_num) (by norm_num) x).symm
  characteristic_comm := by
    ext x
    change attachmentClamp s (1 / 2) (by norm_num) (by norm_num) x.val =
      s.characteristic (radialDiskClamp s.dim (1 / 2) (by norm_num)
        (innerToUnit s.dim (c.inner.symm x)))
    rw [c.inner_val x, attachmentClamp_right]

lemma excisive_of_collarCharts (h : ∀ s : Square, Nonempty (CollarCharts s)) :
    Excisive singularCochains :=
  excisive_of_excisionData (fun s => ⟨(h s).some.excisionData⟩)

end Submission.Obl.dsol_m_singular_cell_attachment_excision
