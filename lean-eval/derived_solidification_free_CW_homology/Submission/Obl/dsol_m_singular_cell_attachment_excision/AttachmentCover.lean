-- Adapted from the same LOT tree, o003 session x0032, commit 02d593858f04.
-- Source: Submission/Obl/dsol_m_cw_comparison/AttachmentCover.lean.
import Submission.Obl.dsol_m_singular_cell_attachment_excision.AttachmentTopology

noncomputable section

open Topology TopologicalSpace Set Metric CategoryTheory CategoryTheory.Limits
open Submission.Lib.CellAttachment

namespace Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry

variable (s : Square)

local instance : CompactSpace s.base := s.compact_base
local instance : T2Space s.space := s.t2_space

def attachmentInner (R : ℝ) : Set s.space :=
  s.characteristic '' {d : disk s.dim | ‖d.1‖ ≤ R}

def attachmentOuter (r : ℝ) : Set s.space :=
  range s.inclusion ∪ s.characteristic '' {d : disk s.dim | r ≤ ‖d.1‖}

lemma attachmentInner_closed (R : ℝ) : IsClosed (attachmentInner s R) :=
  s.characteristic.hom.continuous.isClosedMap _
    (isClosed_le continuous_subtype_val.norm continuous_const)

lemma attachmentOuter_closed (r : ℝ) : IsClosed (attachmentOuter s r) :=
  s.inclusion.hom.continuous.isClosedMap.isClosed_range.union
    (s.characteristic.hom.continuous.isClosedMap _
      (isClosed_le continuous_const continuous_subtype_val.norm))

lemma base_not_mem_inner {R : ℝ} (hR : R < 1) (b : s.base) :
    s.inclusion b ∉ attachmentInner s R := by
  rintro ⟨d, hd, hdb⟩
  have hds : d.1 ∈ sphere (0 : Fin s.dim → ℝ) 1 :=
    (characteristic_mem_base_range_iff s d).mp ⟨b, hdb.symm⟩
  have hn := mem_sphere_zero_iff_norm.mp hds
  exact (not_le_of_gt hR) (hn ▸ hd)

lemma characteristic_mem_inner_iff {R : ℝ} (hR : R < 1) (d : disk s.dim) :
    s.characteristic d ∈ attachmentInner s R ↔ ‖d.1‖ ≤ R := by
  constructor
  · rintro ⟨e, he, heq⟩
    have hes : e.1 ∉ sphere (0 : Fin s.dim → ℝ) 1 := by
      intro hes
      have hn := mem_sphere_zero_iff_norm.mp hes
      exact (not_le_of_gt hR) (hn ▸ he)
    obtain rfl := (characteristic_eq_iff_of_nonboundary s hes).mp heq
    exact he
  · intro hd
    exact ⟨d, hd, rfl⟩

lemma characteristic_mem_outer_iff {r : ℝ} (hr : r ≤ 1) (d : disk s.dim) :
    s.characteristic d ∈ attachmentOuter s r ↔ r ≤ ‖d.1‖ := by
  constructor
  · intro hd
    by_cases hds : d.1 ∈ sphere (0 : Fin s.dim → ℝ) 1
    · rwa [mem_sphere_zero_iff_norm.mp hds]
    rcases hd with hd | ⟨e, he, heq⟩
    · exact False.elim (hds ((characteristic_mem_base_range_iff s d).mp hd))
    · obtain rfl := (characteristic_eq_iff_of_nonboundary s hds).mp heq.symm
      exact he
  · intro hd
    exact Or.inr ⟨d, hd, rfl⟩

lemma inner_compl_subset_outer (r : ℝ) :
    (attachmentInner s r)ᶜ ⊆ attachmentOuter s r := by
  intro x hx
  obtain ⟨b, rfl⟩ | ⟨d, rfl⟩ := attachment_jointly_surjective s x
  · exact Or.inl ⟨b, rfl⟩
  · have hd : ¬ ‖d.1‖ ≤ r := fun hd => hx ⟨d, hd, rfl⟩
    exact Or.inr ⟨d, le_of_lt (lt_of_not_ge hd), rfl⟩

lemma outer_compl_subset_inner (R : ℝ) :
    (attachmentOuter s R)ᶜ ⊆ attachmentInner s R := by
  intro x hx
  obtain ⟨b, rfl⟩ | ⟨d, rfl⟩ := attachment_jointly_surjective s x
  · exact False.elim (hx (Or.inl ⟨b, rfl⟩))
  · have hd : ¬ R ≤ ‖d.1‖ := fun hd => hx (Or.inr ⟨d, hd, rfl⟩)
    exact ⟨d, le_of_lt (lt_of_not_ge hd), rfl⟩

/-- The standard closed collar and inner disk form an interior cover of an attachment. -/
lemma attachment_interiors_cover {r R : ℝ} (hrR : r < R) (hR : R < 1) :
    interior (attachmentOuter s r) ∪ interior (attachmentInner s R) = univ := by
  have h₁ : (attachmentInner s r)ᶜ ⊆ interior (attachmentOuter s r) :=
    (attachmentInner_closed s r).isOpen_compl.subset_interior_iff.mpr
      (inner_compl_subset_outer s r)
  have h₂ : (attachmentOuter s R)ᶜ ⊆ interior (attachmentInner s R) :=
    (attachmentOuter_closed s R).isOpen_compl.subset_interior_iff.mpr
      (outer_compl_subset_inner s R)
  apply eq_univ_of_forall
  intro x
  obtain ⟨b, rfl⟩ | ⟨d, rfl⟩ := attachment_jointly_surjective s x
  · exact Or.inl (h₁ (base_not_mem_inner s (hrR.trans hR) b))
  · by_cases hd : r < ‖d.1‖
    · exact Or.inl (h₁ (fun hi => (not_le_of_gt hd)
        ((characteristic_mem_inner_iff s (hrR.trans hR) d).mp hi)))
    · exact Or.inr (h₂ (fun ho => (not_le_of_gt
        ((le_of_not_gt hd).trans_lt hrR))
          ((characteristic_mem_outer_iff s hR.le d).mp ho)))

lemma outer_inter_inner {r R : ℝ} (hr : r ≤ 1) (hR : R < 1) :
    attachmentOuter s r ∩ attachmentInner s R =
      s.characteristic '' {d : disk s.dim | r ≤ ‖d.1‖ ∧ ‖d.1‖ ≤ R} := by
  ext x
  constructor
  · rintro ⟨hx, d, hd, rfl⟩
    exact ⟨d, ⟨(characteristic_mem_outer_iff s hr d).mp hx, hd⟩, rfl⟩
  · rintro ⟨d, ⟨hdr, hdR⟩, rfl⟩
    exact ⟨(characteristic_mem_outer_iff s hr d).mpr hdr, ⟨d, hdR, rfl⟩⟩

end Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry
