-- Adapted from the same LOT tree, o003 session x0032, commit 02d593858f04.
-- Source: Submission/Obl/dsol_m_cw_comparison/AttachmentTopology.lean.
import Mathlib
import Submission.Lib.CellAttachment

noncomputable section

open Topology TopologicalSpace Set Metric CategoryTheory CategoryTheory.Limits
open Submission.Lib.CellAttachment

namespace Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry

variable (s : Square)

local instance : CompactSpace s.base := s.compact_base
local instance : T2Space s.space := s.t2_space

lemma boundaryInclusion_injective (n : ℕ) : Function.Injective (boundaryInclusion n) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : disk n => z.1) h)

/-- The base of a standard disk attachment embeds as a closed subset. -/
lemma attachment_base_closedEmbedding : IsClosedEmbedding s.inclusion := by
  apply s.inclusion.hom.continuous.isClosedEmbedding
  exact Types.pushoutCocone_inr_injective_of_isColimit
    ((s.isPushout.map (forget TopCat)).flip.isColimit)
    (boundaryInclusion_injective s.dim)

lemma attachment_jointly_surjective (x : s.space) :
    (∃ b, s.inclusion b = x) ∨ ∃ d, s.characteristic d = x :=
  Types.eq_or_eq_of_isPushout (s.isPushout.map (forget TopCat)) x

lemma attachment_cross_iff (b : s.base) (d : disk s.dim) :
    s.inclusion b = s.characteristic d ↔
      ∃ a : boundary s.dim, s.attaching a = b ∧ boundaryInclusion s.dim a = d := by
  have h := Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    ((s.isPushout.map (forget TopCat)).flip.isColimit)
    (boundaryInclusion_injective s.dim) d b
  constructor
  · intro he
    obtain ⟨a, ha, hb⟩ := h.mp he.symm
    exact ⟨a, hb, ha⟩
  · rintro ⟨a, hb, ha⟩
    exact (h.mpr ⟨a, ha, hb⟩).symm

/-- Points on the characteristic disk map to the base exactly at its boundary. -/
lemma characteristic_mem_base_range_iff (d : disk s.dim) :
    s.characteristic d ∈ range s.inclusion ↔ (d.1 : Fin s.dim → ℝ) ∈ sphere 0 1 := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, _, ha⟩ := (attachment_cross_iff s b d).mp hb
    exact congrArg Subtype.val ha ▸ a.2
  · intro hd
    refine ⟨s.attaching ⟨d.1, hd⟩, ?_⟩
    exact ConcreteCategory.congr_hom s.isPushout.w ⟨d.1, hd⟩

/-- The characteristic map makes no identifications away from the attaching boundary. -/
lemma characteristic_injective_off_boundary :
    Set.InjOn s.characteristic {d : disk s.dim | d.1 ∉ sphere (0 : Fin s.dim → ℝ) 1} := by
  classical
  let l : (s.base : Type) ⟶ Option (disk s.dim) := ↾fun _ => none
  let r : (disk s.dim : Type) ⟶ Option (disk s.dim) :=
    ↾fun d => if d.1 ∈ sphere (0 : Fin s.dim → ℝ) 1 then none else some d
  have hw : (forget TopCat).map s.attaching ≫ l =
      (forget TopCat).map (boundaryInclusion s.dim) ≫ r := by
    apply ConcreteCategory.hom_ext
    intro a
    change none = if (a.1 : Fin s.dim → ℝ) ∈ sphere 0 1 then none else _
    rw [if_pos a.2]
  let k := (s.isPushout.map (forget TopCat)).desc l r hw
  have hk (d : disk s.dim) (hd : d.1 ∉ sphere (0 : Fin s.dim → ℝ) 1) :
      k (s.characteristic d) = some d := by
    have he := ConcreteCategory.congr_hom
      ((s.isPushout.map (forget TopCat)).inr_desc l r hw) d
    exact he.trans (if_neg hd)
  intro x hx y hy hxy
  apply Option.some.inj
  exact (hk x hx).symm.trans ((congrArg (fun z : s.space => k z) hxy).trans (hk y hy))

lemma characteristic_eq_iff_of_nonboundary {d e : disk s.dim}
    (hd : d.1 ∉ sphere (0 : Fin s.dim → ℝ) 1) :
    s.characteristic d = s.characteristic e ↔ d = e := by
  constructor
  · intro h
    have he : e.1 ∉ sphere (0 : Fin s.dim → ℝ) 1 := by
      intro he
      have hey := (characteristic_mem_base_range_iff s e).mpr he
      rw [← h] at hey
      exact hd ((characteristic_mem_base_range_iff s d).mp hey)
    exact characteristic_injective_off_boundary s hd he h
  · rintro rfl
    rfl

def squarePresentation : C(s.base ⊕ disk s.dim, s.space) where
  toFun := Sum.elim s.inclusion s.characteristic
  continuous_toFun := s.inclusion.hom.continuous.sumElim s.characteristic.hom.continuous

lemma squarePresentation_surjective : Function.Surjective (squarePresentation s) := by
  intro x
  obtain ⟨b, hb⟩ | ⟨d, hd⟩ := attachment_jointly_surjective s x
  · exact ⟨Sum.inl b, hb⟩
  · exact ⟨Sum.inr d, hd⟩

lemma squarePresentation_quotient : IsQuotientMap (squarePresentation s) :=
  .of_surjective_continuous (squarePresentation_surjective s) (squarePresentation s).continuous

section Families

variable {T Z : Type} [TopologicalSpace T] [TopologicalSpace Z]
    (l : C(T × s.base, Z)) (r : C(T × disk s.dim, Z))
    (h : ∀ (t : T) (a : boundary s.dim), l (t, s.attaching a) =
      r (t, boundaryInclusion s.dim a))

def attachmentFamilyLeft (t : T) : s.base ⟶ TopCat.of Z :=
  TopCat.ofHom (l.comp ⟨fun b => (t, b), continuous_const.prodMk continuous_id⟩)

def attachmentFamilyRight (t : T) : disk s.dim ⟶ TopCat.of Z :=
  TopCat.ofHom (r.comp ⟨fun d => (t, d), continuous_const.prodMk continuous_id⟩)

include h in
lemma attachmentFamily_comm (t : T) :
    s.attaching ≫ attachmentFamilyLeft s l t =
      boundaryInclusion s.dim ≫ attachmentFamilyRight s r t := by
  ext a
  exact h t a

/-- Descend a family pointwise through the attaching pushout. -/
def attachmentFamilyDesc (p : T × s.space) : Z :=
  s.isPushout.desc (attachmentFamilyLeft s l p.1) (attachmentFamilyRight s r p.1)
    (attachmentFamily_comm s l r h p.1) p.2

lemma attachmentFamilyDesc_left (t : T) (b : s.base) :
    attachmentFamilyDesc s l r h (t, s.inclusion b) = l (t, b) :=
  ConcreteCategory.congr_hom (s.isPushout.inl_desc _ _ _) b

lemma attachmentFamilyDesc_right (t : T) (d : disk s.dim) :
    attachmentFamilyDesc s l r h (t, s.characteristic d) = r (t, d) :=
  ConcreteCategory.congr_hom (s.isPushout.inr_desc _ _ _) d

/-- For a compact Hausdorff parameter, the descended family is jointly continuous. -/
lemma continuous_attachmentFamilyDesc [CompactSpace T] [T2Space T] :
    Continuous (attachmentFamilyDesc s l r h) := by
  let q : C(T × (s.base ⊕ disk s.dim), T × s.space) :=
    ⟨fun p => (p.1, squarePresentation s p.2),
      continuous_fst.prodMk ((squarePresentation s).continuous.comp continuous_snd)⟩
  have hq : IsQuotientMap q := .of_surjective_continuous
    (by
      rintro ⟨t, x⟩
      obtain ⟨a, ha⟩ := squarePresentation_surjective s x
      exact ⟨(t, a), Prod.ext rfl ha⟩) q.continuous
  apply hq.continuous_iff.mpr
  have hc : Continuous (fun p : T × (s.base ⊕ disk s.dim) =>
      Sum.elim l r (Homeomorph.prodSumDistrib p)) :=
    (l.continuous.sumElim r.continuous).comp
      (Homeomorph.prodSumDistrib : T × (s.base ⊕ disk s.dim) ≃ₜ
        (T × s.base) ⊕ (T × disk s.dim)).continuous
  apply hc.congr
  rintro ⟨t, b | d⟩
  · exact (attachmentFamilyDesc_left s l r h t b).symm
  · exact (attachmentFamilyDesc_right s l r h t d).symm

end Families

end Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry
