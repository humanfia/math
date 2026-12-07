
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.ArcPair

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Set
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.unionProjection, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/UnionHomeomorph.lean:13-18, lib 73afa41051ce.
/-- The continuous quotient map presenting a union as two overlapping pieces. -/
def unionProjection (A B : Set X) : C(A ⊕ B, ↥(A ∪ B)) :=
  ⟨Sum.elim (fun x => ⟨x.val, Or.inl x.property⟩)
    (fun x => ⟨x.val, Or.inr x.property⟩),
    continuous_sum_dom.mpr ⟨continuous_subtype_val.subtype_mk _,
      continuous_subtype_val.subtype_mk _⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.unionProjection_surjective, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/UnionHomeomorph.lean:20-24, lib 73afa41051ce.
theorem unionProjection_surjective (A B : Set X) :
    Function.Surjective (unionProjection A B) := by
  rintro ⟨x, hx | hx⟩
  · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.exists_homeomorph_union, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/UnionHomeomorph.lean:26-72, lib 73afa41051ce.
/-- Glue two ambient homeomorphisms on compact pieces. They agree on the
source intersection, and the images overlap precisely on that intersection. -/
theorem exists_homeomorph_union [T2Space X] [T2Space Y]
    (A B : Set X) (hA : IsCompact A) (hB : IsCompact B)
    (f g : X ≃ₜ Y)
    (hcompat : ∀ x ∈ A ∩ B, f x = g x)
    (hinter : f '' (A ∩ B) = f '' A ∩ g '' B) :
    ∃ e : ↥(A ∪ B) ≃ₜ ↥(f '' A ∪ g '' B),
      (∀ x (hx : x ∈ A), (e ⟨x, Or.inl hx⟩ : Y) = f x) ∧
      (∀ x (hx : x ∈ B), (e ⟨x, Or.inr hx⟩ : Y) = g x) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let q' : C(A ⊕ B, ↥(f '' A ∪ g '' B)) :=
    ⟨Sum.elim (fun x => ⟨f x, Or.inl (mem_image_of_mem f x.property)⟩)
      (fun x => ⟨g x, Or.inr (mem_image_of_mem g x.property)⟩),
      continuous_sum_dom.mpr
        ⟨(f.continuous.comp continuous_subtype_val).subtype_mk _,
          (g.continuous.comp continuous_subtype_val).subtype_mk _⟩⟩
  have hq' : Function.Surjective q' := by
    rintro ⟨y, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  have hcross (x : A) (y : B) : (x : X) = y ↔ f x = g y := by
    constructor
    · intro hxy
      exact (hcompat x ⟨x.property, hxy ▸ y.property⟩).trans (congrArg g hxy)
    · intro heq
      have hz : f x ∈ f '' A ∩ g '' B :=
        ⟨mem_image_of_mem f x.property, heq ▸ mem_image_of_mem g y.property⟩
      rw [← hinter] at hz
      obtain ⟨z, hz, hzx⟩ := hz
      have hzy : g z = g y := (hcompat z hz).symm.trans (hzx.trans heq)
      exact (f.injective hzx).symm.trans (g.injective hzy)
  have hrel : ∀ x y, unionProjection A B x = unionProjection A B y ↔ q' x = q' y := by
    intro x y
    rw [Subtype.ext_iff, Subtype.ext_iff]
    rcases x with x | x <;> rcases y with y | y
    · change (x : X) = y ↔ f x = f y
      exact f.injective.eq_iff.symm
    · exact hcross x y
    · exact eq_comm.trans ((hcross y x).trans eq_comm)
    · change (x : X) = y ↔ g x = g y
      exact g.injective.eq_iff.symm
  obtain ⟨e, he⟩ := homeomorph_of_same_fibers (unionProjection A B) q'
    (unionProjection_surjective A B) hq' hrel
  exact ⟨e, fun x hx => congrArg Subtype.val (he (Sum.inl ⟨x, hx⟩)),
    fun x hx => congrArg Subtype.val (he (Sum.inr ⟨x, hx⟩))⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

end
