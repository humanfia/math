import Mathlib

open Set

namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

/-- Replace the restriction of a homeomorphism to a closed set by another
homeomorphism of the same sets agreeing at the frontier. -/
theorem replaceOnClosed {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (g : X ≃ₜ Y) {S : Set X} {T : Set Y}
    (hS : IsClosed S) (hm : ∀ x : X, x ∈ S ↔ g x ∈ T) (w : S ≃ₜ T)
    (hw : ∀ x : S, x.val ∈ frontier S → (w x).val = g x.val) :
    ∃ k : X ≃ₜ Y, (∀ x : S, k x.val = (w x).val) ∧
      ∀ x ∉ S, k x = g x := by
  classical
  let correction : S ≃ₜ S := w.trans (g.subtype hm).symm
  let k : X ≃ Y := (Equiv.Perm.ofSubtype correction.toEquiv).trans g.toEquiv
  have hin (x : S) : k x.val = (w x).val := by
    change g (Equiv.Perm.ofSubtype correction.toEquiv x.val) = _
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ x.property]
    exact g.apply_symm_apply _
  have hout (x : X) (hx : x ∉ S) : k x = g x := by
    change g (Equiv.Perm.ofSubtype correction.toEquiv x) = _
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
  have h₁ : ContinuousOn k S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp w.continuous).congr (fun x => (hin x).symm)
  have h₂ : ContinuousOn k (interior S)ᶜ := by
    apply g.continuous.continuousOn.congr
    intro x hx
    by_cases hxS : x ∈ S
    · exact (hin ⟨x, hxS⟩).trans (hw ⟨x, hxS⟩ ⟨subset_closure hxS, hx⟩)
    · exact hout x hxS
  have hcover : S ∪ (interior S)ᶜ = univ :=
    eq_univ_of_forall (fun x => by
      by_cases hx : x ∈ interior S
      · exact Or.inl (interior_subset hx)
      · exact Or.inr hx)
  have hc := h₁.union_of_isClosed h₂ hS isOpen_interior.isClosed_compl
  rw [hcover, continuousOn_univ] at hc
  exact ⟨hc.homeoOfEquivCompactToT2, hin, hout⟩

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair
