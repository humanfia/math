import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.FiberTranscendence
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PointDimension
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.FiberTranscendence
open AlgebraicGeometry CategoryTheory
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- The residue field of any point of a smooth d-dimensional scheme over a field has
transcendence degree at most d. -/
theorem degree_le_dimension {k : Type u} [Field k] (X : Over (Spec (.of k))) {d : ℕ}
    (h : SmoothOfRelativeDimension d X.hom) (x : X.left) : degree X x ≤ d := by
  obtain ⟨U,hU,V,hV,hx,e,hf⟩ := h.exists_isStandardSmoothOfRelativeDimension x
  have eqU : U = ⊤ := top_unique fun z _ ↦ Subsingleton.elim (X.hom x) z ▸ e hx
  subst U
  let A := Γ(X.left,V)
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ V e
  let : Algebra k A := f.hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension d k A := by
    change f.hom.IsStandardSmoothOfRelativeDimension d
    let e₀ : k ≃+* Γ(Spec (.of k),⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    have h₀ : e₀.toRingHom.IsStandardSmoothOfRelativeDimension 0 := RingHom.IsStandardSmoothOfRelativeDimension.equiv e₀
    exact Nat.add_zero d ▸ hf.comp h₀
  let V' := Over.mk (Spec.map f)
  let j : V' ⟶ X := Over.homMk hV.fromSpec (by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom hU hV e,
      IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv,← Spec.map_comp]
    rfl)
  obtain ⟨y,hy⟩ := (hV.range_fromSpec.symm ▸ hx : x ∈ Set.range hV.fromSpec)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  rw [show x = j.left y from hy.symm,degree_image_eq j y]
  exact (degree_spec (k := k) (A := A) y).trans_le (PointDimension.degree_le y.asIdeal)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.FiberTranscendence
