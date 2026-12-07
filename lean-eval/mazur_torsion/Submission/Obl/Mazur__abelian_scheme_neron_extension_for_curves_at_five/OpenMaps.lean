import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.SectionExtension
namespace Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.GroupHomExtension
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {S : Scheme.{u}} {U X B : Over S}
def overOpen (X : Over S) (V : X.left.Opens) : Over S := Over.mk (V.ι ≫ X.hom)
def openIncl (X : Over S) (V : X.left.Opens) : overOpen X V ⟶ X := Over.homMk V.ι
abbrev openPart (j : U ⟶ X) [IsOpenImmersion j.left] [IsDominant j.left] (r : U ⟶ B) :
    X.left.PartialMap B.left where
  domain := j.left.opensRange
  dense_domain := j.left.denseRange
  hom := j.left.isoOpensRange.inv ≫ r.left
theorem openPart_isOver (j : U ⟶ X) [IsOpenImmersion j.left] [IsDominant j.left] (r : U ⟶ B) :
    (openPart j r).IsOver X.hom B.hom := by
  constructor
  change (j.left.isoOpensRange.inv ≫ r.left) ≫ B.hom = j.left.opensRange.ι ≫ X.hom
  rw [Category.assoc, r.w, ← j.w, Scheme.Hom.isoOpensRange_inv_comp_assoc]
def regMap [IsReduced X.left] [B.left.IsSeparated] [S.IsSeparated]
    (p : X.left.PartialMap B.left) [p.IsOver X.hom B.hom] :
    overOpen X p.toRationalMap.domain ⟶ B :=
  Over.homMk p.toRationalMap.toPartialMap.hom (p.toRationalMap.toPartialMap.over X.hom B.hom)
/-- The original map on an open factors through its maximal extension. -/
theorem factor_regMap [IsReduced X.left] [B.left.IsSeparated] [S.IsSeparated]
    (j : U ⟶ X) [IsOpenImmersion j.left] [IsDominant j.left] (r : U ⟶ B) :
    let p := openPart j r
    letI := openPart_isOver j r
    ∃ t : U ⟶ overOpen X p.toRationalMap.domain,
      t ≫ openIncl X _ = j ∧ t ≫ regMap p = r := by
  let p := openPart j r
  let t := j.left.isoOpensRange.hom ≫ X.left.homOfLE p.le_domain_toRationalMap
  have ht : t ≫ p.toRationalMap.domain.ι = j.left := by simp [t, p]
  refine ⟨Over.homMk t (by change t ≫ _ ≫ X.hom = _; rw [← Category.assoc, ht, j.w]),
    Over.OverMorphism.ext ht, Over.OverMorphism.ext ?_⟩
  change (j.left.isoOpensRange.hom ≫ _) ≫ p.toRationalMap.toPartialMap.hom = _
  have he : X.left.homOfLE p.le_domain_toRationalMap ≫ p.toRationalMap.toPartialMap.hom = p.hom := p.toPartialMap_toRationalMap_restrict
  rw [Category.assoc, he]
  exact j.left.isoOpensRange.hom_inv_id_assoc _
abbrev difference [GrpObj B] (r : U ⟶ B) : U ⊗ U ⟶ B :=
  (fst U U ≫ r) / (snd U U ≫ r)
abbrev diag (X : Over S) : X ⟶ X ⊗ X := lift (𝟙 X) (𝟙 X)
theorem diag_naturality (j : U ⟶ X) : diag U ≫ (j ⊗ₘ j) = j ≫ diag X := by
  ext <;> simp [diag]
theorem difference_diag [GrpObj B] (r : U ⟶ B) : diag U ≫ difference r = 1 := by
  simp [diag, difference, div_eq_mul_inv, comp_mul, GrpObj.comp_inv]
/-- The open on which the difference is regular and the second value is known
projects onto the whole source. -/
theorem difference_cover_surjective [GeometricallyIntegral X.hom]
    (G : X.left.Opens) (hG : ∀ x : X.left, ∃ y ∈ G, X.hom y = X.hom x)
    (D : (X ⊗ X).left.Opens) (hD : ∀ x : X.left, (diag X).left x ∈ D) :
    Surjective ((D ⊓ ((snd X X).left ⁻¹ᵁ G)).ι ≫ (fst X X).left) := by
  let p := (fst X X).left
  let q := (snd X X).left
  have : GeometricallyIntegral p := inferInstanceAs (GeometricallyIntegral (pullback.fst X.hom X.hom))
  constructor
  intro x
  let inc := p.fiberι x
  have hr : Set.range inc = p ⁻¹' {x} := p.range_fiberι x
  have hx₁ : (inc ⁻¹ᵁ D : (p.fiber x).Opens).carrier.Nonempty := by
    have h : (diag X).left x ∈ Set.range inc := by
      rw [hr]; change (diag X ≫ fst X X).left x = x
      simp [diag]
    obtain ⟨z, e⟩ := h
    exact ⟨z, show inc z ∈ D from e.symm ▸ hD x⟩
  have hx₂ : (inc ⁻¹ᵁ (q ⁻¹ᵁ G) : (p.fiber x).Opens).carrier.Nonempty := by
    obtain ⟨y, hy, he⟩ := hG x
    obtain ⟨t, ht, ht'⟩ := Scheme.Pullback.exists_preimage_pullback x y he.symm
    obtain ⟨z, rfl⟩ : t ∈ Set.range inc := hr.ge ht
    exact ⟨z, show pullback.snd X.hom X.hom (inc z) ∈ G from ht'.symm ▸ hy⟩
  obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter (inc ⁻¹ᵁ D).isOpen
    (inc ⁻¹ᵁ (q ⁻¹ᵁ G)).isOpen hx₁ hx₂
  exact ⟨⟨inc z, hz, hz'⟩, hr.le ⟨z, rfl⟩⟩
end
end Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
