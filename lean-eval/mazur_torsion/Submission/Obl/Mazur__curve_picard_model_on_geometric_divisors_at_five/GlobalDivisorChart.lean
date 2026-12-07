import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertFamily
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.CurvePicardDiagonal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
variable {C : Over (Spec (.of R))} [IsSeparated C.hom] (W : AffineOpen C A) {n : ℕ} {b : Fin n → A}
namespace AffineOpen
def restriction (I : (C ⊗ affineTest R T).left.IdealSheafData) : Ideal (T ⊗[R] A) :=
  specIdeal _ (I.comap (W.intoCurve T))
theorem restriction_ideal (p : Point R b T) : W.restriction (W.ideal p) = p.ideal := by
  have := W.open_intoCurve (T := T)
  have := p.isClosedImmersion (W.intoCurve T) (pullback.snd C.hom (affineTest R T).hom) W.intoCurve_snd
  have sq : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.ideal))) (𝟙 _) (W.intoCurve T)
      (p.immersion (W.intoCurve T)) := IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  rw [restriction, ideal, ker_comap_of_isPullback sq,specIdeal_ker]
  exact Ideal.mk_ker
theorem support_ideal (p : Point R b T) :
    ((W.ideal p).support : Set _) ⊆ Set.range (W.intoCurve T) := by
  have := W.open_intoCurve (T := T)
  let i := p.immersion (W.intoCurve T)
  have : IsClosedImmersion i := p.isClosedImmersion _ (pullback.snd C.hom (affineTest R T).hom) W.intoCurve_snd
  change (i.ker.support : Set (C ⊗ affineTest R T).left) ⊆ _
  rw [Scheme.Hom.support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]
  rintro _ ⟨z,rfl⟩
  exact ⟨_,rfl⟩
omit [IsSeparated C.hom] in
theorem eq_of_restriction {I J : (C ⊗ affineTest R T).left.IdealSheafData}
    (hI : (I.support : Set _) ⊆ Set.range (W.intoCurve T))
    (hJ : (J.support : Set _) ⊆ Set.range (W.intoCurve T))
    (h : W.restriction I = W.restriction J) : I = J := by
  have := W.open_intoCurve (T := T)
  have hc : I.comap (W.intoCurve T) = J.comap (W.intoCurve T) := (specIdeal _).injective h
  apply SectionIdeal.stalk_ext
  intro x
  by_cases hx : x ∈ Set.range (W.intoCurve T)
  · obtain ⟨z,rfl⟩ := hx
    apply (asIso ((W.intoCurve T).stalkMap z)).commRingCatIsoToRingEquiv.idealComapOrderIso.symm.injective
    change (stalkIdeal I _).map ((W.intoCurve T).stalkMap z).hom =
      (stalkIdeal J _).map ((W.intoCurve T).stalkMap z).hom
    rw [← stalkIdeal_comap,← stalkIdeal_comap,hc]
  · rw [stalkIdeal_eq_top (fun hx' => hx (hI hx')),stalkIdeal_eq_top (fun hx' => hx (hJ hx'))]
theorem ideal_injective : Function.Injective (W.ideal (b := b) (T := T)) := by
  intro p q h
  have hp : p.basedIdeal = q.basedIdeal := Subtype.ext <|
    (W.restriction_ideal p).symm.trans ((congrArg W.restriction h).trans (W.restriction_ideal q))
  exact p.point_basedIdeal.symm.trans ((congrArg BasedIdeal.point hp).trans q.point_basedIdeal)
/-- An ideal occurs in the chart if its support lies in the affine open
and the quotient there has the prescribed basis. -/
theorem existsUnique_ideal (I : (C ⊗ affineTest R T).left.IdealSheafData)
    (h : (I.support : Set _) ⊆ Set.range (W.intoCurve T))
    (K : BasedIdeal R T b) (hK : K.val = W.restriction I) :
    ∃! p : Point R b T, W.ideal p = I := by
  have he : W.ideal K.point = I := W.eq_of_restriction (W.support_ideal _) h
    ((W.restriction_ideal _).trans ((congrArg Subtype.val K.basedIdeal_point).trans hK))
  exact ⟨K.point,he,fun q hq => W.ideal_injective (hq.trans he.symm)⟩
end AffineOpen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
