import Submission.Lib.HS304RegularLocalWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A quasi-isomorphism onto a single complex is epi in its supported degree. -/
theorem toSingle_f_epi_of_quasiIso {K : CochainComplex C ℤ} {P : C} {r : ℤ}
    (s : K ⟶ (CochainComplex.singleFunctor C r).obj P) [QuasiIsoAt s r] :
    Epi (s.f r) := by
  have heq : K.iCycles r ≫ s.f r = K.homologyπ r ≫ homologyMap s r ≫
      (singleObjHomologySelfIso (ComplexShape.up ℤ) r P).hom ≫
        (singleObjXSelf (ComplexShape.up ℤ) r P).inv := by
    rw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom_assoc,
      ← singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc,
      cyclesMap_i]
  have : Epi (K.iCycles r ≫ s.f r) := by
    rw [heq]
    infer_instance
  exact epi_of_epi (K.iCycles r) (s.f r)

variable {D : Type*} [Category* D] [Abelian D]

/-- A degreewise section of a map to a single complex gives a section of
complexes when the source has no terms above that degree. -/
theorem map_toSingle_split (F : C ⥤ D) [F.Additive]
    {K : CochainComplex C ℤ} {P : C} {r : ℤ} [K.IsStrictlyLE r]
    (s : K ⟶ (CochainComplex.singleFunctor C r).obj P)
    (t : F.obj P ⟶ F.obj (K.X r))
    (ht : t ≫ F.map (s.f r ≫ (singleObjXSelf (ComplexShape.up ℤ) r P).hom) = 𝟙 _) :
    IsSplitEpi ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map s) := by
  let e := (singleMapHomologicalComplex F (ComplexShape.up ℤ) r).app P
  let a : (CochainComplex.singleFunctor D r).obj (F.obj P) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    mkHomFromSingle t (by
      intro q hrq
      have hq : r < q := by change r + 1 = q at hrq; omega
      have hz := K.isZero_of_isStrictlyLE r q hq
      change t ≫ F.map (K.d r q) = 0
      rw [hz.eq_of_tgt (K.d r q) 0, F.map_zero, comp_zero])
  have ha : a ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map s = e.inv := by
    apply from_single_hom_ext
    dsimp only [a, e]
    rw [comp_f, mkHomFromSingle_f]
    change _ = ((singleMapHomologicalComplex F (ComplexShape.up ℤ) r).inv.app P).f r
    rw [singleMapHomologicalComplex_inv_app_self]
    apply (cancel_mono (F.map (singleObjXSelf (ComplexShape.up ℤ) r P).hom)).mp
    simp only [Functor.mapHomologicalComplex_map_f, Category.assoc,
      ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
    rw [ht, Category.comp_id]
  refine ⟨⟨{ section_ := e.hom ≫ a, id := ?_ }⟩⟩
  rw [Category.assoc, ha, e.hom_inv_id]
  rfl

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
