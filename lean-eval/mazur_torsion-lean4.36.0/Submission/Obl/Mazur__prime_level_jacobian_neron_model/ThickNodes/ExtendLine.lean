-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/ExtendLine.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.DivisorialSheaf
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.PicardExtension
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Mazur__curve_picard_model_on_geometric_divisors_at_five
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y : Scheme.{u}}
private def presentationPower (E : CartierIdeal.Presentation Y) (n : ℕ) : CartierIdeal.Presentation Y where
  generator y := (E.generator y)^n
  regular y := (E.regular y).pow n
  U := E.U
  mem := E.mem
  sectionAt y := (E.sectionAt y)^n
  frame x := (E.frame x)^n
  equation x y hy := by
    change (E.generator y)^n * ((E.frame x y)^n).val = _
    rw [Units.val_pow_eq_pow_val,← mul_pow,E.equation x y hy]
    exact (map_pow (Y.presheaf.germ (E.U x) y hy).hom _ _).symm
private theorem power_class (E : CartierIdeal.Presentation Y) (n : ℕ) :
    (presentationPower E n).lineClass = E.lineClass^n := by
  change QuotientGroup.mk _ = (QuotientGroup.mk E.frames : Picard.Group Y)^n
  rw [← QuotientGroup.mk_pow]
  rfl
/-- An effective closed subscheme of a quasi-compact open is recovered from its closure. -/
theorem closure_restrict (j : Y ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (J : Y.IdealSheafData) :
    (J.map j).comap j = J := by
  have sq : IsPullback J.subschemeι (𝟙 _) j (J.subschemeι ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  change (((J.subschemeι ≫ j).ker.ideal _).comap _) = _
  rw [← Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ sq,J.ker_subschemeι]
variable [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] (j : Y ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
omit [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] in
private theorem closure_stalk (J : Y.IdealSheafData) (y : Y) :
    (stalkIdeal (J.map j) (j y)).map (j.stalkMap y).hom = stalkIdeal J y := by
  rw [← stalkIdeal_comap,closure_restrict j J]
omit [IsLocallyNoetherian X] in
private theorem closure_nonzero (J : Y.IdealSheafData) (hJ : CartierIdeal.IsCartier J) :
    stalkIdeal (J.map j) (genericPoint X) ≠ ⊥ := by
  rw [← genericPoint_eq_of_isOpenImmersion j]
  intro h
  have h0 := closure_stalk j J (genericPoint Y)
  rw [h,Ideal.map_bot] at h0
  obtain ⟨b,hb,he⟩ := hJ.2 (genericPoint Y)
  exact hb.ne_zero (Ideal.span_singleton_eq_bot.mp (he.symm.trans h0.symm))
private theorem extend_effective_power (J : Y.IdealSheafData) (hJ : CartierIdeal.IsCartier J)
    (n : ℕ) (hN : CartierIdeal.IsCartier (hullSheaf ((J.map j)^n))) :
    ∃ L : Picard.Group X, Picard.pull j L = (CartierIdeal.lineClass J hJ)^n := by
  let I := J.map j
  let N := hullSheaf (I^n)
  let E := CartierIdeal.presentation N hN
  let F := CartierIdeal.presentation J hJ
  have reg (y : Y) : IsLeftRegular (j.stalkMap y (E.generator (j y))) :=
    (isRegular_iff_ne_zero.mpr ((map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso _).injective).mpr
      (E.regular _).ne_zero)).left
  refine ⟨E.lineClass,(E.pull_lineClass j reg).symm.trans ((CartierIdeal.Presentation.lineClass_eq
    (E.pull j reg) (presentationPower F n) fun y ↦ ?_).trans (power_class F n))⟩
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  have eI : stalkIdeal I (j y) = Ideal.span {e.symm (F.generator y)} := by
    apply e.idealComapOrderIso.symm.injective
    change (stalkIdeal I (j y)).map (j.stalkMap y).hom =
      (Ideal.span {e.symm (F.generator y)}).map e.toRingHom
    rw [closure_stalk,CartierIdeal.stalk_span J hJ y,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun d ↦ Ideal.span {d}) (e.apply_symm_apply _).symm
  change Ideal.span {(j.stalkMap y) (E.generator (j y))} = Ideal.span {(F.generator y)^n}
  rw [← Set.image_singleton,← Ideal.map_span,← CartierIdeal.stalk_span N hN,stalk_hull_power,eI,
    Ideal.span_singleton_pow,hull_principal,Ideal.map_span,Set.image_singleton,map_pow]
  exact congrArg (fun b ↦ Ideal.span {b^n}) (e.apply_symm_apply _)
private theorem mem_of_effective [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (fac : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (H : @Subgroup (Picard.Group Y) (inferInstance : CommGroup (Picard.Group Y)).toGroup)
    (hH : ∀ (J : Y.IdealSheafData) (hJ : CartierIdeal.IsCartier J), CartierIdeal.lineClass J hJ ∈ H)
    (L : Picard.Group Y) : L ∈ H := by
  obtain ⟨d,hd⟩ := QuotientGroup.mk'_surjective (LocalEquations.principal
    (fun y : Y ↦ (rationalUnit y).range)) ((Cartier.picardEquiv Y) L)
  have he := PicardExtension.lift_equations fac (𝟙 Y) d
  rw [Picard.pull_id_apply] at he
  rw [← he.trans ((Cartier.picardEquiv Y).symm_apply_eq.mpr hd)]
  unfold PicardExtension.extendDivisor
  apply H.prod_mem
  intro v hv
  apply H.zpow_mem
  exact hH _ (PrimeDivisor.isCartier fac _ (PicardExtension.imagePrime (𝟙 Y) v).prop)
/-- A common local bound on the divisorial Cartier index annihilates the entire
cokernel of Picard restriction to a locally factorial Noetherian open. -/
theorem fixed_multiple [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (n : ℕ) (hc : ∀ (x : X) (I : Ideal (X.presheaf.stalk x)), (divHull (I^n)).IsPrincipal)
    (fac : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (L : Picard.Group Y) :
    ∃ M : Picard.Group X, Picard.pull j M = L^n := by
  let H := (Picard.pull j).range.comap (powMonoidHom (α := Picard.Group Y) n)
  change L ∈ H
  apply mem_of_effective fac H _ L
  intro J hJ
  exact extend_effective_power j J hJ n (cartier_fixed _ (closure_nonzero j J hJ) n (fun x ↦ hc x _))
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
