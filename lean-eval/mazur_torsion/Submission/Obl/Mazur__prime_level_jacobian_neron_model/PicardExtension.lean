-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/PicardExtension.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.CartierOrders
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenPicard
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.PicardExtension
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Filter Topology IsLocalRing
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Mazur__curve_picard_model_on_geometric_divisors_at_five
open CartierOrders
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
/-- Choose Cartier equations for a line given by an effective ideal, with
orders normalized to those of the actual ideal at all prime divisors. -/
theorem equations_of_presentation (E : CartierIdeal.Presentation X) :
    ∃ e : Equations X, Cartier.ofPicard X E.lineClass = QuotientGroup.mk e ∧
      ∀ x : X, X.ord (e.val x).val x =
        X.ord (algebraMap (X.presheaf.stalk x) X.functionField (E.generator x)) x := by
  let g (x : X) := Units.mk0 (algebraMap (X.presheaf.stalk x) X.functionField (E.generator x))
    (Scheme.algebraMap_functionField_ne_zero (E.regular x).ne_zero)
  let η := genericPoint X
  let c : Equations X := ⟨fun _ ↦ g η, fun x ↦ .of_forall fun y ↦ by simp⟩
  let e₀ : Equations X := LocalEquations.pullEquations (H := fun x : X ↦ (rationalUnit x).range)
    (J := Picard.regularAt X) id continuous_id (Cartier.genericValue X)
    (fun _ _ h ↦ ⟨_, (Cartier.genericValue_eq h).symm⟩) E.frames
  have hc : (QuotientGroup.mk c : Cartier.ClassGroup X) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨g η,fun _ ↦ by change g η / g η ∈ _; simp⟩
  refine ⟨c * e₀,by change QuotientGroup.mk e₀ = _; rw [QuotientGroup.mk_mul,hc]; exact (one_mul (QuotientGroup.mk e₀ : Cartier.ClassGroup X)).symm,fun x ↦ ?_⟩
  have : Nonempty (E.U x) := ⟨x,E.mem x⟩
  have germ (y : X) (hy : y ∈ E.U x) :
      (g y * rationalUnit y (E.frame x y)).val = X.germToFunctionField (E.U x) (E.sectionAt x) := by
    change algebraMap _ X.functionField _ * algebraMap _ X.functionField _ = _
    rw [← map_mul,E.equation x y hy,X.algebraMap_germ_eq_germToFunctionField hy]
  have hη : η ∈ E.U x := generic_of_eventually ((E.U x).isOpen.mem_nhds (E.mem x))
  change X.ord (g η * rationalUnit η (E.frame x η)).val x = _
  rw [(germ η hη).trans (germ x (E.mem x)).symm,Units.val_mul,Scheme.ord_mul
    (g x).ne_zero (rationalUnit x (E.frame x x)).ne_zero]
  exact (congrArg (_ + ·) (Scheme.ord_algebraMap_eq_zero_of_isUnit (E.frame x x).isUnit)).trans (add_zero _)
variable (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
variable (j : Y ⟶ X) [IsOpenImmersion j]
omit [IsIntegral X] [IsLocallyNoetherian X] in
include fac j in
theorem factorial_on_open (y : Y) : UniqueFactorizationMonoid (Y.presheaf.stalk y) := by
  have := fac (j y)
  exact (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    inferInstance
variable [IsIntegral Y] [IsLocallyNoetherian Y]
open Classical in
/-- The closure of a prime divisor restricts to order one at its generic
point and to order zero at every other codimension-one point. -/
theorem prime_restriction (z : PrimePoint X) :
    ∃ e : Equations Y, Cartier.ofPicard Y
        (Picard.pull j (CartierIdeal.lineClass _ (PrimeDivisor.isCartier fac z.val z.prop))) =
        QuotientGroup.mk e ∧
      ∀ w : PrimePoint Y, Y.ord (e.val w.val).val w.val = if j w.val = z.val then 1 else 0 := by
  let I := PrimeDivisor.ideal z.val
  have hI := PrimeDivisor.isCartier fac z.val z.prop
  let E := CartierIdeal.presentation I hI
  have hr (w : Y) : IsLeftRegular (j.stalkMap w (E.generator (j w))) := by
    apply (isRegular_iff_ne_zero.mpr ?_).left
    exact (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso (j.stalkMap w)).injective).mpr
      (E.regular _).ne_zero
  let F := E.pull j hr
  obtain ⟨e,he,ho⟩ := equations_of_presentation F
  refine ⟨e,he,fun w ↦ ?_⟩
  rw [ho]
  have hgen : Ideal.span {F.generator w.val} =
      (stalkIdeal I (j w.val)).map (j.stalkMap w.val).hom := by
    rw [CartierIdeal.stalk_span I hI,Ideal.map_span,Set.image_singleton]
    rfl
  by_cases h : j w.val = z.val
  · rw [ite_eq_left h]
    have hself : stalkIdeal I (j w.val) = maximalIdeal (X.presheaf.stalk (j w.val)) := by
      change stalkIdeal (PrimeDivisor.ideal z.val) _ = _
      rw [← h,PrimeDivisor.stalk_self]
    rw [hself,IsLocalRing.map_maximalIdeal_of_surjective _
      (ConcreteCategory.bijective_of_isIso (j.stalkMap w.val)).surjective] at hgen
    have := factorial_on_open fac j w.val
    have := dvr w
    exact Scheme.ord_algebraMap_irreducible
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hgen.symm)
  · rw [ite_eq_right h]
    have hsp : ¬ z.val ⤳ j w.val := by
      intro hs
      let := specializationOrder X
      have hlt : j w.val < z.val := lt_of_le_of_ne (show j w.val ≤ z.val from hs) h
      have H := coheight_strictAnti hlt (show coheight z.val < ⊤ by simp [z.prop])
      rw [z.prop,coheight_eq_of_isOpenImmersion j,w.prop] at H
      exact lt_irrefl _ H
    rw [PrimeDivisor.stalk_off hsp,Ideal.map_top] at hgen
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit (Ideal.span_singleton_eq_top.mp hgen)
private def ordAt (w : PrimePoint Y) : Equations Y →* Multiplicative ℤ where
  toFun e := Multiplicative.ofAdd (Y.ord (e.val w.val).val w.val)
  map_one' := show Y.ord (1 : Y.functionField) w.val = 0 by simp
  map_mul' e d := Scheme.ord_mul (e.val w.val).ne_zero (d.val w.val).ne_zero
abbrev imagePrime (w : PrimePoint Y) : PrimePoint X :=
  ⟨j w.val,(coheight_eq_of_isOpenImmersion j).trans w.prop⟩
abbrev primeLine (z : PrimePoint X) : Picard.Group X :=
  CartierIdeal.lineClass _ (PrimeDivisor.isCartier fac z.val z.prop)
/-- The product of the line classes of the closures of the prime divisors
appearing in a Weil divisor on the open. -/
def extendDivisor (D : PrimePoint Y →₀ ℤ) : Picard.Group X :=
  ∏ v ∈ D.support,primeLine fac (imagePrime j v) ^ D v
theorem realize (D : PrimePoint Y →₀ ℤ) :
    ∃ e : Equations Y, Cartier.ofPicard Y (Picard.pull j (extendDivisor fac j D)) =
        QuotientGroup.mk e ∧ ∀ w : PrimePoint Y, Y.ord (e.val w.val).val w.val = D w := by
  classical
  choose e he hord using fun v : PrimePoint Y ↦ prime_restriction fac j (imagePrime j v)
  let m := QuotientGroup.mk' (LocalEquations.principal (fun w : Y ↦ (rationalUnit w).range))
  refine ⟨∏ v ∈ D.support,e v ^ D v,?_,fun w ↦ ?_⟩
  · change _ = m _
    simp only [extendDivisor,primeLine,map_prod,map_zpow,he,m,QuotientGroup.mk'_apply]
  · change ((ordAt w) (∏ v ∈ D.support, e v ^ D v)).toAdd = _
    have hv (v : PrimePoint Y) : ((ordAt w) (e v)).toAdd = if w = v then 1 else 0 := by
      rw [show ((ordAt w) (e v)).toAdd = _ from hord v w]
      simp [j.isOpenEmbedding.injective.eq_iff, Subtype.val_inj]
    rw [map_prod]
    simp only [map_zpow,toAdd_prod,toAdd_zpow,zsmul_eq_mul]
    change ∑ v ∈ D.support,D v * ((ordAt w) (e v)).toAdd = D w
    simp only [hv,mul_ite,mul_one,mul_zero]
    by_cases hw : w ∈ D.support
    · simp [hw]
    · simp [hw, Finsupp.notMem_support_iff.mp hw]
/-- Restriction of the sum of the closures has the prescribed Cartier class. -/
theorem lift_equations [NoetherianSpace Y] (d : Equations Y) :
    Picard.pull j (extendDivisor fac j (Finsupp.ofSupportFinite _ (finite_support d))) =
      (Cartier.picardEquiv Y).symm (QuotientGroup.mk d) := by
  let D : PrimePoint Y →₀ ℤ := Finsupp.ofSupportFinite _ (finite_support d)
  obtain ⟨e,he,ho⟩ := realize fac j D
  apply (Cartier.picardEquiv Y).injective
  rw [MulEquiv.apply_symm_apply]
  change Cartier.ofPicard Y (Picard.pull j (extendDivisor fac j D)) = QuotientGroup.mk d
  rw [he]
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply principal_of_ord_zero (factorial_on_open fac j)
  intro w
  change Y.ord (e.val w.val / d.val w.val).val w.val = 0
  rw [Units.val_div_eq_div_val,Scheme.ord_div _ (e.val _).ne_zero (d.val _).ne_zero, ho]
  exact sub_self _
include fac in
theorem surjective [NoetherianSpace Y] : Function.Surjective (Picard.pull j) := by
  intro L
  obtain ⟨d,hd⟩ := QuotientGroup.mk'_surjective (LocalEquations.principal
    (fun y : Y ↦ (rationalUnit y).range)) ((Cartier.picardEquiv Y) L)
  exact ⟨_, (lift_equations fac j d).trans ((Cartier.picardEquiv Y).symm_apply_eq.mpr hd)⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.PicardExtension
