import Submission.Lib.FiniteProjectiveLineFiber.AffineClosedFiber
import Submission.Lib.FiniteProjectiveLineFiber.FiniteOverlap
namespace Submission.Lib.FiniteProjectiveLineFiber
open AlgebraicGeometry CategoryTheory Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R K : Type u} [CommRing R] [CommRing K] [IsNoetherianRing R]
variable {X Y : Scheme.{u}}
private theorem noetherianOverlap_of_parameters (s : X ⟶ Spec (.of R))
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (a : Γ(X,U)) (b : Γ(X,V))
    (hA : U ⊓ V = X.basicOpen a) (hB : U ⊓ V = X.basicOpen b)
    (hab : X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a *
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b = 1)
    (hfin : let := openScalars s U; (Polynomial.aeval (R := R) a).toRingHom.Finite) :
    noetherianOverlap s U V := by
  let := openScalars s U
  let := openScalars s V
  let := openScalars s (U ⊓ V)
  let f := restrictOver s (inf_le_left : U ⊓ V ≤ U)
  let g := restrictOver s (inf_le_right : U ⊓ V ≤ V)
  let := (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom.toAlgebra
  let := (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom.toAlgebra
  have := hU.isLocalization_of_eq_basicOpen a (homOfLE inf_le_left) hA
  have := hV.isLocalization_of_eq_basicOpen b (homOfLE inf_le_right) hB
  have := finite_quotient_of_reciprocal_parameters f g a b hab hfin
    (IsLocalization.Away.surj a) (IsLocalization.Away.surj b)
  exact inferInstanceAs (IsNoetherian R (Γ(X,U ⊓ V) ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range)))
/-- The pullback of sections, as an algebra morphism over the common base. -/
def sectionPull (t : Y ⟶ Spec (.of R)) (m : X ⟶ Y) (U : Y.Opens) :
    let := openScalars t U
    let := openScalars (m ≫ t) (m ⁻¹ᵁ U)
    Γ(Y, U) →ₐ[R] Γ(X, m ⁻¹ᵁ U) :=
  let := openScalars t U
  let := openScalars (m ≫ t) (m ⁻¹ᵁ U)
  { (m.app U).hom with
    commutes' := fun r ↦ by
      change ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫
        Y.presheaf.map (homOfLE le_top).op ≫ m.app U) r =
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (m ≫ t).appTop ≫ X.presheaf.map (homOfLE le_top).op) r
      rw [m.naturality, Scheme.Hom.comp_appTop, Category.assoc]
      rfl }
/-- For a finite cover of the projective line, the affine charts upstairs
inherit the reciprocal parameters and the required denominator clearing. -/
theorem preconnected_fiber_of_finite_cover_of_parameters (t : Y ⟶ Spec (.of R)) (m : X ⟶ Y)
    [IsFinite m] [IsIso (m ≫ t).appTop] {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hcov : U ⊔ V = ⊤) (a : Γ(Y,U)) (b : Γ(Y,V))
    (hA : U ⊓ V = Y.basicOpen a) (hB : U ⊓ V = Y.basicOpen b)
    (hab : Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a *
      Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b = 1)
    (hfin : let := openScalars t U; (Polynomial.aeval (R := R) a).toRingHom.Finite)
    (π : R) [(Ideal.span {π}).IsMaximal] (q : R →+* K) (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {π}) :
    PreconnectedSpace ↥(pullback (m ≫ t) (Spec.map (CommRingCat.ofHom q))) := by
  let U' := m ⁻¹ᵁ U
  let V' := m ⁻¹ᵁ V
  have hcov' : U' ⊔ V' = ⊤ := by rw [← m.preimage_sup, hcov, m.preimage_top]
  have hA' : U' ⊓ V' = X.basicOpen (m.app U a) := by rw [← m.preimage_inf, hA, Scheme.preimage_basicOpen]
  have hB' : U' ⊓ V' = X.basicOpen (m.app V b) := by rw [← m.preimage_inf, hB, Scheme.preimage_basicOpen]
  apply preconnected_closed_fiber_of_affine_opens (m ≫ t) (hU.preimage _) (hV.preimage _)
    (hA' ▸ (hU.preimage _).basicOpen _) hcov' _ π q hq hker
  apply noetherianOverlap_of_parameters _ (hU.preimage _) (hV.preimage _) _ _ hA' hB'
  · have h := congrArg (m.app (U ⊓ V)) hab
    rw [map_mul, map_one] at h
    apply Eq.trans _ h
    exact congrArg₂ (· * ·)
      ((congrArg (fun h : Γ(Y,U) ⟶ Γ(X,m ⁻¹ᵁ (U ⊓ V)) ↦ h a)
        (m.naturality (homOfLE inf_le_left).op)).symm)
      ((congrArg (fun h : Γ(Y,V) ⟶ Γ(X,m ⁻¹ᵁ (U ⊓ V)) ↦ h b)
        (m.naturality (homOfLE inf_le_right).op)).symm)
  · let := openScalars t U
    let := openScalars (m ≫ t) U'
    have hcomp : (Polynomial.aeval (R := R) (m.app U a)).toRingHom =
        (m.app U).hom.comp (Polynomial.aeval (R := R) a).toRingHom :=
      RingHom.ext (Polynomial.aeval_algHom_apply (sectionPull t m U) a)
    change (Polynomial.aeval (R := R) (m.app U a)).toRingHom.Finite
    rw [hcomp]
    exact (IsFinite.finite_app m U hU).comp hfin
end
end Submission.Lib.FiniteProjectiveLineFiber
