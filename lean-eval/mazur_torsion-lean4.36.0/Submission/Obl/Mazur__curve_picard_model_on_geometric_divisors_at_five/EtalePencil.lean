import Mathlib
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.FiniteStein
import Submission.Lib.PrimeChartCompactification.ProjectiveLine
import Submission.Lib.FiniteProjectiveLineFiber.AffineClosedFiber
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace EtalePencil
open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
abbrev polyBase (R : Type u) [CommRing R] : Spec (.of R[X]) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
abbrev zeroSection (R : Type u) [CommRing R] : Spec (.of R) ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom (evalRingHom (0 : R)))
/-- An affine open containing the whole section admits an étale coordinate
which vanishes on the section. -/
theorem exists_etale_chart (f : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 f]
    (s : Spec (.of R) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    ∃ (A : CommRingCat.{u}) (j : Spec A ⟶ X) (t : Spec A ⟶ Spec (.of R[X]))
      (c : Spec (.of R) ⟶ Spec A), IsOpenImmersion j ∧ Etale t ∧
        t ≫ polyBase R = j ≫ f ∧ c ≫ j = s ∧ c ≫ t = zeroSection R := by
  let x := s (IsLocalRing.closedPoint R)
  obtain ⟨U,hU,V,hV,hx,e,hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have htop : U = ⊤ := by
    apply IsLocalRing.closed_point_mem_iff.mp
    have hfx : f x = IsLocalRing.closedPoint R := congr($(hs) (IsLocalRing.closedPoint R))
    exact hfx ▸ e hx
  subst U
  let A := Γ(X,V)
  let j := hV.fromSpec
  have hr : Set.range s ⊆ Set.range j := by
    rw [hV.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map s.continuous).mem_open V.isOpen hx
  let c := IsOpenImmersion.lift j s hr
  have hc : c ≫ j = s := IsOpenImmersion.lift_fac .. 
  let a := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V e
  have hbase : j ≫ f = Spec.map a :=
    Submission.Lib.FiniteProjectiveLineFiber.fromSpec_over_base f hV
  have hstd' : a.hom.IsStandardSmoothOfRelativeDimension 1 :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_left_isIso _ _).mpr hstd
  obtain ⟨g,hg,hEt⟩ := hstd'.exists_etale_mvPolynomial
  let ep := (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm
  let w := g.comp ep.toRingHom
  have hw : w.Etale := RingHom.Etale.respectsIso.2 _ _ hEt
  have hwC : w.comp C = a.hom := by
    rw [← hg]
    exact RingHom.ext fun r ↦ congrArg g (ep.commutes r)
  let k := (Spec.preimage c).hom
  have hka : k.comp a.hom = RingHom.id R := by
    apply congrArg CommRingCat.Hom.hom
    apply Spec.map_injective
    change Spec.map (a ≫ Spec.preimage c) = _
    rw [Spec.map_comp, Spec.map_preimage, ← hbase, ← Category.assoc, hc, hs]
    exact (Spec.map_id _).symm
  let d := algEquivAevalXAddC (-(k (w Polynomial.X)))
  let w' := w.comp d.toRingHom
  have hEt' : w'.Etale := RingHom.Etale.respectsIso.2 _ _ hw
  have hw'C : w'.comp C = a.hom := by
    rw [← hwC]
    exact RingHom.ext fun r ↦ congrArg w (d.commutes r)
  have hzero : k.comp w' = evalRingHom (0 : R) := by
    apply Polynomial.ringHom_ext
    · intro r
      simpa using ((congrArg k (RingHom.congr_fun hw'C r)).trans (RingHom.congr_fun hka r) : k (w' (C r)) = r)
    · change k (w (d (Polynomial.X : R[X]))) = _
      have hd : d (Polynomial.X : R[X]) = Polynomial.X + C (-(k (w Polynomial.X))) := by
        simp [d, algEquivAevalXAddC]
      simp only [hd, map_add, map_neg]
      have hh := congrArg k (RingHom.congr_fun hwC (k (w Polynomial.X)))
      change k (w (C _)) = k (a.hom _) at hh
      rw [hh, show k (a.hom (k (w Polynomial.X))) = k (w Polynomial.X) from RingHom.congr_fun hka _, add_neg_cancel]
      simp
  refine ⟨A,j,Spec.map (CommRingCat.ofHom w'),c,inferInstance,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hEt', ?_, hc, ?_⟩
  · rw [hbase, polyBase, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hw'C)
  · rw [← Spec.map_preimage c, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hzero)
theorem locallyQuasiFinite_of_etale {W Z : Scheme.{u}} (a : W ⟶ Z) [Etale a] :
    LocallyQuasiFinite a := by
  constructor
  intro U hU V hV e
  let := (a.appLE U V e).hom.toAlgebra
  have : Algebra.Etale Γ(Z,U) Γ(W,V) := a.etale_appLE hU hV e
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Z,U) Γ(W,V))
omit [IsLocalRing R] in
/-- The étale chart has an integral proper compactification finite over the
projective line. The ambient smooth curve and the compactification contain
the same neighborhood of the entire marked section. -/
theorem exists_finite_compactification [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [IsIntegral X] (f : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 f]
    (s : Spec (.of R) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    ∃ (A : CommRingCat.{u}) (j : Spec A ⟶ X) (t : Spec A ⟶ Spec (.of R[X]))
      (c : Spec (.of R) ⟶ Spec A) (Y : Scheme.{u}) (i : Spec A ⟶ Y)
      (q : Y ⟶ Proj (grading R)), IsOpenImmersion j ∧ Etale t ∧
      t ≫ polyBase R = j ≫ f ∧ c ≫ j = s ∧ c ≫ t = zeroSection R ∧
      IsIntegral Y ∧ IsOpenImmersion i ∧ IsDominant i ∧ IsFinite q ∧
      i ≫ q = t ≫ affineChart R := by
  obtain ⟨A,j,t,c,hj,ht,h,tj,tc⟩ := exists_etale_chart f s hs
  have : Nonempty (Spec A) := ⟨c (IsLocalRing.closedPoint R)⟩
  have := isIntegral_of_isOpenImmersion j
  let m := t ≫ affineChart R
  have := openImmersion_affineChart R
  have := proper_structureMap R
  have hm : m ≫ structureMap R = j ≫ f := by
    rw [Category.assoc, affineChart_structureMap]
    exact h
  have : Flat (m ≫ structureMap R) := by
    rw [hm]
    have := SmoothOfRelativeDimension.smooth 1 f
    infer_instance
  have : LocallyOfFiniteType m := inferInstanceAs (LocallyOfFiniteType (t ≫ affineChart R))
  have : QuasiCompact m := by
    have : QuasiCompact (m ≫ structureMap R) := by
      rw [hm]
      rw [← Spec.map_preimage (j ≫ f)]
      infer_instance
    exact QuasiCompact.of_comp m (structureMap R)
  have : IsSeparated m := IsSeparated.of_comp m (structureMap R)
  have := locallyQuasiFinite_of_etale t
  have : LocallyQuasiFinite m := inferInstanceAs (LocallyQuasiFinite (t ≫ affineChart R))
  exact ⟨A,j,t,c,_,m.toNormalization,m.fromNormalization,hj,ht,h,tj,tc,inferInstance,
    inferInstance,inferInstance,
    Mazur__abelian_quotient_good_reduction_at_five.finite_fromNormalization_over_dvr R m (structureMap R),
    m.toNormalization_fromNormalization⟩
end
end EtalePencil
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
