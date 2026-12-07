import Mathlib.RingTheory.PowerSeries.Inverse
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.TraitJacobian
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFibers
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticMark
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ChartQuotient
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] PicardBaseChange.pbIntegral PicardBaseChange.pbProper PicardBaseChange.pbSmooth
/-- A formal disc with a rational center gives Picard representability over its
coefficient field by restriction along the center. -/
theorem picard_over_field {k : Type u} [Field k] [CharZero k] {C : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    (c : Over.mk (𝟙 _) ⟶ C) :
    ∃ J : AbelianScheme (Spec (.of k)), Nonempty (yonedaGrp.obj J.group ≅ RelativePicard.functor c) := by
  let R := PowerSeries k
  let u := Spec.map (CommRingCat.ofHom (PowerSeries.C (R := k)))
  let v := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := k)))
  have hvu : v ≫ u = 𝟙 _ := by
    dsimp only [u, v]
    rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
    exact CommRingCat.hom_ext PowerSeries.constantCoeff_comp_C
  have : CharZero (IsLocalRing.ResidueField R) := by
    let f := (IsLocalRing.residue R).comp (PowerSeries.C (R := k))
    exact charZero_of_injective_ringHom f.injective
  have : CharZero R := charZero_of_injective_ringHom (PowerSeries.C (R := k)).injective
  have : CharZero (FractionRing R) := charZero_of_injective_ringHom (IsFractionRing.injective R (FractionRing R))
  obtain ⟨J, ⟨e⟩⟩ := TraitJacobian.picard_model (pullSection u c) (FractionRing R)
  let F := RelativePicard.functor c
  have be : Over.map v ⋙ Over.map u ≅ 𝟭 _ :=
    (Over.mapComp v u).symm ≪≫ eqToIso (congrArg Over.map hvu) ≪≫ Over.mapId _
  refine ⟨baseChange v J, ⟨yonedaGroupPullbackIso v J.group ≪≫ ?_⟩⟩
  let h := Functor.isoWhiskerLeft (Over.map v).op (e ≪≫ (PicardBaseChange.functorIso u c).symm)
  let t := (Functor.opComp (Over.map v) (Over.map u)).symm ≪≫ (NatIso.op be.symm) ≪≫ Functor.opId _
  exact h ≪≫ (Functor.associator (Over.map v).op (Over.map u).op F).symm ≪≫
    Functor.isoWhiskerRight t F ≪≫ F.leftUnitor
private theorem iso_of_albanese {S : Scheme} {X : Over S} {x : Over.mk (𝟙 S) ⟶ X}
    {J B : AbelianScheme S} {a : X ⟶ J.group.X} {b : X ⟶ B.group.X}
    (ha : IsAlbanese x J a) (hb : IsAlbanese x B b) :
    ∃ e : J.group ≅ B.group, a ≫ e.hom.hom.hom = b := by
  obtain ⟨f, ⟨hf, hfa⟩, _⟩ := ha.2 B b hb.1
  obtain ⟨g, ⟨hg, hgb⟩, _⟩ := hb.2 J a ha.1
  refine ⟨⟨Grp.homMk f, Grp.homMk g, Grp.hom_ext _ _ ?_, Grp.hom_ext _ _ ?_⟩, hfa⟩
  · exact (ha.2 J a ha.1).unique ⟨inferInstance, by change a ≫ f ≫ g = a; rw [← Category.assoc, hfa, hgb]⟩
      ⟨inferInstance, Category.comp_id _⟩
  · exact (hb.2 B b hb.1).unique ⟨inferInstance, by change b ≫ g ≫ f = b; rw [← Category.assoc, hgb, hfa]⟩
      ⟨inferInstance, Category.comp_id _⟩
variable (p : ℕ) [Fact p.Prime]
private theorem rational_smooth : SmoothOfRelativeDimension 1 (ArithmeticCurve.fiber p ℚ).hom := by
  obtain ⟨d, hd, hs⟩ := ArithmeticCurve.dimension_away p
  exact hs ℚ (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
attribute [local instance] rational_smooth ArithmeticCurve.proper_fiber ArithmeticCurve.integral_generic
/-- The Jacobian specified by the Hecke model represents the degree-zero
Picard functor of the complete rational modular curve. -/
theorem modular_jacobian (M : Model p) :
    Nonempty (yonedaGrp.obj M.J.group ≅ RelativePicard.functor (ArithmeticCurve.sectionOver p ℚ)) := by
  let C := ArithmeticCurve.fiber p ℚ
  let c := ArithmeticCurve.sectionOver p ℚ
  let j := ArithmeticCurve.rationalInclusion p
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have : IsOpenImmersion j.left := ArithmeticCurve.rational_open p
  obtain ⟨J, ⟨e⟩⟩ := picard_over_field c
  obtain ⟨L, hL⟩ := exists_abelClass c
  obtain ⟨a, hpoint, hsurj, hrel⟩ := RelativePicard.exists_abel_map c J e L hL
  have U : IsAlbanese c J a := by
    refine ⟨hpoint, fun B f hf ↦ ?_⟩
    apply Submission.Mazur.abelian_hom_of_geometric_divisor_relations C inferInstance
      inferInstance inferInstance c J B a f hpoint hf hsurj
    exact fun D hD ↦ Submission.Mazur.principal_divisor_sum_in_abelian_variety C B f D (hrel D hD)
  have hc : infinityQ p ≫ j = c := ArithmeticCurve.rational_cusp p
  obtain ⟨g, _⟩ := iso_of_albanese (isAlbanese_on_open (infinityQ p) j a (hc.symm ▸ U)) M.universal
  exact ⟨yonedaGrp.mapIso g.symm ≪≫ e⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
