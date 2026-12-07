import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SquareIdentity
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.CofiniteHecke
import Submission.Lib.PrimaryHeckeDescent
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.HeckeCube
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.CurvePicard Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.GeometricDivisors Submission.Lib.PrimaryHeckeDescent
open Mazur__exists_primary_hecke_quotient_with_kernel_flag
open ArithmeticCurve MarkedHeckeOperator
open Mazur__curve_picard_model_on_geometric_divisors_at_five FrameSections HilbertChart
open scoped PrimeTrait
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem generic_cube {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero R] [Algebra R ℚ] [IsFractionRing R ℚ] [PerfectField (IsLocalRing.ResidueField R)]
    (C : Over (Spec (.of R))) [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Over.mk (𝟙 _) ⟶ C) :
    ∃ X : Cube.Variety ℚ, Cube.Property X ∧ X.X = (Over.pullback generic).obj C := by
  let v := generic (R := R)
  let Y := (Over.pullback v).obj C
  let y := pullSection v c
  have : SmoothOfRelativeDimension 1 Y.hom := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd C.hom v))
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.snd C.hom v))
  have : GeometricallyIntegral Y.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd C.hom v))
  let X : Cube.Variety ℚ := ⟨Y,y,inferInstance,SmoothOfRelativeDimension.smooth 1 Y.hom,inferInstance⟩
  obtain ⟨q,hqf,hqflat,hq,_⟩ := FlatPencil.exists_finite_flat C.hom c.left c.w ℚ
  obtain ⟨P,_⟩ := exists_cover_with_left q hq
  let PQ : PencilCover Y.hom := P.baseChange (IsPullback.of_hasPullback C.hom v)
  obtain ⟨J,⟨e⟩⟩ := TraitJacobian.picard_model c ℚ
  let B := baseChange v J
  let eQ : yonedaGrp.obj B.group ≅ RelativePicard.functor y :=
    yonedaGroupPullbackIso v J.group ≪≫ Functor.isoWhiskerLeft _ e ≪≫ PicardBaseChange.functorIso v c
  exact ⟨X,Cube.curve X PQ B eQ,rfl⟩
private def shift (A : AbelianScheme baseQ) (s : 𝟙_ _ ⟶ A.group.X) : A.group.X ≅ A.group.X where
  hom := (𝟙 A.group.X : A.group.X ⟶ A.group.X) / (toUnit A.group.X ≫ s)
  inv := (𝟙 A.group.X : A.group.X ⟶ A.group.X) * (toUnit A.group.X ≫ s)
  hom_inv_id := by simp only [comp_mul,Category.comp_id,comp_toUnit_assoc,div_mul_cancel]
  inv_hom_id := by simp only [GrpObj.comp_div,Category.comp_id,comp_toUnit_assoc,mul_div_cancel_right]
theorem dominating {p : ℕ} (hp : p.Prime) (M : Model p) (D : FieldFactor M) :
    ∃ (X : Cube.Variety ℚ) (i : X.X ⟶ D.A.group.X),
      Cube.Property X ∧ X.point ≫ i = η[D.A.group.X] ∧ Surjective i.left := by
  let := Fact.mk hp
  obtain ⟨d,hd,hgeom⟩ := good_model p
  obtain ⟨r,hr,hrp⟩ := Nat.exists_infinite_primes (d.natAbs.primeFactors.sup id + 1)
  let := Fact.mk hrp
  let R := PrimeTrait.O r
  have : CharZero R := (algebraMap R ℚ).charZero
  have hu : IsUnit (d : R) := PrimeTrait.unit_away r hd fun h ↦
    (Nat.not_succ_le_self _) (hr.trans (Finset.le_sup (f := id) h))
  obtain ⟨_,_,_⟩ := hgeom R hu
  let v := generic (R := R)
  let C := fiber p R
  let c := sectionOver p R
  let Y := (Over.pullback v).obj C
  let j := genericInclusionOver p v
  have : IsOpenImmersion j.left := generic_open p v
  obtain ⟨V,hV,hY⟩ := generic_cube C c
  obtain ⟨J,a,e,_,n,hn⟩ := marked_abel M j c (generic_cusp p v)
  let b := Lib.AbelSum.sumMap (baseChange v J) ((Over.pullback v).map a) n
  have : Surjective b.left := hn v
  let z (T : Over baseQ) := Mazur__pointed_curve_smooth_abel_sum.Power T n
  let u : (V.power n).X ⟶ D.A.group.X := (eqToIso (congrArg z hY)).hom ≫ b ≫ e.hom.hom.hom ≫ D.q.hom.hom
  have : IsIso e.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget _ ⋙ Over.forget baseQ).mapIso e).hom))
  have : IsIso (eqToIso (congrArg z hY)).hom.left :=
    inferInstanceAs (IsIso (((Over.forget baseQ).mapIso (eqToIso (congrArg z hY))).hom))
  have := D.onto
  have : Surjective u.left := inferInstanceAs (Surjective
    ((eqToIso (congrArg z hY)).hom.left ≫ b.left ≫ e.hom.hom.hom.left ≫ D.q.hom.hom.left))
  let s := (V.power n).point ≫ u
  let i := u ≫ (shift D.A s).hom
  refine ⟨V.power n,i,Cube.power V hV n,?_,inferInstanceAs (Surjective (u.left ≫ (shift D.A s).hom.left))⟩
  change (V.power n).point ≫ u ≫ ((𝟙 D.A.group.X : D.A.group.X ⟶ D.A.group.X) / (toUnit _ ≫ s)) = _
  rw [← Category.assoc,GrpObj.comp_div,Category.comp_id,comp_toUnit_assoc]
  have hs : toUnit (𝟙_ (Over baseQ)) = 𝟙 _ := Subsingleton.elim _ _
  simpa only [s,hs,Category.id_comp,div_self'] using (one_eq_one D.A.group.X).symm
theorem square {p : ℕ} (hp : p.Prime) (M : Model p) (D : FieldFactor M)
    (L : Picard.Group D.A.group.X.left) (hL : SquareIdentity.Symmetric D.A L) :
    ∃ n : ℕ, 0 < n ∧ System.SquareLaw D.A (L^n) := by
  obtain ⟨X,i,hX,hi,hs⟩ := dominating hp M D
  exact SquareIdentity.of_dominating D.A L X hX i hi hL
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.HeckeCube
