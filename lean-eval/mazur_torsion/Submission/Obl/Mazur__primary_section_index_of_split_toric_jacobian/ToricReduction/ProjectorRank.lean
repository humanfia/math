import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SpecializedImage
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricDescent
import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Smooth
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj GrpObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Mazur__abelian_prime_torsion_simple_quotient Mazur__abelian_hom_connected_finite_factor
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AbelianScheme.commutative AbelianScheme.smooth AbelianScheme.connected
variable {R F : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    {A B : AbelianScheme baseQ} (N : MarkedModel R F A)
    {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (T : TorusComponent ((Over.pullback (toResidue R)).mapGrp.obj N.group) L)
private theorem joint_rank (E C : Module.End ℤ L) {m : ℕ} (hm : m ≠ 0) (hs : E+C = (m : Module.End ℤ L)) :
    Module.finrank ℤ L ≤ Module.finrank ℤ E.range + Module.finrank ℤ C.range := by
  let i := E.rangeRestrict.prod C.rangeRestrict
  have inj : Function.Injective i := by
    intro x y he
    have h₁ : E x = E y := congrArg (fun z : E.range × C.range ↦ z.1.val) he
    have h₂ : C x = C y := congrArg (fun z : E.range × C.range ↦ z.2.val) he
    have he' : (E+C) x = (E+C) y := congrArg₂ (· + ·) h₁ h₂
    rw [hs] at he'
    apply smul_right_injective L (Int.natCast_ne_zero.mpr hm)
    simpa only [Nat.cast_smul_eq_nsmul,natCast_apply_eq_smul] using he'
  simpa only [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj
/-- The dimension of an abelian quotient is the rank of the projector on the
special torus of the source. The denominator of the projector may have any prime divisors. -/
theorem dimension_of_projector (q : A.group ⟶ B.group) [Surjective q.hom.hom.left]
    (v : B.group ⟶ A.group) {m : ℕ} (hm : m ≠ 0)
    (ret : v.hom.hom ≫ q.hom.hom = (𝟙 B.group.X : _ ⟶ _)^m) :
    SmoothOfRelativeDimension (Module.finrank ℤ (RealizedAction.operator N T (q ≫ v)).range) B.group.X.hom := by
  have := GeometricallyConnected.connectedSpace A.group.X.hom A.group.X.hom.isOpenMap
  have := GeometricallyConnected.connectedSpace B.group.X.hom B.group.X.hom.isOpenMap
  have := smooth_surjection q
  obtain ⟨d,hd⟩ := exists_smooth_relative_dimension B.group.X.hom
  obtain ⟨e,he⟩ := exists_smooth_relative_dimension q.hom.hom.left
  have total := dimension_of_toric_model N T
  have dim := smoothOfRelativeDimension_comp e d q.hom.hom.left B.group.X.hom
  rw [q.hom.hom.w] at dim
  have : Nonempty A.group.X.left := ⟨(η[A.group.X]).left (closedPoint ℚ)⟩
  have sum := smooth_dimension_unique A.group.X.hom dim total
  let f := q ≫ v
  let c := (𝟙 A.group : _ ⟶ _)^m / f
  let E := RealizedAction.operator N T f
  let C := RealizedAction.operator N T c
  have leE : Module.finrank ℤ E.range ≤ d := operator_rank_le N T f B.group.X hd q.hom.hom v.hom.hom rfl
  have hzero : c.hom.hom ≫ q.hom.hom = 1 := by
    dsimp only [c, f]
    simp only [Grp.Hom.hom_hom_div,Grp.Hom.hom_pow,Mon.Hom.hom_pow]
    change ((𝟙 A.group.X : _ ⟶ _)^m / (q.hom.hom ≫ v.hom.hom)) ≫ q.hom.hom = 1
    rw [div_comp,pow_comp,Category.id_comp,Category.assoc,ret,comp_pow,Category.comp_id,div_self']
  let z := η[B.group.X]
  let Z := Over.mk (pullback.snd q.hom.hom.left z.left)
  have ca : c.hom.hom.left ≫ q.hom.hom.left = A.group.X.hom ≫ z.left :=
    congrArg (fun t : A.group.X ⟶ B.group.X ↦ t.left) hzero
  let a : A.group.X ⟶ Z := Over.homMk (pullback.lift c.hom.hom.left A.group.X.hom ca) (pullback.lift_snd ..)
  let b : Z ⟶ A.group.X := Over.homMk (pullback.fst q.hom.hom.left z.left) (by
    change pullback.fst _ _ ≫ A.group.X.hom = pullback.snd _ _
    rw [← q.hom.hom.w,pullback.condition_assoc,z.w]
    exact Category.comp_id _)
  have hdZ : SmoothOfRelativeDimension e Z.hom := inferInstanceAs (SmoothOfRelativeDimension e (pullback.snd _ _))
  have leC : Module.finrank ℤ C.range ≤ e := operator_rank_le N T c Z hdZ a b (Over.OverMorphism.ext (pullback.lift_fst ..))
  have add : E+C = (m : Module.End ℤ L) := by
    rw [← RealizedAction.operator_power N T m]
    apply Eq.symm
    apply RealizedAction.operator_add
    dsimp only [c]
    rw [Grp.Hom.hom_hom_div]
    exact (mul_div_cancel _ _).symm
  have joint := joint_rank E C hm add
  have eqd : Module.finrank ℤ E.range = d := by omega
  exact eqd.symm ▸ hd
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
