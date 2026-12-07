import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DiskSpecialization
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SpecialFiberEquation
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodDiskEquation
open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory MonObj PowerSeries
open Submission.Lib.GeometricDivisors Submission.Lib.PointedAlbanese Submission.Lib.AbelSum
open Submission.Lib.HeckeCuspDisk Submission.Lib.PrimeModularPolynomial
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
open scoped PowerSeries CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R k : Type} [CommRing R] [CommRing k]
abbrev sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)
abbrev parameter (k : Type) [CommRing k] := testScheme (C (R := k))
private theorem over_coeff (red : R →+* k) : sp (C (R := k)) ≫ sp red = sp ((C (R := k)).comp red) :=
  (Spec.map_comp (CommRingCat.ofHom red) (CommRingCat.ofHom (C (R := k)))).symm
/-- A point of an integral scheme with residue power series coordinates,
viewed as a point of its special fiber. -/
def up (red : R →+* k) {X : Over (Spec (.of R))}
    (x : DiskSpecialization.disk red ⟶ X) : parameter k ⟶ (Over.pullback (sp red)).obj X :=
  (PointTransport.projectedPoints (sp red) (sp (C (R := k))) _ (over_coeff red) X).symm x
theorem up_fst (red : R →+* k) {X : Over (Spec (.of R))} (x : DiskSpecialization.disk red ⟶ X) :
    (up red x).left ≫ pullback.fst X.hom (sp red) = x.left := pullback.lift_fst ..
private theorem ext_fst (red : R →+* k) {X : Over (Spec (.of R))}
    {x y : parameter k ⟶ (Over.pullback (sp red)).obj X}
    (h : x.left ≫ pullback.fst X.hom (sp red) = y.left ≫ pullback.fst X.hom (sp red)) : x = y :=
  Over.OverMorphism.ext (pullback.hom_ext h (x.w.trans y.w.symm))
theorem up_comp {red : R →+* k} {X Y : Over (Spec (.of R))} (x : DiskSpecialization.disk red ⟶ X)
    (f : X ⟶ Y) : up red (x ≫ f) = up red x ≫ (Over.pullback (sp red)).map f := by
  apply ext_fst
  rw [up_fst, Over.comp_left, Over.comp_left, Category.assoc,
    show ((Over.pullback (sp red)).map f).left ≫ _ = _ from pullback.lift_fst ..,
    ← Category.assoc,up_fst]
def point (red : R →+* k) {X : Over (Spec (.of R))} (x : parameter R ⟶ X) :
    parameter k ⟶ (Over.pullback (sp red)).obj X :=
  up red (DiskSpecialization.arc red 1 one_ne_zero 1 ≫ x)
theorem point_comp {red : R →+* k} {X Y : Over (Spec (.of R))} (x : parameter R ⟶ X)
    (f : X ⟶ Y) : point red (x ≫ f) = point red x ≫ (Over.pullback (sp red)).map f := by
  rw [point,← Category.assoc,up_comp]; rfl
variable (r : ℕ) [Fact r.Prime]
local instance : ExpChar (ZMod r)⟦X⟧ r := by
  have : CharP (ZMod r)⟦X⟧ r := charP_of_injective_algebraMap' (ZMod r) r
  exact .prime Fact.out
private def diskFrob (n : ℕ) : testScheme (C (R := ZMod r)) ⟶ testScheme (C (R := ZMod r)) :=
  testMap (iterateFrobenius (ZMod r)⟦X⟧ r n) (RingHom.ext fun x ↦ by
    change (C x) ^ r ^ n = C x
    rw [← map_pow]
    exact congrArg C (by simpa only [ZMod.card] using FiniteField.pow_card_pow n x))
private theorem branch_frob (e : R →+* ZMod r) (n : ℕ) (a : R⟦X⟧) :
    (branch e 1 one_ne_zero 1 a) ^ r ^ n = branch e (r^n) (pow_ne_zero _ (NeZero.ne r)) 1 a := by
  have h := PowerSeries.map_iterateFrobenius_expand r (NeZero.ne r) (PowerSeries.map e a) n
  have eq : iterateFrobenius (ZMod r) r n = RingHom.id _ := RingHom.ext fun x ↦ by
    change x ^ r ^ n = x
    simpa only [ZMod.card] using FiniteField.pow_card_pow n x
  rw [eq, PowerSeries.map_id] at h
  simpa only [branch, RingHom.comp_apply, PowerSeries.expand_one, PowerSeries.rescale_one, RingHom.id_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.coe_id, id_eq] using h.symm
private theorem diskFrob_one : SchemeFrobenius.map (testScheme (C (R := ZMod r))) = diskFrob r 1 := by
  apply Over.OverMorphism.ext
  rw [SchemeFrobenius.spec_left (ZMod r)⟦X⟧]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x ↦ by change x ^ Fintype.card (ZMod r) = x ^ r ^ 1; rw [ZMod.card, pow_one]
private theorem diskFrob_two :
    SchemeFrobenius.map (testScheme (C (R := ZMod r))) ≫ SchemeFrobenius.map (testScheme (C (R := ZMod r))) =
      diskFrob r 2 := by
  rw [diskFrob_one]
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  exact (iterateFrobenius_add (ZMod r)⟦X⟧ r 1 1).symm
private theorem point_iterate (red : R →+* ZMod r) {X : Over (Spec (.of R))}
    (x : parameter R ⟶ X) (n : ℕ) :
    diskFrob r n ≫ point red x =
      up red (DiskSpecialization.arc red (r^n) (pow_ne_zero _ (NeZero.ne r)) 1 ≫ x) := by
  apply ext_fst
  rw [Over.comp_left, Category.assoc, show (point red x).left ≫ _ = _ from up_fst ..,up_fst]
  change Spec.map _ ≫ Spec.map _ ≫ x.left = Spec.map _ ≫ x.left
  rw [← Category.assoc,← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact RingHom.ext (branch_frob r red n)
variable {r}
/-- The characteristic-zero trace on the ramified complex disk in the
two explicit rows indexed by Z/r and its complementary branch. -/
def Trace [Algebra R ℚ] (r : ℕ) [Fact r.Prime] {G : Over (Spec (.of R))}
    [MonObj G] [IsCommMonObj G] (a b : parameter R ⟶ G) : Prop :=
  let i := (algebraMap ℚ ℂ).comp (algebraMap R ℚ)
  DiskSpecialization.arc i r (NeZero.ne r) 1 ≫ b =
    (∏ j : ZMod r, DiskSpecialization.arc i 1 one_ne_zero (zetaM r ^ j.val) ≫ a) *
        (DiskSpecialization.arc i (r^2) (pow_ne_zero _ (NeZero.ne r)) 1 ≫ a)
/-- The special-fiber trace identity on its actual formal disk. -/
theorem on_disk [Algebra R ℚ] (hi : Function.Injective (algebraMap R ℚ)) (red : R →+* ZMod r)
    {J : AbelianScheme (Spec (.of R))} (a b : parameter R ⟶ J.group.X)
    (h : letI := J.commutative; Trace r a b) :
    let B := baseChange (sp red) J
    let φ := SchemeFrobenius.map (parameter (ZMod r))
    φ ≫ point red b = (point red a : _ ⟶ B.group.X)^r * (φ ≫ φ ≫ point red a) := by
  let := J.commutative
  have := J.proper
  let A := PointTransport.projectedGroup (sp red) (sp (C (R := ZMod r))) _ (over_coeff red) J.group.X
  have e := congrArg A.symm (DiskSpecialization.specialize hi r red a b h)
  rw [map_mul,map_pow] at e
  dsimp only
  rw [← Category.assoc (SchemeFrobenius.map _) (SchemeFrobenius.map _) (point red a),
    diskFrob_two r,diskFrob_one r,point_iterate,point_iterate]
  simp only [pow_one]
  exact e
private theorem detect_on_open {k : Type} [Field k] {U C : Over (Spec (.of k))}
    [IsReduced C.left] {J : AbelianScheme (Spec (.of k))}
    (j : U ⟶ C) [IsDominant j.left] (a : C ⟶ J.group.X)
    (n : ℕ) [IsDominant (sumMap J a n).left] (s t : J.group ⟶ J.group)
    (h : (j ≫ a) ≫ s.hom.hom = (j ≫ a) ≫ t.hom.hom) : s.hom.hom = t.hom.hom := by
  have := J.proper
  have := Lib.AbelianRigidity.geometricallyIntegral_abelianScheme J
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.group.X.hom
  have he : a ≫ s.hom.hom = a ≫ t.hom.hom :=
    Lib.SmoothCurveExtension.restrict_injective j (by simpa only [Category.assoc] using h)
  apply Lib.SmoothCurveExtension.restrict_injective (sumMap J a n)
  exact ((sumMap_comp J J a s.hom.hom n).trans (congrArg (sumMap J · n) he)).trans
    (sumMap_comp J J a t.hom.hom n).symm
/-- An equation on a dense open of a curve passes to the entire target
as soon as an ordered sum of the curve map is dominant. -/
theorem of_generating_curve {k : Type} [Field k] [Fintype k] {U C : Over (Spec (.of k))}
    [IsReduced C.left] (J : AbelianScheme (Spec (.of k)))
    (j : U ⟶ C) [IsDominant j.left] (a : C ⟶ J.group.X) (n : ℕ)
    [IsDominant (sumMap J a n).left] (T : J.group ⟶ J.group) (r : ℕ)
    (h : SchemeFrobenius.map U ≫ (j ≫ a) ≫ T.hom.hom =
       ((j ≫ a) ^ r) * (SchemeFrobenius.map U ≫ SchemeFrobenius.map U ≫ (j ≫ a))) :
    SchemeFrobenius.map J.group.X ≫ T.hom.hom =
      (𝟙 J.group.X) ^ r * (SchemeFrobenius.map J.group.X ≫ SchemeFrobenius.map J.group.X) := by
  let := J.commutative
  have := SchemeFrobenius.isMonHom_map J.group.X
  let φ : J.group ⟶ J.group := Grp.homMk (SchemeFrobenius.map J.group.X)
  let e := j ≫ a
  have h₁ : e ≫ φ.hom.hom = SchemeFrobenius.map U ≫ e := (SchemeFrobenius.natural e).symm
  have h₂ : e ≫ φ.hom.hom ≫ φ.hom.hom = SchemeFrobenius.map U ≫ SchemeFrobenius.map U ≫ e := by
    rw [← Category.assoc, h₁, Category.assoc, h₁]
  let s := φ ≫ T
  let t := (𝟙 J.group) ^ r * (φ ≫ φ)
  have ht : t.hom.hom = (𝟙 J.group.X) ^ r * (φ.hom.hom ≫ φ.hom.hom) := by
    simp only [t, Grp.Hom.hom_mul, Mon.Hom.hom_mul, Grp.Hom.hom_pow, Mon.Hom.hom_pow]
    rfl
  refine (detect_on_open j a n s t ?_).trans ht
  rw [ht]
  change e ≫ φ.hom.hom ≫ T.hom.hom = e ≫ ((𝟙 J.group.X) ^ r * (φ.hom.hom ≫ φ.hom.hom))
  rw [comp_mul, comp_pow, Category.comp_id, h₂, ← Category.assoc, h₁, Category.assoc]
  exact h
/-- An integral Abel map with a dominant reduced cusp disk and a generating
sum satisfies the Eichler–Shimura equation on the whole Jacobian. -/
theorem equation [Algebra R ℚ] (hi : Function.Injective (algebraMap R ℚ)) (red : R →+* ZMod r)
    {X : Over (Spec (.of R))} (u : parameter R ⟶ X) (J : AbelianScheme (Spec (.of R)))
    (a : X ⟶ J.group.X) (T : J.group ⟶ J.group)
    [IsReduced ((Over.pullback (sp red)).obj X).left] [IsDominant (point red u).left]
    (n : ℕ) [IsDominant (sumMap (baseChange (sp red) J) ((Over.pullback (sp red)).map a) n).left]
    (h : letI := J.commutative; Trace r (u ≫ a) ((u ≫ a) ≫ T.hom.hom)) :
    SpecialFiberEquation.Equation (sp red) J T := by
  let F := Over.pullback (sp red)
  let B := baseChange (sp red) J
  apply of_generating_curve B (point red u) (F.map a) n (F.mapGrp.map T) r
  have e := on_disk hi red (u ≫ a) ((u ≫ a) ≫ T.hom.hom) h
  simp only [point_comp,Functor.map_comp,Category.assoc] at e
  simp only [Category.assoc]
  exact e
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodDiskEquation
