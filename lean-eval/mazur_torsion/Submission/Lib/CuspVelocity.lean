-- Adapted from: here:o037
import Submission.Lib.CuspTangent
import Submission.Lib.PointedAlbanese
namespace Submission.Lib.CuspVelocity
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspTangent
open scoped PowerSeries
noncomputable section
private abbrev Series := PowerSeries BaseRing
private abbrev D := DualNumber Series
/-- Send a series to its value at q + ε, where ε² = 0. -/
def taylorJet {R : Type*} [CommRing R] : R⟦X⟧ →+* DualNumber (R⟦X⟧) where
  toFun f := ⟨f, derivative (R := R) f⟩
  map_one' := TrivSqZeroExt.ext rfl (derivative (R := R)).map_one_eq_zero
  map_zero' := TrivSqZeroExt.ext rfl (map_zero _)
  map_add' _ _ := TrivSqZeroExt.ext rfl (map_add _ _ _)
  map_mul' f g := TrivSqZeroExt.ext rfl (by
    change derivative (R := R) (f*g) = f * derivative (R := R) g + derivative (R := R) f * g
    rw [(derivative (R := R)).leibniz, smul_eq_mul, smul_eq_mul, mul_comm g])
private abbrev constantJet := TrivSqZeroExt.inlHom Series Series
private abbrev diskBase := constantJet.comp (C (R := BaseRing))
private abbrev disk : Over base := Over.mk (Spec.map (CommRingCat.ofHom diskBase))
private def arc (p : ℕ) (j : Series →+* D) (hj : j.comp C = diskBase) : disk ⟶ chart p :=
  Over.homMk (Spec.map (CommRingCat.ofHom (j.comp (chartAlgebra p).val.toRingHom))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext hj)
private def moving (p : ℕ) := arc p taylorJet (RingHom.ext fun _ =>
  TrivSqZeroExt.ext rfl (derivative_C (R := BaseRing)))
private def stationary (p : ℕ) := arc p constantJet rfl
private abbrev specialize : D →+* BaseRing :=
  constantCoeff.comp (TrivSqZeroExt.fstHom Series Series Series).toRingHom
private def diskZero : Over.mk (𝟙 base) ⟶ disk :=
  Over.homMk (Spec.map (CommRingCat.ofHom specialize)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext constantCoeff_C))
private theorem diskZero_arc (p : ℕ) (j : Series →+* D) (hj) (h : ∀ x, (j x).fst = x) :
    diskZero ≫ arc p j hj = infinity p := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext fun x => congrArg constantCoeff (h (x : Series)))
private theorem local_dual {R : Type*} [CommRing R] [IsLocalRing R] : IsLocalRing (DualNumber R) where
  isUnit_or_isUnit_of_add_one {a b} h := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h)
local instance : IsLocalRing D := local_dual
private theorem local_specialize : IsLocalHom specialize where
  map_nonunit _ ha := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_constantCoeff.mpr ha)
/-- The tangent along the formal cusp arc, translated back to the group identity. -/
def velocityPoint {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) : disk ⟶ J.group.X :=
  (moving p ≫ a) / (stationary p ≫ a)
abbrev origin (J : AbelianScheme base) := η[J.group.X].left (closedPoint BaseRing)
theorem velocity_center {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) :
    (velocityPoint a).left (closedPoint D) = origin J := by
  have : IsLocalHom specialize := local_specialize
  have h : diskZero ≫ velocityPoint a = η[J.group.X] := by
    rw [velocityPoint, GrpObj.comp_div, ← Category.assoc, ← Category.assoc,
      moving, stationary, diskZero_arc p taylorJet _ (fun _ => rfl),
      diskZero_arc p constantJet _ (fun _ => rfl), div_self']
    exact (MonObj.one_eq_one J.group.X).symm
  exact (show diskZero.left (closedPoint BaseRing) = closedPoint D from
    IsLocalRing.comap_closedPoint specialize) ▸ congrArg
      (fun f : Over.mk (𝟙 base) ⟶ J.group.X => f.left (closedPoint BaseRing)) h
private def localValue {R : CommRingCat} [IsLocalRing R] {Y : Scheme} (f : Spec R ⟶ Y)
    (y : Y) (h : f (closedPoint R) = y) : Y.presheaf.stalk y →+* R :=
  h ▸ (Scheme.stalkClosedPointTo f).hom
private theorem localValue_spec {R : CommRingCat} [IsLocalRing R] {Y : Scheme}
    (f : Spec R ⟶ Y) (y : Y) (h : f (closedPoint R) = y) :
    Spec.map (CommRingCat.ofHom (localValue f y h)) ≫ Y.fromSpecStalk y = f := by
  subst y
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk f
/-- Evaluating a germ at the identity on the logarithmic derivative of a chart map. -/
def velocityGerm {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) :
    J.group.X.left.presheaf.stalk (origin J) →+* D :=
  localValue (velocityPoint a).left (origin J) (velocity_center a)
abbrev cuspScalar (p : ℕ) : BaseRing →+* cuspResidueField p :=
  (residue (cuspStalk p)).comp ((algebraMap (chartAlgebra p) (cuspStalk p)).comp
    (algebraMap BaseRing (chartAlgebra p)))
/-- The weight-two q-expansion, in the normalization in which the differential
is written h(q) dq/q. The coefficient of qⁿ is the coefficient of qⁿ⁻¹ dq. -/
def invariantExpansion {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (b : J.group.X.left.presheaf.stalk (origin J)) : PowerSeries (cuspResidueField p) :=
  X * PowerSeries.map (cuspScalar p) ((velocityGerm a b).snd)
theorem invariantExpansion_constant {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (b : J.group.X.left.presheaf.stalk (origin J)) : constantCoeff (invariantExpansion a b) = 0 := by
  simp [invariantExpansion]
/-- The map on stalks at the two marked closed points. -/
def pointedCuspMap {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (ha : infinity p ≫ a = η[J.group.X]) :
    J.group.X.left.presheaf.stalk (origin J) →+* cuspStalk p :=
  let h : a.left (cuspPoint p) = origin J :=
    congrArg (fun s : Over.mk (𝟙 base) ⟶ J.group.X => s.left (closedPoint BaseRing)) ha
  h ▸ (a.left.stalkMap (cuspPoint p)).hom
private theorem spec_map_stalk_at {X Y : Scheme} (f : X ⟶ Y) (x : X) {y : Y}
    (h : f x = y) :
    Spec.map (CommRingCat.ofHom (h ▸ (f.stalkMap x).hom : Y.presheaf.stalk y →+* _)) ≫
      Y.fromSpecStalk y = X.fromSpecStalk x ≫ f := by
  subst y
  exact Scheme.SpecMap_stalkMap_fromSpecStalk _
private abbrev k (p : ℕ) := cuspResidueField p
private abbrev jetBase (p : ℕ) := (TrivSqZeroExt.inlHom (k p) (k p)).comp (cuspScalar p)
private abbrev jetScheme (p : ℕ) : Over base := Over.mk (Spec.map (CommRingCat.ofHom (jetBase p)))
private def dualMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    DualNumber R →+* DualNumber S where
  toFun a := ⟨f a.fst, f a.snd⟩
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' _ _ := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' a b := TrivSqZeroExt.ext (map_mul f _ _) (by
    change f (a.fst*b.snd + a.snd*b.fst) = f a.fst * f b.snd + f a.snd * f b.fst
    simp)
private abbrev atZero (p : ℕ) := dualMap ((cuspScalar p).comp constantCoeff)
private def jetInDisk (p : ℕ) : jetScheme p ⟶ disk :=
  Over.homMk (Spec.map (CommRingCat.ofHom (atZero p))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    refine CommRingCat.hom_ext (RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_)
    · change cuspScalar p (constantCoeff (C r)) = cuspScalar p r
      rw [constantCoeff_C]
    · change cuspScalar p (constantCoeff 0) = 0
      simp)
private abbrev firstJet (p : ℕ) := (firstOrder (cuspScalar p)).comp (chartAlgebra p).val.toRingHom
private theorem atZero_moving (p : ℕ) : (jetInDisk p ≫ moving p).left =
    Spec.map (CommRingCat.ofHom (firstJet p)) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x => TrivSqZeroExt.ext rfl ?_
  change cuspScalar p (constantCoeff (derivative (x : Series))) = cuspScalar p (coeff 1 (x : Series))
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
private theorem atZero_stationary (p : ℕ) : jetInDisk p ≫ stationary p =
    CartesianMonoidalCategory.toUnit (jetScheme p) ≫ infinity p := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x => TrivSqZeroExt.ext rfl ?_
  change cuspScalar p (constantCoeff 0) = 0
  simp
private theorem atZero_velocity {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (ha : infinity p ≫ a = η[J.group.X]) :
    Spec.map (CommRingCat.ofHom (atZero p)) ≫ (velocityPoint a).left =
      Spec.map (CommRingCat.ofHom (firstJet p)) ≫ a.left := by
  have h : jetInDisk p ≫ velocityPoint a = (jetInDisk p ≫ moving p) ≫ a := by
    rw [velocityPoint, GrpObj.comp_div, ← Category.assoc, ← Category.assoc, atZero_stationary,
      Category.assoc (CartesianMonoidalCategory.toUnit _) (infinity p) a, ha, ← Hom.one_def, div_one]
  rw [← atZero_moving]
  exact congrArg (·.left) h
set_option backward.isDefEq.respectTransparency false in
private theorem spec_cuspJet (p : ℕ) :
    Spec.map (CommRingCat.ofHom (cuspJet p)) ≫ (chart p).left.fromSpecStalk (cuspPoint p) =
      Spec.map (CommRingCat.ofHom (firstJet p)) := by
  change Spec.map _ ≫ (Spec (.of (chartAlgebra p))).fromSpecStalk _ = _
  rw [Spec.fromSpecStalk_eq (.of (chartAlgebra p)) (cuspPoint p), ← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext (cuspJet_germ p))
/-- The first coefficient of the logarithmic derivative is the ordinary q-tangent
of a pointed map. -/
theorem invariantExpansion_coeff_one {p : ℕ} {J : AbelianScheme base}
    (a : chart p ⟶ J.group.X) (ha : infinity p ≫ a = η[J.group.X])
    (b : J.group.X.left.presheaf.stalk (origin J)) :
    coeff 1 (invariantExpansion a b) = cuspTangent p (pointedCuspMap a ha b) := by
  have h : (atZero p).comp (velocityGerm a) = (cuspJet p).comp (pointedCuspMap a ha) := by
    apply congrArg (CommRingCat.Hom.hom (R := J.group.X.left.presheaf.stalk (origin J)) (S := .of (DualNumber (k p)))) (a₁ := CommRingCat.ofHom _) (a₂ := CommRingCat.ofHom _)
    apply Spec.map_inj.mp
    apply (cancel_mono (J.group.X.left.fromSpecStalk (origin J))).mp
    change (Spec.map (CommRingCat.ofHom (velocityGerm a) ≫ CommRingCat.ofHom (atZero p))) ≫ _ =
      (Spec.map (CommRingCat.ofHom (pointedCuspMap a ha) ≫ CommRingCat.ofHom (cuspJet p))) ≫ _
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      show Spec.map (CommRingCat.ofHom (velocityGerm a)) ≫ _ = _ from
        localValue_spec (velocityPoint a).left (origin J) (velocity_center a),
      show Spec.map (CommRingCat.ofHom (pointedCuspMap a ha)) ≫ _ = _ from
        spec_map_stalk_at a.left (cuspPoint p) _, ← Category.assoc, spec_cuspJet, atZero_velocity a ha]
    rfl
  rw [invariantExpansion, coeff_succ_X_mul, coeff_map, coeff_zero_eq_constantCoeff_apply]
  exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun h b)
theorem velocityPoint_comp {p : ℕ} {J A : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (π : J.group.X ⟶ A.group.X) [IsMonHom π] :
    velocityPoint (a ≫ π) = velocityPoint a ≫ π := by
  simp only [velocityPoint, GrpObj.div_comp, Category.assoc]
/-- The map on local rings at the origins of a homomorphism of abelian schemes. -/
def originMap {J A : AbelianScheme base} (π : J.group.X ⟶ A.group.X) [IsMonHom π] :
    A.group.X.left.presheaf.stalk (origin A) →+* J.group.X.left.presheaf.stalk (origin J) :=
  let h : π.left (origin J) = origin A :=
    congrArg (fun s : Over.mk (𝟙 base) ⟶ A.group.X => s.left (closedPoint BaseRing)) (IsMonHom.one_hom π)
  h ▸ (π.left.stalkMap (origin J)).hom
theorem invariantExpansion_comp {p : ℕ} {J A : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (π : J.group.X ⟶ A.group.X) [IsMonHom π] (b : A.group.X.left.presheaf.stalk (origin A)) :
    invariantExpansion (a ≫ π) b = invariantExpansion a (originMap π b) := by
  have h : velocityGerm (a ≫ π) = (velocityGerm a).comp (originMap π) := by
    apply congrArg (CommRingCat.Hom.hom (R := A.group.X.left.presheaf.stalk (origin A)) (S := .of D))
      (a₁ := CommRingCat.ofHom _) (a₂ := CommRingCat.ofHom _)
    apply Spec.map_inj.mp
    apply (cancel_mono (A.group.X.left.fromSpecStalk (origin A))).mp
    change _ = Spec.map (CommRingCat.ofHom (originMap π) ≫ CommRingCat.ofHom (velocityGerm a)) ≫ _
    rw [Spec.map_comp, Category.assoc, show Spec.map (CommRingCat.ofHom (originMap π)) ≫ _ = _ from
      spec_map_stalk_at π.left (origin J) _, ← Category.assoc,
      show Spec.map (CommRingCat.ofHom (velocityGerm a)) ≫ _ = _ from
        localValue_spec (velocityPoint a).left (origin J) (velocity_center a)]
    exact (localValue_spec (velocityPoint (a ≫ π)).left (origin A) (velocity_center (a ≫ π))).trans
      (congrArg (·.left) (velocityPoint_comp a π))
  change X * PowerSeries.map _ ((velocityGerm (a ≫ π) b).snd) = _
  rw [h]
  rfl
end
end Submission.Lib.CuspVelocity
