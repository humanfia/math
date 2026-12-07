import Submission.Lib.HeckeCuspDisk.JetProduct
import Submission.Lib.HeckeCuspDisk.Substitution
namespace Submission.Lib.HeckeCuspDisk
open AlgebraicGeometry CategoryTheory MonObj PowerSeries
open scoped PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspVelocity
noncomputable section
variable {K : Type} [CommRing K] (e : BaseRing →+* K)
abbrev diskBaseMap := (C (R := K)).comp e
/-- The cusp point of the chart with parameter q=ξ z^k. -/
def branchArc (p k : ℕ) (hk : k ≠ 0) (ξ : K) :
    testScheme (diskBaseMap e) ⟶ chart p :=
  testMap ((branch e k hk ξ).comp (chartAlgebra p).val.toRingHom)
    (RingHom.ext (branch_C e k hk ξ))
private abbrev eulerArrow : dualTest (diskBaseMap e) ⟶ testScheme (diskBaseMap e) :=
  testMap eulerJet (RingHom.ext fun r => TrivSqZeroExt.ext rfl (by
    change X * derivative (C (e r)) = 0
    rw [derivative_C, mul_zero]))
private abbrev staticArrow : dualTest (diskBaseMap e) ⟶ testScheme (diskBaseMap e) :=
  testMap (TrivSqZeroExt.inlHom K⟦X⟧ K⟦X⟧) rfl
/-- The Euler derivative of a formal point, translated to the identity. -/
private def eulerVelocity {J : AbelianScheme base} (f : testScheme (diskBaseMap e) ⟶ J.group.X) :
    dualTest (diskBaseMap e) ⟶ J.group.X :=
  (eulerArrow e ≫ f) / (staticArrow e ≫ f)
private theorem eulerVelocity_reduced {J : AbelianScheme base}
    (f : testScheme (diskBaseMap e) ⟶ J.group.X) :
    directionMap (diskBaseMap e) (0 : K⟦X⟧ →ₗ[K⟦X⟧] K⟦X⟧) ≫ eulerVelocity e f = 1 := by
  rw [eulerVelocity, GrpObj.comp_div, ← Category.assoc, ← Category.assoc]
  apply div_eq_one.mpr
  congr 1
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  refine RingHom.ext fun g => TrivSqZeroExt.ext ?_ ?_
  · exact (TrivSqZeroExt.fst_map _ _).trans (TrivSqZeroExt.fst_map _ _).symm
  · exact (TrivSqZeroExt.snd_map _ _).trans (TrivSqZeroExt.snd_map _ _).symm
private abbrev seriesJet (k : ℕ) (hk : k ≠ 0) (ξ : K) :=
  weightedJet (branch e k hk ξ) (C (k : K) * branch e k hk ξ X)
private abbrev jetPullback (k : ℕ) (hk : k ≠ 0) (ξ : K) :
    dualTest (diskBaseMap e) ⟶ dualTest (C (R := BaseRing)) :=
  testMap (seriesJet e k hk ξ) (RingHom.ext fun r => TrivSqZeroExt.ext
    (branch_C e k hk ξ r) (by change _ * branch e k hk ξ 0 = 0; rw [map_zero, mul_zero]))
private theorem branch_velocity {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (k : ℕ) (hk : k ≠ 0) (ξ : K) :
    eulerVelocity e (branchArc e p k hk ξ ≫ a) = jetPullback e k hk ξ ≫ velocityPoint a := by
  delta eulerVelocity velocityPoint
  rw [GrpObj.comp_div, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 2
  · apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext fun g =>
      RingHom.congr_fun (eulerJet_branch e k hk ξ) g.val)
  · apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
    apply CommRingCat.hom_ext
    refine RingHom.ext fun g => TrivSqZeroExt.ext rfl ?_
    change 0 = _ * branch e k hk ξ 0
    rw [map_zero, mul_zero]
private theorem velocityGerm_spec {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) :
    Spec.map (CommRingCat.ofHom (velocityGerm a)) ≫ J.group.X.left.fromSpecStalk (origin J) =
      (velocityPoint a).left := by
  let : IsLocalRing (DualNumber BaseRing⟦X⟧) := {
    isUnit_or_isUnit_of_add_one := fun h =>
      (IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h)).imp
        TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr }
  have spec {R : CommRingCat} [IsLocalRing R] {Y : Scheme} (f : Spec R ⟶ Y)
      {y : Y} (h : f (IsLocalRing.closedPoint R) = y) :
      Spec.map (CommRingCat.ofHom (h ▸ (Scheme.stalkClosedPointTo f).hom :
        Y.presheaf.stalk y →+* R)) ≫ Y.fromSpecStalk y = f := by
    subst y
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk f
  exact spec (velocityPoint a).left (velocity_center a)
private def branchGerm {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (k : ℕ) (hk : k ≠ 0) (ξ : K) :=
  (seriesJet e k hk ξ).comp (velocityGerm a)
private theorem branchGerm_spec {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (k : ℕ) (hk : k ≠ 0) (ξ : K) :
    Spec.map (CommRingCat.ofHom (branchGerm e a k hk ξ)) ≫ J.group.X.left.fromSpecStalk (origin J) =
      (eulerVelocity e (branchArc e p k hk ξ ≫ a)).left := by
  change Spec.map (CommRingCat.ofHom (velocityGerm a) ≫ CommRingCat.ofHom _) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, velocityGerm_spec, branch_velocity]
  rfl
private theorem branchGerm_snd {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (k : ℕ) (hk : k ≠ 0) (ξ : K) (u : J.group.X.left.presheaf.stalk (origin J)) :
    (branchGerm e a k hk ξ u).snd = C (k : K) * branch e k hk ξ (integralExpansion a u) := by
  change (_ * _) * _ = _ * branch e k hk ξ (X * _)
  rw [map_mul, _root_.mul_assoc]
/-- A trace identity of chart points gives the corresponding trace identity of
invariant differentials over the coefficient ring, before any residue reduction. -/
theorem integralExpansion_of_disk_trace [IsLocalRing K] {p : ℕ} {J : AbelianScheme base}
    (a f : chart p ⟶ J.group.X) {I : Type} [Fintype I]
    (n : ℕ) (hn : n ≠ 0) (k : I → ℕ) (hk : ∀ i, k i ≠ 0) (ξ : I → K)
    (traceEq : letI := J.commutative
      branchArc e p n hn 1 ≫ f = ∏ i, branchArc e p (k i) (hk i) (ξ i) ≫ a)
    (u : J.group.X.left.presheaf.stalk (origin J)) :
    C (n : K) * branch e n hn 1 (integralExpansion f u) =
      ∑ i, C (k i : K) * branch e (k i) (hk i) (ξ i) (integralExpansion a u) := by
  let := J.commutative
  let P i := branchArc e p (k i) (hk i) (ξ i) ≫ a
  have hvel : eulerVelocity e (branchArc e p n hn 1 ≫ f) = ∏ i, eulerVelocity e (P i) := by
    rw [traceEq, eulerVelocity, comp_prod_points, comp_prod_points, ← Finset.prod_div_distrib]
    rfl
  simpa only [branchGerm_snd] using
    snd_product (diskBaseMap e) J.group.X (origin J) (fun i => eulerVelocity e (P i))
      (fun i => eulerVelocity_reduced e (P i)) (fun i => branchGerm e a (k i) (hk i) (ξ i))
      (fun i => branchGerm_spec e a (k i) (hk i) (ξ i)) (branchGerm e f n hn 1)
      ((branchGerm_spec e f n hn 1).trans (congrArg (·.left) hvel)) u
end
end Submission.Lib.HeckeCuspDisk
