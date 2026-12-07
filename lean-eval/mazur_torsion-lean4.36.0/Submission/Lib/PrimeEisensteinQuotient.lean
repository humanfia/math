-- Adapted from: here:o087
import Submission.Lib.CuspidalTorsion
import Submission.Lib.HeckeCuspDisk
import Submission.Lib.PrimeEisensteinQuotient.Ideal
namespace Submission.Lib.PrimeEisensteinQuotient
open AlgebraicGeometry CategoryTheory MonObj PowerSeries
open Submission.Lib.HeckeCuspDisk Submission.Lib.ModularCuspChart
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.PointedAlbanese
open Submission.Lib.GeometricDivisors
noncomputable section
abbrev baseQ := Spec (.of ℚ)
abbrev chartQ (p : ℕ) := (Over.pullback genericInclusion).obj (chart p)
abbrev infinityQ (p : ℕ) := pullSection genericInclusion (infinity p)
private abbrev diskQ := testScheme ((C (R := ℂ)).comp (Rat.castHom ℂ))
/-- View one of the complex Hecke cusp arcs as a point of the rational chart. -/
def genericArc {p : ℕ} (a : testScheme (diskBaseMap complexEmbedding) ⟶ chart p) :
    diskQ ⟶ chartQ p :=
  (Over.mapPullbackAdj genericInclusion).homEquiv diskQ (chart p) (Over.homMk a.left (by
    refine a.w.trans ?_
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl))
/-- The graph of `T_r` on an Abel map or on a map to any modular quotient.
The source has parameter `q=z^r`. The branches are the upper triangular
representatives of the prime-level correspondence. -/
def IsHeckeTrace {p : ℕ} {A : AbelianScheme baseQ} (a : chartQ p ⟶ A.group.X)
    (r : ℕ) (hr : r.Prime) (t : A.group ⟶ A.group) : Prop :=
  letI := A.commutative
  genericArc (sourceArc p r hr.pos) ≫ a ≫ t.hom.hom =
    ∏ i : Index p r, genericArc (targetArc i) ≫ a
/-- The geometric points in additive notation for the action of the Hecke ring. -/
def geometricGroup (A : AbelianScheme baseQ) : AddCommGrpCat :=
  letI := A.commutative
  AddCommGrpCat.of (Additive (Points A.group.X))
/-- Postcomposition by a scheme-theoretic group homomorphism. -/
def onPoints {A B : AbelianScheme baseQ} (h : A.group ⟶ B.group) :
    geometricGroup A →+ geometricGroup B :=
  (IsMonHom.monoidHom h.hom.hom (Over.mk (geometricPoint ℚ))).toAdditive
/-- A presentation of the actual Hecke algebra of the prime-level Jacobian.
The pointed universal property specifies the Jacobian. The trace identities
fix the prime operators, and faithful generation fixes their integral ring. -/
structure Model (p : ℕ) where
  J : AbelianScheme baseQ
  abel : chartQ p ⟶ J.group.X
  universal : IsAlbanese (infinityQ p) J abel
  T : Type
  [ring : CommRing T]
  op : ℕ → T
  generated : Subring.closure (op '' {r : ℕ | r.Prime}) = ⊤
  action : T →+* AddMonoid.End (geometricGroup J)
  faithful : Function.Injective action
  primeAction : ∀ r (hr : r.Prime), ∃ t : J.group ⟶ J.group,
    action (op r) = onPoints t ∧ IsHeckeTrace abel r hr t
attribute [scoped instance] Model.ring
open scoped IsMulCommutative
/-- Commuting prime trace operators on the pointed Albanese generate a
model by taking their subring of additive endomorphisms of geometric points. -/
def Model.ofOperators {p : ℕ} (J : AbelianScheme baseQ) (a : chartQ p ⟶ J.group.X)
    (ha : IsAlbanese (infinityQ p) J a) (t : ℕ → (J.group ⟶ J.group))
    (htrace : ∀ r (hr : r.Prime), IsHeckeTrace a r hr (t r))
    (hcomm : ∀ r s : ℕ, r.Prime → s.Prime → t r ≫ t s = t s ≫ t r) : Model p := by
  classical
  let endo (r : ℕ) : AddMonoid.End (geometricGroup J) := onPoints (t r)
  let primes := {r : ℕ | r.Prime}
  let R := Subring.closure (endo '' primes)
  have : IsMulCommutative R := Subring.isMulCommutative_closure (by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ _
    ext x
    exact congrArg (fun z : J.group ⟶ J.group ↦ onPoints z x) (hcomm s r hs hr))
  let op (r : ℕ) : R := if hr : r.Prime then ⟨endo r, Subring.subset_closure ⟨r, hr, rfl⟩⟩ else 0
  refine { J := J, abel := a, universal := ha, T := R, op := op,
           generated := ?_, action := R.subtype, faithful := Subtype.val_injective,
           primeAction := ?_ }
  · apply (Function.LeftInverse.injective (Subring.comap_map_eq_self_of_injective R.subtype_injective))
    rw [RingHom.map_closure, ← RingHom.range_eq_map, Subring.range_subtype]
    change Subring.closure _ = Subring.closure (endo '' primes)
    congr 1
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, by simp [op, (show r.Prime from hr)]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨op r, ⟨r, hr, rfl⟩, by simp [op, (show r.Prime from hr)]⟩
  · intro r hr
    refine ⟨t r, ?_, htrace r hr⟩
    change (op r).val = onPoints (t r)
    simp only [op, dite_eq_left hr]
    rfl
def KillsIntersection {p : ℕ} (M : Model p) {B : AbelianScheme baseQ} (h : M.J.group ⟶ B.group) :
    Prop :=
  ∀ t ∈ (⨅ n : ℕ, eisensteinIdeal p M.op ^ n), ∀ x : geometricGroup M.J,
    onPoints h (M.action t x) = 0
def IsEisensteinQuotient {p : ℕ} (M : Model p) (E : AbelianScheme baseQ)
    (q : M.J.group ⟶ E.group) : Prop :=
  Surjective q.hom.hom.left ∧ KillsIntersection M q ∧
    ∀ (B : AbelianScheme baseQ) (h : M.J.group ⟶ B.group), KillsIntersection M h →
      ∃! v : E.group ⟶ B.group, q ≫ v = h
end
end Submission.Lib.PrimeEisensteinQuotient
