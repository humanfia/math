import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.Thickening
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Stalk
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits IsLocalRing Topology
open Submission.Lib.CurvePicard
noncomputable section
universe u
variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}} {f : Y ⟶ X}
    {b : Y ⟶ Spec B} {s : X ⟶ Spec A} {q : A ⟶ B}
namespace AdicThickenings
variable (R : Type u) [CommRing R] (p : ℕ)
abbrev stageRing (n : ℕ) := R ⧸ (Ideal.span {(p:R)})^(n+1)
abbrev transition (n : ℕ) : stageRing R p (n+1) →+* stageRing R p n :=
  Ideal.Quotient.factorPowSucc (Ideal.span {(p:R)}) (n+1)
/-- Restriction between two fibers of the same family over a morphism of bases. -/
def fiberMap {S C V W : Scheme.{u}} (c : C ⟶ S) {v : V ⟶ S} {w : W ⟶ S}
    (i : V ⟶ W) (hi : i ≫ w = v) : pullback c v ⟶ pullback c w :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i) (by
    rw [Category.assoc, hi, pullback.condition])
theorem fiberMap_cartesian {S C V W : Scheme.{u}} (c : C ⟶ S) {v : V ⟶ S} {w : W ⟶ S}
    (i : V ⟶ W) (hi : i ≫ w = v) :
    IsPullback (fiberMap c i hi) (pullback.snd c v) (pullback.snd c w) i := by
  apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback c w)
  rw [pullback.lift_fst, hi]
  exact IsPullback.of_hasPullback c v
variable {S C : Scheme.{u}} (c : C ⟶ S)
    (v : (n : ℕ) → Spec (.of (stageRing R p n)) ⟶ S)
    (hv : ∀ n, Spec.map (CommRingCat.ofHom (transition R p n)) ≫ v (n+1) = v n)
abbrev restriction (n : ℕ) : pullback c (v n) ⟶ pullback c (v (n+1)) :=
  fiberMap c _ (hv n)
end AdicThickenings
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
