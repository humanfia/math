import Submission.Lib.AbelianImageQuotient.HeckeAction
import Submission.Lib.AbelianImageQuotient.Universal
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor
import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
import Submission.Lib.AbelianQuotientPoints
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeProjection
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.AbelianImageQuotient Submission.Lib.GeometricDivisors
variable {p : ℕ} (M : Model p) {B : AbelianScheme baseQ}
/-- Hecke elements killed after projection to the given abelian variety. -/
def projectionIdeal (h : M.J.group ⟶ B.group) : Ideal M.T where
  carrier := {t | ∀ x : geometricGroup M.J, onPoints h (M.action t x) = 0}
  zero_mem' := by intro x; rw [map_zero]; exact (onPoints h).map_zero
  add_mem' := by
    intro a b ha hb x
    rw [map_add]
    change onPoints h (M.action a x + M.action b x) = 0
    rw [map_add, ha x, hb x, add_zero]
  smul_mem' := by
    intro a b hb x
    change onPoints h (M.action (a*b) x) = 0
    rw [_root_.mul_comm, map_mul]
    exact hb (M.action a x)
theorem one_mem_projection_iff (h : M.J.group ⟶ B.group) :
    1 ∈ projectionIdeal M h ↔ h.hom.hom = 1 := by
  have := M.J.smooth
  have := B.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme M.J
  constructor
  · intro hk
    apply Submission.Lib.GeometricDivisorDescent.hom_ext_on_points
    intro x
    rw [MonObj.comp_one]
    have H := hk (show geometricGroup M.J from x)
    rw [map_one] at H
    exact H
  · intro he x
    change (show Points M.J.group.X from M.action 1 x) ≫ h.hom.hom = 1
    rw [he, MonObj.comp_one]
/-- A surjective universal quotient killing the images of a Hecke ideal. -/
def IsIdealQuotient (L : Ideal M.T) (Q : AbelianScheme baseQ) (q : M.J.group ⟶ Q.group) : Prop :=
  Surjective q.hom.hom.left ∧ L ≤ projectionIdeal M q ∧
    ∀ (D : AbelianScheme baseQ) (h : M.J.group ⟶ D.group), L ≤ projectionIdeal M h →
      ∃! v : Q.group ⟶ D.group, q ≫ v = h
theorem isIdealQuotient_eisenstein (E : AbelianScheme baseQ) (q : M.J.group ⟶ E.group) :
    IsIdealQuotient M (⨅ n : ℕ, eisensteinIdeal p M.op ^ n) E q ↔ IsEisensteinQuotient M E q :=
  Iff.rfl
theorem exists_ideal_quotient (L : Ideal M.T) :
    ∃ (Q : AbelianScheme baseQ) (q : M.J.group ⟶ Q.group), IsIdealQuotient M L Q q := by
  let S := {v : M.J.group ⟶ M.J.group | ∃ t ∈ L, M.action t = onPoints v}
  have criterion (D : AbelianScheme baseQ) (h : M.J.group ⟶ D.group) :
      KillsEndomorphisms S h ↔ L ≤ projectionIdeal M h := by
    constructor
    · intro hk t ht x
      obtain ⟨s,he⟩ := exists_hecke_endomorphism M t
      rw [he]
      change ((show Points M.J.group.X from x) ≫ s.hom.hom) ≫ h.hom.hom = 1
      rw [Category.assoc, hk s ⟨t,ht,he⟩, comp_one]
    · rintro hk s ⟨t,ht,he⟩
      have := M.J.smooth
      have := D.proper
      have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme M.J
      apply Submission.Lib.GeometricDivisorDescent.hom_ext_on_points
      intro x
      rw [comp_one, ← Category.assoc]
      have hx := hk ht (show geometricGroup M.J from x)
      rw [he] at hx
      exact hx
  obtain ⟨Q,q,hs,hk,hu⟩ := exists_quotient_killing_endomorphisms
    Submission.Mazur.abelian_hom_connected_finite_factor
    Submission.Mazur.abelian_hom_of_geometric_divisor_relations M.J S
  exact ⟨Q,q,hs,(criterion _ q).mp hk,fun D h hh ↦ hu D h ((criterion D h).mpr hh)⟩
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeProjection
