import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ScalarPiece
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.TorsionSupport
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Lib.PrimeEisensteinQuotient
variable {R V G : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- The submodule of the geometric representation killed by the given exponent. -/
def torsionModule (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V]
    (n : ℕ) : Submodule R V := ((n : ℕ) • (LinearMap.id : V →ₗ[R] V)).ker
theorem stable_torsionModule (σ : G → V →ₗ[R] V) (n : ℕ) :
    StableUnder σ (torsionModule R V n) := by
  intro g x hx
  change n • σ g x = 0
  rw [← map_nsmul, (show n • x = 0 from hx), map_zero]
/-- A cyclic subquotient killed by ℓ can be regarded as a subquotient of
the actual ℓ-torsion submodule. -/
theorem fixedCyclicSubquotient_on_torsion {B : Type*} [AddCommGroup B]
    (σ : G → V →ₗ[R] V) (y : R) (ℓ : ℕ) (b : B)
    (h : HasFixedCyclicSubquotient (fun i : Option G ↦
      i.elim (Module.toAddMonoidEnd R V y) (fun g ↦ (σ g).toAddMonoidHom)) ℓ b) :
    HasFixedCyclicSubquotient
      (scalarAndOperators σ y (torsionModule R V ℓ) (stable_torsionModule σ ℓ)) ℓ b := by
  obtain ⟨S, hℓS, hs, φ, hφ, hf⟩ := h
  let W := torsionModule R V ℓ
  let L := S.comap W.subtype.toAddMonoidHom
  let j := (W.subtype.toAddMonoidHom.comp L.subtype).codRestrict S (fun x ↦ x.property)
  have hj : Function.Surjective j := by
    intro z
    exact ⟨⟨⟨z.val, hℓS z.val z.property⟩, z.property⟩, rfl⟩
  refine ⟨L, fun x hx ↦ Subtype.ext (hℓS x.val hx), ?_, φ.comp j, hφ.comp hj, ?_⟩
  · rintro (_ | g) x hx
    · exact hs none _ hx
    · exact hs (some g) _ hx
  · rintro (_ | g) x z hz
    · exact hf none (j x) (j z) (congrArg Subtype.val hz)
    · exact hf (some g) (j x) (j z) (congrArg Subtype.val hz)
/-- A scalar in the kernel of its action on one nonzero vector of a
field-scalar piece annihilates the whole piece. -/
theorem mem_annihilator_of_fixed {W : Type*} [AddCommGroup W] [Module R W]
    (hs : HasFieldScalarImage R W) (t : R) (x : W) (hx : x ≠ 0) (ht : t • x = 0) :
    t ∈ Module.annihilator R W := by
  apply Module.mem_annihilator.mpr
  exact (hs t).resolve_right fun h ↦ hx (h (ht.trans (smul_zero t).symm))
open CategoryTheory AlgebraicGeometry MonObj Submission.Lib.PointedAlbanese
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.ModularCuspChart Submission.Lib.CuspidalTorsion
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
