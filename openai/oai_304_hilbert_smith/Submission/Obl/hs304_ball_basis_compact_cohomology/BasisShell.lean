import Submission.Obl.hs304_ball_basis_compact_cohomology.EccentricShell
import Submission.Obl.hs304_ball_basis_compact_cohomology.Reduction
import Submission.Obl.hs304_semialgebraic_sphere_duality.BallSimplexModel

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

abbrev BallSpace (n : ℕ) := (TestSpace.closedBall n).top
abbrev BoundarySpace (n : ℕ) := ↥((ballInteriorOpen n : Set (BallSpace n))ᶜ)
abbrev BasisComplement (n : ℕ) (U : Basis n) := ↥((U.obj : Set (BallSpace n))ᶜ)
abbrev SphereSpace (n : ℕ) := UnitSphere (EuclideanSpace ℝ (Fin n))
abbrev SphereCylinder (n : ℕ) := SphereSpace n × unitInterval

/-- Flattening the two subtypes identifies the literal basis complement
with the eccentric shell in Euclidean coordinates. -/
def shellComplementHomeomorph (n : ℕ) (U : Basis n)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hU : (U.obj : Set (BallSpace n)) =
      (Subtype.val : BallSpace n → EuclideanSpace ℝ (Fin n)) ⁻¹' Metric.ball c r) :
    eccentricShell c r ≃ₜ BasisComplement n U where
  toFun x := ⟨⟨(x : EuclideanSpace ℝ (Fin n)), by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.property.1⟩, by
      change ¬ (⟨(x : EuclideanSpace ℝ (Fin n)), _⟩ : BallSpace n) ∈
        (U.obj : Set (BallSpace n))
      rw [hU]
      change ¬ dist (x : EuclideanSpace ℝ (Fin n)) c < r
      rw [dist_eq_norm]
      exact not_lt_of_ge x.property.2⟩
  invFun y := ⟨y.val.val, by
    constructor
    · simpa only [Metric.mem_closedBall, dist_zero_right] using y.val.property
    · have hy : y.val ∉ (U.obj : Set (BallSpace n)) := y.property
      have hy' : y.val ∉
          (Subtype.val : BallSpace n → EuclideanSpace ℝ (Fin n)) ⁻¹' Metric.ball c r :=
        fun h => hy ((Set.ext_iff.mp hU y.val).mpr h)
      change ¬ dist y.val.val c < r at hy'
      rw [dist_eq_norm] at hy'
      exact le_of_not_gt hy'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exists_basisShellHomeomorph (n : ℕ) (U : Basis n) :
    ∃ e : SphereCylinder n ≃ₜ BasisComplement n U,
      ∀ u : SphereSpace n, (e (u, 1)).val.val = (u : EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨c, r, hr, hc, hU⟩ := U.property
  refine ⟨(eccentricShellHomeomorph c r hr hc).trans (shellComplementHomeomorph n U c r hU), ?_⟩
  intro u
  exact eccentricShellHomeomorph_one c r hr hc u

/-- A basis-ball complement is a cylinder on the actual outer sphere. -/
def basisShellHomeomorph (n : ℕ) (U : Basis n) : SphereCylinder n ≃ₜ BasisComplement n U :=
  (exists_basisShellHomeomorph n U).choose

theorem basisShellHomeomorph_one (n : ℕ) (U : Basis n) (u : SphereSpace n) :
    (basisShellHomeomorph n U (u, 1)).val.val = (u : EuclideanSpace ℝ (Fin n)) :=
  (exists_basisShellHomeomorph n U).choose_spec u

/-- The literal closed complement of the unit interior is its boundary sphere. -/
def interiorComplementHomeomorph (n : ℕ) : SphereSpace n ≃ₜ BoundarySpace n :=
  (sphereBallBoundaryHomeomorph n).trans (Homeomorph.setCongr (ballInterior_compl n).symm)

theorem interiorComplementHomeomorph_val (n : ℕ) (u : SphereSpace n) :
    (interiorComplementHomeomorph n u).val.val = (u : EuclideanSpace ℝ (Fin n)) := rfl

/-- Inclusion of the actual outer boundary into a basis complement. -/
def complementBoundaryInclusion (n : ℕ) (U : Basis n) :
    TopCat.of (BoundarySpace n) ⟶ TopCat.of (BasisComplement n U) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, Set.compl_subset_compl.mpr (basis_le_interior n U) x.property⟩,
    by fun_prop⟩

/-- The endpoint map used by the cylinder cohomology comparison. -/
def sphereCylinderEndpoint (n : ℕ) : TopCat.of (SphereSpace n) ⟶ TopCat.of (SphereCylinder n) :=
  TopCat.ofHom ⟨fun u => (u, 1), continuous_id.prodMk continuous_const⟩

theorem basisShellHomeomorph_endpoint (n : ℕ) (U : Basis n) (u : SphereSpace n) :
    basisShellHomeomorph n U (sphereCylinderEndpoint n u) =
      complementBoundaryInclusion n U (interiorComplementHomeomorph n u) := by
  apply Subtype.ext
  apply Subtype.ext
  exact basisShellHomeomorph_one n U u

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
