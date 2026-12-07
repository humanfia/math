import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ReciprocalSections
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ProjectiveCoordinates
import Submission.Obl.Mazur__prime_level_chart_compactification.ProjectiveCharts
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory Opposite Polynomial
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open scoped Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
def infinitySections :
    letI := openScalars (structureMap R) (coordOpen R 1)
    Γ(Proj (grading R), coordOpen R 1) ≃ₐ[R] R[X] := by
  let := openScalars (structureMap R) (coordOpen R 1)
  let e := coordSectionsEquiv R (affineEquiv R)
  refine AlgEquiv.ofRingEquiv (f := e) (fun r => ?_)
  have h : CommRingCat.ofHom (algebraMap R _) ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom (algebraMap R R[X]) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← fromSpec_over_base (structureMap R) (coordAffine R 1),
      ← Category.assoc, coordSectionsEquiv_fromSpec]
    exact affineChart_structureMap R
  exact congrArg (fun z : CommRingCat.of R ⟶ _ => z r) h
theorem infinitySections_parameter :
    infinitySections (coordSection R 1 0) = Polynomial.X :=
  (coordSectionsEquiv_apply R _ _).trans (reciprocalLineEquiv_ratio R)
variable [IsNoetherianRing R]
def chartOfFiniteFlat (t : Y ⟶ Spec (.of R)) (m : X ⟶ Y) [IsFinite m] [Flat m]
    {U : Y.Opens} (hU : IsAffineOpen U) (a : Γ(Y,U))
    (E : letI := openScalars t U; Γ(Y,U) ≃ₐ[R] R[X]) (hE : E a = Polynomial.X) :
    PencilChart (m ≫ t) := by
  let := openScalars t U
  let := openScalars (m ≫ t) (m ⁻¹ᵁ U)
  let θ := (Polynomial.aeval (R := R) (m.app U a)).toRingHom
  have hθ : θ = (m.app U).hom.comp E.symm.toRingHom := by
    apply RingHom.ext
    intro q
    change Polynomial.aeval ((sectionPull t m U) a) q = (sectionPull t m U) (E.symm q)
    rw [Polynomial.aeval_algHom_apply]
    congr 1
    apply E.injective
    rw [← Polynomial.aeval_algHom_apply, hE, Polynomial.aeval_X_left_apply, E.apply_symm_apply]
  let := parameterAlgebra (m ≫ t) (m.app U a)
  have hfin : θ.Finite := hθ ▸ (m.finite_app U hU).comp
    (RingHom.Finite.of_surjective _ E.symm.surjective)
  have hm : (m.app U).hom.Flat := by
    rw [m.app_eq_appLE]
    exact m.flat_appLE hU (hU.preimage m) le_rfl
  have hflat : θ.Flat := hθ ▸ (RingHom.Flat.of_bijective E.symm.bijective).comp hm
  have : Module.Finite R[X] Γ(X,m ⁻¹ᵁ U) := hfin
  have : Module.Flat R[X] Γ(X,m ⁻¹ᵁ U) := hflat
  have := Module.finitePresentation_of_finite R[X] Γ(X,m ⁻¹ᵁ U)
  exact ⟨m ⁻¹ᵁ U, hU.preimage m, m.app U a, hfin, Module.Flat.projective_of_finitePresentation⟩
def coverOfFiniteFlat (m : X ⟶ Proj (grading R)) [IsFinite m] [Flat m] :
    PencilCover (m ≫ structureMap R) where
  l := chartOfFiniteFlat _ m (coordAffine R 0) (coordSection R 0 1) (finiteLineSections R) (finiteLineSections_j R)
  r := chartOfFiniteFlat _ m (coordAffine R 1) (coordSection R 1 0) infinitySections infinitySections_parameter
  cover := by
    apply top_unique
    intro x _
    exact Submission.Obl.Mazur__prime_level_chart_compactification.mem_coordinate_open R (m x)
  left_basic := by
    change m ⁻¹ᵁ coordOpen R 0 ⊓ m ⁻¹ᵁ coordOpen R 1 = X.basicOpen (m.app _ _)
    rw [← m.preimage_inf, basicOpen_ratioSection (coordMem R 0) (coordMem R 1), Scheme.preimage_basicOpen]
  right_basic := by
    change m ⁻¹ᵁ coordOpen R 0 ⊓ m ⁻¹ᵁ coordOpen R 1 = X.basicOpen (m.app _ _)
    rw [← m.preimage_inf, inf_comm, basicOpen_ratioSection (coordMem R 1) (coordMem R 0),
      Scheme.preimage_basicOpen]
  reciprocal := by
    have h := congrArg (m.app (coordOpen R 0 ⊓ coordOpen R 1))
      (reciprocal_ratioSections (coordMem R 0) (coordMem R 1))
    rw [map_mul, map_one] at h
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) h
    · exact (congrArg (fun u : Γ(Proj (grading R),coordOpen R 0) ⟶ Γ(X,m ⁻¹ᵁ (coordOpen R 0 ⊓ coordOpen R 1)) => u (coordSection R 0 1))
        (m.naturality (homOfLE (inf_le_left : coordOpen R 0 ⊓ coordOpen R 1 ≤ _)).op)).symm
    · exact (congrArg (fun u : Γ(Proj (grading R),coordOpen R 1) ⟶ Γ(X,m ⁻¹ᵁ (coordOpen R 0 ⊓ coordOpen R 1)) => u (coordSection R 1 0))
        (m.naturality (homOfLE (inf_le_right : coordOpen R 0 ⊓ coordOpen R 1 ≤ _)).op)).symm
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
