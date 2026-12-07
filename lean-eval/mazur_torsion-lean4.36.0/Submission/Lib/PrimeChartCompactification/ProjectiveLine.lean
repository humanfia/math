import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.FiniteType
namespace Submission.Lib.PrimeChartCompactification.ProjectiveLine
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial
noncomputable section
variable (R : Type*) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev grading := MvPolynomial.homogeneousSubmodule (Fin 2) R
abbrev coordinate : MvPolynomial (Fin 2) R := MvPolynomial.X 1
private theorem coordinate_mem : coordinate R ∈ grading R 1 := MvPolynomial.isHomogeneous_X R 1
private abbrev evalAtOne : MvPolynomial (Fin 2) R →+* R[X] :=
  (MvPolynomial.aeval ![X, (1 : R[X])]).toRingHom
private theorem eval_coordinate : evalAtOne R (coordinate R) = 1 := by
  simp [evalAtOne, coordinate]
/-- Dehomogenize a degree-zero fraction at the second homogeneous coordinate. -/
def dehomogenize : Away (grading R) (coordinate R) →+* R[X] :=
  (Localization.awayLift (evalAtOne R) (coordinate R) (by rw [eval_coordinate]; exact isUnit_one)).comp
    (algebraMap _ _)
private theorem dehomogenize_mk (n : ℕ) (a : MvPolynomial (Fin 2) R)
    (ha : a ∈ grading R (n • 1)) :
    dehomogenize R (Away.mk (grading R) (coordinate_mem R) n a ha) = evalAtOne R a := by
  change Localization.awayLift (evalAtOne R) (coordinate R) (by rw [eval_coordinate]; exact isUnit_one) (Localization.mk a ⟨coordinate R ^ n, n, rfl⟩) = _
  rw [Localization.awayLift_mk _ _ _ (1 : R[X]) (by rw [eval_coordinate, one_mul])]
  simp
/-- The standard affine open has polynomial coordinate ring. -/
def affineEquiv : Away (grading R) (coordinate R) ≃+* R[X] :=
  RingEquiv.ofBijective (dehomogenize R) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (grading R) (coordinate_mem R) z
      rw [dehomogenize_mk] at hz
      have h := homogenize_eq_of_isHomogeneous (p := (0 : R[X]))
        (n := n • 1) (q := a) ha hz
      have ha0 : a = 0 := by simpa using h.symm
      exact mk_eq_zero_of_num _ (Subtype.ext ha0)
    · intro p
      have hp : p.homogenize p.natDegree ∈ grading R (p.natDegree • 1) := by
        simp [grading, MvPolynomial.mem_homogeneousSubmodule, isHomogeneous_homogenize]
      refine ⟨Away.mk (grading R) (coordinate_mem R) _ _ hp, ?_⟩
      rw [dehomogenize_mk]
      exact p.aeval_homogenize_X_one le_rfl
/-- The homogeneous polynomials of degree zero are the constants. -/
def constants : R ≃+* grading R 0 :=
  RingEquiv.ofBijective (algebraMap R (grading R 0)) <| by
    constructor
    · intro x y h
      exact MvPolynomial.C_injective (σ := Fin 2) R (congrArg Subtype.val h)
    · rintro ⟨a, ha⟩
      change a ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R 0 at ha
      rw [MvPolynomial.homogeneousSubmodule_zero] at ha
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp ha
      exact ⟨r, Subtype.ext hr⟩
def structureMap : Proj (grading R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (grading R) ≫ Spec.map (CommRingCat.ofHom (constants R).toRingHom)
theorem proper_structureMap : IsProper (structureMap R) := by
  have : IsScalarTower R (grading R 0) (MvPolynomial (Fin 2) R) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := grading R 0) (A := MvPolynomial (Fin 2) R) fun _ ↦ rfl
  have : Algebra.FiniteType (grading R 0) (MvPolynomial (Fin 2) R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsIso (CommRingCat.ofHom (constants R).toRingHom) :=
    (constants R).toCommRingCatIso.isIso_hom
  dsimp only [structureMap]
  infer_instance
/-- The polynomial line embeds as the second standard open of the projective line. -/
def affineChart : Spec (.of R[X]) ⟶ Proj (grading R) :=
  Spec.map (CommRingCat.ofHom (affineEquiv R).toRingHom) ≫
    Proj.awayι (grading R) (coordinate R) (coordinate_mem R) zero_lt_one
theorem openImmersion_affineChart : IsOpenImmersion (affineChart R) := by
  have : IsIso (CommRingCat.ofHom (affineEquiv R).toRingHom) :=
    (affineEquiv R).toCommRingCatIso.isIso_hom
  dsimp only [affineChart]
  infer_instance
theorem affineChart_structureMap :
    affineChart R ≫ structureMap R = Spec.map (CommRingCat.ofHom (algebraMap R R[X])) := by
  simp only [affineChart, structureMap, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have h : MvPolynomial.C r ∈ grading R (0 • 1) := MvPolynomial.isHomogeneous_C (Fin 2) r
  exact (dehomogenize_mk R 0 _ h).trans ((MvPolynomial.aeval ![X, (1 : R[X])]).commutes r)
end
end Submission.Lib.PrimeChartCompactification.ProjectiveLine
