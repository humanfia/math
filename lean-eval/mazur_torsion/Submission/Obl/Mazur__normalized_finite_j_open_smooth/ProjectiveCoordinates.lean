import Submission.Lib.FiniteProjectiveLineFiber
import Submission.Lib.PrimeChartFiniteJ
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open scoped Polynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type*) [CommRing R]
abbrev coordMem (i : Fin 2) : MvPolynomial.X i ∈ grading R 1 :=
  MvPolynomial.isHomogeneous_X R i
abbrev coordOpen (i : Fin 2) := Proj.basicOpen (grading R) (MvPolynomial.X i)
abbrev coordSection (i k : Fin 2) := ratioSection (coordMem R i) (coordMem R k)
private abbrev evalJ := (MvPolynomial.aeval (R := R) ![(1 : R[X]), Polynomial.X]).toRingHom
private def dehomJ : Away (grading R) (MvPolynomial.X 0) →+* R[X] :=
  (Localization.awayLift (evalJ R) (MvPolynomial.X (0 : Fin 2)) (by simp [evalJ])).comp (algebraMap _ _)
private theorem dehomJ_mk (n : ℕ) (a : MvPolynomial (Fin 2) R)
    (ha : a ∈ grading R (n • 1)) :
    dehomJ R (Away.mk (grading R) (coordMem R 0) n a ha) = evalJ R a := by
  change Localization.awayLift (evalJ R) (MvPolynomial.X (0 : Fin 2)) (by simp [evalJ])
    (Localization.mk a ⟨_, n, rfl⟩) = _
  rw [Localization.awayLift_mk _ _ _ (1 : R[X]) (by simp [evalJ])]
  simp
private abbrev swapVars : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
private theorem evalSwap (a : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![Polynomial.X, (1 : R[X])] (MvPolynomial.rename swapVars a) =
      evalJ R a := by
  rw [MvPolynomial.aeval_rename]
  change MvPolynomial.aeval _ a = MvPolynomial.aeval _ a
  congr 2
  funext i
  fin_cases i <;> simp [swapVars]
/-- Dehomogenizing at the first variable sends the other variable to the affine coordinate. -/
def finiteLineEquiv : Away (grading R) (MvPolynomial.X 0) ≃+* R[X] :=
  RingEquiv.ofBijective (dehomJ R) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (coordMem R 0) z
      rw [dehomJ_mk, ← evalSwap] at hz
      have h := Polynomial.homogenize_eq_of_isHomogeneous
        (n := n • 1) (MvPolynomial.IsHomogeneous.rename_isHomogeneous ha) hz
      have hzero : MvPolynomial.rename swapVars a = 0 := by simpa using h.symm
      apply mk_eq_zero_of_num _ (Subtype.ext ?_)
      exact MvPolynomial.rename_injective _ swapVars.injective (hzero.trans (map_zero _).symm)
    · intro b
      let a := MvPolynomial.rename swapVars (b.homogenize b.natDegree)
      have ha : a ∈ grading R (b.natDegree • 1) := by
        change a.IsHomogeneous _
        simpa only [smul_eq_mul, mul_one, a] using
          (Polynomial.isHomogeneous_homogenize b).rename_isHomogeneous (f := swapVars)
      refine ⟨Away.mk (grading R) (coordMem R 0) _ a ha, ?_⟩
      dsimp only [a]
      rw [dehomJ_mk, ← evalSwap, MvPolynomial.rename_rename]
      rw [show (swapVars ∘ swapVars) = id by funext i; simp [swapVars],
        MvPolynomial.rename_id_apply]
      exact b.aeval_homogenize_X_one le_rfl
abbrev jRatio := Away.isLocalizationElem (coordMem R 0) (coordMem R 1)
abbrev tRatio := Away.isLocalizationElem (coordMem R 1) (coordMem R 0)
theorem finiteLineEquiv_ratio : finiteLineEquiv R (jRatio R) = Polynomial.X := by
  change dehomJ R (Away.mk _ _ _ _ _) = _
  rw [dehomJ_mk]
  simp [evalJ]
theorem reciprocalLineEquiv_ratio : affineEquiv R (tRatio R) = Polynomial.X := by
  let ev : MvPolynomial (Fin 2) R →+* R[X] :=
    (MvPolynomial.aeval ![Polynomial.X, (1 : R[X])]).toRingHom
  change Localization.awayLift ev (coordinate R) (by simp [ev, coordinate])
    (Localization.mk ((MvPolynomial.X 0)^1) ⟨coordinate R ^ 1, 1, rfl⟩) = _
  rw [Localization.awayLift_mk _ _ _ (1 : R[X]) (by simp [ev, coordinate])]
  simp [ev]
/-- The `j`-coordinate affine line inside the projective line. -/
def finiteLineMap : Spec (.of R[X]) ⟶ Proj (grading R) :=
  Spec.map (CommRingCat.ofHom (finiteLineEquiv R).toRingHom) ≫
    Proj.awayι (grading R) (MvPolynomial.X 0) (coordMem R 0) zero_lt_one
theorem finiteLineMap_structureMap :
    finiteLineMap R ≫ structureMap R = Spec.map (CommRingCat.ofHom (algebraMap R R[X])) := by
  simp only [finiteLineMap, structureMap, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have h : MvPolynomial.C r ∈ grading R (0 • 1) := MvPolynomial.isHomogeneous_C (Fin 2) r
  exact (dehomJ_mk R 0 _ h).trans ((MvPolynomial.aeval ![(1 : R[X]), Polynomial.X]).commutes r)
abbrev coordAffine (i : Fin 2) : IsAffineOpen (coordOpen R i) :=
  Proj.isAffineOpen_basicOpen _ _ (coordMem R i) zero_lt_one
def coordSectionsEquiv {i : Fin 2} (e : Away (grading R) (MvPolynomial.X i) ≃+* R[X]) :
    Γ(Proj (grading R), coordOpen R i) ≃+* R[X] :=
  (Proj.basicOpenIsoAway (grading R) (MvPolynomial.X i) (coordMem R i)
    zero_lt_one).symm.commRingCatIsoToRingEquiv.trans e
theorem coordSectionsEquiv_apply {i : Fin 2} (e : Away (grading R) (MvPolynomial.X i) ≃+* R[X])
    (a : Away (grading R) (MvPolynomial.X i)) :
    coordSectionsEquiv R e (Proj.awayToSection _ _ a) = e a := by
  exact congrArg e ((Proj.basicOpenIsoAway _ _ (coordMem R i) zero_lt_one
    ).commRingCatIsoToRingEquiv.symm_apply_apply a)
theorem coordSectionsEquiv_fromSpec {i : Fin 2}
    (e : Away (grading R) (MvPolynomial.X i) ≃+* R[X]) :
    Spec.map (CommRingCat.ofHom (coordSectionsEquiv R e).toRingHom) ≫ (coordAffine R i).fromSpec =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Proj.awayι (grading R) (MvPolynomial.X i) (coordMem R i) zero_lt_one := by
  have h : Spec.map (Proj.awayToSection (grading R) (MvPolynomial.X i)) ≫
      Proj.awayι _ _ (coordMem R i) zero_lt_one = (coordAffine R i).fromSpec := by
    rw [← cancel_epi (coordAffine R i).isoSpec.hom, IsAffineOpen.isoSpec_hom_fromSpec,
      ← Category.assoc, ← Proj.basicOpenIsoSpec_inv_ι]
    exact Iso.hom_inv_id_assoc (Proj.basicOpenIsoSpec _ _ (coordMem R i) zero_lt_one) _
  rw [← h, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext (coordSectionsEquiv_apply R e))
/-- On D₊(X₀) the ring of sections is the polynomial algebra over the base. -/
def finiteLineSections :
    letI := openScalars (structureMap R) (coordOpen R 0)
    Γ(Proj (grading R), coordOpen R 0) ≃ₐ[R] R[X] := by
  letI := openScalars (structureMap R) (coordOpen R 0)
  let e := coordSectionsEquiv R (finiteLineEquiv R)
  refine AlgEquiv.ofRingEquiv (f := e) (fun r ↦ ?_)
  have he : CommRingCat.ofHom (algebraMap R _) ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom (algebraMap R R[X]) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← fromSpec_over_base (structureMap R) (coordAffine R 0),
      ← Category.assoc, coordSectionsEquiv_fromSpec]
    exact finiteLineMap_structureMap R
  exact congrArg (fun u : CommRingCat.of R ⟶ _ ↦ u r) he
theorem finiteLineSections_j :
    finiteLineSections R (coordSection R 0 1) = Polynomial.X :=
  (coordSectionsEquiv_apply R _ _).trans (finiteLineEquiv_ratio R)
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
