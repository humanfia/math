import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertSmooth
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.UnramifiedIdeal
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open Module Polynomial
open scoped TensorProduct Pointwise
noncomputable section
variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
variable {n : ℕ} {a : A} (p : Point R (powers a n) T)
def Point.powerBasis : PowerBasis T p.Quot where
  gen := p.quotientMap a
  dim := n
  basis := (Pi.basisFun T (Fin n)).map p.coordinates.symm
  basis_eq_pow i := by
    apply p.coordinates.injective
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply, ← map_pow, p.coordinates_fromA]
    ext j
    simpa [powers, Pi.basisFun_apply, Pi.single_apply, eq_comm] using (p.basis i j).symm
/-- The monic equation obtained by writing the next power in the basis. -/
def Point.equation : T[X] := p.powerBasis.minpolyGen
theorem Point.equation_monic : p.equation.Monic := p.powerBasis.minpolyGen_monic
abbrev coordinate (a : A) : T[X] →ₐ[T] T ⊗[R] A := aeval (1 ⊗ₜ[R] a)
theorem Point.mk_coordinate (z : T[X]) :
    Ideal.Quotient.mk p.ideal (coordinate a z) = aeval (p.quotientMap a) z :=
  (aeval_algHom_apply (Ideal.Quotient.mkₐ T p.ideal) _ _).symm
theorem Point.coordinate_surjective :
    Function.Surjective ((Ideal.Quotient.mk p.ideal).comp (coordinate a).toRingHom) := by
  intro x
  obtain ⟨f,hf⟩ := p.powerBasis.exists_eq_aeval' x
  exact ⟨f,(p.mk_coordinate f).trans hf.symm⟩
theorem Point.contraction : p.ideal.comap (coordinate a).toRingHom = Ideal.span {p.equation} := by
  let e := AdjoinRoot.equiv' p.equation p.powerBasis
    (by rw [← p.powerBasis.minpolyGen_eq]; rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self) p.powerBasis.aeval_minpolyGen
  ext f
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    ← AdjoinRoot.mk_eq_zero]
  change Ideal.Quotient.mk p.ideal (coordinate a f) = 0 ↔ _
  rw [p.mk_coordinate]
  have he : e (AdjoinRoot.mk p.equation f) = aeval (p.quotientMap a) f := rfl
  rw [← he, EmbeddingLike.map_eq_zero_iff]
theorem Point.local_equation (hfg : p.ideal.FG)
    (hu : (coordinate (R := R) (T := T) a).toRingHom.FormallyUnramified) :
    coordinate a p.equation ∈ p.ideal ∧
      ∃ r : T ⊗[R] A, r - 1 ∈ p.ideal ∧ r • p.ideal ≤ Ideal.span {coordinate a p.equation} := by
  let := (coordinate (R := R) (T := T) a).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified T[X] (T ⊗[R] A) := hu
  constructor
  · exact (show p.equation ∈ p.ideal.comap (coordinate a).toRingHom by
      rw [p.contraction]; exact Ideal.subset_span rfl)
  · exact UnramifiedIdeal.exists_generator p.ideal hfg p.coordinate_surjective p.equation p.contraction
private theorem unramified_lTensor {D : Type*} [CommRing D] [Algebra R D] (f : D →ₐ[R] A)
    (hu : f.toRingHom.FormallyUnramified) :
    (Algebra.TensorProduct.lTensor (S := T) T f).toRingHom.FormallyUnramified := by
  let := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := T) (B := D)
  have : Algebra.FormallyUnramified D A := hu
  let e := Algebra.IsPushout.cancelBaseChangeAlg R T D (T ⊗[R] D) A
  have fac : (Algebra.TensorProduct.lTensor (S := T) T f).toRingHom =
      e.toRingHom.comp (algebraMap (T ⊗[R] D) ((T ⊗[R] D) ⊗[D] A)) := by
    apply RingHom.ext
    intro x
    apply e.symm.injective
    change e.symm ((Algebra.TensorProduct.lTensor (S := T) T f) x) = e.symm (e _)
    rw [e.symm_apply_apply]
    exact congr($(Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor R D A T) x)
  rw [fac]
  exact (RingHom.formallyUnramified_algebraMap.mpr inferInstance).comp
    (.of_surjective e.surjective)
private theorem coordinate_factor : (coordinate (R := R) (T := T) a).toRingHom =
    (Algebra.TensorProduct.lTensor (S := T) T (aeval (R := R) a)).toRingHom.comp
      (polyEquivTensor' R T).toRingHom := by
  apply RingHom.ext (fun x => ?_)
  have heq : coordinate (R := R) (T := T) a =
      (Algebra.TensorProduct.lTensor (S := T) T (aeval (R := R) a)).comp (polyEquivTensor' R T).toAlgHom := by
    apply Polynomial.algHom_ext
    simp [coordinate]
  exact DFunLike.congr_fun heq x
theorem unramified_coordinate (hu : (aeval (R := R) a).toRingHom.FormallyUnramified) :
    (coordinate (R := R) (T := T) a).toRingHom.FormallyUnramified := by
  rw [coordinate_factor]
  exact (RingHom.FormallyUnramified.of_surjective (polyEquivTensor' R T).surjective).comp
    (unramified_lTensor _ hu)
theorem flat_coordinate (hf : (aeval (R := R) a).toRingHom.Flat) :
    (coordinate (R := R) (T := T) a).toRingHom.Flat := by
  rw [coordinate_factor]
  exact (RingHom.Flat.of_bijective (polyEquivTensor' R T).bijective).comp (hf.lTensor T)
theorem Point.regular_equation (hf : (aeval (R := R) a).toRingHom.Flat) :
    IsRegular (coordinate (R := R) a p.equation) := by
  let := (coordinate (R := R) (T := T) a).toRingHom.toAlgebra
  have : Module.Flat T[X] (T ⊗[R] A) := flat_coordinate hf
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  apply (show IsSMulRegular (T ⊗[R] A) p.equation from ?_)
  · simpa only [Algebra.smul_def] using! hxy
  · exact
    (Module.Flat.isSMulRegular_of_isRegular (M := T ⊗[R] A) p.equation_monic.isRegular)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
