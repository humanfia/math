import Submission.Lib.ComplexUniformization
import Submission.Lib.VeluChange
import Submission.Lib.VeluCovariance
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.LatticeQuotient
namespace Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
open WeierstrassCurve WeierstrassCurve.Affine UpperHalfPlane
open Submission.Lib Submission.Lib.ModularPolynomialChart Submission.Lib.PrimeModularPolynomial
open Submission.Lib.TateNormalForm
private noncomputable abbrev jRatio (D : WeierstrassCurve ℂ) := D.c₄ ^ 3 / D.Δ
private theorem jRatio_change (D : WeierstrassCurve ℂ) (C : VariableChange ℂ) :
    jRatio (C • D) = jRatio D := by
  rw [jRatio, jRatio, variableChange_c₄, variableChange_Δ, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 C.u⁻¹.ne_zero)
private theorem lattice_quotient_equation (p : ℕ) [Fact p.Prime] (τ : ℍ)
    (P : (latticeModel (upperPeriodPair τ)).toAffine.Point)
    [Fintype (AddSubgroup.zmultiples P)] (hp : addOrderOf P = p) :
    bivarEval (phi p) (j τ)
      (jRatio (Velu.model (latticeModel (upperPeriodPair τ)) (AddSubgroup.zmultiples P))) = 0 := by
  let L := upperPeriodPair τ
  let : (ComplexUniformization.latticeCurve L).IsElliptic := upperPeriodPair_elliptic τ
  have h := velu_modular_equation_of_exp p τ (ComplexUniformization.latticeExp L)
    (ComplexUniformization.latticeExp_surjective L) (ComplexUniformization.latticeExp_ker L)
    (fun z hz => ⟨_, _, ComplexUniformization.exp_affine L hz⟩) P hp
  simpa only [specializeZ, Polynomial.coe_mapRingHom, Polynomial.eval_map, bivarEval, jRatio] using h
/-- Over the complex numbers a cyclic prime-order kernel realizes one of the Hecke roots. -/
private theorem complex_quotient_equation (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (P : W.toAffine.Point) [Fintype (AddSubgroup.zmultiples P)]
    (hp : addOrderOf P = p) :
    bivarEval (phi p) W.j (jRatio (Velu.model W (AddSubgroup.zmultiples P))) = 0 := by
  obtain ⟨τ, C, hτ, hC⟩ := exists_latticeModel W
  have hlat : ∀ (Q : (C • W).toAffine.Point) [Fintype (AddSubgroup.zmultiples Q)],
      addOrderOf Q = p → bivarEval (phi p) (j τ)
        (jRatio (Velu.model (C • W) (AddSubgroup.zmultiples Q))) = 0 := by
    rw [hC]
    exact lattice_quotient_equation p τ
  let e := variableChangePointEquiv C W
  let Q := e.symm P
  have ho : addOrderOf Q = p := (addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective P).trans hp
  let : Finite (AddSubgroup.zmultiples Q) := (addOrderOf_pos_iff.mp (ho ▸ (Fact.out : p.Prime).pos)).finite_zmultiples
  let := Fintype.ofFinite (AddSubgroup.zmultiples Q)
  have hm (x : (C • W).toAffine.Point) :
      x ∈ AddSubgroup.zmultiples Q ↔ e x ∈ AddSubgroup.zmultiples P := by
    rw [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [map_zsmul, show e Q = P from e.apply_symm_apply P]⟩
    · rintro ⟨k, h⟩
      exact ⟨k, e.injective (by rwa [map_zsmul, show e Q = P from e.apply_symm_apply P])⟩
  have h := hlat Q ho
  rw [hτ, VeluChange.model_change C W _ _ hm, jRatio_change] at h
  exact h
/-- Galois stability makes the complex Hecke root rational. -/
theorem prime_modular_root_from_kernel (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [DecidableEq (AlgebraicClosure ℚ)] (T : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point)
    [hp : Fact (addOrderOf T).Prime]
    (hs : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      Point.map σ.toAlgHom T ∈ AddSubgroup.zmultiples T) :
    ∃ b : ℚ, ((phi (addOrderOf T)).map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) E.j)).IsRoot b := by
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let P := Point.map (W' := E.toAffine) ι T
  have ho : addOrderOf P = addOrderOf T := addOrderOf_injective (Point.map ι) (Point.map_injective ι) T
  let : Finite (AddSubgroup.zmultiples P) := (addOrderOf_pos_iff.mp (ho ▸ hp.out.pos)).finite_zmultiples
  let : Fintype (AddSubgroup.zmultiples P) := Fintype.ofFinite _
  let : (E.baseChange ℂ).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ ℂ)).IsElliptic
  apply VeluCovariance.exists_root_of_stable_cyclic E ι T hp.out.ne_zero hs
  exact (E.map_j (algebraMap ℚ ℂ)) ▸ complex_quotient_equation _ (E.baseChange ℂ) P ho
end Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
