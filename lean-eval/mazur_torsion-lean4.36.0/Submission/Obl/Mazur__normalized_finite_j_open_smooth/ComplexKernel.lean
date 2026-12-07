import Submission.Lib.ComplexUniformization
import Submission.Lib.VeluCovariance
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.LatticeQuotient
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open WeierstrassCurve UpperHalfPlane
open Submission.Lib Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Lib.TateNormalForm Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
noncomputable section
private theorem inv_level_not_period (τ : ℍ) (p : ℕ) [hp : Fact p.Prime] :
    (p : ℂ)⁻¹ ∉ (upperPeriodPair τ).lattice := by
  intro hz
  obtain ⟨m,n,he⟩ := PeriodPair.mem_lattice.mp hz
  rw [upperPeriodPair_ω₁, upperPeriodPair_ω₂, mul_one] at he
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h : ((m : ℂ) + n * τ) * p = 1 := by rw [he]; field_simp
  have hi := congrArg Complex.im h
  simp [Complex.mul_im, Complex.add_im] at hi
  have hn : n = 0 := by
    have hτ := τ.im_pos.ne'
    simpa [hτ,hp.out.ne_zero] using hi
  rw [hn] at h
  norm_num at h
  have hi' : (m : ℤ)*(p : ℤ)=1 := by exact_mod_cast h
  have hd : (p : ℤ) ∣ 1 := ⟨m,by rw [mul_comm]; exact hi'.symm⟩
  exact hp.out.not_dvd_one (by exact_mod_cast hd)
private abbrev HasKernel (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℂ) (j₀ : ℂ) :=
  ∃ (H : AddSubgroup E.toAffine.Point) (_ : Fintype H),
    (∀ Q ∈ H, Q ≠ 0 → addOrderOf Q = p) ∧
      bivarEval (phi p) j₀ ((Velu.model E H).c₄^3/(Velu.model E H).Δ) = 0
private theorem lattice_has_kernel (p : ℕ) [hp : Fact p.Prime] (τ : ℍ) :
    HasKernel p (latticeModel (upperPeriodPair τ)) (j τ) := by
  let L := upperPeriodPair τ
  let : (ComplexUniformization.latticeCurve L).IsElliptic := upperPeriodPair_elliptic τ
  let exp : ℂ →+ (latticeModel (upperPeriodPair τ)).toAffine.Point :=
    ComplexUniformization.latticeExp L
  let P := exp (p : ℂ)⁻¹
  have hk (z : ℂ) : exp z = 0 ↔ z ∈ L.lattice := ComplexUniformization.exp_eq_zero L
  have hP : addOrderOf P = p := by
    apply addOrderOf_eq_prime
    · change p • exp _ = 0
      rw [← map_nsmul, hk, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
      exact L.ω₁_mem_lattice
    · exact (hk _).not.mpr (inv_level_not_period τ p)
  let : Finite (AddSubgroup.zmultiples P) := Nat.finite_of_card_ne_zero (by
    simpa only [Nat.card_zmultiples, hP] using hp.out.ne_zero)
  let : Fintype (AddSubgroup.zmultiples P) := Fintype.ofFinite _
  refine ⟨AddSubgroup.zmultiples P,inferInstance,?_,?_⟩
  · intro Q hQ hn
    have hd := addOrderOf_dvd_of_mem_zmultiples hQ
    rw [hP] at hd
    exact (hp.out.eq_one_or_self_of_dvd _ hd).resolve_left fun hh => hn (by simpa using hh)
  · have he := velu_modular_equation_of_exp p τ exp (ComplexUniformization.latticeExp_surjective L)
      (ComplexUniformization.latticeExp_ker L)
      (fun z hz => ⟨_, _, ComplexUniformization.exp_affine L hz⟩) P hP
    simpa only [specializeZ, Polynomial.coe_mapRingHom, Polynomial.eval_map, bivarEval] using he
/-- Some complex cyclic kernel of order p gives a Vélu equation with modular j-invariant. -/
theorem exists_modular_kernel (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    ∃ (H : AddSubgroup E.toAffine.Point) (_ : Fintype H),
      (∀ Q ∈ H, Q ≠ 0 → addOrderOf Q = p) ∧
      bivarEval (phi p) E.j ((Velu.model E H).c₄^3/(Velu.model E H).Δ) = 0 := by
  classical
  obtain ⟨τ,C,hj,hC⟩ := exists_latticeModel E
  have h : HasKernel p (C • E) E.j := hC ▸ hj ▸ lattice_has_kernel p τ
  obtain ⟨H,hF,hH,hV⟩ := h
  let e := variableChangePointEquiv C E
  let J := H.map e.toAddMonoidHom
  let : Fintype J := Fintype.ofEquiv H (e.addSubgroupMap H).toEquiv
  refine ⟨J,inferInstance,?_,?_⟩
  · rintro _ ⟨Q,hQ,rfl⟩ hn
    exact (addOrderOf_injective e.toAddMonoidHom e.injective Q).trans (hH Q hQ (fun hh => hn (by
      rw [hh]; exact e.map_zero)))
  · have hm := VeluCovariance.model_variableChange C E H
    change C • Velu.model E J = Velu.model (C • E) H at hm
    rw [← hm, variableChange_c₄, variableChange_Δ, mul_pow, ← pow_mul,
      mul_div_mul_left _ _ (pow_ne_zero 12 C.u⁻¹.ne_zero)] at hV
    exact hV
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
