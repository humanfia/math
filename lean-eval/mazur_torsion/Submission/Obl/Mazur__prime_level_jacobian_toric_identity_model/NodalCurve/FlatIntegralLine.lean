import Submission.Lib.NormalLineModel.NormalizationFiber
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LiftFlat
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve
open Polynomial Algebra Module
open scoped Polynomial TensorProduct
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LiftFlat
noncomputable section
private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases h : I = ⊥
  · subst I
    apply eq_bot_iff.mpr
    intro x hx
    rw [Ideal.jacobson_bot] at hx
    rcases Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx 3) with h | h <;>
      change x = 0 <;> omega
  · have := hI.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal
private theorem polynomial_pid (k : Type) [Field k] : IsPrincipalIdealRing k[X] := by
  classical
  infer_instance
/-- A finite normalization of the affine line over the integers is flat over
the line, including points above the ramified rational primes. -/
theorem flat_normalization_int_line (K L N : Type) [Field K] [Field L] [CommRing N]
    [IsDomain N] [Algebra ℤ[X] K] [IsFractionRing ℤ[X] K] [Algebra ℤ[X] L]
    [Algebra K L] [IsScalarTower ℤ[X] K L] [Algebra.IsAlgebraic K L]
    [Algebra ℤ[X] N] [FaithfulSMul ℤ[X] N] [Module.Finite ℤ[X] N]
    [Algebra N L] [IsScalarTower ℤ[X] N L] [IsIntegralClosure N ℤ[X] L] :
    Module.Flat ℤ[X] N := by
  classical
  apply Module.flat_of_localized_maximal
  intro P hP
  have := int_jacobson
  let I := P.comap (C : ℤ →+* ℤ[X])
  have hI : I.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  obtain ⟨r, hr⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span {r} at hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Ideal.bot_lt_of_maximal I Int.not_isField).ne' (hr.trans (by simp))
  have hrp : Prime r := (Ideal.span_singleton_prime hr0).mp (hr ▸ hI.isPrime)
  let π : ℤ[X] := C r
  let U := Ideal.span {π}
  let J := U.map (algebraMap ℤ[X] N)
  let B := ℤ[X] ⧸ U
  let Q := N ⧸ J
  let f := Ideal.Quotient.mk U
  let d := Ideal.Quotient.mk J
  let : Algebra B Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have hp : Prime π := Polynomial.prime_C_iff.mpr hrp
  have : U.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hmap : I.map C = U := by rw [hr, Ideal.map_span, Set.image_singleton]
  let k := ℤ ⧸ I
  let : Field k := Ideal.Quotient.field I
  let e : k[X] ≃+* B := I.polynomialQuotientEquivQuotientPolynomial.trans (Ideal.quotEquivOfEq hmap)
  have : IsPrincipalIdealRing k[X] := polynomial_pid k
  have : IsPrincipalIdealRing B :=
    IsPrincipalIdealRing.of_surjective (R := k[X]) (S := B) e.toRingHom e.surjective
  have : Module.IsTorsionFree B Q := Lib.NormalLineModel.normalization_quotient_torsionFree π K L hp
  have hfinite : (algebraMap B Q).Finite := by
    apply RingHom.Finite.of_comp_finite (f := f)
    change (d.comp (algebraMap ℤ[X] N)).Finite
    exact (RingHom.Finite.of_surjective d Ideal.Quotient.mk_surjective).comp
      (RingHom.finite_algebraMap.mpr inferInstance)
  have : Module.Finite B Q := RingHom.finite_algebraMap.mp hfinite
  let b := Module.Free.chooseBasis B Q
  let : Fintype (Module.Free.ChooseBasisIndex B Q) := Fintype.ofFinite _
  obtain ⟨h, hh, g, s, hs⟩ := split_of_free_reduction π f d
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker) (fun m hm ↦ by
      have hv := Ideal.Quotient.eq_zero_iff_mem.mp hm
      rw [show J = Ideal.span {algebraMap ℤ[X] N π} from by
        simp only [J, U, Ideal.map_span, Set.image_singleton], Ideal.mem_span_singleton] at hv
      obtain ⟨w, hw⟩ := hv
      exact ⟨w, hw.trans (Algebra.smul_def π w).symm⟩) (fun m hm ↦ (smul_eq_zero.mp hm).resolve_left hp.ne_zero) (fun a ↦ rfl) b
  have hUP : U ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr (show r ∈ I from
    hr ▸ Ideal.mem_span_singleton_self r)
  have hgood : h ∈ P.primeCompl := by
    intro hbad
    have hb : 1-h ∈ U := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change f (1-h) = 0
      rw [map_sub f, map_one f, hh, sub_self])
    have hone : 1-h+h ∈ P := P.add_mem (hUP hb) hbad
    rw [sub_add_cancel] at hone
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hone isUnit_one)
  let T := Localization.AtPrime P
  have := flat_of_split T ((IsLocalization.AtPrime.isUnit_to_map_iff T P h).mpr hgood) g s hs
  have := Module.Flat.trans ℤ[X] T (T ⊗[ℤ[X]] N)
  exact Module.Flat.of_linearEquiv ((LocalizedModule.equivTensorProduct P.primeCompl N).restrictScalars ℤ[X])
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve
