import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.CuspCorner
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
open Polynomial IsLocalRing
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open scoped nonZeroDivisors
noncomputable section
variable {F : Type} [Field F]
private abbrev orderRing (x : F) : Subring F :=
  letI := (lineMap x).toAlgebra
  (integralClosure ℤ[X] F).toSubring
/-- A normal local ring in the common function field contains the normalized
coordinate algebra as soon as it contains the polynomial parameter. -/
private theorem order_le {x : F} (S : Subring F) [IsIntegrallyClosed S] [IsFractionRing S F]
    (hx : x ∈ S) : orderRing x ≤ S := by
  let := (lineMap x).toAlgebra
  let g := eval₂RingHom (Int.castRingHom S) (⟨x,hx⟩ : S)
  have H : (algebraMap S F).comp g = (RingHom.id F).comp (lineMap x) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp [g,lineMap]
    rfl
  intro b hb
  have hi := IsIntegral.map_of_comp_eq g (RingHom.id F) H hb
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change c.val = b at hc
  exact hc ▸ c.property
private theorem inv_mem {S : Subring F} {x : S} (h : IsUnit x) : x.val⁻¹ ∈ S := by
  obtain ⟨u,rfl⟩ := h
  have he : (u.val.val : F) * (u⁻¹.val : S).val = 1 := congrArg Subtype.val u.mul_inv
  exact (inv_eq_of_mul_eq_one_right he).symm ▸ u⁻¹.val.property
private theorem local_le {R S : Subring F} [IsFractionRing R F] (I : Ideal R) [I.IsPrime]
    (h : R ≤ S) (hu : ∀ b ∉ I, IsUnit (Subring.inclusion h b)) :
    (Localization.subalgebra.ofField F I.primeCompl I.primeCompl_le_nonZeroDivisors).toSubring ≤ S := by
  rintro _ ⟨a,b,hb,rfl⟩
  exact S.mul_mem (h a.property) (inv_mem (hu b hb))
private def overIntegers {U V : Type} [CommRing U] [CommRing V] [Algebra ℤ U] [Algebra ℤ V]
    (e : U ≃+* V) : U ≃ₐ[ℤ] V :=
  { e with commutes' := RingHom.congr_fun (Subsingleton.elim
        (e.toRingHom.comp (algebraMap ℤ U)) (algebraMap ℤ V)) }
namespace CuspPair
variable {p : ℕ} [Fact p.Prime] (D : CuspPair p F)
/-- Exchange the roles of the two invariants in the normal stalk. The center
of the same local ring in the opposite chart is on its simple-root branch. -/
theorem smooth_at_cusp (P : Ideal D.A) [P.IsPrime] (ht : D.t ∈ P) : Algebra.IsSmoothAt ℤ P := by
  classical
  by_cases hz : D.z ∈ P
  · have := D.fractions
    have := D.flip.fractions
    have : IsFractionRing (orderRing D.x) F := D.fractions
    have : IsFractionRing (orderRing D.y) F := D.flip.fractions
    let S := (D.stalk P).toSubring
    let : Algebra D.A S := inferInstanceAs (Algebra D.A (D.stalk P))
    have : IsLocalization P.primeCompl S := inferInstanceAs (IsLocalization P.primeCompl (D.stalk P))
    have : IsIntegrallyClosed S := D.stalk_normal P
    obtain ⟨u,hu,hu₀⟩ := D.opposite_parameter P ht
    obtain ⟨v,hv,hv₁⟩ := D.opposite_unit P ht hz u hu hu₀
    have : IsFractionRing S F := inferInstanceAs (IsFractionRing (D.stalk P) F)
    have : IsLocalRing S := D.stalk_local P
    have h₀ : orderRing D.y ≤ S := order_le S (hu ▸ u.property)
    let i := Subring.inclusion h₀
    let J : Ideal D.flip.A := (maximalIdeal S).comap i
    have : J.IsPrime := Ideal.comap_isPrime i (maximalIdeal S)
    have htu : i D.flip.t = u := Subtype.ext (show lineMap D.y X = u.val from (eval₂_X ..).trans hu.symm)
    have hzv : i D.flip.z = v := Subtype.ext hv.symm
    have ht' : D.flip.t ∈ J := by
      change i D.flip.t ∈ maximalIdeal S
      rw [htu]
      exact (residue_eq_zero_iff _).mp hu₀
    have hz' : D.flip.z ∉ J := by
      change i D.flip.z ∉ maximalIdeal S
      rw [hzv]
      exact notMem_maximalIdeal.mpr hv₁
    have H := D.flip.smooth_of_unit J ht' hz'
    let T := (D.flip.stalk J).toSubring
    let : Algebra D.flip.A T := inferInstanceAs (Algebra D.flip.A (D.flip.stalk J))
    have : IsLocalization J.primeCompl T := inferInstanceAs (IsLocalization J.primeCompl (D.flip.stalk J))
    have : IsIntegrallyClosed T := D.flip.stalk_normal J
    have : IsFractionRing T F := inferInstanceAs (IsFractionRing (D.flip.stalk J) F)
    have hTS : T ≤ S := @local_le F _ (orderRing D.y) S _ J (show J.IsPrime from inferInstance) h₀ fun b hb ↦
      notMem_maximalIdeal.mp (show i b ∉ maximalIdeal S from hb)
    let incl := Subring.inclusion hTS
    have hlocal (b : T) (hb : IsUnit (incl b)) : IsUnit b := by
      obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj J.primeCompl b
      have unit_s := IsLocalization.map_units T s
      have ha : IsUnit (i a) := by
        change IsUnit (incl (algebraMap D.flip.A T a))
        rw [← he,map_mul]
        exact hb.mul (unit_s.map incl)
      have hunit := (IsLocalization.AtPrime.isUnit_to_map_iff T J a).mpr
        (show a ∉ J from notMem_maximalIdeal.mpr ha)
      exact isUnit_of_mul_isUnit_left (he.symm ▸ hunit : IsUnit (b * algebraMap D.flip.A T s.val))
    have hxt : D.x ∈ T := by
      let t' := algebraMap D.flip.A T D.flip.t
      let z' := algebraMap D.flip.A T D.flip.z
      have he : t'.val = D.y := eval₂_X ..
      have hne := (IsLocalization.AtPrime.isUnit_to_map_iff T J D.flip.z).mpr hz'
      have hy := D.other_trans.ne_zero
      have hx := D.trans.ne_zero
      have heq : D.x = t'.val^p * z'.val⁻¹ := by
        rw [he]
        change D.x = D.y^p * (D.y^p * D.x⁻¹)⁻¹
        field_simp
      exact heq ▸ T.mul_mem (T.pow_mem t'.property p) (inv_mem (S := T) hne)
    have h₁ := order_le T hxt
    have hST : S ≤ T := @local_le F _ (orderRing D.x) T _ P (show P.IsPrime from inferInstance) h₁ fun b hb ↦ hlocal _ <|
      (IsLocalization.AtPrime.isUnit_to_map_iff S P b).mpr hb
    have eqS : T = S := le_antisymm hTS hST
    let eT := IsLocalization.algEquiv J.primeCompl (Localization.AtPrime J) T
    have : Algebra.FormallySmooth ℤ T := Algebra.FormallySmooth.of_equiv (A := Localization.AtPrime J) (overIntegers (U := Localization.AtPrime J) (V := T) eT.toRingEquiv)
    have : Algebra.FormallySmooth ℤ S := eqS ▸ ‹Algebra.FormallySmooth ℤ T›
    let eS := IsLocalization.algEquiv P.primeCompl S (Localization.AtPrime P)
    exact Algebra.FormallySmooth.of_equiv (A := ↥S) (overIntegers (U := S) (V := Localization.AtPrime P) eS.toRingEquiv)
  · exact D.smooth_of_unit P ht hz
end CuspPair
/-- The cuspidal locus of the normalized reciprocal chart is smooth over ℤ,
including over the two primes of wild automorphisms. -/
theorem smooth_integer_cusps (p : ℕ) [Fact p.Prime] (P : Ideal (order (sourceParameter p))) [P.IsPrime]
    (ht : polynomialMap (sourceParameter p) X ∈ P) : Algebra.IsSmoothAt ℤ P := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero (PowerSeries BaseRing)
  let : CharZero (functionField p) := (functionField p).subtype.charZero
  have hj := Submission.Obl.Mazur__normalized_finite_j_open_smooth.source_j_transcendental p
  have hx : Transcendental ℚ (sourceParameter p) := fun h ↦ hj h.inv
  have htx := hx.restrictScalars (by exact Int.cast_injective (α := ℚ))
  obtain ⟨w,hw,hu,_⟩ := exists_fricke p
  have hty : Transcendental ℤ (targetParameter p) := by
    rw [← hw]
    exact fun h ↦ htx ((isAlgebraic_algHom_iff (f := w.toIntAlgEquiv.toAlgHom) w.injective).mp h)
  have he : bivarEval (phi p) (sourceParameter p)⁻¹ (targetParameter p)⁻¹ = 0 :=
    (functionField p).subtype.injective (by rw [map_bivarEval,map_zero]; exact chart_modular_equation p)
  let D : CuspPair p (functionField p) :=
    ⟨_,_,htx,hty,parameter_generators p,he,(fricke_relation p (phi p)).mp he⟩
  exact D.smooth_at_cusp P ht
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
