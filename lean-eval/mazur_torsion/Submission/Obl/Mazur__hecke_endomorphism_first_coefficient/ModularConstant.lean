import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.DiscriminantNorm
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Orbit
import Submission.Lib.ModularPolynomialChart.Expansions
/-! Adapted from: here:o037
characteristic five. -/
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open UpperHalfPlane ModularForm EisensteinSeries PowerSeries
open Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Obl.Mazur__x0_section_reducing_to_infinity (phi_coeff_degree)
open scoped PowerSeries MatrixGroups nonZeroDivisors
noncomputable section
/-- The homogeneous form obtained from an integral polynomial of degree at most d. -/
def homogenizeValue {T : Type*} [CommRing T] (P : Polynomial ℤ) (d : ℕ) (u v : T) : T :=
  ∑ i ∈ Finset.range (d+1), (P.coeff i : T) * u^i * v^(d-i)
theorem map_homogenizeValue {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (P : Polynomial ℤ) (d : ℕ) (u v : S) :
    f (homogenizeValue P d u v) = homogenizeValue P d (f u) (f v) := by
  simp only [homogenizeValue, map_sum, map_mul, map_pow, map_intCast]
theorem homogenizeValue_mul {T : Type*} [CommRing T] (P : Polynomial ℤ) (d : ℕ)
    (hd : P.natDegree ≤ d) (u v : T) :
    homogenizeValue P d (u*v) v = P.eval₂ (Int.castRingHom T) u * v^d := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  exact (mul_assoc ..).symm
private abbrev integers := RI
private abbrev castZ := PowerSeries.map (Int.castRingHom integers)
/-- Actual integral power series and the holomorphic functions they expand. -/
private def nomePairs : Subring (integers⟦X⟧ × (ℍ → ℂ)) where
  carrier := {z | HasNomeExpansion integers.subtype z.1 z.2}
  zero_mem' := by simpa [Pi.zero_def, Pi.one_def] using HasNomeExpansion.const (e := integers.subtype) 0
  one_mem' := by simpa [Pi.zero_def, Pi.one_def] using HasNomeExpansion.const (e := integers.subtype) 1
  mul_mem' := fun ha hb => ha.mul hb
  add_mem' := fun ha hb => ha.add hb
  neg_mem' := fun ha => ha.neg
private abbrev series := (RingHom.fst _ _).comp nomePairs.subtype
private abbrev analytic := (RingHom.snd _ _).comp nomePairs.subtype
private abbrev value (τ : ℍ) := (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp analytic
private theorem analytic_injective : Function.Injective analytic := by
  apply (injective_iff_map_eq_zero analytic).mpr
  intro z hz
  exact Subtype.ext (Prod.ext ((HasNomeExpansion.eq_zero_iff Subtype.val_injective z.2).mpr hz) hz)
private theorem E4_nome : HasNomeExpansion integers.subtype (castZ E4Z) E₄ := by
  intro τ
  apply (ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL τ).congr_fun
  intro n
  congr 1
  have he := E_qExpansion_coeff (k := 4) (by decide) (by decide) n
  rw [show bernoulli 4 = -1/30 by rw [bernoulli, bernoulli'_four]; norm_num] at he
  change _ = PowerSeries.coeff n (qExpansion 1 (E (k := 4) _))
  rw [he]
  have hcoeff : coeff n ((240 : ℤ⟦X⟧) * sigmaPS 3) = 240 * coeff n (sigmaPS 3) := by
    rw [← map_ofNat (PowerSeries.C : ℤ →+* ℤ⟦X⟧) 240, coeff_C_mul]
  rw [coeff_map, E4Z, map_add, hcoeff]
  by_cases h : n = 0 <;> simp [sigmaPS, h]
  norm_num
  exact Or.inl (map_ofNat integers.subtype 240)
private theorem delta_nome : HasNomeExpansion integers.subtype (castZ deltaInt) discriminant := by
  intro τ
  have h := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL τ
  change HasSum (fun n => coeff n (qExpansion 1 discriminant) * q τ^n) (discriminant τ) at h
  rw [qExpansion_discriminant_int] at h
  simpa [coeff_map] using h
private def dilate (p : ℕ) [NeZero p] (a : nomePairs) : nomePairs :=
  ⟨(expand p (NeZero.ne p) (series a), fun τ => value (AInf p • τ) a), HasNomeExpansion.expand a.2 p⟩
private def eisenstein : nomePairs := ⟨(castZ E4Z, _), E4_nome⟩
private def deltaPair : nomePairs := ⟨(castZ deltaInt, _), delta_nome⟩
private def translatePair (p : ℕ) [NeZero p] (b : ZMod p) (a : nomePairs) : nomePairs := by
  let z : integers := ⟨zetaM p ^ b.val, RI.pow_mem (zetaM_mem_RI) _⟩
  refine ⟨(rescale z (series a), fun τ => value (Acol p b.val • AInf p • τ) a), ?_⟩
  intro τ
  have hw : wParam p (AInf p • τ) = q τ := by
    rw [wParam, q_eq, coe_AInf_smul]
    congr 1
    field_simp [NeZero.ne (p : ℂ)]
  have hq : q (Acol p b.val • AInf p • τ) = z.val * q τ := by rw [q_Acol_smul, hw, zpow_natCast]
  apply (a.2 (Acol p b.val • AInf p • τ)).congr_fun
  intro n
  rw [hq, mul_pow, coeff_rescale, map_mul, map_pow]
  change z.val^n * (integers.subtype (coeff n a.val.1)) * q τ^n =
    (integers.subtype (coeff n a.val.1)) * (z.val^n * q τ^n)
  ring
private def neighborPair (p : ℕ) [NeZero p] : Option (ZMod p) → nomePairs → nomePairs
  | none => fun a => dilate p (dilate p a)
  | some b => translatePair p b
private theorem value_neighbor (p : ℕ) [NeZero p] (i : Option (ZMod p)) (a : nomePairs) (τ : ℍ) :
    value τ (neighborPair p i a) = value (modularNeighbor p i (AInf p • τ)) a := by
  cases i <;> rfl
private theorem constantCoeff_identity (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    homogenizeValue ((phi p).coeff 0) (p+1) (E₄ τ ^ 3) (discriminant τ) =
      ∏ i : Option (ZMod p), E₄ (modularNeighbor p i τ)^3 := by
  rw [← j_mul_discriminant, homogenizeValue_mul _ _ (phi_coeff_degree p 0)]
  have hc := congrArg (Polynomial.eval 0) (specialize_phi p τ)
  rw [orbitPoly_eval_eq_prod] at hc
  simp only [← Polynomial.coeff_zero_eq_eval_zero, specializeZ, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    Polynomial.coe_eval₂RingHom, zero_sub] at hc
  rw [hc, ← prod_neg_discriminant_neighbors p τ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [neg_mul_neg, ← j_mul_discriminant]
  cases i <;> rfl
private theorem homogeneous_series (p : ℕ) [Fact p.Prime] :
    homogenizeValue ((phi p).coeff 0) (p+1) (series (dilate p eisenstein)^3)
      (series (dilate p deltaPair)) =
        ∏ i, (series (neighborPair p i eisenstein))^3 := by
  have he : homogenizeValue ((phi p).coeff 0) (p+1) ((dilate p eisenstein)^3)
      (dilate p deltaPair) = ∏ i, (neighborPair p i eisenstein)^3 := by
    apply analytic_injective
    funext τ
    change value τ _ = value τ _
    simpa only [map_homogenizeValue, map_pow, map_prod, value_neighbor]
      using! constantCoeff_identity p (AInf p • τ)
  simpa only [map_homogenizeValue, map_pow, map_prod] using congrArg series he
private theorem map_E4Z {T : Type*} [CommRing T] [CharP T 5] (h : ℤ⟦X⟧ →+* T) :
    h E4Z = 1 := by
  have h5 : (5 : T) = 0 := CharP.cast_eq_zero T 5
  have h240 : (240 : T) = 0 := by
    rw [show (240 : T) = 5*48 by norm_num, h5, zero_mul]
  rw [E4Z, map_add, map_one, map_mul, map_ofNat, h240, zero_mul, add_zero]
private theorem homogeneous_mod_five (p : ℕ) [Fact p.Prime]
    {k : Type*} [Field k] [CharP k 5] (r : integers →+* k) :
    homogenizeValue ((phi p).coeff 0) (p+1) 1 (Polynomial.X : Polynomial k) = 1 := by
  have : CharP k⟦X⟧ 5 := charP_of_injective_ringHom (f := (PowerSeries.C : k →+* k⟦X⟧)) C_injective 5
  let red := PowerSeries.map r
  let v := red (series (dilate p deltaPair))
  have hc (n : ℕ) : coeff (p*n) v = r (Int.castRingHom integers (coeff n deltaInt)) := by
    change coeff (p*n) (PowerSeries.map r (expand p (NeZero.ne p) (castZ deltaInt))) = _
    rw [coeff_map, coeff_expand_mul, coeff_map]
  have hv : v ≠ 0 := by
    intro hv
    have h := hc 1
    simp [hv, deltaInt_coeff_one] at h
  have h0 : constantCoeff v = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa only [mul_zero, deltaInt_coeff_zero, map_zero] using hc 0
  have ht : Transcendental k v := by
    intro ha
    obtain ⟨a, ha', b, hb⟩ := ha.exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hv)
    apply ha'
    simpa [h0] using congrArg constantCoeff hb
  have he : red (series (dilate p eisenstein)) = 1 :=
    map_E4Z ((red.comp (expand p (NeZero.ne p)).toRingHom).comp castZ)
  have hn (i : Option (ZMod p)) : red (series (neighborPair p i eisenstein)) = 1 := by
    cases i with
    | none => exact map_E4Z (((red.comp (expand p (NeZero.ne p)).toRingHom).comp
        (expand p (NeZero.ne p)).toRingHom).comp castZ)
    | some b => exact map_E4Z ((red.comp (rescale (⟨(zetaM p)^b.val, RI.pow_mem zetaM_mem_RI _⟩ :
        integers))).comp castZ)
  apply (transcendental_iff_injective.mp ht)
  change (Polynomial.aeval v).toRingHom _ = (Polynomial.aeval v).toRingHom _
  rw [map_homogenizeValue, map_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
  simpa only [map_homogenizeValue, map_prod, map_pow, he, hn, one_pow, Finset.prod_const_one]
    using congrArg red (homogeneous_series p)
/-- Above the reciprocal j-line the leading coefficient of the cleared equation for a
reciprocal Hecke neighbor is identically one in characteristic five. -/
theorem reciprocal_constant_mod_five (p : ℕ) [Fact p.Prime] :
    homogenizeValue ((phi p).coeff 0) (p+1) 1 (Polynomial.X : Polynomial (ZMod 5)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let m := RingHom.ker (Int.castRingHom (ZMod 5))
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Int.castRingHom (ZMod 5)) (ZMod.ringHom_surjective _)
  have : Algebra.IsIntegral ℤ integers := inferInstanceAs (Algebra.IsIntegral ℤ (integralClosure ℤ ℂ))
  obtain ⟨Q, hQ, hQm⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integers) m
  let k := integers ⧸ Q
  let : Field k := Ideal.Quotient.field Q
  have hm : (5 : ℤ) ∈ m := show (5 : ZMod 5) = 0 from CharP.cast_eq_zero _ 5
  rw [Ideal.over_def Q m] at hm
  have h5 : (5 : k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (show (5 : integers) ∈ Q from hm)
  have : CharP k 5 := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr h5
  let f := ZMod.castHom (dvd_refl 5) k
  apply Polynomial.map_injective f f.injective
  change Polynomial.mapRingHom f _ = Polynomial.mapRingHom f _
  rw [map_homogenizeValue, map_one, Polynomial.coe_mapRingHom, Polynomial.map_X]
  exact homogeneous_mod_five p (Ideal.Quotient.mk Q)
theorem reciprocal_constant_eval (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R 5]
    (t : R) : homogenizeValue ((phi p).coeff 0) (p+1) 1 t = 1 := by
  let e := Polynomial.eval₂RingHom (ZMod.castHom (dvd_refl 5) R) t
  simpa only [map_homogenizeValue, map_one, e, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    using congrArg e (reciprocal_constant_mod_five p)
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
