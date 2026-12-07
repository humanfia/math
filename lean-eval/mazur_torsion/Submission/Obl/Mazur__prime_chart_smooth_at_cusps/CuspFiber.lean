import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.FrickeStalk
namespace Submission.Obl.Mazur__prime_chart_smooth_at_cusps
open Polynomial IsLocalRing Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCusps Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Lib.CuspTangent Submission.Obl.Mazur__x0_section_reducing_to_infinity
open scoped PowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]
/-- Constant term of the integral expansion at infinity. -/
def infinityChar : chartAlgebra p →ₐ[BaseRing] BaseRing :=
  { PowerSeries.constantCoeff.comp (chartAlgebra p).val.toRingHom with
    commutes' := PowerSeries.constantCoeff_C }
def infinityValue (k : Type*) [Field k] [Algebra BaseRing k] : chartAlgebra p →ₐ[BaseRing] k :=
  (Algebra.ofId BaseRing k).comp (infinityChar p)
def zeroValue (k : Type*) [Field k] [Algebra BaseRing k] : chartAlgebra p →ₐ[BaseRing] k :=
  (Algebra.ofId BaseRing k).comp (zeroCuspChar p)
private theorem root_one_of_ne_zero {k : Type*} [Field k] (e : chartAlgebra p →+* k)
    (ht : e (parameter p) = 0) (hz : e (cuspCoordinate p) ≠ 0) : e (cuspCoordinate p) = 1 := by
  have H := congrArg e (cuspCoordinate_root p)
  rw [map_eval_cuspEquation, ht, cuspEquation_zero] at H
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, phi_corner, Int.cast_neg, Int.cast_one,
    neg_one_mul, map_zero, ← sub_eq_add_neg, pow_succ] at H
  exact mul_left_cancel₀ (pow_ne_zero p hz) (by simpa only [mul_one] using sub_eq_zero.mp H)
/-- Over any residue characteristic on this base, a point with cusp coordinate
nonzero and t=0 is the width-one cusp. -/
theorem eq_infinity_of_cuspCoordinate_ne_zero {k : Type*} [Field k] [Algebra BaseRing k]
    (e : chartAlgebra p →ₐ[BaseRing] k) (ht : e (parameter p) = 0) (hz : e (cuspCoordinate p) ≠ 0) :
    e = infinityValue p k := by
  let c := infinityValue p k
  let z := cuspCoordinate p
  have h1 : e z = c z := (root_one_of_ne_zero p e.toRingHom ht hz).trans (by
    change 1 = algebraMap BaseRing k (PowerSeries.constantCoeff (z : PowerSeries BaseRing))
    rw [cuspCoordinate_const, map_one])
  have heLine : e.comp (lineToChart p) = c.comp (lineToChart p) := by
    apply AlgHom.adjoin_ext
    rintro _ rfl
    change e (parameter p) = algebraMap BaseRing k (PowerSeries.constantCoeff invJ)
    rw [ht, invJ_const, map_zero]
  have heP (P : reciprocalLine[X]) : e (aeval z P) = c (aeval z P) := by
    have eq := congrArg AlgHom.toRingHom heLine
    change e.toRingHom.comp (algebraMap reciprocalLine (chartAlgebra p)) =
      c.toRingHom.comp (algebraMap reciprocalLine (chartAlgebra p)) at eq
    change e.toRingHom _ = c.toRingHom _
    simp only [aeval_def, hom_eval₂, eq, show e.toRingHom z = c.toRingHom z from h1]
  obtain ⟨Q, _, _, _, hu, hden⟩ := cusp_minpoly_presentation p
  let d := aeval z Q.derivative
  have hdu : IsUnit (infinityChar p d) := notMem_maximalIdeal.mp <|
    (IsLocalization.AtPrime.isUnit_to_map_iff (cuspStalk p) (cuspPoint p).asIdeal d).mp hu
  have hd : c d ≠ 0 := (hdu.map (algebraMap BaseRing k)).ne_zero
  ext a
  obtain ⟨P, hP⟩ := hden a
  apply mul_left_cancel₀ hd
  calc
    _ = e (aeval z P) := by rw [hP, map_mul, ← heP Q.derivative]
    _ = c (aeval z P) := heP P
    _ = _ := by rw [hP, map_mul]
private abbrev w := (exists_fricke p).choose
private abbrev T := sourceParameter p
private abbrev U := targetParameter p
private abbrev Z := chartToFunction p (cuspCoordinate p)
private def cornerForm {A : Type*} [CommRing A] (t u z v : A) : A :=
  z + (phiCoeff p 0 (p+1) : A)*v + ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p+1),
    (phiCoeff p i j : A)*t^(p-j)*u^(p-i)
private theorem map_cornerForm {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (t u z v : A) :
    f (cornerForm p t u z v) = cornerForm p (f t) (f u) (f z) (f v) := by simp [cornerForm]
private theorem cornerForm_zero {k : Type*} [Field k] : cornerForm p (0:k) 0 0 0 = -1 := by
  simp only [cornerForm, mul_zero, zero_add]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr p.lt_succ_self)]
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr p.lt_succ_self)]
    · simp [phi_corner]
    · intro j hj hne
      have := Finset.mem_range.mp hj
      simp [zero_pow (show p-j ≠ 0 by omega)]
  · intro i hi hne
    have := Finset.mem_range.mp hi
    simp [zero_pow (show p-i ≠ 0 by omega)]
private theorem clear_cusp_poles {K : Type*} [Field K] (t u z v : K)
    (ht : t ≠ 0) (hu : u ≠ 0) (hz : z*u = t^p) (hz' : v*t = u^p)
    (hrel : bivarEval (phi p) t⁻¹ u⁻¹ = 0) :
    z + (phiCoeff p 0 (p+1) : K)*v + ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p+1),
      (phiCoeff p i j : K)*t^(p-j)*u^(p-i) = 0 := by
  let scale := t ^ p * u ^ p
  have cut {x : K} (hx : x ≠ 0) {n : ℕ} (hn : n ≤ p) : x^p * x⁻¹^n = x^(p-n) := by
    nth_rw 1 [← Nat.sub_add_cancel hn]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  have cut₁ {x : K} (hx : x ≠ 0) : x^p * x⁻¹^(p+1) = x⁻¹ := by
    rw [pow_succ, ← mul_assoc, cut hx le_rfl, Nat.sub_self, pow_zero, one_mul]
  have hmain : scale*((u)⁻¹^(p+1) + (phiCoeff p 0 (p+1) : K)*(t)⁻¹^(p+1)) =
      z + (phiCoeff p 0 (p+1) : K) * v := by
    rw [(eq_mul_inv_iff_mul_eq₀ hu).mpr hz, (eq_mul_inv_iff_mul_eq₀ ht).mpr hz']
    dsimp only [scale]
    linear_combination t ^ p * cut₁ hu + (phiCoeff p 0 (p+1) : K) * u ^ p * cut₁ ht
  rw [eval_phi_box] at hrel
  have h := congrArg (scale * ·) hrel
  simp only [mul_add, Finset.mul_sum, mul_zero] at h
  rw [← hmain, mul_add]
  convert h using 2
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [← cut ht (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), ← cut hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  dsimp only [scale]
  ring
private theorem corner_identity :
    Z p + (phiCoeff p 0 (p+1) : functionField p) * w p (Z p) +
      ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p+1),
        (phiCoeff p i j : functionField p) * T p ^ (p-j) * U p ^ (p-i) = 0 := by
  have ht : T p ≠ 0 := by
    intro h
    have h' := congrArg (functionField p).subtype h
    change algebraMap (PowerSeries BaseRing) _ invJ = 0 at h'
    exact invJ_transcendental (IsFractionRing.to_map_eq_zero_iff.mp h' ▸ isAlgebraic_zero)
  have hu : U p ≠ 0 := by
    change targetParameter p ≠ 0
    rw [← (exists_fricke p).choose_spec.1]
    exact (map_ne_zero_iff _ (w p).injective).mpr ht
  have hz : Z p * U p = T p ^ p := by
    apply Subtype.ext
    exact (map_mul (algebraMap (PowerSeries BaseRing) _) ..).symm.trans
      ((congrArg (algebraMap (PowerSeries BaseRing) _) (cuspCoordinate_mul p)).trans (map_pow ..))
  have hz' : w p (Z p) * T p = U p ^ p := by
    simpa only [map_mul, map_pow, (exists_fricke p).choose_spec.1, (exists_fricke p).choose_spec.2.1]
      using congrArg (w p) hz
  have hrel : bivarEval (phi p) (T p)⁻¹ (U p)⁻¹ = 0 := (functionField p).subtype.injective <| by
    rw [map_bivarEval, map_zero]; exact chart_modular_equation p
  exact clear_cusp_poles p _ _ _ _ ht hu hz hz' hrel
private def frickeAtPrime (I : Ideal (chartAlgebra p)) [I.IsPrime] (ht : parameter p ∈ I) :
    chartAlgebra p →+* chartLocalRing p I :=
  ((w p).toRingHom.comp (chartToFunction p)).codRestrict (chartLocalRing p I) (fricke_chart_regular p I ht)
private theorem nonzero_coordinate_or_fricke {k : Type*} [Field k]
    (I : Ideal (chartAlgebra p)) [I.IsPrime] (ht : parameter p ∈ I) (e : chartLocalRing p I →+* k)
    (he : e (algebraMap (chartAlgebra p) (chartLocalRing p I) (parameter p)) = 0) :
    e (algebraMap (chartAlgebra p) (chartLocalRing p I) (cuspCoordinate p)) ≠ 0 ∨
      e (frickeAtPrime p I ht (cuspCoordinate p)) ≠ 0 := by
  let S := chartLocalRing p I
  let t := algebraMap (chartAlgebra p) S (parameter p)
  let u : S := ⟨U p, targetParameter_mem_chartLocalRing p I ht⟩
  let z := algebraMap (chartAlgebra p) S (cuspCoordinate p)
  let v := frickeAtPrime p I ht (cuspCoordinate p)
  have hu : e u = 0 := targetParameter_residue p I ht e he
  have eq : cornerForm p t u z v = 0 := by
    apply Subtype.val_injective
    exact (map_cornerForm p S.val.toRingHom t u z v).trans (corner_identity p)
  have q := (map_cornerForm p e t u z v).symm.trans ((congrArg e eq).trans e.map_zero)
  by_contra! h
  change e z = 0 ∧ e v = 0 at h
  rw [show e t = 0 from he, hu, h.1, h.2, cornerForm_zero] at q
  exact neg_ne_zero.mpr one_ne_zero q
private abbrev toSeriesField := algebraMap (PowerSeries BaseRing) (FractionRing (PowerSeries BaseRing))
private theorem fricke_fraction_at_infinity (b : chartAlgebra p) :
    ∃ a d : chartAlgebra p, IsUnit (infinityChar p d) ∧
      w p (chartToFunction p b) * chartToFunction p d = chartToFunction p a ∧
      zeroCuspChar p b * infinityChar p d = infinityChar p a := by
  have ht : parameter p ∈ (cuspPoint p).asIdeal := by
    change PowerSeries.constantCoeff invJ ∈ maximalIdeal BaseRing
    rw [invJ_const]; exact Ideal.zero_mem _
  obtain ⟨a, d, hd, h⟩ := fricke_chart_regular p _ ht b
  have hdu : IsUnit (infinityChar p d) := notMem_maximalIdeal.mp hd
  have hn : chartToFunction p d ≠ 0 := by
    have := chart_isFractionRing p
    apply (map_ne_zero_iff _ (IsFractionRing.injective (chartAlgebra p) (functionField p))).mpr
    exact mem_nonZeroDivisors_iff_ne_zero.mp ((cuspPoint p).asIdeal.primeCompl_le_nonZeroDivisors hd)
  have hm := (eq_mul_inv_iff_mul_eq₀ hn).mp h
  refine ⟨a, d, hdu, hm, ?_⟩
  have hₛ : zeroCuspSeries p b * (d : PowerSeries BaseRing) = (a : PowerSeries BaseRing) := by
    apply IsFractionRing.injective (PowerSeries BaseRing) (FractionRing (PowerSeries BaseRing))
    rw [map_mul]
    change toSeriesField (zeroCuspSeries p b) * _ = _
    rw [show toSeriesField (zeroCuspSeries p b) = frickeExpansion p (chartToFunction p b) from
      (exists_fricke_series p).choose_spec b]
    exact (map_mul (functionField p).subtype ..).symm.trans (congrArg (functionField p).subtype hm)
  exact (PowerSeries.constantCoeff.map_mul ..).symm.trans (congrArg PowerSeries.constantCoeff hₛ)
private theorem fricke_fixes_base (r : BaseRing) :
    w p (chartToFunction p (algebraMap BaseRing (chartAlgebra p) r)) =
      chartToFunction p (algebraMap BaseRing (chartAlgebra p) r) := by
  let f := (chartToFunction p).comp (algebraMap BaseRing (chartAlgebra p))
  have : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  have : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero (PowerSeries BaseRing)
  have : CharZero (functionField p) := (functionField p).subtype.charZero
  exact (map_baseRat ((w p).toRingHom.comp f) r).trans (map_baseRat f r).symm
/-- The geometric fiber above t=0 consists exactly of the two standard cusps.
This holds over every field with a map from the base, in both residue characteristics. -/
theorem eq_infinity_or_zero_of_parameter_zero {k : Type*} [Field k] [Algebra BaseRing k]
    (e : chartAlgebra p →ₐ[BaseRing] k) (ht : e (parameter p) = 0) :
    e = infinityValue p k ∨ e = zeroValue p k := by
  let I := RingHom.ker e.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime e.toRingHom
  let S := chartLocalRing p I
  have htI : parameter p ∈ I := ht
  let g := algebraMap (chartAlgebra p) S
  let fw := frickeAtPrime p I htI
  have units (s : I.primeCompl) : IsUnit (e.toRingHom s.val) := isUnit_iff_ne_zero.mpr s.property
  let E : S →+* k := IsLocalization.lift units
  have hE (a : chartAlgebra p) : E (g a) = e a := IsLocalization.lift_eq units a
  have he' (r : BaseRing) : fw (algebraMap BaseRing (chartAlgebra p) r) =
      g (algebraMap BaseRing (chartAlgebra p) r) := Subtype.ext (fricke_fixes_base p r)
  let e' : chartAlgebra p →ₐ[BaseRing] k := {
    E.comp fw with commutes' := fun r => (congrArg E (he' r)).trans ((hE _).trans (e.commutes r)) }
  have htE : E (g (parameter p)) = 0 := (hE _).trans ht
  have ht' : e' (parameter p) = 0 := by
    have hfu : fw (parameter p) = ⟨U p, targetParameter_mem_chartLocalRing p I htI⟩ :=
      Subtype.ext (exists_fricke p).choose_spec.1
    exact (congrArg E hfu).trans (targetParameter_residue p I htI E htE)
  obtain ha | hb := nonzero_coordinate_or_fricke p I htI E htE
  · exact Or.inl (eq_infinity_of_cuspCoordinate_ne_zero p e ht (hE _ ▸ ha))
  right
  have h' := eq_infinity_of_cuspCoordinate_ne_zero p e' ht' hb
  have hdE (a : chartAlgebra p) : E (fw a) = algebraMap BaseRing k (infinityChar p a) :=
    DFunLike.congr_fun h' a
  ext b
  obtain ⟨a, d, hd, hm, heq⟩ := fricke_fraction_at_infinity p b
  have hf : g b * fw d = fw a := by
    apply Subtype.ext
    have h := congrArg (w p) hm
    rw [map_mul, (exists_fricke p).choose_spec.2.2] at h
    exact h
  apply mul_right_cancel₀ (hd.map (algebraMap BaseRing k)).ne_zero
  calc
    e b * _ = E (g b * fw d) := by rw [E.map_mul, hE, hdE]
    _ = E (fw a) := congrArg E hf
    _ = _ := (hdE a).trans ((congrArg (algebraMap BaseRing k) heq).symm.trans (map_mul _ _ _))
/-- Every scheme point over t=0 lies on one of the two cusp sections above its
own image in Spec R. This also describes the generic points of both horizontal divisors. -/
theorem point_over_cusp (x : PrimeSpectrum (chartAlgebra p)) (hx : parameter p ∈ x.asIdeal) :
    let y := PrimeSpectrum.comap (algebraMap BaseRing (chartAlgebra p)) x
    x = PrimeSpectrum.comap (infinityChar p).toRingHom y ∨
      x = PrimeSpectrum.comap (zeroCuspChar p).toRingHom y := by
  let k := x.asIdeal.ResidueField
  let f := algebraMap (chartAlgebra p) k
  let baseMap := algebraMap BaseRing (chartAlgebra p)
  let := (f.comp baseMap).toAlgebra
  let e : chartAlgebra p →ₐ[BaseRing] k := { f with commutes' _ := rfl }
  have hk (b : chartAlgebra p) : f b = 0 ↔ b ∈ x.asIdeal :=
    Ideal.algebraMap_residueField_eq_zero
  have H (c : chartAlgebra p →ₐ[BaseRing] BaseRing) (h : ∀ b, f b = f (baseMap (c b))) :
      x = PrimeSpectrum.comap c.toRingHom (PrimeSpectrum.comap baseMap x) := by
    apply PrimeSpectrum.ext
    ext b
    change b ∈ x.asIdeal ↔ baseMap (c b) ∈ x.asIdeal
    rw [← hk, ← hk, h b]
  obtain hh | hh := eq_infinity_or_zero_of_parameter_zero p e ((hk _).mpr hx)
  · exact Or.inl (H _ fun b => DFunLike.congr_fun hh b)
  · exact Or.inr (H _ fun b => DFunLike.congr_fun hh b)
end
end Submission.Obl.Mazur__prime_chart_smooth_at_cusps
