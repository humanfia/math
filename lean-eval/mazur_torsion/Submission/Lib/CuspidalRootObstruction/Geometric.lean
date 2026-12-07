import Submission.Lib.CuspidalRootObstruction.Rational
import Submission.Lib.CuspDiskDescent.BranchDescent
namespace Submission.Lib.CuspidalRootObstruction
open PowerSeries
open scoped PowerSeries TensorProduct
open Submission.Lib.CuspDiskDescent
noncomputable section
private abbrev ZS := PowerSeries ℤ
private abbrev ZF := FractionRing ZS
private abbrev FF (K : Type*) [Field K] := FractionRing K⟦X⟧
private abbrev iZ := algebraMap ZS ZF
private abbrev iK (K : Type*) [Field K] := algebraMap K⟦X⟧ (FF K)
private abbrev intMap (K : Type*) [Field K] := PowerSeries.map (Int.castRingHom K)
local instance : CharZero ZS := constantCoeff.charZero
local instance : CharZero ZF := IsFractionRing.charZero ZS
local instance (K : Type*) [Field K] [CharZero K] : CharZero K⟦X⟧ := constantCoeff.charZero
local instance (K : Type*) [Field K] [CharZero K] : CharZero (FF K) := IsFractionRing.charZero K⟦X⟧
local instance : Algebra ℤ ZF := Ring.toIntAlgebra _
local instance : Algebra ℤ ZS := Ring.toIntAlgebra _
local instance (K : Type*) [Field K] : Algebra ℤ K⟦X⟧ := Ring.toIntAlgebra _
private abbrev coeffChange (K : Type*) [Field K] : K ⊗[ℤ] ZS →ₐ[K] K⟦X⟧ :=
  AlgHom.liftEquiv _ _ _ _ (intMap K).toIntAlgHom
/-- Fractions of finite linear combinations of integral series with coefficients in K. -/
def expandedField (K : Type*) [Field K] : Subfield (FF K) :=
  Subfield.closure ((iK K).comp (coeffChange K).toRingHom).range
/-- Extending integer coefficients gives a field embedding on fractions. -/
def mapIntFraction (K : Type*) [Field K] [CharZero K] : ZF →+* FF K :=
  IsFractionRing.lift (g := (iK K).comp (intMap K))
    ((IsFractionRing.injective K⟦X⟧ (FF K)).comp
      (PowerSeries.map_injective (Int.castRingHom K) Int.cast_injective))
theorem intFraction_apply (K : Type*) [Field K] [CharZero K] (s : ZS) :
    mapIntFraction K (iZ s) = iK K (intMap K s) :=
  IsFractionRing.lift_algebraMap (g := (iK K).comp (intMap K)) _ s
private theorem tensor_mem (K : Type*) [Field K] (a : K ⊗[ℤ] ZS) :
    iK K (coeffChange K a) ∈ expandedField K := Subfield.subset_closure ⟨a, rfl⟩
theorem expandedField_const (K : Type*) [Field K] (c : K) :
    iK K (C c) ∈ expandedField K := by
  simpa only [coeffChange, AlgHom.liftEquiv_tmul, map_one, smul_eq_C_mul, mul_one]
    using tensor_mem K (c ⊗ₜ[ℤ] (1 : ZS))
theorem expandedField_intFrac (K : Type*) [Field K] [CharZero K] (v : ZF) :
    mapIntFraction K v ∈ expandedField K := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective ZS v
  rw [map_div₀, intFraction_apply, intFraction_apply]
  apply (expandedField K).div_mem <;>
    simpa only [coeffChange, AlgHom.liftEquiv_tmul, one_smul, RingHom.toIntAlgHom_apply] using tensor_mem K (1 ⊗ₜ[ℤ] _)
/-- A coefficient projection on a finite linear combination of integral series. -/
private def projectTensor {K : Type*} [Field K] [CharZero K] (l : K →ₗ[ℚ] ℚ) :
    K ⊗[ℤ] ZS →ₗ[ℤ] ℚ ⊗[ℤ] ZS :=
  TensorProduct.map (l.restrictScalars ℤ) LinearMap.id
private theorem project_coeff {K : Type*} [Field K] [CharZero K] (l : K →ₗ[ℚ] ℚ)
    (u : K ⊗[ℤ] ZS) (n : ℕ) :
    coeff n (coeffChange ℚ (projectTensor l u)) = l (coeff n (coeffChange K u)) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul c s =>
    simp only [projectTensor, coeffChange, AlgHom.liftEquiv_tmul, coeff_smul]
    change l c * ((coeff n s : ℤ) : ℚ) = l (c * ((coeff n s : ℤ) : K))
    rw [mul_comm c, mul_comm (l c)]
    simpa only [zsmul_eq_mul] using (map_zsmul l (coeff n s) c).symm
private def tensorRatToFraction : ℚ ⊗[ℤ] ZS →ₐ[ℚ] ZF :=
  AlgHom.liftEquiv _ _ _ _ iZ.toIntAlgHom
private theorem tensorRatToFraction_spec (a : ℚ ⊗[ℤ] ZS) :
    mapIntFraction ℚ (tensorRatToFraction a) = iK ℚ (coeffChange ℚ a) := by
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul c s =>
    simp only [coeffChange, tensorRatToFraction, AlgHom.liftEquiv_tmul, Algebra.smul_def,
      map_mul]
    have hC : (iK ℚ).comp (C : ℚ →+* PowerSeries ℚ) = Rat.castHom _ := Subsingleton.elim _ _
    change mapIntFraction ℚ (c : ZF) * mapIntFraction ℚ (iZ s) = iK ℚ (C c) * _
    rw [map_ratCast, intFraction_apply]
    exact congrArg (· * iK ℚ (intMap ℚ s)) (RingHom.congr_fun hC c).symm
/-- If a series with rational coefficients becomes a fraction of K-linear
combinations of integral series, it was already a fraction of integral series.
Project a nonzero denominator coefficient to a nonzero rational coordinate. -/
theorem descend_expanded_fraction {K : Type*} [Field K] [CharZero K] (b : PowerSeries ℚ)
    (h : iK K (PowerSeries.map (Rat.castHom K) b) ∈ expandedField K) :
    ∃ u : ZF, mapIntFraction ℚ u = iK ℚ b := by
  let j := (iK K).comp (coeffChange K).toRingHom
  let f := PowerSeries.map (Rat.castHom K)
  have hb : iK K (f b) ∈ Subfield.closure (j.range : Set (FF K)) := h
  obtain ⟨_, hu, _, hv, hdiv⟩ := Subfield.mem_closure_iff.mp hb
  rw [Subring.closure_eq] at hu hv
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv
  by_cases hz : j v = 0
  · have hzero : b = 0 := by
      apply (map_eq_zero_iff f (PowerSeries.map_injective (Rat.castHom K) Rat.cast_injective)).mp
      apply (map_eq_zero_iff _ (IsFractionRing.injective K⟦X⟧ (FF K))).mp
      simpa [hz] using hdiv.symm
    exact ⟨0, by simp [hzero]⟩
  have hmul : coeffChange K u = f b * coeffChange K v :=
    IsFractionRing.injective K⟦X⟧ (FF K) (by rw [map_mul]; exact (div_eq_iff hz).mp hdiv)
  have hne : coeffChange K v ≠ 0 := fun h => hz (show iK K (coeffChange K v) = 0 by rw [h, map_zero])
  obtain ⟨n, hn⟩ := exists_coeff_ne_zero_iff_ne_zero.mpr hne
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  let a := projectTensor l u
  let d := projectTensor l v
  have hd : coeffChange ℚ d ≠ 0 := fun h => hl <| (project_coeff l v n).symm.trans (by
    change coeff n (coeffChange ℚ d) = 0
    rw [h, map_zero])
  have he : coeffChange ℚ a = b * coeffChange ℚ d := by
    ext k
    rw [show coeff k (coeffChange ℚ a) = _ from project_coeff l u k, hmul,
      coeff_mul, map_sum, coeff_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [show coeff m.2 (coeffChange ℚ d) = _ from project_coeff l v m.2]
    change l (coeff m.1 (PowerSeries.map _ b) * _) = _
    rw [coeff_map]
    change l (((coeff m.1 b : ℚ) : K) * _) = _
    simpa only [Rat.smul_def, Rat.cast_id] using
      l.map_smul (coeff m.1 b) (coeff m.2 (coeffChange K v))
  refine ⟨tensorRatToFraction a / tensorRatToFraction d, ?_⟩
  rw [map_div₀, tensorRatToFraction_spec, tensorRatToFraction_spec,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd), he, map_mul]
private theorem map_rat_intMap (K : Type*) [Field K] [CharZero K] (s : ZS) :
    PowerSeries.map (Rat.castHom K) (intMap ℚ s) = intMap K s := by
  ext n
  simp [intMap, coeff_map]
/-- Extract the rational, normalized branch of an m-th root of a rational
series with leading coefficient one. -/
private theorem descend_unit_root {K : Type*} [Field K] [CharZero K]
    (s : PowerSeries ℚ) {m : ℕ} (hm : 0 < m) (b : PowerSeries K)
    (hb : b^m = PowerSeries.map (Rat.castHom K) s) (h₀ : constantCoeff b = 1) :
    ∃ t : PowerSeries ℚ, PowerSeries.map (Rat.castHom K) t = b := by
  let P : Polynomial (PowerSeries ℚ) := Polynomial.X^m - Polynomial.C s
  apply powerSeries_descends_of_simple_root (Rat.castHom K) P b 1 (by simpa using h₀)
  · simp [P, hb]
  · simp [P, Polynomial.derivative_pow, hm.ne']
/-- The first coefficient obstruction still holds after extending the
constants to any characteristic-zero field. -/
theorem dvd_linear_over_constants {K : Type*} [Field K] [CharZero K]
    (s : ZS) (hs : constantCoeff s = 1) {m d : ℕ} (hm : 0 < m)
    (v : FF K) (hv : v ∈ expandedField K) (c : K) (hc : c ≠ 0)
    (h : v ^ m = iK K (C c) * (iK K (intMap K s)) ^ d) :
    (m : ℤ) ∣ (d : ℤ) * coeff 1 s := by
  have h' : v ^ m = iK K (C c * (intMap K s)^d) := by simpa only [map_mul, map_pow] using h
  obtain ⟨b,hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := PowerSeries K)).mp
    (IsIntegral.of_pow hm (h' ▸ isIntegral_algebraMap (x := C c * (intMap K s)^d)))
  have hb' : b^m = C c * (intMap K s)^d := IsFractionRing.injective K⟦X⟧ (FF K) (by rw [map_pow,hb,h'])
  have hsK : constantCoeff (intMap K s) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hs, map_one]
  let a := constantCoeff b
  have ha : a^m = c := by
    simpa only [a, map_pow, map_mul, constantCoeff_C, hsK, one_pow, mul_one] using
      congrArg constantCoeff hb'
  have hane : a ≠ 0 := fun haz => hc (ha.symm.trans (by simp [haz, hm.ne']))
  let b₁ := b * C a⁻¹
  have h₁ : constantCoeff b₁ = 1 := by
    change constantCoeff (b * C a⁻¹) = 1
    rw [map_mul, constantCoeff_C]
    exact mul_inv_cancel₀ hane
  have hpow : b₁^m = (intMap K s)^d := by
    change (b * C a⁻¹)^m = _
    rw [mul_pow, ← map_pow, inv_pow, ha, hb', mul_right_comm, ← map_mul,
      mul_inv_cancel₀ hc, map_one, one_mul]
  let sQ := intMap ℚ s
  obtain ⟨t, ht⟩ := descend_unit_root (sQ^d) hm b₁ (by rw [map_pow,map_rat_intMap,hpow]) h₁
  have ht' : t^m = sQ^d := (PowerSeries.map_injective (Rat.castHom K) Rat.cast_injective) (by
    rw [map_pow, ht, map_pow, map_rat_intMap, hpow])
  have hmem : iK K (PowerSeries.map (Rat.castHom K) t) ∈ expandedField K := by
    rw [ht, show b₁ = b * C a⁻¹ from rfl, map_mul, hb]
    exact (expandedField K).mul_mem hv (expandedField_const K _)
  obtain ⟨u, hu⟩ := descend_expanded_fraction t hmem
  apply dvd_linear_of_power s hs hm u 1 one_ne_zero
  simp only [Rat.cast_one, one_mul]
  apply (mapIntFraction ℚ).injective
  rw [map_pow, hu, ← map_pow, ht', map_pow, map_pow, intFraction_apply]
/-- The power equation of a principal multiple of the geometric cusp
difference forces the same divisibility as over the rational model. -/
theorem levelPred_dvd_geometric_discrRatio {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact p.Prime] (d : ℕ) (v : FF K) (hv : v ∈ expandedField K)
    (c : K) (hc : c ≠ 0)
    (h : v^(p-1) = iK K (C c) * (mapIntFraction K (discrRatio p))^d) :
    p-1 ∣ 24*d := by
  have hp := (Fact.out : p.Prime).one_lt
  let x := mapIntFraction K (iZ X)
  have hx : x ≠ 0 := (map_ne_zero (mapIntFraction K)).mpr
    ((map_ne_zero_iff iZ (IsFractionRing.injective _ _)).mpr X_ne_zero)
  have hnorm : (v / x^d)^(p-1) = iK K (C c) * (iK K (intMap K (ratioUnit p)))^d := by
    rw [div_pow, h, discrRatio_eq, map_mul, map_pow, intFraction_apply K (ratioUnit p), mul_pow]
    change _ * ((x ^ (p-1))^d * _) / ((x^d)^(p-1)) = _
    rw [← pow_mul, ← pow_mul, mul_comm (p-1) d]
    field_simp [hx]
  have hv' : v / x^d ∈ expandedField K :=
    (expandedField K).div_mem hv ((expandedField K).pow_mem (expandedField_intFrac K _) _)
  have hd := dvd_linear_over_constants (ratioUnit p) (ratioUnit_const p) (by omega : 0 < p-1)
    _ hv' c hc hnorm
  rw [ratioUnit_linear hp, mul_comm] at hd
  exact_mod_cast hd
end
end Submission.Lib.CuspidalRootObstruction
