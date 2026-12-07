import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ModularField
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ModularSplitting
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.GoodReduction
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Polynomial IntermediateField FiveMap
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
section Coefficients
variable {R : Type*} [CommRing R]
def legendreA (t : R) := -3*(t^2-t+1)
def legendreB (t : R) := (2*t-1)*(t-2)*(t+1)
theorem legendre_discriminant (t : R) :
    4*legendreA t^3+27*legendreB t^2 = -729*t^2*(1-t)^2 := by
  unfold legendreA legendreB
  ring
end Coefficients
section Invariant
variable {K : Type*} [Field K] [CharZero K]
def legendreJ (t : K) := 256*(t^2-t+1)^3/(t^2*(1-t)^2)
private theorem legendreJ_ratio (t : K) :
    6912*legendreA t^3/(4*legendreA t^3+27*legendreB t^2) = legendreJ t := by
  rw [legendre_discriminant]
  unfold legendreA legendreJ
  rw [show (-729:K)*t^2*(1-t)^2 = -729*(t^2*(1-t)^2) by ring,
    show (6912:K)*(-3*(t^2-t+1))^3 = -729*(256*(t^2-t+1)^3) by ring]
  exact mul_div_mul_left _ _ (by norm_num : (-729:K) ≠ 0)
theorem legendreJ_transcendental {t : K} (ht : Transcendental ℚ t) :
    Transcendental ℚ (legendreJ t) := by
  intro hj
  let J := ℚ⟮legendreJ t⟯
  let : Algebra.IsAlgebraic ℚ J := isAlgebraic_adjoin_simple hj.isIntegral
  let j : J := ⟨_,mem_adjoin_simple_self ℚ _⟩
  let G : J[X] := 256*(X^2-X+1)^3-C j*X^2*(1-X)^2
  apply ht.extendScalars J
  refine ⟨G,?_,?_⟩
  · intro he
    have := congrArg (eval (0:J)) he
    norm_num [G] at this
  · have ht' : 1-t ≠ 0 := fun he => ht (sub_eq_zero.mp he ▸ isAlgebraic_one)
    have h₀ := ht.ne_zero
    change G.eval₂ (algebraMap J K) t = 0
    simp only [G,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_ofNat,eval₂_X,eval₂_add,eval₂_one,eval₂_C]
    change 256*(t^2-t+1)^3-legendreJ t*t^2*(1-t)^2 = 0
    unfold legendreJ
    field_simp
    ring
end Invariant
/-- A characteristic-zero algebraic extension of a rational function field in
one parameter over the rationals admits a complex embedding. -/
theorem complex_embedding_of_ratFunc {K : Type*} [Field K] [Algebra (RatFunc ℚ) K]
    [Algebra.IsAlgebraic (RatFunc ℚ) K] : Nonempty (K →+* ℂ) := by
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have ht : Transcendental ℚ (liouvilleNumber 2) :=
    (transcendental_liouvilleNumber (by decide)).extendScalars ℚ
  have ht' : Transcendental ℚ (algebraMap ℝ ℂ (liouvilleNumber 2)) :=
    fun h => ht ((isAlgebraic_algHom_iff (algebraMap ℝ ℂ).toRatAlgHom
      (algebraMap ℝ ℂ).injective).mp h)
  let e := RatFunc.algEquivOfTranscendental _ ht'
  let : Algebra (RatFunc ℚ) ℂ := ((adjoin ℚ {algebraMap ℝ ℂ (liouvilleNumber 2)}).val.toRingHom.comp
    e.toRingHom).toAlgebra
  exact ⟨(IsAlgClosed.lift (R := RatFunc ℚ) (S := K) (M := ℂ)).toRingHom⟩
universe u v
/-- A monic separable polynomial on the Legendre base whose generic splitting
field contains the q-expansion field with the prescribed source j. -/
theorem legendre_periodic_cover {R : Type u} [CommRing R] [Nontrivial R] (i : BaseRing →+* R)
    (t : R) (ht : IsUnit t) (ht' : IsUnit (1-t)) (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) :
    ∃ F : R[X], F.Monic ∧ F.Separable ∧
      ∀ (K : Type v) [Field K] [CharZero K] (_c : K →+* ℂ) (f : R →+* K),
        Transcendental ℚ (f t) → (F.map f).Splits →
        ∃ φ : functionField p →+* K, φ (sourceParameter p)⁻¹ = legendreJ (f t) := by
  have hd : IsUnit (4*legendreA t^3+27*legendreB t^2) := by
    rw [legendre_discriminant]
    have hu : IsUnit (-729:R) := by
      simpa only [map_intCast, Int.cast_neg, Int.cast_ofNat,map_neg,map_ofNat] using
        (base_int_unit (-729) (by decide)).map i
    exact (hu.mul (ht.pow 2)).mul (ht'.pow 2)
  obtain ⟨F,hF,hs,ha⟩ := exists_monic_periodic i _ _ hd (p-2)
  rw [show p-2+1 = p-1 by omega] at ha
  refine ⟨F,hF,hs,?_⟩
  intro K _ _ c f htrans hsplit
  have hper := hsplit.of_dvd (hF.map f).ne_zero ((ha.map (mapRingHom f)).dvd)
  change ((periodicPolynomial (legendreA t) (legendreB t) (p-1)).map f).Splits at hper
  rw [map_periodic] at hper
  have hA : f (legendreA t) = legendreA (f t) := by simp only [legendreA,map_neg,map_mul,map_sub,map_pow,map_add,map_one,map_ofNat]
  have hB : f (legendreB t) = legendreB (f t) := by simp only [legendreB,map_mul,map_sub,map_add,map_one,map_ofNat]
  rw [hA,hB] at hper
  have hd' : 4*legendreA (f t)^3+27*legendreB (f t)^2 ≠ 0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,hA,hB] using (hd.map f).ne_zero
  obtain ⟨y,hy⟩ := exists_modular_root_of_splits c p hp5 _ _ hd' hper
  rw [legendreJ_ratio] at hy
  obtain ⟨φ,hφ,_⟩ := embedding_of_modular_root p (legendreJ_transcendental htrans) hy
  exact ⟨φ,hφ⟩
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
