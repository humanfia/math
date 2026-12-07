import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.ModularConstant
import Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension.HeckeGenericOrbit
import Submission.Lib.AbelSumDetection.SmoothLifting
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Coordinate
/-! Adapted from: here:o037
Integrality of the reciprocal coordinates of the prime Hecke branches. -/
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open Polynomial Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Obl.Mazur__x0_section_reducing_to_infinity (phi_coeff_degree)
open Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open scoped Polynomial Submission.Lib.PrimeChartNormalization
noncomputable section
abbrev heckeDenominator {A : Type*} [CommRing A] (l : ℕ) [Fact l.Prime] (t : A) :=
  homogenizeValue ((phi l).coeff 0) (l+1) 1 t
/-- Clearing both j-coordinates gives an integral equation for the reciprocal neighbor
where the constant coefficient of the modular equation is invertible. -/
theorem integral_reciprocal_neighbor {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (l : ℕ) [Fact l.Prime] (t : A) (ht : algebraMap A L t ≠ 0)
    (hunit : IsUnit (heckeDenominator l t)) (y : L) (hy : y ≠ 0)
    (he : bivarEval (phi l) (algebraMap A L t)⁻¹ y⁻¹ = 0) : IsIntegral A y := by
  classical
  let d := l+1
  let f := algebraMap A L
  let c (i : ℕ) := homogenizeValue ((phi l).coeff i) d 1 t
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hunit
  change c 0 * w = 1 at hw
  let P : A[X] := ∑ i ∈ Finset.range (d+1), C (c i * w) * X^(d-i)
  refine ⟨P, monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le ..).trans ((natDegree_X_pow_le _).trans (Nat.sub_le ..))
  · simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range_succ_iff.mpr (Nat.zero_le _))
      (fun i hi hi0 => ite_eq_right (by have := Finset.mem_range.mp hi; omega))]
    simpa using hw
  · change P.eval₂ f y = 0
    simp only [P, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul]
    have hc (i : ℕ) : f (c i) = ((phi l).coeff i).eval₂ (Int.castRingHom L) (f t)⁻¹ * (f t)^d := by
      dsimp only [c]
      rw [map_homogenizeValue, map_one, ← inv_mul_cancel₀ ht]
      exact homogenizeValue_mul _ _ (phi_coeff_degree l i) _ _
    change (phi l).eval₂ (eval₂RingHom (Int.castRingHom L) (f t)⁻¹) y⁻¹ = 0 at he
    rw [eval₂_eq_sum_range' _ (show (phi l).natDegree < d+1 by rw [(phi_monic_natDegree l).2]; omega)] at he
    calc
      _ = (∑ i ∈ Finset.range (d+1),
          (eval₂RingHom (Int.castRingHom L) (f t)⁻¹) ((phi l).coeff i) * (y⁻¹)^i) *
          ((f t)^d * f w * y^d) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hc, pow_sub₀ _ hy (Finset.mem_range_succ_iff.mp hi), inv_pow]
        simp only [coe_eval₂RingHom]
        ac_rfl
      _ = 0 := by rw [he, zero_mul]
/-- Integrality of the reciprocal-j coordinate controls the normalized chart. -/
theorem integral_chart_branch {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (p : ℕ) [Fact p.Prime] (r : BaseRing →+* A) (b : chartAlgebra p →+* L)
    (hb : IsIntegral A (b (parameter p))) (x : chartAlgebra p) : IsIntegral A (b x) := by
  let D := integralClosure A L
  let g : BaseRing[X] →+* D := eval₂RingHom ((algebraMap A D).comp r) ⟨b (parameter p), hb⟩
  let v : reciprocalLine →+* D := g.comp reciprocalLineEquiv.symm.toRingHom
  let h := b.comp (lineToChart p).toRingHom
  have he : (algebraMap D L).comp g = h.comp reciprocalLineEquiv.toRingHom := by
    apply Polynomial.ringHom_ext' (Submission.Lib.AbelSumDetection.baseHom_ext _ _)
    change ((g X : D) : L) = h (reciprocalLineEquiv X)
    simp only [g, coe_eval₂RingHom, eval₂_X]
    exact (congrArg h (algEquivOfTranscendental_apply_X invJ invJ_transcendental)).symm
  have hcomm : (algebraMap D L).comp v = b.comp (algebraMap reciprocalLine (chartAlgebra p)) := by
    ext t
    obtain ⟨P, rfl⟩ := reciprocalLineEquiv.surjective t
    change algebraMap D L (g (reciprocalLineEquiv.symm (reciprocalLineEquiv P))) = h (reciprocalLineEquiv P)
    rw [AlgEquiv.symm_apply_apply]
    exact RingHom.congr_fun he P
  have := chart_module_finite p
  exact isIntegral_trans (R := A) (b x) (IsIntegral.map_of_comp_eq v b hcomm
    (Algebra.IsIntegral.isIntegral (R := reciprocalLine) x))
private theorem chart_parameter_ne (p : ℕ) [Fact p.Prime] : chartToFunction p (parameter p) ≠ 0 := by
  have := chart_isFractionRing p
  exact (map_ne_zero_iff (algebraMap (chartAlgebra p) (functionField p)) (IsFractionRing.injective ..)).mpr
    fun h => Submission.Obl.Mazur__x0_section_reducing_to_infinity.invJ_ne (congrArg Subtype.val h)
private theorem chart_parameter_inv (p : ℕ) : (chartToFunction p (parameter p))⁻¹ = sourceJ p := rfl
/-- The actual Hecke branch embeddings all carry the chart algebra into the integral
closure after inverting the prime modular denominator on the source. -/
theorem genericHeckeBranch_integral {A : Type*} [CommRing A] [Algebra A CuspLaurentField]
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (v : chartAlgebra p →+* A)
    (hv : (algebraMap A CuspLaurentField).comp v = (genericHeckeBase p l).comp (chartToFunction p))
    (hu : IsUnit (v (heckeDenominator l (parameter p)))) (i : PrimeHeckeIndex p l) (x : chartAlgebra p) :
    IsIntegral A (genericHeckeBranch p l i (chartToFunction p x)) := by
  let t := chartToFunction p (parameter p)
  let b := genericHeckeBranch p l i
  let e := genericHeckeBase p l
  have h := ((genericHeckeIncidence_iff (RingHom.id _) p l _ _).mpr ⟨i,rfl,rfl⟩).1
  change bivarEval (phi l) (e (sourceJ p)) (b (sourceJ p)) = 0 at h
  have hbase : algebraMap A CuspLaurentField (v (parameter p)) = e t := RingHom.congr_fun hv _
  apply integral_chart_branch p (v.comp (algebraMap BaseRing (chartAlgebra p))) (b.comp (chartToFunction p)) _ x
  apply integral_reciprocal_neighbor l (v (parameter p))
  · rw [hbase]
    exact (map_ne_zero_iff _ e.injective).mpr (chart_parameter_ne p)
  · simpa only [heckeDenominator, map_homogenizeValue, map_one] using hu
  · exact (map_ne_zero_iff _ b.injective).mpr (chart_parameter_ne p)
  · simpa only [hbase, RingHom.comp_apply, ← map_inv₀, chart_parameter_inv, t] using! h
/-- A finite set of integral branch embeddings of the chart factors simultaneously
through one finite algebra over the source. -/
theorem chart_branches_finite_cover {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (p : ℕ) [Fact p.Prime] (r : BaseRing →+* A) {I : Type*} [Finite I]
    (b : I → chartAlgebra p →+* L) (hi : ∀ i x, IsIntegral A (b i x)) :
    ∃ D : Subalgebra A L, Module.Finite A D ∧ ∀ i x, b i x ∈ D := by
  classical
  obtain ⟨s, hs⟩ := (chart_finiteType p).out
  let S := ⋃ i, b i '' (s : Set (chartAlgebra p))
  let D := Algebra.adjoin A S
  refine ⟨D, Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_iUnion
    (fun i => s.finite_toSet.image (b i))) ?_, ?_⟩
  · intro y hy
    obtain ⟨i,x,_,rfl⟩ := Set.mem_iUnion.mp hy
    exact hi i x
  · intro i x
    let B : Subalgebra BaseRing (chartAlgebra p) :=
      { (D.toSubring.comap (b i)) with
        algebraMap_mem' := fun z => by
          have he := RingHom.congr_fun (Submission.Lib.AbelSumDetection.baseHom_ext
            ((b i).comp (algebraMap BaseRing (chartAlgebra p))) ((algebraMap A L).comp r)) z
          change ((b i).comp (algebraMap BaseRing (chartAlgebra p))) z ∈ D
          rw [he]
          exact D.algebraMap_mem (r z) }
    have hle : Algebra.adjoin BaseRing (s : Set (chartAlgebra p)) ≤ B :=
      Algebra.adjoin_le fun y hy => Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i,y,hy,rfl⟩)
    rw [hs] at hle
    exact hle (Algebra.mem_top : x ∈ ⊤)
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
