import Mathlib
namespace Submission.Obl.Mazur__level_twentyFive_quintic.GenusTwo
open Polynomial NumberField Module
open scoped Matrix
noncomputable section
def shifted (R : Type*) [CommRing R] : R[X] :=
  X^5 + 5*X^4 + 15*X^3 + 25*X^2 + 25*X + 10
theorem shifted_monic (R : Type*) [CommRing R] [Nontrivial R] : (shifted R).Monic := by
  unfold shifted
  monicity <;> norm_num
theorem shifted_degree (R : Type*) [CommRing R] [Nontrivial R] : (shifted R).natDegree = 5 := by
  unfold shifted
  compute_degree!
theorem shifted_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (shifted R).map f = shifted S := by simp [shifted]
theorem shifted_eisenstein : (shifted ℤ).IsEisensteinAt (Ideal.span {(5 : ℤ)}) := by
  constructor
  · simp [Ideal.mem_span_singleton, (shifted_monic ℤ).leadingCoeff]
  · intro i hi
    rw [shifted_degree] at hi
    rw [Ideal.mem_span_singleton]
    interval_cases i <;> norm_num [shifted, coeff_add, coeff_X_pow, coeff_X, coeff_ofNat_mul]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [shifted, coeff_add]
theorem shifted_irreducible : Irreducible (shifted ℚ) := by
  rw [← shifted_map (algebraMap ℤ ℚ), ← (shifted_monic ℤ).irreducible_iff_irreducible_map_fraction_map]
  exact shifted_eisenstein.irreducible
    ((Ideal.span_singleton_prime (by norm_num : (5 : ℤ) ≠ 0)).mpr (by norm_num)) (shifted_monic ℤ).isPrimitive
    (by rw [shifted_degree]; decide)
scoped instance : Fact (Irreducible (shifted ℚ)) := ⟨shifted_irreducible⟩
abbrev K := AdjoinRoot (shifted ℚ)
def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis (shifted_monic ℚ).ne_zero
def g : K := pb.gen
def t : K := g+1
theorem g_rel : g^5 + 5*g^4 + 15*g^3 + 25*g^2 + 25*g + 10 = 0 := by
  have h : aeval g (shifted ℚ) = 0 := AdjoinRoot.aeval_eq .. |>.trans AdjoinRoot.mk_self
  simpa only [shifted, map_add, map_mul, map_pow, map_ofNat, aeval_X] using h
theorem t_rel : t^5+5*t^3+5*t-1 = 0 := by dsimp only [t]; linear_combination g_rel
theorem g_integral : IsIntegral ℤ g :=
  ⟨shifted ℤ, shifted_monic ℤ, by simpa [shifted] using g_rel⟩
theorem t_integral : IsIntegral ℤ t := g_integral.add isIntegral_one
theorem minpoly_g : minpoly ℚ g = shifted ℚ :=
  (minpoly.eq_of_irreducible_of_monic shifted_irreducible
    (by simp only [shifted, map_add, map_mul, map_pow, aeval_X, map_ofNat]; exact g_rel)
    (shifted_monic ℚ)).symm
def basisK : Basis (Fin 5) ℚ K := pb.basis.reindex (finCongr (shifted_degree ℚ))
theorem basisK_apply (i : Fin 5) : basisK i = g^(i : ℕ) := by
  simp only [basisK, Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
scoped instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis basisK
theorem rank_K : finrank ℚ K = 5 := by simp [finrank_eq_card_basis basisK]
def gMatrix : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0,0,0,0,-10; 1,0,0,0,-25; 0,1,0,0,-25; 0,0,1,0,-15; 0,0,0,1,-5]
theorem mulMatrix_g : Algebra.leftMulMatrix basisK g = gMatrix := by
  classical
  have h0 : g*basisK 0 = basisK 1 := by simp [basisK_apply]
  have h1 : g*basisK 1 = basisK 2 := by norm_num [basisK_apply]; ring
  have h2 : g*basisK 2 = basisK 3 := by norm_num [basisK_apply]; ring
  have h3 : g*basisK 3 = basisK 4 := by norm_num [basisK_apply]; ring
  have h4 : g*basisK 4 = (-10:ℚ) • basisK 0 + (-25:ℚ) • basisK 1 +
      (-25:ℚ) • basisK 2 + (-15:ℚ) • basisK 3 + (-5:ℚ) • basisK 4 := by
    norm_num [basisK_apply,Algebra.smul_def]
    linear_combination g_rel
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j <;> fin_cases i <;>
    norm_num [Fin.isValue,h0,h1,h2,h3,h4,gMatrix,Finsupp.single_apply]
theorem discr_pb : Algebra.discr ℚ pb.basis = 5^7 := by
  rw [Algebra.discr_powerBasis_eq_norm,rank_K]
  change (-1:ℚ)^(5*(5-1)/2)*(Algebra.norm ℚ) (aeval g (minpoly ℚ g).derivative) = _
  rw [minpoly_g, Algebra.norm_eq_matrix_det basisK]
  simp [shifted,derivative_add,derivative_mul,mulMatrix_g,map_ofNat]
  decide +kernel
theorem integral_mem {z : K} (hz : IsIntegral ℤ z) : z ∈ Algebra.adjoin ℤ ({g} : Set K) := by
  have hmin : minpoly ℤ g = shifted ℤ := by
    apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ g_integral,minpoly_g,shifted_map]
  apply mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (B := pb) (n := 7) (by norm_num : Prime (5:ℤ)) g_integral hz _ (hmin ▸ shifted_eisenstein)
  have H := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) g_integral hz
  rw [discr_pb] at H
  simpa only [g,zsmul_eq_mul,Int.cast_pow,Int.cast_ofNat,Algebra.smul_def,map_pow,map_ofNat] using H
def gamma : K := 65+10*t+70*t^2+5*t^3+15*t^4
def curve (R : Type*) [CommRing R] : R[X] :=
  X^5-75*X^4+1000*X^3-40000*X^2-200000*X-2400000
theorem curve_at_gamma : aeval gamma (curve ℚ) = 0 := by
  simp only [curve, map_sub, map_add, map_mul, map_ofNat, map_pow, aeval_X, gamma]
  linear_combination
    (759375*t^15 + 1265625*t^14 + 14765625*t^13 + 20109375*t^12 + 115640625*t^11 + 127700000*t^10 + 472015625*t^9 + 418125000*t^8 + 1085515625*t^7 + 761546875*t^6 + 1418650000*t^5 + 775312500*t^4 + 997734375*t^3 + 410156250*t^2 + 300000000*t + 88281250) * t_rel
end
end Submission.Obl.Mazur__level_twentyFive_quintic.GenusTwo
