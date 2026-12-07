import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ComplexKernel
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveTorsion
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveDegree
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open WeierstrassCurve Polynomial
open Submission.Lib Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point FiveMap
noncomputable section
private theorem periodic_ne_zero {K : Type*} [Field K] [CharZero K] (a b : K) {n : ℕ}
    (hn : n ≠ 0) : periodicPolynomial a b n ≠ 0 := by
  intro he
  have hc := (periodic_degree a b n).2
  rw [he,coeff_zero] at hc
  have hh : (1:K) ≠ 25^n := by exact_mod_cast (Nat.one_lt_pow hn (by decide : 1 < 25)).ne
  exact hh (sub_eq_zero.mp hc.symm)
private theorem velu_ratio_in_field {K : Type*} [Field K] (f : K →+* ℂ) (a b : K)
    (W : WeierstrassCurve ℂ) (hW : W = ⟨0,0,0,f a,f b⟩)
    (H : AddSubgroup W.toAffine.Point) [Fintype H]
    (hx : ∀ P : H, abscissa P.val ∈ f.fieldRange) :
    (Velu.model W H).c₄^3 / (Velu.model W H).Δ ∈ f.fieldRange := by
  have term (P : H) : (Velu.coeffTerm W P.val).1 ∈ f.fieldRange ∧
      (Velu.coeffTerm W P.val).2 ∈ f.fieldRange := by
    have hp := hx P
    cases he : P.val with
    | zero => exact ⟨f.fieldRange.zero_mem,f.fieldRange.zero_mem⟩
    | some x y h =>
      rw [he] at hp
      obtain ⟨c,hc⟩ := hp
      change f c = x at hc
      simp only [Velu.coeffTerm,hW, b₂,b₄,b₆]
      subst x
      constructor
      · exact ⟨6*c^2+2*a,by simp only [map_add, map_mul, map_pow, map_ofNat]; ring⟩
      · exact ⟨4*c^3+4*a*c+4*b+c*(6*c^2+2*a),by simp only [map_add, map_mul, map_pow, map_ofNat]; ring⟩
  obtain ⟨c,hc⟩ := f.fieldRange.sum_mem (t := Finset.univ) fun P _ => (term P).1
  obtain ⟨d,hd⟩ := f.fieldRange.sum_mem (t := Finset.univ) fun P _ => (term P).2
  let D : WeierstrassCurve K := ⟨0,0,0,a-5*(c/2),b-7*(d/2)⟩
  have he : Velu.model W H = D.map f := by
    dsimp only [Velu.model]
    rw [Prod.fst_sum,Prod.snd_sum,← hc,← hd]
    ext <;> simp [D,hW,b₂,map_ofNat]
  exact ⟨D.c₄^3/D.Δ, by rw [he, map_c₄, map_Δ, map_div₀, map_pow]⟩
/-- Splitting the periodic polynomial suffices to realize a prime modular root. -/
theorem exists_modular_root_of_splits {K : Type*} [Field K] (f : K →+* ℂ)
    (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) (a b : K)
    (hΔ : 4*a^3+27*b^2 ≠ 0) (hs : (periodicPolynomial a b (p-1)).Splits) :
    ∃ y : K, bivarEval (phi p) (6912*a^3/(4*a^3+27*b^2)) y = 0 := by
  let W : WeierstrassCurve ℂ := ⟨0,0,0,f a,f b⟩
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  have hΔ' : 4*f a^3+27*f b^2 ≠ 0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat] using ((_root_.map_ne_zero f).mpr hΔ)
  let : W.IsElliptic := ⟨by
    rw [W.Δ_of_isShortNF,isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) hΔ'⟩
  obtain ⟨H,hF,hH,hr⟩ := exists_modular_kernel p W
  have hx (P : H) : abscissa P.val ∈ f.fieldRange := by
    by_cases hn : P.val = 0
    · rw [hn]; exact f.fieldRange.zero_mem
    have hrel := abscissaRelations_of_embedding (E := W) (AddMonoidHom.id _) Function.injective_id
    have hroot : (periodicPolynomial (f a) (f b) (p-1)).IsRoot (abscissa P.val) :=
      isRoot_of_prime_torsion hrel hp.out hp5 (hH _ P.property hn)
    have hne := periodic_ne_zero (f a) (f b) (n := p-1) (by omega)
    have hmem := (mem_roots hne).mpr hroot
    rw [← map_periodic f,hs.roots_map f] at hmem
    obtain ⟨c,_,hc⟩ := Multiset.mem_map.mp hmem
    exact ⟨c,hc⟩
  obtain ⟨y,hy⟩ := velu_ratio_in_field f a b W rfl H hx
  refine ⟨y, f.injective ?_⟩
  rw [map_bivarEval,map_zero,hy]
  rw [W.j_of_isShortNF] at hr
  simpa only [map_div₀,map_mul,map_add,map_ofNat,map_pow] using hr
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
