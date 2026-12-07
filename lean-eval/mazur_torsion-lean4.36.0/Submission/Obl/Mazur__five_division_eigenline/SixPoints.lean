import Mathlib
namespace Submission.Obl.Mazur__five_division_eigenline
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open CoordinateRing
open scoped nonZeroDivisors Polynomial.Bivariate
variable {K : Type*} [Field K] {W : Affine K}
private theorem pointIdeals_isCoprime {x₁ x₂ y₁ y₂ : K} (hx : x₁ ≠ x₂) :
    IsCoprime (XYIdeal W x₁ (C y₁)) (XYIdeal W x₂ (C y₂)) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  have h₁ : XClass W x₁ ∈ XYIdeal W x₁ (C y₁) := Ideal.subset_span (by simp)
  have h₂ : XClass W x₂ ∈ XYIdeal W x₂ (C y₂) := Ideal.subset_span (by simp)
  apply Ideal.eq_top_of_isUnit_mem _ (Submodule.sub_mem _ (Ideal.mem_sup_right h₂) (Ideal.mem_sup_left h₁))
  have h : XClass W x₂ - XClass W x₁ = mk W (C (C (x₁ - x₂))) := by
    simp only [XClass, map_sub]
    abel
  rw [h]
  exact (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)).map C).map C).map (CoordinateRing.mk W)
private theorem eval_of_mem_pointIdeal {x y : K} (h : W.Equation x y) {p q : K[X]}
    (hm : p • (1 : W.CoordinateRing) + q • mk W Y ∈ XYIdeal W x (C y)) :
    p.eval x + q.eval x * y = 0 := by
  have hw : W.polynomial.eval₂ (evalRingHom x) y = 0 := by
    rwa [eval₂_evalRingHom]
  let ev := AdjoinRoot.lift (evalRingHom x) y hw
  have hv : XYIdeal W x (C y) ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro z (rfl | rfl)
    · simp [RingHom.mem_ker, XClass, ev]
    · simp [RingHom.mem_ker, YClass, ev]
  have he := RingHom.mem_ker.mp (hv hm)
  simpa only [ev, CoordinateRing.smul, map_add, map_mul, map_one, mul_one,
    AdjoinRoot.lift_mk, eval₂_C, eval₂_X, coe_evalRingHom] using he
/-- The point ideals of distinct abscissas have quotient dimension equal to their number.
If their points sum to zero, the class map makes their product principal. -/
private theorem vanishing_generator [DecidableEq K] (x y : Fin 6 → K)
    (h : ∀ i, W.Nonsingular (x i) (y i)) (hx : Function.Injective x)
    (hs : ∑ i, Point.some (x i) (y i) (h i) = 0) :
    ∃ p q : K[X], (Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • mk W Y)).natDegree = 6 ∧
      ∀ i, p.eval (x i) + q.eval (x i) * y i = 0 := by
  let I := fun i => XYIdeal W (x i) (C (y i))
  let J := fun i => XYIdeal' (W := W) (h i)
  have hcoe : ((∏ i, J i : _) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      (∏ i, I i : Ideal W.CoordinateRing) := by
    change Units.coeHom _ (∏ i, J i) =
      FractionalIdeal.coeIdealHom _ _ (∏ i, I i)
    rw [map_prod, map_prod]
    rfl
  have hclass : ClassGroup.mk W.FunctionField (∏ i, J i) = 1 := by
    rw [map_prod]
    calc
      _ = (∑ i, Point.toClass (Point.some (x i) (y i) (h i))).toMul := by
        rw [toMul_sum]
        rfl
      _ = 1 := by rw [← map_sum, hs]; rfl
  obtain ⟨g, hne, hg⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mp hclass
  have hc : Pairwise (Function.onFun IsCoprime I) := fun _ _ hij => pointIdeals_isCoprime (hx.ne hij)
  have hI : ∏ i, I i = ⨅ i, I i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (hc.set_pairwise _)
  let e : (W.CoordinateRing ⧸ ⨅ i, I i) ≃ₐ[K] ((i : Fin 6) → W.CoordinateRing ⧸ I i) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient I hc) (fun _ => rfl)
  let e' : ((i : Fin 6) → W.CoordinateRing ⧸ I i) ≃ₐ[K] (Fin 6 → K) :=
    AlgEquiv.piCongrRight (fun i => quotientXYIdealEquiv (h i).1)
  have hdim : (Algebra.norm K[X] g).natDegree = 6 := by
    rw [← finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hne,
      (Ideal.quotientEquivAlgOfEq K (hg.symm.trans hI)).toLinearEquiv.finrank_eq,
      (e.trans e').toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨p,q,hg'⟩ := exists_smul_basis_eq g
  refine ⟨p, q, hg' ▸ hdim, fun i => eval_of_mem_pointIdeal (h i).1 ?_⟩
  rw [hg']
  apply (iInf_le I i : (⨅ j, I j) ≤ I i)
  rw [← hI, hg]
  exact Ideal.subset_span (by simp)
/-- The functions of pole order at most six on the affine cubic have the form
`p(x) + q(x)y`. Six points with zero sum cut out one with leading term `x^3`. -/
theorem six_points_cubic [DecidableEq K] (x y : Fin 6 → K)
    (h : ∀ i, W.Nonsingular (x i) (y i)) (hx : Function.Injective x)
    (hs : ∑ i, Point.some (x i) (y i) (h i) = 0) :
    ∃ a b c d e : K, ∀ i, x i ^ 3 + a * x i ^ 2 + b * x i + c + (d * x i + e) * y i = 0 := by
  obtain ⟨p, q, hdeg, he⟩ := vanishing_generator x y h hx hs
  have hd := (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 6)).mpr hdeg
  rw [degree_norm_smul_basis] at hd
  have hpq : p.natDegree = 3 ∧ q.natDegree ≤ 1 := by
    rw [← degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3), natDegree_le_iff_degree_le]
    rcases hp : p.degree with _ | m <;> rcases hq : q.degree with _ | n <;>
      rw [hp, hq] at hd <;>
      simp [WithBot.none_eq_bot, WithBot.some_eq_coe, ← WithBot.coe_ofNat] at hd ⊢ <;> norm_cast at hd ⊢ <;> omega
  have hl : p.coeff 3 ≠ 0 := by
    rw [← hpq.1, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hpq
  refine ⟨p.coeff 2 / p.coeff 3, p.coeff 1 / p.coeff 3, p.coeff 0 / p.coeff 3,
    q.coeff 1 / p.coeff 3, q.coeff 0 / p.coeff 3, fun i => ?_⟩
  have hval := he i
  rw [eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4),
    eq_X_add_C_of_natDegree_le_one hpq.2] at hval
  simp [Finset.sum_range_succ] at hval
  field_simp
  linear_combination hval
/-- A function of pole order at most five vanishing at six distinct abscissas is zero.
Its norm has the same six roots and has degree at most five. -/
theorem six_points_independent (x y : Fin 6 → K) (h : ∀ i, W.Equation (x i) (y i))
    (hx : Function.Injective x) {a b c d e : K}
    (hz : ∀ i, a * x i ^ 2 + b * x i + c + (d * x i + e) * y i = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let p : K[X] := C a * X ^ 2 + C b * X + C c
  let q : K[X] := C d * X + C e
  let N := Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • mk W Y)
  have hN : N = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero N hx
    · intro i
      have hv : p.eval (x i) + q.eval (x i) * y i = 0 := by simpa [p, q] using hz i
      rw [show N = _ from norm_smul_basis (W' := W) p q]
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      rw [eq_neg_of_add_eq_zero_left hv]
      linear_combination (q.eval (x i)) ^ 2 * ((W.equation_iff ..).mp (h i))
    · have hd : N.degree ≤ 5 := by
        rw [show N.degree = _ from degree_norm_smul_basis (W' := W) p q]
        grw [show p.degree ≤ 2 from degree_quadratic_le, show q.degree ≤ 1 from degree_linear_le]
        decide
      exact lt_of_le_of_lt (natDegree_le_of_degree_le hd) (by decide)
  obtain ⟨hp, hq⟩ := smul_basis_eq_zero ((Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis W)).mp hN)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [p, coeff_add, coeff_C_mul] using congr($(hp).coeff 2)
  · simpa [p, coeff_add, coeff_C_mul] using congr($(hp).coeff 1)
  · simpa [p, coeff_add, coeff_C_mul] using congr($(hp).coeff 0)
  · simpa [q, coeff_add, coeff_C_mul] using congr($(hq).coeff 1)
  · simpa [q, coeff_add, coeff_C_mul] using congr($(hq).coeff 0)
end Submission.Obl.Mazur__five_division_eigenline
