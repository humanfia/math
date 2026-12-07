import Submission.Lib.ModularPolynomialChart
import Submission.Lib.PrimeModularDiscriminant.Asymptotics
namespace Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularDiscriminant
open UpperHalfPlane Polynomial Filter
open scoped Topology
noncomputable section
theorem phi_swap_complex {p : ℕ} [Fact p.Prime] {u v : ℂ}
    (h : bivarEval (phi p) u v = 0) : bivarEval (phi p) v u = 0 := by
  obtain ⟨τ, rfl⟩ := j_surjective u
  have h : ((specializeZ (j τ) (phi p)).eval v) = 0 := by
    simpa only [specializeZ, coe_mapRingHom, eval_map, bivarEval] using h
  rw [specialize_phi, orbitPoly_eval_eq_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  obtain rfl := sub_eq_zero.mp hi
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  cases i with
  | none =>
    have hpt : Acol p 0 • (AInf p • τ) = τ := by
      apply UpperHalfPlane.ext
      rw [coe_Acol_smul, coe_AInf_smul]
      push_cast
      field_simp
      ring
    have H := eval_phi p (AInf p • τ) (some 0)
    simp only [f_some, ZMod.val_zero, Nat.cast_zero, hpt] at H
    simpa only [bivarEval, specializeZ, coe_mapRingHom, eval_map, f_none] using H
  | some b =>
    have hpt : AInf p • (Acol p b.val • τ) = (b.val : ℝ) +ᵥ τ := by
      apply UpperHalfPlane.ext
      rw [coe_AInf_smul, coe_Acol_smul]
      simp only [coe_vadd, Complex.ofReal_natCast, Int.cast_natCast]
      field_simp
      ring
    have H := eval_phi p (Acol p b.val • τ) none
    rw [f_none, hpt, show j ((b.val : ℝ) +ᵥ τ) = j τ by
      simpa only [Int.cast_natCast] using j_vadd_int (b.val : ℤ) τ] at H
    simpa only [bivarEval, specializeZ, coe_mapRingHom, eval_map, f_some] using H
theorem phi_swap_rat {p : ℕ} [Fact p.Prime] {u v : ℚ}
    (h : bivarEval (phi p) u v = 0) : bivarEval (phi p) v u = 0 := by
  let e := Rat.castHom ℂ
  apply e.injective
  rw [map_bivarEval, map_zero]
  exact phi_swap_complex (by rw [← map_bivarEval, h, map_zero])
/-- Recover the degree bound and top coefficient of a polynomial from its
value at j after multiplication by qⁿ. -/
private theorem coeff_of_scaled_limit (P : ℤ[X]) (n : ℕ) {a : ℂ}
    (h : Tendsto (fun τ => P.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ n) atImInfty (𝓝 a)) :
    P.natDegree ≤ n ∧ (P.coeff n : ℂ) = a := by
  have top (d : ℕ) (hd : P.natDegree ≤ d) :
      Tendsto (fun τ => P.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ d)
        atImInfty (𝓝 (P.coeff d : ℂ)) := by
    have H := tendsto_finsetSum (Finset.range (d+1)) fun i hi =>
      term_tendsto (P.coeff i : ℂ) i d (by simpa using Finset.mem_range.mp hi)
    simpa only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true] using
      (H.congr fun τ => by
        rw [eval₂_eq_sum_range' _ (show P.natDegree < d+1 by omega) _, Finset.sum_mul]
        simp)
  have hd : P.natDegree ≤ n := by
    by_contra! hlt
    have H := h.mul (q_tendsto_zero.pow (P.natDegree-n))
    have hz : Tendsto (fun τ => P.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ P.natDegree)
        atImInfty (𝓝 0) := by
      simpa [mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le, zero_pow (show P.natDegree-n ≠ 0 by omega)]
        using H
    have eq := tendsto_nhds_unique (top P.natDegree le_rfl) hz
    have h0 : P = 0 := leadingCoeff_eq_zero.mp (by exact_mod_cast eq)
    simp [h0] at hlt
  exact ⟨hd, tendsto_nhds_unique (top n hd) h⟩
variable (p : ℕ) [Fact p.Prime]
private def scale : Option (ZMod p) → ℍ → ℂ
  | none, τ => q τ ^ p
  | some _, τ => wParam p τ
private def orbitLead : Option (ZMod p) → ℂ
  | none => 1
  | some b => branchRoot b
private theorem scale_limit (i : Option (ZMod p)) :
    Tendsto (scale p i) atImInfty (𝓝 0) := by
  cases i with
  | none =>
    change Tendsto (fun τ => q τ ^ p) _ _
    simpa [NeZero.ne p] using q_tendsto_zero.pow p
  | some b => exact w_tendsto_zero p
private theorem scaled_f_limit (i : Option (ZMod p)) :
    Tendsto (fun τ => scale p i τ * f p i τ) atImInfty (𝓝 (orbitLead p i)) := by
  cases i with
  | none =>
    simpa only [scale, orbitLead, pow_two, pow_mul, wParam_pow_m, mul_comm] using none_lead p
  | some b => simpa only [scale, orbitLead, mul_comm] using some_lead b
private theorem coeff_limit_prod {ι : Type*} (s : Finset ι)
    (G : ι → ℍ → ℂ[X]) (D : ι → ℂ[X])
    (h : ∀ i n, Tendsto (fun τ => (G i τ).coeff n) atImInfty (𝓝 ((D i).coeff n))) (n : ℕ) :
    Tendsto (fun τ => (∏ i ∈ s, G i τ).coeff n) atImInfty (𝓝 ((∏ i ∈ s, D i).coeff n)) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, coeff_mul]
    exact tendsto_finsetSum _ fun k _ => (h i k.1).mul (ih k.2)
private theorem phi_coeff_limit (n : ℕ) :
    Tendsto (fun τ => ((phi p).coeff n).eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ (p+1))
      atImInfty (𝓝 ((C (∏ i : Option (ZMod p), -orbitLead p i) : ℂ[X]).coeff n)) := by
  let G (i : Option (ZMod p)) (τ : ℍ) := C (scale p i τ) * (X - C (f p i τ))
  have H (i : Option (ZMod p)) (k : ℕ) : Tendsto (fun τ => (G i τ).coeff k) atImInfty
      (𝓝 ((C (-orbitLead p i) : ℂ[X]).coeff k)) := by
    simp only [G, coeff_C_mul, coeff_sub, coeff_C, coeff_X]
    by_cases hk : k = 0
    · subst k; simpa using (scaled_f_limit p i).neg
    · simpa [hk, Ne.symm hk] using (scale_limit p i).mul_const (if 1 = k then (1:ℂ) else 0)
  have lim := coeff_limit_prod Finset.univ G (fun i => C (-orbitLead p i)) H n
  rw [← map_prod] at lim
  refine lim.congr (fun τ => ?_)
  simp only [G, Finset.prod_mul_distrib, ← map_prod, coeff_C_mul]
  rw [Fintype.prod_option]
  simp only [scale, Finset.prod_const, Finset.card_univ, ZMod.card, wParam_pow_m, ← pow_succ]
  change _ * (orbitPoly p τ).coeff n = _
  rw [← specialize_phi, specializeZ, coe_mapRingHom, coeff_map, coe_eval₂RingHom, mul_comm]
theorem phi_coeff_degree (n : ℕ) : ((phi p).coeff n).natDegree ≤ p+1 :=
  (coeff_of_scaled_limit _ _ (phi_coeff_limit p n)).1
theorem phi_coeff_degree_of_pos {n : ℕ} (hn : 0 < n) : ((phi p).coeff n).natDegree ≤ p := by
  have h := coeff_of_scaled_limit _ _ (phi_coeff_limit p n)
  have hz : ((phi p).coeff n).coeff (p+1) = 0 := by
    exact_mod_cast (by simpa only [coeff_C, ite_eq_right hn.ne, ite_eq_right hn.ne'] using h.2 : (((phi p).coeff n).coeff (p+1) : ℂ) = 0)
  by_contra! hlt
  have hd : ((phi p).coeff n).natDegree = p+1 := by have := h.1; omega
  rw [← hd] at hz
  have h0 := leadingCoeff_eq_zero.mp hz
  simp [h0] at hlt
end
end Submission.Obl.Mazur__x0_section_reducing_to_infinity
