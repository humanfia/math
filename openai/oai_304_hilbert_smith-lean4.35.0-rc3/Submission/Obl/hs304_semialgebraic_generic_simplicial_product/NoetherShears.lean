import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

/-!
The private Nagata-shear argument from pinned Mathlib's
`Mathlib/RingTheory/NoetherNormalization.lean` is adapted here to coefficients
in an arbitrary integral domain. The source file proves a unit leading
coefficient over a field; the version here retains the actual nonzero scalar
coefficient, so the coefficient domain may itself be a parameter polynomial
ring. The adapted private lemmas are `lt_up`, `sum_r_mul_ne`,
`degreeOf_zero_t`, `degreeOf_t_ne_of_ne`, `leadingCoeff_finSuccEquiv_t`, and
the leading-term selection in `T_leadingcoeff_isUnit`.
-/

open Polynomial MvPolynomial Nat List RingHom

noncomputable section

namespace NoetherShears

variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (v w : Fin (n + 1) →₀ ℕ)

local notation3 "up" => 2 + f.totalDegree
local notation3 "r" => fun (i : Fin (n + 1)) ↦ up ^ i.1

abbrev substitution (c : R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  aeval fun i => if i = 0 then X 0 else X i + c • X 0 ^ r i

omit [IsDomain R] in
theorem substitution_comp_neg (c : R) :
    (substitution f c).comp (substitution f (-c)) = AlgHom.id _ _ := by
  rw [comp_aeval, ← MvPolynomial.aeval_X_left]
  ext i v
  cases i using Fin.cases <;> simp

abbrev equivalence : MvPolynomial (Fin (n + 1)) R ≃ₐ[R]
    MvPolynomial (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom (substitution f 1) (substitution f (-1))
    (substitution_comp_neg f 1) (by simpa using substitution_comp_neg f (-1))

omit [IsDomain R] in
private theorem lt_up {f : MvPolynomial (Fin (n + 1)) R} {v : Fin (n + 1) →₀ ℕ}
    (hv : ∀ i, v i < 2 + f.totalDegree) : ∀ l ∈ ofFn v, l < 2 + f.totalDegree := by
  grind

omit [IsDomain R] in
private theorem sum_r_mul_ne (vlt : ∀ i, v i < up) (wlt : ∀ i, w i < up) (hne : v ≠ w) :
    ∑ x : Fin (n + 1), r x * v x ≠ ∑ x : Fin (n + 1), r x * w x := by
  intro h
  refine hne <| Finsupp.ext <| congrFun <| ofFn_inj.mp ?_
  apply ofDigits_inj_of_len_eq (Nat.lt_add_right f.totalDegree one_lt_two)
    (by simp) (lt_up vlt) (lt_up wlt)
  simpa only [ofDigits_eq_sum_mapIdx, mapIdx_eq_ofFn, get_ofFn, length_ofFn,
    Fin.val_cast, mul_comm, sum_ofFn] using! h

private theorem degreeOf_zero_t {a : R} (ha : a ≠ 0) :
    ((equivalence f) (monomial v a)).degreeOf 0 = ∑ i : Fin (n + 1), (r i) * v i := by
  rw [← natDegree_finSuccEquiv, monomial_eq, Finsupp.prod_pow v fun a => X a]
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, map_mul, map_prod, map_pow,
    AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ite_eq_left,
    Fin.succ_ne_zero, ite_false, one_smul, map_add, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
    algebraMap_eq]
  have h (i : Fin n) :
      (Polynomial.C (X (R := R) i) + Polynomial.X ^ r i.succ) ^ v i.succ ≠ 0 :=
    pow_ne_zero (v i.succ) (leadingCoeff_ne_zero.mp <| by simp [add_comm, leadingCoeff_X_pow_add_C])
  rw [natDegree_mul (by simp [ha]) (mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr
    (fun i _ => h i))), natDegree_mul (by simp) (Finset.prod_ne_zero_iff.mpr (fun i _ => h i)),
    natDegree_prod _ _ (fun i _ => h i), natDegree_finSuccEquiv, degreeOf_C]
  simpa only [natDegree_pow, zero_add, natDegree_X, mul_one, Fin.val_zero, pow_zero, one_mul,
    add_right_inj] using Finset.sum_congr rfl (fun i _ => by
    rw [add_comm (Polynomial.C _), natDegree_X_pow_add_C, mul_comm])

private theorem degreeOf_t_ne_of_ne (hv : v ∈ f.support) (hw : w ∈ f.support) (hne : v ≠ w) :
    (equivalence f <| monomial v <| f.coeff v).degreeOf 0 ≠
    (equivalence f <| monomial w <| f.coeff w).degreeOf 0 := by
  rw [degreeOf_zero_t _ _ <| mem_support_iff.mp hv, degreeOf_zero_t _ _ <| mem_support_iff.mp hw]
  refine sum_r_mul_ne f v w (fun i => ?_) (fun i => ?_) hne <;>
    exact lt_of_le_of_lt ((monomial_le_degreeOf i ‹_›).trans (degreeOf_le_totalDegree f i))
      (by lia)

private theorem leadingCoeff_finSuccEquiv_t :
    (finSuccEquiv R n <| equivalence f <| monomial v <| f.coeff v).leadingCoeff =
    algebraMap R _ (f.coeff v) := by
  rw [monomial_eq, Finsupp.prod_fintype]
  · simp only [map_mul, map_prod, leadingCoeff_mul, leadingCoeff_prod]
    rw [AlgEquiv.ofAlgHom_apply, algHom_C, algebraMap_eq, finSuccEquiv_apply,
      eval₂Hom_C, coe_comp]
    simp only [AlgEquiv.ofAlgHom_apply, Function.comp_apply, leadingCoeff_C, map_pow,
      leadingCoeff_pow, algebraMap_eq]
    have hlead : ∀ j, ((finSuccEquiv R n) ((substitution f) 1 (X j))).leadingCoeff = 1 := by
      intro j
      by_cases hj : j = 0
      · simp [hj, finSuccEquiv_apply]
      · simp only [aeval_eq_bind₁, bind₁_X_right, ite_eq_right hj, one_smul, map_add, map_pow]
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
        simp [finSuccEquiv_X_succ, finSuccEquiv_X_zero, add_comm]
    simp only [hlead, one_pow, Finset.prod_const_one, mul_one]
  · exact fun i => pow_zero _

/-- The new vertical leading scalar is one of the original nonzero
coefficients, so its nonvanishing can be controlled before the shear. -/
theorem exists_support_leadingCoeff (hf : f ≠ 0) :
    ∃ v ∈ f.support, (finSuccEquiv R n (equivalence f f)).leadingCoeff =
      MvPolynomial.C (f.coeff v) := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image f.support
    (fun v => (equivalence f <| monomial v <| f.coeff v).degreeOf 0) (support_nonempty.mpr hf)
  let h := fun w => MvPolynomial.monomial w (f.coeff w)
  simp only [← natDegree_finSuccEquiv] at hmax
  have hlt : ∀ x ∈ f.support \ {v}, (finSuccEquiv R n ((equivalence f) (h x))).degree <
      (finSuccEquiv R n ((equivalence f) (h v))).degree := by
    intro x hx
    obtain ⟨hx, hxv⟩ := Finset.mem_sdiff.mp hx
    apply degree_lt_degree <| lt_of_le_of_ne (hmax x hx) ?_
    simpa only [natDegree_finSuccEquiv] using
      degreeOf_t_ne_of_ne f _ _ hx hv (ne_of_not_mem_cons hxv)
  have hsumlead :
      (finSuccEquiv R n ((equivalence f) (h v + ∑ x ∈ f.support \ {v}, h x))).leadingCoeff =
      (finSuccEquiv R n ((equivalence f) (h v))).leadingCoeff := by
    simp only [map_add, map_sum]
    rw [add_comm]
    apply leadingCoeff_add_of_degree_lt <| (lt_of_le_of_lt <| degree_sum_le _ _) ?_
    have hmon : h v ≠ 0 := by simpa [h] using mem_support_iff.mp hv
    have himage : (finSuccEquiv R n ((equivalence f) (h v))) ≠ 0 := by
      intro hz
      apply hmon
      simpa only [map_eq_zero_iff _ (AlgEquiv.injective _)] using hz
    exact (Finset.sup_lt_iff <| Ne.bot_lt (fun hh => himage <| degree_eq_bot.mp hh)).mpr hlt
  refine ⟨v, hv, ?_⟩
  have hfsum : f = h v + ∑ x ∈ f.support \ {v}, h x :=
    f.support_sum_monomial_coeff.symm.trans
      (Finset.sum_eq_add_sum_sdiff_singleton_of_mem hv h)
  calc
    _ = (finSuccEquiv R n ((equivalence f) (h v + ∑ x ∈ f.support \ {v}, h x))).leadingCoeff :=
      congrArg (fun p => (finSuccEquiv R n ((equivalence f) p)).leadingCoeff) hfsum
    _ = (finSuccEquiv R n ((equivalence f) (h v))).leadingCoeff := hsumlead
    _ = MvPolynomial.C (f.coeff v) := leadingCoeff_finSuccEquiv_t f v

/-- The coefficient-witness spelling used by the relative source adapter. -/
theorem exists_coefficient_leadingCoeff (hf : f ≠ 0) :
    ∃ v ∈ f.support,
      (finSuccEquiv R n (equivalence f f)).leadingCoeff = MvPolynomial.C (f.coeff v) :=
  exists_support_leadingCoeff f hf

/-- A triangular polynomial automorphism makes the vertical leading
coefficient a nonzero scalar from the original coefficient domain. -/
theorem exists_scalar_leadingCoeff (hf : f ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ (finSuccEquiv R n (equivalence f f)).leadingCoeff = MvPolynomial.C a := by
  obtain ⟨v, hv, hlead⟩ := exists_support_leadingCoeff f hf
  exact ⟨f.coeff v, mem_support_iff.mp hv, hlead⟩

omit [IsDomain R] in
/-- The algebraic automorphism has the expected literal coordinate formula
after every specialization of the coefficient domain. -/
theorem eval₂_equivalence {S : Type} [CommRing S] (spec : R →+* S)
    (p : MvPolynomial (Fin (n + 1)) R) (x : Fin (n + 1) → S) :
    MvPolynomial.eval₂ spec x (equivalence f p) =
      MvPolynomial.eval₂ spec
        (fun i => if i = 0 then x 0 else x i + x 0 ^ r i) p := by
  change (MvPolynomial.eval₂Hom spec x)
    (MvPolynomial.aeval (fun i => if i = 0 then X 0 else X i + (1 : R) • X 0 ^ r i) p) = _
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval₂Hom_bind₁]
  have hq :
      (fun i => (MvPolynomial.eval₂Hom spec x)
        (if i = 0 then X 0 else X i + (1 : R) • X 0 ^ r i)) =
      (fun i => if i = 0 then x 0 else x i + x 0 ^ r i) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [hq]
  rfl

/-- In a polynomial coefficient domain, the only possible failure of a
nonzero specialized vertical leading coefficient lies over the zero set of
one nonzero parameter polynomial; it is independent of all remaining source
coordinates. -/
theorem exists_real_specialization_leadingCoeff (hf : f ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ (spec : R →+* ℝ) (x : Fin n → ℝ),
      MvPolynomial.eval₂ spec x (finSuccEquiv R n (equivalence f f)).leadingCoeff = spec a := by
  obtain ⟨a, ha, hlead⟩ := exists_scalar_leadingCoeff f hf
  refine ⟨a, ha, ?_⟩
  intro spec x
  rw [hlead]
  simp

/-- One common source shear normalizes an entire finite family. Apply the
construction to their product; every factor of its nonzero scalar leading
coefficient is again a scalar in an integral-domain polynomial ring. -/
theorem exists_simultaneous_scalar_leadingCoeff {κ : Type} [Fintype κ]
    (F : κ → MvPolynomial (Fin (n + 1)) R) (hF : ∀ i, F i ≠ 0) :
    ∃ a : κ → R, ∀ i, a i ≠ 0 ∧
      (finSuccEquiv R n (equivalence (∏ j, F j) (F i))).leadingCoeff = MvPolynomial.C (a i) := by
  classical
  let g := ∏ j, F j
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hF i)
  obtain ⟨a, ha, hlead⟩ := exists_scalar_leadingCoeff g hg
  have hprod : (∏ i, (finSuccEquiv R n (equivalence g (F i))).leadingCoeff) =
      MvPolynomial.C a := by
    rw [← Polynomial.leadingCoeff_prod]
    simpa only [g, map_prod] using hlead
  have hi (i : κ) : ∃ b : R, b ≠ 0 ∧
      (finSuccEquiv R n (equivalence g (F i))).leadingCoeff = MvPolynomial.C b := by
    have hd : (finSuccEquiv R n (equivalence g (F i))).leadingCoeff ∣ MvPolynomial.C a := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨b, hba, hbi⟩ := (MvPolynomial.dvd_C_iff_exists ha).mp hd
    refine ⟨b, ?_, hbi⟩
    intro hb
    rw [hb, zero_dvd_iff] at hba
    exact ha hba
  choose b hb hbl using hi
  exact ⟨b, fun i => ⟨hb i, hbl i⟩⟩

end NoetherShears

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
