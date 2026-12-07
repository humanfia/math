import Submission.Lib.LevelThirteenDescent
namespace Submission.Obl.Mazur__x13_reduced_ideal_half
open Polynomial Module Submission.Lib.LevelThirteenDescent
noncomputable section
private abbrev Poly := ℚ[X]
theorem curvePolynomial_degree : curvePolynomial.natDegree = 6 := by
  unfold curvePolynomial
  compute_degree!
theorem curvePolynomial_monic : curvePolynomial.Monic := by
  unfold curvePolynomial
  monicity <;> norm_num
private def curveOver (R : Type) [CommRing R] : R[X] :=
  X^6 + 2*X^5 + X^4 + 2*X^3 + 6*X^2 + 4*X + 1
private theorem curveOver_coprime (d : ℕ) (hd : 1 ≤ d) (hle : d ≤ 3) :
    IsCoprime (curveOver (ZMod 3)) (X^(3^d)-X) := by
  interval_cases d
  · refine ⟨1+2*X+2*X^2, X+X^2+X^5, ?_⟩
    unfold curveOver; ring_nf; reduce_mod_char
  · refine ⟨1+2*X+2*X^2+2*X^4+X^5+2*X^7+X^8, X+X^2+X^3+2*X^4+2*X^5, ?_⟩
    unfold curveOver; ring_nf; reduce_mod_char
  · refine ⟨1+X+2*X^2+2*X^3+X^4+2*X^8+2*X^10+X^12+2*X^14+X^15+2*X^16+
        X^17+X^20+2*X^21+X^24+X^25, 2+2*X^4, ?_⟩
    unfold curveOver; ring_nf; reduce_mod_char
theorem curvePolynomial_irreducible : Irreducible curvePolynomial := by
  have hm (R : Type) [CommRing R] [Nontrivial R] : (curveOver R).Monic := by
    unfold curveOver; monicity <;> norm_num
  have hdeg : (curveOver (ZMod 3)).natDegree = 6 := by unfold curveOver; compute_degree!
  have hmap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
      (curveOver R).map φ = curveOver S := by simp [curveOver]
  change Irreducible (curveOver ℚ)
  rw [← hmap (algebraMap ℤ ℚ), ← (hm ℤ).irreducible_iff_irreducible_map_fraction_map]
  apply (hm ℤ).irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _
  rw [hmap]
  apply ((hm _).irreducible_iff_degree_lt (by intro h; simp [h] at hdeg)).2
  intro q hq hdiv
  by_contra hn
  have hpos := degree_pos_of_not_isUnit_of_dvd_monic (hm _) hn hdiv
  obtain ⟨r, hir, hr⟩ := exists_irreducible_of_natDegree_pos (natDegree_pos_iff_degree_pos.mpr hpos)
  have hle := natDegree_le_of_dvd hr (ne_zero_of_degree_gt hpos)
  rw [← natDegree_le_iff_degree_le, hdeg] at hq
  apply hir.not_isUnit ((curveOver_coprime r.natDegree hir.natDegree_pos (by omega)).isUnit_of_dvd'
    (hr.trans hdiv) ?_)
  simpa only [Nat.card_zmod] using hir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
private def halfAtInfinity : Poly := X^3 + X^2 + 1
private theorem halfAtInfinity_relation :
    halfAtInfinity^2 - curvePolynomial = -4 * X * (X+1) := by
  unfold halfAtInfinity curvePolynomial
  ring
private theorem interpolation (u v a : Poly) (hu : u.Monic) :
    ∃ A T S : Poly,
      A.natDegree ≤ u.natDegree+1 ∧ T.natDegree ≤ 1 ∧ S.natDegree ≤ 2 ∧
      (A ≠ 0 ∨ T ≠ 0 ∨ S ≠ 0) ∧
      curvePolynomial ∣ (A + halfAtInfinity*T) - a*S ∧
      u ∣ (A + halfAtInfinity*T) - v*T := by
  classical
  let d := u.natDegree
  let V (n : ℕ) := ↥(degreeLT ℚ n)
  let (n : ℕ) : FiniteDimensional ℚ (V n) := Module.Finite.of_basis (degreeLT.basis ℚ n)
  let : FiniteDimensional ℚ (AdjoinRoot u) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hu).basis
  let : FiniteDimensional ℚ (AdjoinRoot curvePolynomial) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' curvePolynomial_monic).basis
  let D := V (d+2) × V 2 × V 3
  let A : D →ₗ[ℚ] Poly := (degreeLT ℚ (d+2)).subtype.comp (LinearMap.fst ℚ _ _)
  let T : D →ₗ[ℚ] Poly :=
    (degreeLT ℚ 2).subtype.comp ((LinearMap.fst ℚ _ _).comp (LinearMap.snd ℚ _ _))
  let S : D →ₗ[ℚ] Poly :=
    (degreeLT ℚ 3).subtype.comp ((LinearMap.snd ℚ _ _).comp (LinearMap.snd ℚ _ _))
  let R := A + (LinearMap.mulLeft ℚ halfAtInfinity).comp T
  let L := ((AdjoinRoot.mkₐ curvePolynomial).toLinearMap.comp (R - (LinearMap.mulLeft ℚ a).comp S)).prod
    ((AdjoinRoot.mkₐ u).toLinearMap.comp (R - (LinearMap.mulLeft ℚ v).comp T))
  have hdim (n : ℕ) : finrank ℚ (V n) = n := by
    simp [V, finrank_eq_card_basis (degreeLT.basis ℚ n)]
  have hlt : finrank ℚ (AdjoinRoot curvePolynomial × AdjoinRoot u) < finrank ℚ D := by
    simp only [D, finrank_prod, hdim]
    change finrank ℚ (ℚ[X] ⧸ Ideal.span {curvePolynomial}) +
      finrank ℚ (ℚ[X] ⧸ Ideal.span {u}) < _
    rw [finrank_quotient_span_eq_natDegree, finrank_quotient_span_eq_natDegree, curvePolynomial_degree]
    dsimp [d]
    omega
  obtain ⟨p, hp, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
  have he : L p = 0 := hp
  have hb {n : ℕ} (q : V (n+1)) : (q : Poly).natDegree ≤ n := by
    by_cases hz : (q : Poly) = 0
    · simp [hz]
    · have := (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.mp q.property)
      omega
  refine ⟨A p, T p, S p, hb p.1, hb p.2.1, hb p.2.2, ?_, ?_, ?_⟩
  · by_contra! hz
    apply hne
    exact Prod.ext (Subtype.ext hz.1) (Prod.ext (Subtype.ext hz.2.1) (Subtype.ext hz.2.2))
  · exact AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst he)
  · exact AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd he)
/-- A polynomial square modulo the branch sextic yields a nonzero solution
of the norm equation. Its second coordinate and square factor have degrees
at most one and two respectively. -/
theorem interpolated_half_norm (u v a : Poly) (c : ℚ)
    (hu : u.Monic) (hd : u.natDegree ≤ 2) (hv : u ∣ curvePolynomial-v^2)
    (ha : curvePolynomial ∣ a^2-C c*u) :
    ∃ R T S : Poly, S ≠ 0 ∧ T.natDegree ≤ 1 ∧ S.natDegree ≤ 2 ∧
      u ∣ R-v*T ∧ R^2-curvePolynomial*T^2 = C c*u*S^2 := by
  obtain ⟨A, T, S, hA, hT, hS, hn, hf, hv'⟩ := interpolation u v a hu
  let R := A+halfAtInfinity*T
  let N := R^2-curvePolynomial*T^2-C c*u*S^2
  have hfd : curvePolynomial ∣ N := by
    obtain ⟨k, hk⟩ := hf
    change R - a*S = _ at hk
    obtain ⟨l, hl⟩ := ha
    refine ⟨k*(R+a*S)+l*S^2-T^2, ?_⟩
    dsimp only [N]
    linear_combination (R+a*S)*hk+S^2*hl
  have hud : u ∣ N := by
    obtain ⟨k, hk⟩ := hv'
    change R - v*T = _ at hk
    obtain ⟨l, hl⟩ := hv
    refine ⟨k*(R+v*T)-l*T^2-C c*S^2, ?_⟩
    dsimp only [N]
    linear_combination (R+v*T)*hk-T^2*hl
  have hcop : IsCoprime curvePolynomial u := by
    apply curvePolynomial_irreducible.coprime_iff_not_dvd.mpr
    intro h
    have := natDegree_le_of_dvd h hu.ne_zero
    rw [curvePolynomial_degree] at this
    omega
  have hH : halfAtInfinity.natDegree = 3 := by unfold halfAtInfinity; compute_degree!
  have hR : R.natDegree ≤ 4 := by
    apply (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    exact natDegree_mul_le.trans (by rw [hH]; omega)
  have hN : N.natDegree ≤ u.natDegree+5 := by
    have he : N = A^2 + (2*halfAtInfinity)*T*A +
        (-4*X*(X+1))*T^2 - C c*u*S^2 := by
      dsimp only [N, R]
      linear_combination T^2 * halfAtInfinity_relation
    rw [he]
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_pow]; omega
        · have h₁ : (2*halfAtInfinity : Poly).natDegree ≤ 3 := by
            unfold halfAtInfinity; compute_degree
          exact natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans (by omega))
      · have h₂ : (-4*X*(X+1) : Poly).natDegree ≤ 2 := by compute_degree
        exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    · exact natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans
        (by rw [natDegree_C, natDegree_pow]; omega))
  have hzero : N = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt (hcop.mul_dvd hfd hud)
    rw [natDegree_mul curvePolynomial_monic.ne_zero hu.ne_zero, curvePolynomial_degree]
    omega
  have heq : R^2-curvePolynomial*T^2 = C c*u*S^2 := sub_eq_zero.mp hzero
  refine ⟨R, T, S, ?_, hT, hS, hv', heq⟩
  intro hSz
  have hrdiv : curvePolynomial ∣ R := by simpa [R, hSz] using hf
  have hrzero := eq_zero_of_dvd_of_natDegree_lt hrdiv (by rw [curvePolynomial_degree]; omega)
  have htz : T = 0 := by
    simpa [hrzero, hSz, curvePolynomial_monic.ne_zero] using heq
  have haz : A = 0 := by simpa [R, htz] using hrzero
  tauto
end
end Submission.Obl.Mazur__x13_reduced_ideal_half
