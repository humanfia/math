import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.Basic

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial

/-- A polynomial of degree at least two has at most one finite point in any finite
backward-invariant set. This is the elementary ramification bound on the affine line. -/
theorem card_le_one_of_finite_backward_invariant (F : Polynomial ℂ)
    (hF : 2 ≤ F.natDegree) (S : Finset ℂ)
    (hback : ∀ z : ℂ, F.eval z ∈ S → z ∈ S) : S.card ≤ 1 := by
  classical
  let H : Polynomial ℂ := ∏ s ∈ S, (X - C s)
  have hHdegree : H.natDegree = S.card := by
    dsimp only [H]
    rw [natDegree_prod_of_monic S (fun s : ℂ => X - C s)
      (fun s _ => monic_X_sub_C s)]
    simp
  by_cases hS : S.card = 0
  · omega
  have hHFdegree : 0 < (H.comp F).natDegree := by
    rw [natDegree_comp, hHdegree]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hS) (by omega)
  have hHF : H.comp F ≠ 0 := ne_zero_of_natDegree_gt hHFdegree
  have hH : H ≠ 0 := ne_zero_of_natDegree_gt (show 0 < H.natDegree by omega)
  have hdF : F.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hHroot (z : ℂ) : H.IsRoot z ↔ z ∈ S := by
    simp only [IsRoot.def, H, eval_prod, eval_sub, eval_X, eval_C,
      Finset.prod_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨s, hs, hzs⟩ => hzs ▸ hs, fun hz => ⟨z, hz, rfl⟩⟩
  have hroots : ∀ z : ℂ, (H.comp F).IsRoot z → H.IsRoot z := by
    intro z hz
    rw [IsRoot.def, eval_comp] at hz
    exact (hHroot z).mpr (hback z ((hHroot (F.eval z)).mp hz))
  have hdiv := (isRoot_of_isRoot_iff_dvd_derivative_mul hHF).mp hroots
  have hsep : H.Separable :=
    separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h)
  have hcop : IsCoprime (H.comp F) (H.derivative.comp F) :=
    (show IsCoprime H H.derivative from hsep).map (compRingHom F)
  rw [derivative_comp, mul_assoc, mul_left_comm F.derivative] at hdiv
  have hdiv' : H.comp F ∣ F.derivative * H := hcop.dvd_of_dvd_mul_left hdiv
  have hdegree := natDegree_le_of_dvd hdiv' (mul_ne_zero hdF hH)
  rw [natDegree_comp, natDegree_mul hdF hH, natDegree_derivative, hHdegree] at hdegree
  have hpred : F.natDegree - 1 + 1 = F.natDegree := by omega
  nlinarith

/-- A finite exceptional point makes a polynomial an affine conjugate of a monomial. -/
theorem eq_shifted_monomial_of_singleton_fiber (F : Polynomial ℂ)
    (hF : 0 < F.natDegree) (b : ℂ)
    (hroot : ∀ z : ℂ, F.eval z = b → z = b) :
    ∃ a : ℂ, a ≠ 0 ∧ F = C a * (X - C b) ^ F.natDegree + C b := by
  let p := F - C b
  have hpdegree : p.natDegree = F.natDegree := natDegree_sub_C
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  have hroots : p.roots = Multiset.replicate p.natDegree b := by
    apply Multiset.eq_replicate.mpr
    refine ⟨IsAlgClosed.card_roots_eq_natDegree, fun z hz => ?_⟩
    apply hroot z
    have := (mem_roots hp).mp hz
    simpa only [IsRoot.def, p, eval_sub, eval_C, sub_eq_zero] using this
  have heq := (IsAlgClosed.splits p).eq_prod_roots
  rw [hroots, Multiset.map_replicate, Multiset.prod_replicate, hpdegree] at heq
  exact ⟨p.leadingCoeff, leadingCoeff_ne_zero.mpr hp, sub_eq_iff_eq_add.mp heq⟩

/-- An affine monomial conjugacy is a Laurent semiconjugacy with denominator exponent zero. -/
theorem laurentSemiconjugacy_of_singleton_fiber (F : Polynomial ℂ)
    (hF : 0 < F.natDegree) (b : ℂ)
    (hroot : ∀ z : ℂ, F.eval z = b → z = b) :
    LaurentSemiconjugacy F := by
  obtain ⟨a, ha, hpoly⟩ := eq_shifted_monomial_of_singleton_fiber F hF b hroot
  refine ⟨X + C b, 0, a, (F.natDegree : ℤ), ha, ?_, ?_, ?_⟩
  · exact_mod_cast hF.ne'
  · refine ⟨1, 2, one_ne_zero, by norm_num, ?_⟩
    simp
  · intro t _ht
    simp only [eval_add, eval_X, eval_C, pow_zero, div_one, zpow_natCast]
    conv_lhs => rw [hpoly]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, add_sub_cancel_right]

/-- A nonempty finite backward-invariant set supplies the Laurent alternative. -/
theorem laurentSemiconjugacy_of_finite_backward_invariant (F : Polynomial ℂ)
    (hF : 2 ≤ F.natDegree) (S : Finset ℂ) (hS : S.Nonempty)
    (hback : ∀ z : ℂ, F.eval z ∈ S → z ∈ S) :
    LaurentSemiconjugacy F := by
  have hcard := card_le_one_of_finite_backward_invariant F hF S hback
  have hcardpos := Finset.card_pos.mpr hS
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  apply laurentSemiconjugacy_of_singleton_fiber F (by omega) b
  intro z hz
  have := hback z (by simpa only [hb, Finset.mem_singleton] using hz)
  simpa only [hb, Finset.mem_singleton] using this

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
