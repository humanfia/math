import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.tantibar_return_no_laurent_semiconjugacy`

Two places at infinity are impossible: if the critical orbit of `f = Tantibar c` is injective,
there is no Laurent polynomial `L(t) = A(t)/t^m`, nonconstant on `ℂ*`, with
`f^10 (L t) = L (a t^k)` for all `t ≠ 0` (`a ≠ 0`, `k ≠ 0`).

Proof. Write `F = f^10` and `Φ t = a t^k`; `Φ` has no critical points on `ℂ*`.
* `crit_finite`: the critical points of `L` in `ℂ*` are the nonzero roots of
  `t A' - m A`, which is a nonzero polynomial since `L` is nonconstant.
* `orbit_collision`: differentiating `F ∘ L = L ∘ Φ` shows that the finite set `V` of critical
  values of `L` satisfies `F(V) ⊆ V`, and that `F(p) ∈ V` for every critical point `p` of `F` in
  `L(ℂ*)`; so the forward orbit of `F(p)` repeats.
* `laurent_omits_le_one`: `L` omits at most one value on `ℂ*`.
* `main`: `F = S^5` with `S = (X² + c̄)² + c` has the critical points `0` and `q` (`q² = -c̄`,
  `q ≠ 0`); one of them lies in `L(ℂ*)`. Their `F`-orbits after one step are
  `n ↦ f^(10n+10)(0)` and `n ↦ f^(10n+9)(0)`, which are injective.
-/

open Polynomial

namespace Submission.Obl.tantibar_return_no_laurent_semiconjugacy

/-- A complex polynomial without nonzero roots is a monomial. -/
lemma eq_C_mul_X_pow_of_no_nonzero_root (P : ℂ[X]) (h : ∀ t : ℂ, t ≠ 0 → P.eval t ≠ 0) :
    ∃ (c : ℂ) (j : ℕ), c ≠ 0 ∧ P = C c * X ^ j := by
  have hP : P ≠ 0 := by
    rintro rfl
    exact h 1 one_ne_zero (eval_zero)
  have hroots : P.roots.card = P.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have h0 : ∀ r ∈ P.roots, r = 0 := by
    intro r hr
    by_contra hne
    exact h r hne ((mem_roots hP).mp hr)
  have key := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  rw [Multiset.eq_replicate_of_mem h0] at key
  simp at key
  exact ⟨P.leadingCoeff, _, leadingCoeff_ne_zero.mpr hP, key.symm⟩

/-- The Laurent polynomial `A(t)/t^m` omits at most one value on `ℂ*`. -/
lemma laurent_omits_le_one (A : ℂ[X]) (m : ℕ)
    (hL : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ A.eval s / s ^ m ≠ A.eval t / t ^ m)
    (w₁ w₂ : ℂ) (hw : w₁ ≠ w₂) :
    ∃ t : ℂ, t ≠ 0 ∧ (A.eval t / t ^ m = w₁ ∨ A.eval t / t ^ m = w₂) := by
  by_contra hcon
  push Not at hcon
  have hroot : ∀ w : ℂ, (∀ t : ℂ, t ≠ 0 → A.eval t / t ^ m ≠ w) →
      ∀ t : ℂ, t ≠ 0 → (A - C w * X ^ m).eval t ≠ 0 := by
    intro w hw t ht h
    apply hw t ht
    rw [eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at h
    rw [h]
    field_simp
  obtain ⟨c₁, j₁, hc₁, e₁⟩ :=
    eq_C_mul_X_pow_of_no_nonzero_root _ (hroot w₁ fun t ht => (hcon t ht).1)
  obtain ⟨c₂, j₂, hc₂, e₂⟩ :=
    eq_C_mul_X_pow_of_no_nonzero_root _ (hroot w₂ fun t ht => (hcon t ht).2)
  have e : C (w₂ - w₁) * X ^ m = C c₁ * X ^ j₁ - C c₂ * X ^ j₂ := by
    rw [← e₁, ← e₂, C_sub]; ring
  by_cases hj : j₁ = m
  · subst hj
    have hA : A = C (c₁ + w₁) * X ^ j₁ := by
      rw [C_add, add_mul, ← e₁]; ring
    obtain ⟨s, t, hs, ht, hst⟩ := hL
    apply hst
    rw [hA]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    field_simp
  · have e' : (C (w₂ - w₁) * X ^ m).coeff j₁ = (C c₁ * X ^ j₁ - C c₂ * X ^ j₂).coeff j₁ := by
      rw [e]
    simp only [coeff_sub, coeff_C_mul_X_pow, hj, ↓reduceIte] at e'
    by_cases hj' : j₁ = j₂
    · subst hj'
      have e'' : (C (w₂ - w₁) * X ^ m).coeff m = (C c₁ * X ^ j₁ - C c₂ * X ^ j₁).coeff m := by
        rw [e]
      simp only [coeff_sub, coeff_C_mul_X_pow, Ne.symm hj, ↓reduceIte] at e''
      exact hw (by linear_combination -e'')
    · simp only [hj', ↓reduceIte] at e'
      exact hc₁ (by linear_combination -e')

lemma hasDerivAt_laurent (A : ℂ[X]) (m : ℕ) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (fun t => A.eval t / t ^ m)
      ((X * derivative A - C (m : ℂ) * A).eval t / t ^ (m + 1)) t := by
  have h := (Polynomial.hasDerivAt A t).div (hasDerivAt_pow m t) (pow_ne_zero m ht)
  convert h using 1
  simp only [eval_sub, eval_mul, eval_X, eval_C]
  rcases m with _ | m
  · simp
    field_simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- The critical points of `A(t)/t^m` in `ℂ*` are finitely many. -/
lemma crit_finite (A : ℂ[X]) (m : ℕ)
    (hL : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ A.eval s / s ^ m ≠ A.eval t / t ^ m) :
    {t : ℂ | t ≠ 0 ∧ deriv (fun t => A.eval t / t ^ m) t = 0}.Finite := by
  set N := X * derivative A - C (m : ℂ) * A with hNdef
  have hd : ∀ t : ℂ, t ≠ 0 → deriv (fun t => A.eval t / t ^ m) t = N.eval t / t ^ (m + 1) :=
    fun t ht => (hasDerivAt_laurent A m ht).deriv
  have hN : N ≠ 0 := by
    intro hN0
    obtain ⟨s, t, hs, ht, hst⟩ := hL
    apply hst
    have hconn : IsPreconnected ({0}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected
    refine IsOpen.is_const_of_deriv_eq_zero (f := fun t => A.eval t / t ^ m)
      isOpen_compl_singleton hconn ?_ ?_ hs ht
    · intro x hx
      exact (hasDerivAt_laurent A m hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [hd x hx, hN0]
      simp
  refine (Polynomial.finite_setOfPred_isRoot hN).subset ?_
  rintro t ⟨ht, hdt⟩
  rw [hd t ht, div_eq_zero_iff] at hdt
  exact hdt.resolve_right (pow_ne_zero _ ht)

/-- The abstract critical-value argument: a critical point of `F` in the image of `ℂ*`
under `L` has a finite forward orbit. -/
lemma orbit_collision (F L Φ Φ' : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hL : ∀ t : ℂ, t ≠ 0 → DifferentiableAt ℂ L t)
    (hcrit : {t : ℂ | t ≠ 0 ∧ deriv L t = 0}.Finite)
    (hΦ : ∀ t : ℂ, t ≠ 0 → HasDerivAt Φ (Φ' t) t)
    (hΦ' : ∀ t : ℂ, t ≠ 0 → Φ' t ≠ 0)
    (hΦ0 : ∀ t : ℂ, t ≠ 0 → Φ t ≠ 0)
    (H : ∀ t : ℂ, t ≠ 0 → F (L t) = L (Φ t))
    (t₀ : ℂ) (ht₀ : t₀ ≠ 0) (hcp : deriv F (L t₀) = 0) :
    ∃ i j : ℕ, i < j ∧ F^[i] (F (L t₀)) = F^[j] (F (L t₀)) := by
  have step : ∀ t : ℂ, t ≠ 0 → deriv F (L t) * deriv L t = 0 →
      Φ t ≠ 0 ∧ deriv L (Φ t) = 0 := by
    intro t ht h0
    refine ⟨hΦ0 t ht, ?_⟩
    have e1 : HasDerivAt (F ∘ L) (deriv F (L t) * deriv L t) t :=
      (hF (L t)).hasDerivAt.comp t (hL t ht).hasDerivAt
    have e2 : HasDerivAt (L ∘ Φ) (deriv L (Φ t) * Φ' t) t :=
      (hL (Φ t) (hΦ0 t ht)).hasDerivAt.comp t (hΦ t ht)
    have e3 : F ∘ L =ᶠ[nhds t] L ∘ Φ := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs using H s hs
    have e4 := e1.unique (e2.congr_of_eventuallyEq e3)
    rw [h0] at e4
    exact (mul_eq_zero.mp e4.symm).resolve_right (hΦ' t ht)
  set V := L '' {t : ℂ | t ≠ 0 ∧ deriv L t = 0} with hVdef
  have hV : V.Finite := hcrit.image L
  have hFV : ∀ v ∈ V, F v ∈ V := by
    rintro _ ⟨t, ⟨ht, hd⟩, rfl⟩
    obtain ⟨h1, h2⟩ := step t ht (by rw [hd, mul_zero])
    exact ⟨Φ t, ⟨h1, h2⟩, (H t ht).symm⟩
  have hp : F (L t₀) ∈ V := by
    obtain ⟨h1, h2⟩ := step t₀ ht₀ (by rw [hcp, zero_mul])
    exact ⟨Φ t₀, ⟨h1, h2⟩, (H t₀ ht₀).symm⟩
  have horb : ∀ n : ℕ, F^[n] (F (L t₀)) ∈ V := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih => rw [Function.iterate_succ_apply']; exact hFV _ ih
  obtain ⟨i, j, hij, he⟩ := hV.exists_lt_map_eq_of_forall_mem horb
  exact ⟨i, j, hij, he⟩

open LeanEval.ComplexAnalysis in
/-- The second iterate of `Tantibar c` is the holomorphic polynomial `(z² + c̄)² + c`. -/
lemma tantibar_two (c z : ℂ) :
    (Tantibar c)^[2] z = (z ^ 2 + starRingEnd ℂ c) ^ 2 + c := by
  show Tantibar c (Tantibar c z) = _
  simp only [Tantibar, map_add, map_pow, Complex.conj_conj]

open LeanEval.ComplexAnalysis in
theorem main (c : ℂ) (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (A : ℂ[X]) (m : ℕ) (a : ℂ) (k : ℤ) (ha : a ≠ 0) (hk : k ≠ 0)
    (hL : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ A.eval s / s ^ m ≠ A.eval t / t ^ m)
    (H : ∀ t : ℂ, t ≠ 0 →
      (Tantibar c)^[10] (A.eval t / t ^ m) = A.eval (a * t ^ k) / (a * t ^ k) ^ m) :
    False := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact one_ne_zero (@hinj 1 0 (by simp [Tantibar]))
  set f := Tantibar c with hf
  set S : ℂ → ℂ := fun z => (z ^ 2 + starRingEnd ℂ c) ^ 2 + c with hSdef
  have hS : ∀ z, HasDerivAt S (2 * (z ^ 2 + starRingEnd ℂ c) * (2 * z)) z := by
    intro z
    have h := (((hasDerivAt_pow 2 z).add_const (starRingEnd ℂ c)).pow 2).add_const c
    convert h using 1
    norm_num
  have hSd : Differentiable ℂ S := fun z => (hS z).differentiableAt
  have hF5 : f^[10] = S^[5] := by
    have h2 : f^[2] = S := funext (tantibar_two c)
    rw [← h2, ← Function.iterate_mul]
  have hFd : Differentiable ℂ f^[10] := by
    rw [hF5]; exact hSd.iterate 5
  have hdF : ∀ p : ℂ, (p ^ 2 + starRingEnd ℂ c) * p = 0 → deriv f^[10] p = 0 := by
    intro p hp
    rw [hF5, show S^[5] = S^[4] ∘ S from Function.iterate_succ S 4,
      deriv_comp p ((hSd.iterate 4) (S p)) (hSd p), (hS p).deriv]
    linear_combination (4 * deriv S^[4] (S p)) * hp
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (-(starRingEnd ℂ c)) two_pos
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hc
    have h : -(starRingEnd ℂ c) = 0 := by rw [← hq]; ring
    simpa using h
  have hfq : f q = 0 := by
    show (starRingEnd ℂ q) ^ 2 + c = 0
    rw [← map_pow, hq, map_neg, Complex.conj_conj, neg_add_cancel]
  have hiter : ∀ (n : ℕ) (x : ℂ), (f^[10])^[n] x = f^[10 * n] x := by
    intro n x; rw [Function.iterate_mul]
  set L : ℂ → ℂ := fun t => A.eval t / t ^ m with hLdef
  set Φ : ℂ → ℂ := fun t => a * t ^ k with hΦdef
  have hcoll := orbit_collision (f^[10]) L Φ (fun t => a * ((k : ℂ) * t ^ (k - 1))) hFd
    (fun t ht => (hasDerivAt_laurent A m ht).differentiableAt)
    (crit_finite A m hL)
    (fun t ht => (hasDerivAt_zpow k t (Or.inl ht)).const_mul a)
    (fun t ht => mul_ne_zero ha (mul_ne_zero (Int.cast_ne_zero.mpr hk) (zpow_ne_zero _ ht)))
    (fun t ht => mul_ne_zero ha (zpow_ne_zero _ ht))
    H
  obtain ⟨t₀, ht₀, h0 | hq'⟩ := laurent_omits_le_one A m hL 0 q hq0.symm
  · obtain ⟨i, j, hij, he⟩ := hcoll t₀ ht₀ (by
      rw [show L t₀ = 0 from h0]
      exact hdF 0 (by ring))
    rw [show L t₀ = 0 from h0, hiter, hiter, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply] at he
    have := hinj he
    omega
  · obtain ⟨i, j, hij, he⟩ := hcoll t₀ ht₀ (by
      rw [show L t₀ = q from hq']
      exact hdF q (by rw [hq]; ring))
    have hFq : f^[10] q = f^[9] 0 := by
      rw [Function.iterate_succ_apply, hfq]
    rw [show L t₀ = q from hq', hFq, hiter, hiter, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply] at he
    have := hinj he
    omega

end Submission.Obl.tantibar_return_no_laurent_semiconjugacy

theorem Submission.tantibar_return_no_laurent_semiconjugacy : ∀ c : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → ∀ (A : Polynomial ℂ) (m : ℕ) (a : ℂ) (k : ℤ), a ≠ 0 → k ≠ 0 → (∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ Polynomial.eval s A / s ^ m ≠ Polynomial.eval t A / t ^ m) → ¬ ∀ t : ℂ, t ≠ 0 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 (Polynomial.eval t A / t ^ m) = Polynomial.eval (a * t ^ k) A / (a * t ^ k) ^ m :=
  fun c hinj A m a k ha hk hL H =>
    Submission.Obl.tantibar_return_no_laurent_semiconjugacy.main c hinj A m a k ha hk hL H
