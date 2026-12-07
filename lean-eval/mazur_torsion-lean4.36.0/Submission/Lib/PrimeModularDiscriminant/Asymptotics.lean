/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
Adapted from: lean-pool:Chudnovsky
LeanPool.Chudnovsky, SingularModuli/Kronecker.lean
-/
import Submission.Lib.PrimeModularDiscriminant.Resultant
namespace Submission.Lib.PrimeModularDiscriminant
open UpperHalfPlane Filter Topology Polynomial ModularForm EisensteinSeries
open Submission.Lib.PrimeModularPolynomial
open scoped MatrixGroups
noncomputable section
theorem q_tendsto_zero : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
theorem jq_tendsto_one : Tendsto (fun τ : ℍ => j τ * q τ) atImInfty (𝓝 1) := by
  have hE : Tendsto (fun τ : ℍ => E₄ τ) atImInfty (𝓝 1) := tendsto_E_atImInfty
  have hP := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  simpa only [jq_eq_inv, one_pow, inv_one, mul_one] using (hE.pow 3).mul hP
theorem w_tendsto_zero (p : ℕ) [NeZero p] : Tendsto (wParam p) atImInfty (𝓝 0) := by
  have h := q_tendsto_zero.comp (tendsto_smul_atImInfty (g := Acol p 0) (by simp [val_Acol]))
  simpa only [Function.comp_def, q_Acol_smul, zpow_zero, one_mul] using h
theorem none_lead (p : ℕ) [NeZero p] :
    Tendsto (fun τ => f p none τ * wParam p τ ^ (p^2)) atImInfty (𝓝 1) := by
  have h := jq_tendsto_one.comp (tendsto_smul_atImInfty (g := AInf p) (by simp [val_AInf]))
  simpa only [Function.comp_def, f_none, q_AInf_smul] using h
theorem some_lead {p : ℕ} [NeZero p] (b : ZMod p) :
    Tendsto (fun τ => f p (some b) τ * wParam p τ) atImInfty (𝓝 (branchRoot b)) := by
  have h := jq_tendsto_one.comp (tendsto_smul_atImInfty (g := Acol p b.val) (by simp [val_Acol]))
  have hlim := h.mul_const (branchRoot b)
  simp only [Function.comp_def, q_Acol_smul, zpow_natCast, one_mul] at hlim
  refine hlim.congr fun τ => ?_
  rw [f_some, branchRoot, inv_pow]
  field_simp [zetaM_ne_zero (m := p)]
theorem none_sub_some_lead {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    Tendsto (fun τ => (f p none τ - f p (some b) τ) * wParam p τ ^ (p^2))
      atImInfty (𝓝 1) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : 1 < p^2 := by nlinarith
  have hw : Tendsto (fun τ => wParam p τ ^ (p^2-1)) atImInfty (𝓝 0) := by
    have h := (w_tendsto_zero p).pow (p^2-1)
    rw [zero_pow (show p^2-1 ≠ 0 by omega)] at h
    exact h
  have hlim := (none_lead p).sub ((some_lead b).mul hw)
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr fun τ => ?_
  rw [sub_mul, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
private theorem col_diff_lead {p : ℕ} [NeZero p] (b c : ZMod p) :
    Tendsto (fun τ => (f p (some b) τ - f p (some c) τ) * wParam p τ)
      atImInfty (𝓝 (branchRoot b - branchRoot c)) := by
  simpa only [sub_mul] using (some_lead b).sub (some_lead c)
theorem norm_resultant_limit (p : ℕ) [Fact p.Prime] :
    Tendsto (fun τ => ‖(orbitResultant p).eval₂ (Int.castRingHom ℂ) (j τ) *
      q τ ^ (2*p^2+(p-1))‖) atImInfty (𝓝 ((p:ℝ)^p)) := by
  classical
  let U (τ : ℍ) := f p none τ
  let A (b : ZMod p) (τ : ℍ) := f p (some b) τ
  let B (b : ZMod p) (τ : ℍ) := (U τ - A b τ) * wParam p τ ^ (p^2)
  let V (b : ZMod p) (τ : ℍ) :=
    ∏ c ∈ Finset.univ.erase b, (A b τ-A c τ) * wParam p τ
  have hB (b : ZMod p) : Tendsto (fun τ => ‖B b τ‖) atImInfty (𝓝 1) := by
    simpa only [norm_one] using (none_sub_some_lead b).norm
  have hV (b : ZMod p) : Tendsto (fun τ => ‖V b τ‖) atImInfty (𝓝 (p:ℝ)) := by
    have h := tendsto_finsetProd (Finset.univ.erase b) (fun c _ => col_diff_lead b c)
    simpa only [norm_prod_branchRoot_sub] using h.norm
  have h₁ := tendsto_finsetProd Finset.univ (fun b _ => hB b)
  have h₂ := tendsto_finsetProd Finset.univ (fun b _ => (hB b).mul (hV b))
  have hlim := h₁.mul h₂
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ, ZMod.card] at hlim
  refine hlim.congr fun τ => ?_
  dsimp only [B, V, U, A]
  rw [eval_orbitResultant, norm_mul]
  simp only [norm_prod, norm_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ZMod.card, Finset.card_erase_of_mem (Finset.mem_univ _), norm_pow]
  simp_rw [norm_sub_rev (f p (some _) τ) (f p none τ)]
  rw [← wParam_pow_m (m := p) τ, norm_pow]
  ring
/-- A single monomial term `c·(j τ)ʳ·qᵈ` tends to `c` if `r = d` and to `0` if `r < d`
(with `r ≤ d`), since it equals `c·(j·q)ʳ·q^{d−r}` and `j·q → 1`, `q → 0`. -/
lemma term_tendsto (c : ℂ) (r d : ℕ) (hrd : r ≤ d) :
    Tendsto (fun τ : ℍ ↦ c * (j τ) ^ r * q τ ^ d) atImInfty (nhds (if r = d then c else 0)) := by
  have hfun : ∀ τ : ℍ, c * (j τ) ^ r * q τ ^ d = c * (j τ * q τ) ^ r * q τ ^ (d - r) := by
    intro τ
    have hq : q τ ^ d = q τ ^ r * q τ ^ (d - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrd]
    rw [hq, mul_pow]; ring
  simp_rw [hfun]
  by_cases h : r = d
  · subst h
    simp only [Nat.sub_self, pow_zero, mul_one, ite_true]
    simpa using tendsto_const_nhds.mul (jq_tendsto_one.pow r)
  · rw [ite_eq_right h]
    have hqdr : Tendsto (fun τ : ℍ ↦ q τ ^ (d - r)) atImInfty (nhds 0) := by
      simpa [zero_pow (show d - r ≠ 0 by omega)] using q_tendsto_zero.pow (d - r)
    have h2 : Tendsto (fun τ : ℍ ↦ c * (j τ * q τ) ^ r) atImInfty (nhds c) := by
      simpa using tendsto_const_nhds.mul (jq_tendsto_one.pow r)
    simpa using h2.mul hqdr
/-- `G(j τ)·q^{natDegree G} → (leadingCoeff G : ℂ)`: matching the polynomial against its top
`q`-power isolates the leading coefficient. -/
lemma eval2_qpow_tendsto (G : Polynomial ℤ) :
    Tendsto (fun τ : ℍ ↦ G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ G.natDegree) atImInfty
      (nhds ((G.leadingCoeff : ℤ) : ℂ)) := by
  have hfun : ∀ τ : ℍ, G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ G.natDegree
      = ∑ r ∈ Finset.range (G.natDegree + 1),
        ((G.coeff r : ℤ) : ℂ) * (j τ) ^ r * q τ ^ G.natDegree := by
    intro τ
    rw [eval₂_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    rw [eq_intCast (Int.castRingHom ℂ) (G.coeff r)]
  simp_rw [hfun]
  have hlim : Tendsto (fun τ : ℍ ↦ ∑ r ∈ Finset.range (G.natDegree + 1),
        ((G.coeff r : ℤ) : ℂ) * (j τ) ^ r * q τ ^ G.natDegree) atImInfty
      (nhds (∑ r ∈ Finset.range (G.natDegree + 1),
        if r = G.natDegree then ((G.coeff r : ℤ) : ℂ) else 0)) :=
    tendsto_finsetSum _ (fun r hr ↦
      term_tendsto _ r G.natDegree (by simp only [Finset.mem_range] at hr; omega))
  have hsum : (∑ r ∈ Finset.range (G.natDegree + 1),
        if r = G.natDegree then ((G.coeff r : ℤ) : ℂ) else 0) = ((G.leadingCoeff : ℤ) : ℂ) := by
    rw [Finset.sum_ite_eq' (Finset.range (G.natDegree + 1)) G.natDegree
      (fun r ↦ ((G.coeff r : ℤ) : ℂ))]
    simp only [Finset.mem_range, Nat.lt_succ_self, ite_true]
    rfl
  rw [hsum] at hlim
  exact hlim
end
end Submission.Lib.PrimeModularDiscriminant
