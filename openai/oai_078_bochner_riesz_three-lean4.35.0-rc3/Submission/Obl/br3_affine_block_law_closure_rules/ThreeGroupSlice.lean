import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceSlices

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- A reference-heavy outer-coordinate slice turns a three-group product
into a comparison with the unchanged middle-coordinate reference. -/
theorem exists_three_group_slice {Ω V C : Type*} [Fintype Ω] [Fintype V] [DecidableEq C]
    (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (b : Ω → Fin 3 → C) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hprod : ∀ t, fiberIn μ univ b t ≤
      L * ∏ i, fiberIn μ univ (fun a => b a i) (t i))
    (p : Ω → V → ℝ) (hp : ∀ a v, 0 ≤ p a v) (hp1 : ∑ a, ∑ v, p a v = 1)
    (ν : V → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (hpair : ∀ a v, p a v ≤ K * μ a * ν v) :
    ∃ a₀ : Ω, 0 < μ a₀ ∧ ∃ q : Ω → V → ℝ,
      (∀ a v, 0 ≤ q a v) ∧ (∑ a, ∑ v, q a v = 1) ∧
      (∀ a v, 0 < q a v → 0 < p a v ∧ b a 0 = b a₀ 0 ∧ b a 2 = b a₀ 2) ∧
      ∀ c v, fiberIn (fun a => q a v) univ (fun a => b a 1) c ≤
        (K * L) * fiberIn μ univ (fun a => b a 1) c * ν v := by
  classical
  let m := fun a => ∑ v, p a v
  have hm (a : Ω) : 0 ≤ m a := sum_nonneg (fun v _ => hp a v)
  obtain ⟨a₀, ha₀, hheavy⟩ := exists_product_heavy_slice m μ μ hm hμ hμ hp1 hμ1 hμ1
    (fun a => b a 0) (fun a => b a 2)
  let E := fun a => b a 0 = b a₀ 0 ∧ b a 2 = b a₀ 2
  let Q := fiberIn m univ (fun a => (b a 0, b a 2)) (b a₀ 0, b a₀ 2)
  have hQ : 0 < Q := by
    apply ha₀.trans_le
    exact single_le_sum (fun a _ => hm a) (mem_filter.mpr ⟨mem_univ a₀, rfl⟩)
  have hμa₀ : 0 < μ a₀ := by
    obtain ⟨v, _, hv⟩ := (sum_pos_iff_of_nonneg (fun v _ => hp a₀ v)).mp ha₀
    by_contra! hn
    have hz := le_antisymm hn (hμ a₀)
    have hh := hpair a₀ v
    rw [hz, mul_zero, zero_mul] at hh
    linarith
  let q := fun a v => if E a then p a v / Q else 0
  have hq (a : Ω) (v : V) : 0 ≤ q a v := by
    dsimp [q]
    split_ifs
    · exact div_nonneg (hp a v) hQ.le
    · exact le_rfl
  have hq1 : ∑ a, ∑ v, q a v = 1 := by
    have heq : (∑ a, ∑ v, q a v) = Q / Q := by
      calc
        _ = ∑ a, if E a then m a / Q else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases he : E a <;> simp only [q, he, ite_true, ite_false, ← sum_div, m,
            sum_const_zero]
        _ = (∑ a ∈ univ.filter E, m a) / Q := by rw [← sum_filter, ← sum_div]
        _ = Q / Q := by simp only [Q, fiberIn, Prod.mk.injEq, E]
    rw [heq, div_self hQ.ne']
  refine ⟨a₀, hμa₀, q, hq, hq1, ?_, ?_⟩
  · intro a v ha
    by_cases he : E a
    · refine ⟨?_, he.1, he.2⟩
      have hh : 0 < p a v / Q := by simpa only [q, if_pos he] using ha
      exact (div_pos_iff_of_pos_right hQ).mp hh
    · simp only [q, if_neg he, lt_self_iff_false] at ha
  · intro c v
    let t : Fin 3 → C := ![b a₀ 0, c, b a₀ 2]
    have heq : (univ.filter (fun a => b a 1 = c)).filter E =
        univ.filter (fun a => b a = t) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, E]
      constructor
      · intro ⟨h₁, h₀, h₂⟩
        funext i
        fin_cases i <;> assumption
      · intro h
        exact ⟨congrFun h 1, congrFun h 0, congrFun h 2⟩
    have hleft : fiberIn (fun a => q a v) univ (fun a => b a 1) c =
        (∑ a ∈ univ.filter (fun a => b a = t), p a v) / Q := by
      unfold fiberIn
      change (∑ a ∈ univ.filter (fun a => b a 1 = c),
        if E a then p a v / Q else 0) = _
      rw [← sum_filter, ← sum_div, heq]
    rw [hleft]
    apply (div_le_iff₀ hQ).mpr
    have hmass : (∑ a ∈ univ.filter (fun a => b a = t), p a v) ≤
        K * fiberIn μ univ b t * ν v := by
      calc
        _ ≤ ∑ a ∈ univ.filter (fun a => b a = t), K * μ a * ν v :=
          sum_le_sum (fun a _ => hpair a v)
        _ = _ := by simp only [fiberIn, ← mul_sum, ← sum_mul]
    have hp' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hprod t) hK) (hν v)
    rw [Fin.prod_univ_three] at hp'
    change K * fiberIn μ univ b t * ν v ≤ K * (L *
      (fiberIn μ univ (fun a => b a 0) (b a₀ 0) *
       fiberIn μ univ (fun a => b a 1) c *
       fiberIn μ univ (fun a => b a 2) (b a₀ 2))) * ν v at hp'
    have hheavy' : fiberIn μ univ (fun a => b a 0) (b a₀ 0) *
        fiberIn μ univ (fun a => b a 2) (b a₀ 2) ≤ Q := hheavy
    have hrest := mul_le_mul_of_nonneg_left hheavy'
      (mul_nonneg (mul_nonneg (mul_nonneg hK hL)
        (fiberIn_nonneg hμ univ (fun a => b a 1) c)) (hν v))
    apply (hmass.trans hp').trans
    convert hrest using 1 <;> ring

end Submission.Obl.br3_affine_block_law_closure_rules
