import Submission.Obl.br3_affine_block_law_closure_rules.ConditionalFiber
import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceResampling
import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceSlices
import Submission.Obl.br3_affine_block_law_closure_rules.TripleBounds

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Slice in X and a coarsening of the middle symbol, and transfer the
remaining middle/Z table to the product of its two named populations. -/
theorem exists_product_slice {Ω V C E Z B : Type*} [Fintype Ω] [Fintype V]
    [DecidableEq C] [DecidableEq E] [DecidableEq Z] [DecidableEq B]
    (p : Ω → V → ℝ) (hp : ∀ a l, 0 ≤ p a l) (hp1 : ∑ a, ∑ l, p a l = 1)
    (μX μZ : Ω → ℝ) (hμX : ∀ a, 0 ≤ μX a) (hμZ : ∀ a, 0 ≤ μZ a)
    (hμX1 : ∑ a, μX a = 1) (F : Ω → C) (G : Ω → E) (H : Ω → Z) (N : Ω → B)
    (hN : ∀ a b, G a = G b → N a = N b) (ν : V → ℝ) (hν : ∀ l, 0 ≤ ν l)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hpair : ∀ a l, p a l ≤ K * (∑ j, p a j) * ν l)
    (hprod : TripleBound (fun a => ∑ j, p a j) F G H
      (fiberIn μX univ F) (fiberIn (fun a => ∑ j, p a j) univ G) (fiberIn μZ univ H) L) :
    ∃ a₀, 0 < ∑ l, p a₀ l ∧
      0 < fiberIn (fun a => ∑ l, p a l) univ N (N a₀) ∧
      ∃ q : (Ω × Ω) → V → ℝ,
        (∀ r l, 0 ≤ q r l) ∧ (∑ r, ∑ l, q r l = 1) ∧
        (∀ r l, q r l ≤ (K * L) *
          (conditionalPopulation (fun a => ∑ j, p a j) N (N a₀) r.1 * μZ r.2) * ν l) ∧
        ∀ r l, 0 < q r l → ∃ a, 0 < p a l ∧ F a = F a₀ ∧ N a = N a₀ ∧
          G a = G r.1 ∧ H a = H r.2 := by
  classical
  let m := fun a => ∑ l, p a l
  have hm (a : Ω) : 0 ≤ m a := sum_nonneg (fun l _ => hp a l)
  obtain ⟨a₀, ha₀, hheavy⟩ := exists_product_heavy_slice m μX m hm hμX hm hp1 hμX1 hp1 F N
  let Q := fiberIn m univ (fun a => (F a, N a)) (F a₀, N a₀)
  let M := fiberIn m univ N (N a₀)
  change fiberIn μX univ F (F a₀) * M ≤ Q at hheavy
  have hQ : 0 < Q := ha₀.trans_le (single_le_sum (fun a _ => hm a) (mem_filter.mpr ⟨mem_univ a₀, rfl⟩))
  have hM : 0 < M := ha₀.trans_le (single_le_sum (fun a _ => hm a) (mem_filter.mpr ⟨mem_univ a₀, rfl⟩))
  let E₀ := fun a => F a = F a₀ ∧ N a = N a₀
  let p₀ := fun a l => if E₀ a then p a l / Q else 0
  have hp₀ (a : Ω) (l : V) : 0 ≤ p₀ a l := by
    dsimp [p₀]
    split_ifs
    · exact div_nonneg (hp a l) hQ.le
    · exact le_rfl
  have hp₀1 : ∑ a, ∑ l, p₀ a l = 1 := by
    have heq : (∑ a, ∑ l, p₀ a l) = Q / Q := by
      calc
        _ = ∑ a, if E₀ a then m a / Q else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases he : E₀ a <;> simp only [p₀, he, ite_true, ite_false, ← sum_div, m, sum_const_zero]
        _ = Q / Q := by
          rw [← sum_filter, ← sum_div]
          simp only [Q, fiberIn, Prod.mk.injEq, E₀]
    rw [heq, div_self hQ.ne']
  have hsupp {a : Ω} {l : V} (ha : 0 < p₀ a l) : 0 < p a l ∧ E₀ a := by
    by_cases he : E₀ a
    · exact ⟨(div_pos_iff_of_pos_right hQ).mp (by simpa only [p₀, if_pos he] using ha), he⟩
    · simp only [p₀, if_neg he, lt_self_iff_false] at ha
  let μ := fun r : Ω × Ω => conditionalPopulation m N (N a₀) r.1 * μZ r.2
  let FR := fun r : Ω × Ω => (G r.1, H r.2)
  let FS := fun a => (G a, H a)
  have hμ (r : Ω × Ω) : 0 ≤ μ r :=
    mul_nonneg (conditionalPopulation_nonneg m hm N (N a₀) r.1) (hμZ r.2)
  have hcell (c : E × Z) (l : V) : fiberIn (fun a => p₀ a l) univ FS c ≤
      (K * L) * fiberIn μ univ FR c * ν l := by
    by_cases hpos : 0 < fiberIn (fun a => p₀ a l) univ FS c
    · obtain ⟨a, ha, hpa⟩ := (sum_pos_iff_of_nonneg (fun a _ => hp₀ a l)).mp hpos
      have hac := (mem_filter.mp ha).2
      obtain ⟨hpa', hFa, hNa⟩ := hsupp hpa
      have href : fiberIn μ univ FR c =
          (fiberIn m univ G c.1 / M) * fiberIn μZ univ H c.2 := by
        rw [← hac]
        rw [fiber_product_population]
        have hh := conditionalPopulation_fiber m N G hN a
        rw [hNa] at hh
        exact congrArg (fun v => v * fiberIn μZ univ H (H a)) hh
      rw [href]
      let S := (univ.filter (fun a => FS a = c)).filter E₀
      have hleft : fiberIn (fun a => p₀ a l) univ FS c = (∑ a ∈ S, p a l) / Q := by
        unfold fiberIn
        change (∑ a ∈ univ.filter (fun a => FS a = c), if E₀ a then p a l / Q else 0) = _
        rw [← sum_filter, ← sum_div]
      rw [hleft]
      apply (div_le_iff₀ hQ).mpr
      have hmass : (∑ a ∈ S, p a l) ≤ K *
          fiberIn m univ (fun a => (F a, G a, H a)) (F a₀, c.1, c.2) * ν l := by
        calc
          _ ≤ ∑ a ∈ univ.filter (fun a => (F a, G a, H a) = (F a₀, c.1, c.2)), p a l :=
            sum_le_sum_of_subset_of_nonneg (by
              intro a ha
              obtain ⟨ha, hE⟩ := mem_filter.mp ha
              have hGH := (mem_filter.mp ha).2
              exact mem_filter.mpr ⟨mem_univ a, Prod.ext hE.1 hGH⟩)
              (fun a _ _ => hp a l)
          _ ≤ ∑ a ∈ univ.filter (fun a => (F a, G a, H a) = (F a₀, c.1, c.2)), K * m a * ν l :=
            sum_le_sum (fun a _ => hpair a l)
          _ = _ := by simp only [fiberIn, ← mul_sum, ← sum_mul]
      have hprod' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hprod (F a₀) c.1 c.2) hK) (hν l)
      have hrest : 0 ≤ (K * L) * (fiberIn m univ G c.1 / M) * fiberIn μZ univ H c.2 * ν l := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK hL)
          (div_nonneg (fiberIn_nonneg hm _ _ _) hM.le)) (fiberIn_nonneg hμZ _ _ _)) (hν l)
      have hh := mul_le_mul_of_nonneg_left hheavy hrest
      apply (hmass.trans hprod').trans
      convert hh using 1 <;> dsimp only [m] <;> field_simp [hM.ne'] <;> ring
    · have hz := le_antisymm (not_lt.mp hpos) (fiberIn_nonneg (fun a => hp₀ a l) _ _ _)
      rw [hz]
      exact mul_nonneg (mul_nonneg (mul_nonneg hK hL) (fiberIn_nonneg hμ _ _ _)) (hν l)
  have href (a : Ω) (l : V) (ha : 0 < p₀ a l) : 0 < fiberIn μ univ FR (FS a) := by
    have hmass : 0 < fiberIn (fun a => p₀ a l) univ FS (FS a) :=
      ha.trans_le (single_le_sum (fun a _ => hp₀ a l) (mem_filter.mpr ⟨mem_univ a, rfl⟩))
    by_contra! hn
    have hz := le_antisymm hn (fiberIn_nonneg hμ _ _ _)
    have hh := hcell (FS a) l
    rw [hz, mul_zero, zero_mul] at hh
    linarith
  let q := ReferenceResampling.law μ FR p₀ FS
  refine ⟨a₀, ha₀, hM, q, ReferenceResampling.nonneg _ _ _ _ hμ hp₀,
    ReferenceResampling.total _ _ _ _ hp₀ hp₀1 href,
    ReferenceResampling.product_bound _ _ _ _ hμ (mul_nonneg hK hL) ν hν hcell, ?_⟩
  intro r l hr
  obtain ⟨a, ha, hcodes⟩ := ReferenceResampling.positive_witness _ _ _ _ hp₀ hr
  obtain ⟨hpa, hFa, hNa⟩ := hsupp ha
  exact ⟨a, hpa, hFa, hNa, congrArg Prod.fst hcodes, congrArg Prod.snd hcodes⟩

end Submission.Obl.br3_affine_block_law_closure_rules
