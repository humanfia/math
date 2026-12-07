import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

noncomputable def conditionalPopulation {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p : Ω → ℝ) (F : Ω → C) (c : C) (a : Ω) : ℝ :=
  if F a = c then p a / fiberIn p univ F c else 0

theorem conditionalPopulation_nonneg {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (F : Ω → C) (c : C) (a : Ω) :
    0 ≤ conditionalPopulation p F c a := by
  unfold conditionalPopulation
  split_ifs
  · exact div_nonneg (hp a) (fiberIn_nonneg hp _ _ _)
  · exact le_rfl

theorem conditionalPopulation_sum {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p : Ω → ℝ) (F : Ω → C) (c : C) (S : Finset Ω) :
    ∑ a ∈ S, conditionalPopulation p F c a = fiberIn p S F c / fiberIn p univ F c := by
  classical
  unfold conditionalPopulation fiberIn
  rw [← sum_filter, ← sum_div]

theorem conditionalPopulation_total {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p : Ω → ℝ) (F : Ω → C) (c : C) (hc : 0 < fiberIn p univ F c) :
    ∑ a, conditionalPopulation p F c a = 1 := by
  rw [conditionalPopulation_sum, div_self hc.ne']

theorem fiber_filter_eq_event {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq C]
    (p : Ω → ℝ) (S : Finset Ω) (F : Ω → C) (c : C) :
    fiberIn p S F c = fiberIn (fun a => if a ∈ S then p a else 0) univ F c := by
  classical
  unfold fiberIn
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp [and_comm]

theorem conditionalPopulation_fiber {Ω C E : Type*} [Fintype Ω] [DecidableEq C] [DecidableEq E]
    (p : Ω → ℝ) (F : Ω → C) (G : Ω → E)
    (hF : ∀ a b, G a = G b → F a = F b) (a₀ : Ω) :
    fiberIn (conditionalPopulation p F (F a₀)) univ G (G a₀) =
      fiberIn p univ G (G a₀) / fiberIn p univ F (F a₀) := by
  classical
  unfold fiberIn
  rw [sum_div]
  apply sum_congr rfl
  intro a ha
  exact if_pos (hF a a₀ (mem_filter.mp ha).2)

theorem fiber_product_population {Ω Ψ C E : Type*} [Fintype Ω] [Fintype Ψ]
    [DecidableEq C] [DecidableEq E] (p : Ω → ℝ) (q : Ψ → ℝ)
    (F : Ω → C) (G : Ψ → E) (c : C) (e : E) :
    fiberIn (fun z : Ω × Ψ => p z.1 * q z.2) univ (fun z => (F z.1, G z.2)) (c, e) =
      fiberIn p univ F c * fiberIn q univ G e := by
  classical
  simp only [fiberIn, sum_filter, Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases ha : F a = c <;> by_cases hb : G b = e <;> simp [ha, hb, Prod.mk.injEq]

end Submission.Obl.br3_affine_block_law_closure_rules
