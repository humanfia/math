import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! Elementary finite probability used for the uniform permutation model. -/

namespace Submission.Obl.FixedPriceModels

open scoped BigOperators

noncomputable def probability {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  by
    classical
    exact Finset.expect Finset.univ (fun ω => if p ω then 1 else 0)

lemma probability_nonneg {Ω : Type*} [Fintype Ω] (p : Ω → Prop) :
    0 ≤ probability p := by
  classical
  exact Finset.expect_nonneg (by intros; split_ifs <;> norm_num)

lemma probability_eq_card {Ω : Type*} [Fintype Ω] (p : Ω → Prop) :
    probability p = (Set.ncard {ω | p ω} : ℝ) / Fintype.card Ω := by
  classical
  simp [probability, Fintype.expect_eq_sum_div_card, Set.ncard_eq_toFinset_card']

lemma probability_mono {Ω : Type*} [Fintype Ω] {p q : Ω → Prop}
    (h : ∀ ω, p ω → q ω) : probability p ≤ probability q := by
  classical
  apply Finset.expect_le_expect
  intro ω hω
  split_ifs <;> simp_all

lemma probability_union_le {Ω : Type*} [Fintype Ω] (p q : Ω → Prop) :
    probability (fun ω => p ω ∨ q ω) ≤ probability p + probability q := by
  classical
  rw [probability, probability, probability, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro ω hω
  split_ifs <;> simp_all

lemma probability_exists_le {Ω ι : Type*} [Fintype Ω] (s : Finset ι)
    (p : ι → Ω → Prop) :
    probability (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, probability (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probability]
  | @insert i s hi ih =>
      simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert hi]
      exact (probability_union_le _ _).trans (add_le_add le_rfl ih)

lemma probability_markov {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) {ε : ℝ} (hε : 0 < ε) :
    probability (fun ω => ε ≤ f ω) ≤ (𝔼 ω, f ω) / ε := by
  classical
  rw [le_div_iff₀ hε, probability, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro ω hω
  split_ifs with h
  · simpa using h
  · simpa using hf ω

lemma exists_of_probability_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → Prop) (hp : probability p < 1) : ∃ ω, ¬ p ω := by
  classical
  by_contra! h
  have : probability p = 1 := by simp [probability, h]
  linarith

lemma probability_congr {Ω : Type*} [Fintype Ω] {p q : Ω → Prop}
    (h : ∀ ω, p ω ↔ q ω) : probability p = probability q := by
  classical
  unfold probability
  exact Finset.expect_congr rfl (fun ω _ => by simp [h ω])

lemma probability_reindex {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (e : Ω ≃ Ψ) (p : Ψ → Prop) :
    probability (fun ω => p (e ω)) = probability p := by
  classical
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

/-- Equal-sized fibers push the uniform law forward to the uniform law. -/
lemma probability_comp_of_fiber_equiv {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    [Nonempty Ω] (f : Ω → Ψ)
    (e : ∀ y z, {ω // f ω = y} ≃ {ω // f ω = z}) (p : Ψ → Prop) :
    probability (fun ω => p (f ω)) = probability p := by
  classical
  let ω₀ : Ω := Classical.arbitrary Ω
  let Z := {ω // f ω = f ω₀}
  let : Nonempty Z := ⟨⟨ω₀, rfl⟩⟩
  let E : Ω ≃ Ψ × Z :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight (fun y => e y (f ω₀))).trans
        (Equiv.sigmaEquivProd Ψ Z))
  unfold probability
  calc
    (𝔼 ω, if p (f ω) then (1 : ℝ) else 0) =
        𝔼 yz : Ψ × Z, if p yz.1 then (1 : ℝ) else 0 :=
      Fintype.expect_equiv E _ _ (fun _ => rfl)
    _ = 𝔼 y, if p y then (1 : ℝ) else 0 := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      change (𝔼 y : Ψ, 𝔼 _ : Z, if p y then (1 : ℝ) else 0) = _
      simp only [Fintype.expect_const]

/-- The coordinates of a uniformly selected finite function are independent. -/
lemma probability_forall_pi {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]
    (p : ι → Ω → Prop) :
    probability (fun f : ι → Ω => ∀ i, p i (f i)) = ∏ i, probability (p i) := by
  classical
  simp only [probability, Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Fintype.card_fun, Nat.cast_pow]
  congr 1
  · rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.prod_boole]
    by_cases h : ∀ i, p i (f i) <;> simp [h]
  · simp

lemma probability_singleton {Ω : Type*} [Fintype Ω] (x : Ω) :
    probability (fun ω => ω = x) = 1 / (Fintype.card Ω : ℝ) := by
  rw [probability_eq_card]
  simp

lemma probability_prod_eq_expect {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (p : Ω → Ψ → Prop) :
    probability (fun z : Ω × Ψ => p z.1 z.2) = 𝔼 ω, probability (p ω) := by
  classical
  unfold probability
  rw [← Finset.univ_product_univ, Finset.expect_product]

lemma probability_and_prod {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (p : Ω → Prop) (q : Ψ → Prop) :
    probability (fun z : Ω × Ψ => p z.1 ∧ q z.2) = probability p * probability q := by
  classical
  rw [probability_prod_eq_expect (fun ω ψ => p ω ∧ q ψ)]
  unfold probability
  dsimp only
  calc
    _ = 𝔼 ω : Ω, 𝔼 ψ : Ψ,
        (if p ω then (1 : ℝ) else 0) * (if q ψ then (1 : ℝ) else 0) := by
      apply Finset.expect_congr rfl
      intro ω hω
      apply Finset.expect_congr rfl
      intro ψ hψ
      by_cases hp : p ω <;> by_cases hq : q ψ <;> simp [hp, hq]
    _ = _ := (Fintype.expect_mul_expect _ _).symm

end Submission.Obl.FixedPriceModels
