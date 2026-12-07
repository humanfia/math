import Mathlib

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

open Finset

noncomputable def indicator (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable p) 1 0

theorem indicator_eq_ite (p : Prop) [Decidable p] : indicator p = (if p then (1 : ℝ) else 0) := by
  by_cases hp : p <;> simp [indicator, hp]

@[simp] theorem indicator_true : indicator True = 1 := by simp [indicator]
@[simp] theorem indicator_false : indicator False = 0 := by simp [indicator]

theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  classical
  simp only [indicator]
  split_ifs <;> norm_num

theorem indicator_le_one (p : Prop) : indicator p ≤ 1 := by
  classical
  simp only [indicator]
  split_ifs <;> norm_num

theorem indicator_mono {p q : Prop} (h : p → q) : indicator p ≤ indicator q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp_all [indicator]

theorem indicator_or_le (p q : Prop) : indicator (p ∨ q) ≤ indicator p + indicator q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator, hp, hq]

theorem indicator_exists_le_sum {ι : Type*} [Fintype ι] (p : ι → Prop) :
    indicator (∃ i, p i) ≤ ∑ i, indicator (p i) := by
  classical
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [show indicator (∃ i, p i) = 1 from by simp [indicator, show ∃ i, p i from ⟨i, hi⟩]]
    calc
      (1 : ℝ) = indicator (p i) := by simp [indicator, hi]
      _ ≤ ∑ j, indicator (p j) :=
        Finset.single_le_sum (fun j _ => indicator_nonneg (p j)) (Finset.mem_univ i)
  · simp only [indicator, h, if_false]
    exact Finset.sum_nonneg fun i _ => indicator_nonneg (p i)

/-- A probability law on a finite set, using real weights. -/
structure Law (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  total : ∑ a, weight a = 1

namespace Law

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

def expect (μ : Law α) (f : α → ℝ) : ℝ := ∑ a, μ.weight a * f a

@[simp] theorem expect_const (μ : Law α) (c : ℝ) : μ.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, μ.total]

@[simp] theorem expect_zero (μ : Law α) : μ.expect (fun _ => 0) = 0 := by simp

theorem expect_mono (μ : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    μ.expect f ≤ μ.expect g := by
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.nonneg a)

theorem expect_nonneg (μ : Law α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ μ.expect f := by
  exact Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (h a)

theorem expect_le_const (μ : Law α) {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    μ.expect f ≤ c := by
  simpa using μ.expect_mono h

@[simp] theorem expect_add (μ : Law α) (f g : α → ℝ) :
    μ.expect (fun a => f a + g a) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

@[simp] theorem expect_sub (μ : Law α) (f g : α → ℝ) :
    μ.expect (fun a => f a - g a) = μ.expect f - μ.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem expect_mul (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun a => c * f a) = c * μ.expect f := by
  simp only [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

@[simp] theorem expect_sum (μ : Law α) (f : α → ι → ℝ) :
    μ.expect (fun a => ∑ i, f a i) = ∑ i, μ.expect (fun a => f a i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_congr (μ : Law α) {f g : α → ℝ}
    (h : ∀ a, μ.weight a ≠ 0 → f a = g a) : μ.expect f = μ.expect g := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : μ.weight a = 0
  · simp [ha]
  · rw [h a ha]

theorem expect_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    μ.expect (fun a => ν.expect (f a)) = ν.expect (fun b => μ.expect (fun a => f a b)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : Law α where
  weight := fun _ => (Fintype.card α : ℝ)⁻¹
  nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by simp [ne_of_gt (Fintype.card_pos : 0 < Fintype.card α)]

@[simp] theorem expect_uniform [Nonempty α] (f : α → ℝ) :
    (uniform α).expect f = (∑ a, f a) / Fintype.card α := by
  simp [expect, uniform, div_eq_mul_inv, mul_comm, Finset.sum_mul]

noncomputable def pi [DecidableEq ι] (μ : ι → Law α) : Law (ι → α) where
  weight := fun a => ∏ i, (μ i).weight (a i)
  nonneg := fun a => Finset.prod_nonneg fun i _ => (μ i).nonneg (a i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [Law.total, Finset.prod_const_one]

/-- Exchange the current value of one coordinate with a fresh value. -/
def resampleEquiv [DecidableEq ι] (i : ι) : ((ι → α) × α) ≃ ((ι → α) × α) where
  toFun := fun p => (Function.update p.1 i p.2, p.1 i)
  invFun := fun p => (Function.update p.1 i p.2, p.1 i)
  left_inv := by
    intro p
    apply Prod.ext
    · funext j
      by_cases hj : j = i <;> simp [hj]
    · simp
  right_inv := by
    intro p
    apply Prod.ext
    · funext j
      by_cases hj : j = i <;> simp [hj]
    · simp

theorem pi_weight_exchange [DecidableEq ι] (μ : ι → Law α) (i : ι) (a : ι → α) (b : α) :
    (pi μ).weight a * (μ i).weight b =
      (pi μ).weight (Function.update a i b) * (μ i).weight (a i) := by
  classical
  have hw : (fun j => (μ j).weight (Function.update a i b j)) =
      Function.update (fun j => (μ j).weight (a j)) i ((μ i).weight b) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  simp only [pi, hw]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

theorem expect_exchange [DecidableEq ι] (μ : ι → Law α) (i : ι)
    (f : (ι → α) → α → ℝ) :
    (pi μ).expect (fun a => (μ i).expect (f a)) =
      (pi μ).expect (fun a => (μ i).expect (fun b => f (Function.update a i b) (a i))) := by
  classical
  simp only [expect, Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun p : (ι → α) × α =>
    (pi μ).weight p.1 * ((μ i).weight p.2 * f p.1 p.2)),
    ← Fintype.sum_prod_type (fun p : (ι → α) × α =>
    (pi μ).weight p.1 * ((μ i).weight p.2 * f (Function.update p.1 i p.2) (p.1 i)))]
  apply Fintype.sum_equiv (resampleEquiv i)
  intro p
  change _ = (pi μ).weight (Function.update p.1 i p.2) *
    ((μ i).weight (p.1 i) * f (Function.update (Function.update p.1 i p.2) i (p.1 i))
      (Function.update p.1 i p.2 i))
  have hu : Function.update (Function.update p.1 i p.2) i (p.1 i) = p.1 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  simp only [hu, Function.update_self]
  simpa only [mul_assoc] using congrArg (fun c => c * f p.1 p.2)
    (pi_weight_exchange μ i p.1 p.2)

theorem expect_resample [DecidableEq ι] (μ : ι → Law α) (i : ι) (f : (ι → α) → ℝ) :
    (pi μ).expect f =
      (pi μ).expect (fun a => (μ i).expect (fun b => f (Function.update a i b))) := by
  simpa only [expect_const] using expect_exchange μ i (fun a _ => f a)

theorem expect_pi_le [DecidableEq ι] (μ : ι → Law α) (i : ι)
    {f : (ι → α) → ℝ} {c : ℝ}
    (h : ∀ a, (μ i).expect (fun b => f (Function.update a i b)) ≤ c) :
    (pi μ).expect f ≤ c := by
  rw [expect_resample μ i f]
  exact expect_le_const _ h

end Law
end Submission.Obl.Quartic__randomized_totalization

namespace Submission.Obl.Quartic__randomized_totalization.Law

variable {α β : Type*} [Fintype α] [Fintype β]

def prod (μ : Law α) (ν : Law β) : Law (α × β) where
  weight := fun p => μ.weight p.1 * ν.weight p.2
  nonneg := fun p => mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, μ.total, ν.total]

@[simp] theorem expect_prod (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    (prod μ ν).expect f = μ.expect (fun a => ν.expect (fun b => f (a, b))) := by
  simp only [expect, prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem weight_pi_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Law α) {a : ι → α} (ha : (pi μ).weight a ≠ 0) (i : ι) :
    (μ i).weight (a i) ≠ 0 := by
  exact (Finset.prod_ne_zero_iff.mp ha) i (Finset.mem_univ i)

end Submission.Obl.Quartic__randomized_totalization.Law

namespace Submission.Obl.Quartic__randomized_totalization.Law

variable {α : Type*} [Fintype α]

theorem expect_mono_support (μ : Law α) {f g : α → ℝ}
    (h : ∀ a, μ.weight a ≠ 0 → f a ≤ g a) : μ.expect f ≤ μ.expect g := by
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : μ.weight a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h a ha) (μ.nonneg a)

end Submission.Obl.Quartic__randomized_totalization.Law
