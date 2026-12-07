import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

open Finset

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

def Algebraic {n : ℕ} (R : Tensor n) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = R k l i j) ∧
  ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

def eval {n : ℕ} (R : Tensor n) (x y z w : Vec n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * x i * y j * z k * w l

def Ortho {n : ℕ} (e : Fin 4 → Vec n) : Prop :=
  ∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0

def weighted {n : ℕ} (R : Tensor n) (e : Fin 4 → Vec n) (a b : ℝ) : ℝ :=
  eval R (e 0) (e 2) (e 0) (e 2) +
  a ^ 2 * eval R (e 0) (e 3) (e 0) (e 3) +
  b ^ 2 * eval R (e 1) (e 2) (e 1) (e 2) +
  a ^ 2 * b ^ 2 * eval R (e 1) (e 3) (e 1) (e 3) -
  2 * a * b * eval R (e 0) (e 1) (e 2) (e 3)

def isotropic {n : ℕ} (R : Tensor n) (e : Fin 4 → Vec n) : ℝ :=
  eval R (e 0) (e 2) (e 0) (e 2) +
  eval R (e 0) (e 3) (e 0) (e 3) +
  eval R (e 1) (e 2) (e 1) (e 2) +
  eval R (e 1) (e 3) (e 1) (e 3) -
  2 * eval R (e 0) (e 1) (e 2) (e 3)

def PIC2 {n : ℕ} (R : Tensor n) : Prop :=
  ∀ e, Ortho e → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
    0 ≤ weighted R e a b

def PIC {n : ℕ} (R : Tensor n) : Prop :=
  ∀ e, Ortho e → 0 ≤ isotropic R e

def hamilton {n : ℕ} (R : Tensor n) : Tensor n := fun i j k l =>
  ∑ p, ∑ q, (R i j p q * R k l p q +
    2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)

def extend {n : ℕ} (R : Tensor n) : Tensor (n + 2) :=
  Fin.addCases (fun i =>
    Fin.addCases (fun j =>
      Fin.addCases (fun k =>
        Fin.addCases (fun l => R i j k l) (fun _ => 0)) (fun _ _ => 0))
      (fun _ _ _ => 0)) (fun _ _ _ _ => 0)

@[simp] theorem extend_old {n : ℕ} (R : Tensor n) (i j k l : Fin n) :
    extend R (i.castAdd 2) (j.castAdd 2) (k.castAdd 2) (l.castAdd 2) = R i j k l := by
  simp [extend]

@[simp] theorem extend_new₁ {n : ℕ} (R : Tensor n) (i : Fin 2) (j k l : Fin (n+2)) :
    extend R (i.natAdd n) j k l = 0 := by simp [extend]

@[simp] theorem extend_new₂ {n : ℕ} (R : Tensor n) (j : Fin 2) (i k l : Fin (n+2)) :
    extend R i (j.natAdd n) k l = 0 := by
  induction i using Fin.addCases <;> simp [extend]

@[simp] theorem extend_new₃ {n : ℕ} (R : Tensor n) (k : Fin 2) (i j l : Fin (n+2)) :
    extend R i j (k.natAdd n) l = 0 := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [extend]

@[simp] theorem extend_new₄ {n : ℕ} (R : Tensor n) (l : Fin 2) (i j k : Fin (n+2)) :
    extend R i j k (l.natAdd n) = 0 := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction k using Fin.addCases <;> simp [extend]

noncomputable def extension (n : ℕ) : Tensor n →L[ℝ] Tensor (n+2) :=
  LinearMap.toContinuousLinearMap {
    toFun := extend
    map_add' := by
      intro R S
      funext i j k l
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        induction k using Fin.addCases <;> induction l using Fin.addCases <;> simp
    map_smul' := by
      intro c R
      funext i j k l
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        induction k using Fin.addCases <;> induction l using Fin.addCases <;> simp }

@[simp] theorem extension_apply {n : ℕ} (R : Tensor n) : extension n R = extend R := rfl

theorem extend_algebraic {n : ℕ} (R : Tensor n) (h : Algebraic R) : Algebraic (extend R) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro i j k l
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction k using Fin.addCases <;> induction l using Fin.addCases <;>
      simp only [extend_old, extend_new₁, extend_new₂, extend_new₃, extend_new₄,
        neg_zero, zero_add]
  · exact h₁ _ _ _ _
  · exact h₂ _ _ _ _
  · exact h₃ _ _ _ _

theorem extend_hamilton {n : ℕ} (R : Tensor n) :
    extend (hamilton R) = hamilton (extend R) := by
  funext i j k l
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction k using Fin.addCases <;> induction l using Fin.addCases <;>
    simp [hamilton, Fin.sum_univ_add]

theorem eval_extend {n : ℕ} (R : Tensor n) (x y z w : Vec (n+2)) :
    eval (extend R) x y z w = eval R (fun i => x (i.castAdd 2))
      (fun i => y (i.castAdd 2)) (fun i => z (i.castAdd 2)) (fun i => w (i.castAdd 2)) := by
  simp [eval, Fin.sum_univ_add]

theorem eval_smul {n : ℕ} (R : Tensor n) (x y z w : Vec n) (a b c d : ℝ) :
    eval R (a • x) (b • y) (c • z) (d • w) = a * b * c * d * eval R x y z w := by
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
