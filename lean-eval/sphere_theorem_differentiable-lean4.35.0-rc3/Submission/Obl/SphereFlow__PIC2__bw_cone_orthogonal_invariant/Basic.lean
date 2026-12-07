import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Contraction

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant

open Submission.Obl.SphereFlow__PIC2__flat_extension_model

noncomputable section

variable {n : ℕ}

/-- The row-orthonormality convention in the frozen statement. -/
def Orthogonal (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0

def act (A : Fin n → Fin n → ℝ) (R : Tensor n) : Tensor n := fun i j k l =>
  ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d

/-- The transpose action on vectors. -/
def pullVec (A : Fin n → Fin n → ℝ) (v : Vec n) : Vec n :=
  fun a => ∑ i, A i a * v i

def ricci (R : Tensor n) (i j : Fin n) : ℝ := ∑ k, R i k j k

def scalar (R : Tensor n) : ℝ := ∑ i, ∑ j, R i j i j

def metricTensor (n : ℕ) : Tensor n := fun i j k l =>
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
  (if i = l then 1 else 0) * (if j = k then 1 else 0)

def wedgeMetric (H : Fin n → Fin n → ℝ) : Tensor n := fun i j k l =>
  H i k * (if j = l then 1 else 0) - H i l * (if j = k then 1 else 0) -
  H j k * (if i = l then 1 else 0) + H j l * (if i = k then 1 else 0)

def deformation (α β : ℝ) (R : Tensor n) : Tensor n :=
  R + β • wedgeMetric (ricci R) + (2 * (α - β) * scalar R / (n : ℝ)) • metricTensor n

def Cone (α β p : ℝ) : Set (Tensor n) :=
  {R | ∃ S, (Algebraic S ∧ PIC2 S) ∧
    (∀ v : Vec n, p * scalar S / (n : ℝ) * (∑ i, v i * v i) ≤
      ∑ i, ∑ j, ricci S i j * v i * v j) ∧ R = deformation α β S}

lemma orthogonal_columns {A : Fin n → Fin n → ℝ} (hA : Orthogonal A) (a b : Fin n) :
    ∑ i, A i a * A i b = if a = b then 1 else 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of A
  have h : M * M.transpose = 1 := by
    ext i j
    exact hA i j
  have h' : M.transpose * M = 1 := mul_eq_one_comm.mp h
  exact congrFun (congrFun h' a) b

lemma act_eq_eval (A : Fin n → Fin n → ℝ) (R : Tensor n) (i j k l : Fin n) :
    act A R i j k l = eval R (A i) (A j) (A k) (A l) := by
  simp only [act, eval]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

lemma algebraic_act (A : Fin n → Fin n → ℝ) {R : Tensor n} (hR : Algebraic R) :
    Algebraic (act A R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    simpa only [act_eq_eval, eval, contract] using contract_skew R hR.1 (A i) (A j) (A k) (A l)
  · intro i j k l
    simpa only [act_eq_eval, eval, contract] using contract_pair R hR.2.1 (A i) (A j) (A k) (A l)
  · intro i j k l
    simpa only [act_eq_eval, eval, contract] using contract_bianchi R hR.2.2 (A i) (A j) (A k) (A l)

lemma dot_pull {A : Fin n → Fin n → ℝ} (hA : Orthogonal A) (u v : Vec n) :
    (∑ a, pullVec A u a * pullVec A v a) = ∑ i, u i * v i := by
  calc
    _ = ∑ i, ∑ j, u i * v j * (∑ a, A i a * A j a) := by
      simp only [pullVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro a _
      ring
    _ = _ := by simp [hA _ _]

/-- Exchange one sum with four nested sums. -/
lemma sum_one_four {ι κ μ ν ξ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [Fintype ν] [Fintype ξ] (f : ι → κ → μ → ν → ξ → ℝ) :
    (∑ i, ∑ a, ∑ b, ∑ c, ∑ d, f i a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, f i a b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_comm]

lemma sum_four_four (f : Fin n → Fin n → Fin n → Fin n →
    Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, ∑ c, ∑ d, f i j k l a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l a b c d := by
  simp_rw [sum_one_four (fun l a b c d => f _ _ _ l a b c d)]
  simp_rw [sum_one_four (fun k a b c d => ∑ l, f _ _ k l a b c d)]
  simp_rw [sum_one_four (fun j a b c d => ∑ k, ∑ l, f _ j k l a b c d)]
  exact sum_one_four _

lemma sum_reverse_four (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ k, ∑ j, ∑ i, f i j k l := by
  rw [sum_exchange_pairs, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]

lemma eval_act (A : Fin n → Fin n → ℝ) (R : Tensor n) (u v w z : Vec n) :
    eval (act A R) u v w z =
      eval R (pullVec A u) (pullVec A v) (pullVec A w) (pullVec A z) := by
  simp only [eval, act, pullVec, Finset.sum_mul, Finset.mul_sum]
  rw [sum_four_four]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  rw [sum_reverse_four]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

lemma pic2_act {A : Fin n → Fin n → ℝ} (hA : Orthogonal A)
    {R : Tensor n} (hR : PIC2 R) : PIC2 (act A R) := by
  intro e he a b ha hb
  have he' : Ortho (fun r => pullVec A (e r)) := by
    intro r s
    rw [dot_pull hA]
    exact he r s
  have h := hR (fun r => pullVec A (e r)) he' a b ha hb
  simpa only [weighted, eval_act] using h

end
end Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant
