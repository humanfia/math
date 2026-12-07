import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.kulkarni_nomizu_sectional`

Evaluating `S + b (H ⋆ id) + a I` on an orthonormal pair `u, v` gives
`K_S(u,v) + b (H(u,u) + H(v,v)) + a`, for arbitrary coefficient arrays `S` and `H`.

The summand splits pointwise (by `ring`) into the `S` term, the four Kronecker-delta terms of
`H ⋆ id` and the two terms of `I`. Each delta term contracts to a product of a bilinear value of
`H` (or an inner product) with an inner product of `u` and `v`; the lemmas `contract_*` below do
this for arbitrary `H`, `u`, `v`. With `|u|² = |v|² = 1` and `⟨u,v⟩ = 0` the two cross terms and
the second round term vanish.
-/

namespace Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional

open Finset

variable {n : ℕ}

/-- Contracting `δ_{jl}`: `∑ H_ik δ_jl u_i v_j u_k v_l = H(u,u) |v|²`. -/
lemma contract_jl (H : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, H i k * (if j = l then (1 : ℝ) else 0) * u i * v j * u k * v l
      = (∑ i, ∑ j, H i j * u i * u j) * ∑ i, v i * v i := by
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- Contracting `δ_{jk}`: `∑ H_il δ_jk u_i v_j u_k v_l = H(u,v) ⟨u,v⟩`. -/
lemma contract_jk (H : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, H i l * (if j = k then (1 : ℝ) else 0) * u i * v j * u k * v l
      = (∑ i, ∑ j, H i j * u i * v j) * ∑ i, u i * v i := by
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, ite_true]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- Contracting `δ_{il}`: `∑ H_jk δ_il u_i v_j u_k v_l = H(v,u) ⟨u,v⟩`. -/
lemma contract_il (H : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, H j k * (if i = l then (1 : ℝ) else 0) * u i * v j * u k * v l
      = (∑ i, ∑ j, H i j * v i * u j) * ∑ i, u i * v i := by
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [mul_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- Contracting `δ_{ik}`: `∑ H_jl δ_ik u_i v_j u_k v_l = H(v,v) |u|²`. -/
lemma contract_ik (H : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, H j l * (if i = k then (1 : ℝ) else 0) * u i * v j * u k * v l
      = (∑ i, ∑ j, H i j * v i * v j) * ∑ i, u i * u i := by
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, ite_true]
  rw [mul_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  ring

/-- Contracting `δ_{ik} δ_{jl}`: `∑ δ_ik δ_jl u_i v_j u_k v_l = |u|² |v|²`. -/
lemma contract_ik_jl (u v : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) *
      u i * v j * u k * v l = (∑ i, u i * u i) * ∑ i, v i * v i := by
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, sum_ite_eq, mem_univ,
    ite_true]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- Contracting `δ_{il} δ_{jk}`: `∑ δ_il δ_jk u_i v_j u_k v_l = ⟨u,v⟩²`. -/
lemma contract_il_jk (u v : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) *
      u i * v j * u k * v l = (∑ i, u i * v i) * ∑ i, u i * v i := by
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

end Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional

theorem Submission.SphereFlow.PIC2.kulkarni_nomizu_sectional : ∀ (n : ℕ) (S : Fin n → Fin n → Fin n → Fin n → ℝ) (H : Fin n → Fin n → ℝ) (a b : ℝ) (u v : Fin n → ℝ), (∑ i, u i * u i) = 1 → (∑ i, v i * v i) = 1 → (∑ i, u i * v i) = 0 → (∑ i, ∑ j, ∑ k, ∑ l, (S i j k l + b * (H i k * (if j = l then 1 else 0) - H i l * (if j = k then 1 else 0) - H j k * (if i = l then 1 else 0) + H j l * (if i = k then 1 else 0)) + a * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) * u i * v j * u k * v l) = (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * u i * v j * u k * v l) + b * ((∑ i, ∑ j, H i j * u i * u j) + (∑ i, ∑ j, H i j * v i * v j)) + a := by
  intro n S H a b u v hu hv huv
  have key : ∀ i j k l, (S i j k l + b * (H i k * (if j = l then 1 else 0) -
      H i l * (if j = k then 1 else 0) - H j k * (if i = l then 1 else 0) +
      H j l * (if i = k then 1 else 0)) + a * ((if i = k then 1 else 0) *
      (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) *
      u i * v j * u k * v l
      = S i j k l * u i * v j * u k * v l
        + b * (H i k * (if j = l then (1 : ℝ) else 0) * u i * v j * u k * v l
          - H i l * (if j = k then (1 : ℝ) else 0) * u i * v j * u k * v l
          - H j k * (if i = l then (1 : ℝ) else 0) * u i * v j * u k * v l
          + H j l * (if i = k then (1 : ℝ) else 0) * u i * v j * u k * v l)
        + a * ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) *
              u i * v j * u k * v l
            - (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) *
              u i * v j * u k * v l) := by
    intro i j k l
    ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional.contract_jl,
    Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional.contract_jk,
    Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional.contract_il,
    Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional.contract_ik,
    Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional.contract_ik_jl,
    Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional.contract_il_jk, hu, hv, huv]
  ring
