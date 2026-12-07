import Mathlib

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Finset

/-- Terms whose two indices lie in the same finite prefix cancel by Hessian symmetry. -/
lemma prefix_internal_cancel {I : Type*} (s : Finset I) (c : I → ℝ) (H : I → I → ℝ)
    (hsym : ∀ i j, H i j = H j i) :
    (∑ i ∈ s, ∑ j ∈ s, (c j - c i) * H i j) = 0 := by
  have heq : (∑ i ∈ s, ∑ j ∈ s, (c j - c i) * H i j) =
      -(∑ i ∈ s, ∑ j ∈ s, (c j - c i) * H i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hsym j i]
    ring
  linarith

/-- A prefix of the characteristic flux is nonpositive under the mixed signs. -/
lemma prefix_characteristic_nonpos {n : ℕ} (c b : Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (hc : Monotone c) (hb : ∀ i, b i ≤ 0)
    (hH : ∀ i j, i ≠ j → H i j ≤ 0) (hsym : ∀ i j, H i j = H j i) (m : ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin n => i.val < m),
      (b i + ∑ j : Fin n, (c j - c i) * H i j)) ≤ 0 := by
  classical
  let s := univ.filter (fun i : Fin n => i.val < m)
  have hsplit (i : Fin n) : (∑ j : Fin n, (c j - c i) * H i j) =
      (∑ j ∈ s, (c j - c i) * H i j) +
      (∑ j ∈ sᶜ, (c j - c i) * H i j) := (sum_add_sum_compl s _).symm
  change (∑ i ∈ s, (b i + ∑ j : Fin n, (c j - c i) * H i j)) ≤ 0
  simp_rw [hsplit, sum_add_distrib]
  rw [prefix_internal_cancel s c H hsym, zero_add]
  apply add_nonpos (sum_nonpos (fun i _ => hb i))
  apply sum_nonpos
  intro i hi
  apply sum_nonpos
  intro j hj
  have hi' : i.val < m := (mem_filter.mp hi).2
  have hj' : ¬j.val < m := by simpa only [s, mem_compl, mem_filter, mem_univ, true_and] using hj
  have hij : i < j := by change i.val < j.val; omega
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hc hij.le)) (hH i j hij.ne)

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
