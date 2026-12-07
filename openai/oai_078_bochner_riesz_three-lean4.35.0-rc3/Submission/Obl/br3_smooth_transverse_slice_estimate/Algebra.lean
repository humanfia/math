import Submission.Lib.BR3RateClosure
import Submission.Lib.BR3CharacteristicTools.Smooth

namespace Submission.Obl.br3_smooth_transverse_slice_estimate

open Finset
open Submission.Lib.BR3RateClosure

/-- The sum of the absolute values of every off-diagonal entry. -/
def offDiagonalMass {m : ℕ} (H : Fin m → Fin m → ℝ) : ℝ :=
  ∑ α, ∑ β, if α = β then 0 else |H α β|

/-- The label-data entries occur twice in the full off-diagonal mass. -/
theorem offDiagonalMass_eq {n : ℕ} (H : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsym : ∀ α β, H α β = H β α)
    (hH : ∀ α β, α ≠ β → H α β ≤ 0) :
    offDiagonalMass H =
      2 * (∑ i : Fin n, -H i.castSucc (Fin.last n)) +
        ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else -H i.castSucc j.castSucc := by
  have habs (α β : Fin (n + 1)) :
      (if α = β then 0 else |H α β|) = (if α = β then 0 else -H α β) := by
    by_cases h : α = β
    · simp [h]
    · simp [h, abs_of_nonpos (hH α β h)]
  unfold offDiagonalMass
  simp_rw [habs, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_inj, Fin.castSucc_ne_last,
    ne_comm.mpr (Fin.castSucc_ne_last _), ite_false, ite_true, add_zero]
  simp_rw [hsym (Fin.last n), sum_add_distrib]
  ring

/-- A small fixed multiple of the full mixed mass is below the coercive flux. -/
theorem offDiagonalMass_flux_le {n : ℕ} (c : Fin n → ℝ) (C δ ν : ℝ)
    (H : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsym : ∀ α β, H α β = H β α) (hc : ∀ i, c i ≤ C)
    (hδ : 0 ≤ δ) (hsep : ∀ i j, i ≠ j → δ ≤ |c j - c i|)
    (hH : ∀ α β, α ≠ β → H α β ≤ 0)
    (hνhalf : ν ≤ 1 / 2) (hνδ : ν ≤ δ ^ 2 / 2) :
    ν * offDiagonalMass H ≤
      -(∑ i : Fin n, (1 + C - c i) *
        (H i.castSucc (Fin.last n) +
          ∑ j : Fin n, (c j - c i) * H i.castSucc j.castSucc)) := by
  have hA : 0 ≤ ∑ i : Fin n, -H i.castSucc (Fin.last n) := by
    apply sum_nonneg
    intro i _
    exact neg_nonneg.mpr (hH _ _ (Fin.castSucc_ne_last i))
  have hB : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else -H i.castSucc j.castSucc := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    split_ifs with hij
    · exact le_rfl
    · exact neg_nonneg.mpr (hH _ _ (Fin.castSucc_inj.not.mpr hij))
  have hco := characteristic_flux_coercive c
    (fun i => H i.castSucc (Fin.last n)) C δ
    (fun i j => H i.castSucc j.castSucc)
    (fun i j => hsym _ _) hc hδ hsep
    (fun i => hH _ _ (Fin.castSucc_ne_last i))
    (fun i j hij => hH _ _ (Fin.castSucc_inj.not.mpr hij))
  rw [offDiagonalMass_eq H hsym hH]
  calc
    _ = (2 * ν) * (∑ i : Fin n, -H i.castSucc (Fin.last n)) +
        ν * (∑ i : Fin n, ∑ j : Fin n,
          if i = j then 0 else -H i.castSucc j.castSucc) := by ring
    _ ≤ 1 * (∑ i : Fin n, -H i.castSucc (Fin.last n)) +
        (δ ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n,
          if i = j then 0 else -H i.castSucc j.castSucc) :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) hA)
        (mul_le_mul_of_nonneg_right hνδ hB)
    _ ≤ _ := by simpa only [one_mul] using hco

end Submission.Obl.br3_smooth_transverse_slice_estimate
