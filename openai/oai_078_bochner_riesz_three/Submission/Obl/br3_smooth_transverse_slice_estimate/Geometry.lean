import Mathlib

namespace Submission.Obl.br3_smooth_transverse_slice_estimate

open Set
open scoped Topology

/-- A compact collar and a smooth cutoff adapted to a compact subset of an open set. -/
theorem exists_collar_cutoff {Q W : Set (ℝ × ℝ)}
    (hQ : IsCompact Q) (hW : IsOpen W) (hQW : Q ⊆ W) :
    ∃ (Q' : Set (ℝ × ℝ)) (χ : (ℝ × ℝ) → ℝ),
      IsCompact Q' ∧ Q ⊆ interior Q' ∧ Q' ⊆ W ∧
      ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      (∀ q, 0 ≤ χ q) ∧ (∀ q ∈ Q, χ q = 1) ∧ tsupport χ ⊆ Q' := by
  obtain ⟨V, hV, hQV, hVW, hVc⟩ :=
    exists_open_between_and_isCompact_closure hQ hW hQW
  obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hV hQ.isClosed hQV
  have hχtsupp : tsupport χ = closure V := by rw [tsupport, hχsupp]
  refine ⟨closure V, χ, hVc, ?_, hVW, hχ, ?_, ?_, ?_, ?_⟩
  · exact hQV.trans (hV.subset_interior_closure)
  · simpa only [HasCompactSupport, hχtsupp] using hVc
  · intro q
    exact (hχrange (mem_range_self q)).1
  · intro q hq
    exact (hχone q).mp hq
  · exact hχtsupp.subset

/-- Finitely many distinct clocks have a positive uniform separation. -/
theorem exists_clock_constants {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℝ)
    (hc : StrictMono c) :
    ∃ C δ : ℝ, (∀ i, c i ≤ C) ∧ 0 < δ ∧
      (∀ i j, i ≠ j → δ ≤ |c j - c i|) := by
  classical
  let C : ℝ := ∑ i, |c i|
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 1 else |c p.2 - c p.1|
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  refine ⟨C, δ, ?_, ?_, ?_⟩
  · intro i
    exact (le_abs_self (c i)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i))
  · apply (Finset.lt_inf'_iff _).mpr
    intro p _
    dsimp [r]
    split_ifs with hp
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hp (hc.injective h).symm))
  · intro i j hij
    have h := Finset.inf'_le (s := Finset.univ) r (Finset.mem_univ (i, j))
    simpa only [r, ite_eq_right hij] using h

end Submission.Obl.br3_smooth_transverse_slice_estimate
