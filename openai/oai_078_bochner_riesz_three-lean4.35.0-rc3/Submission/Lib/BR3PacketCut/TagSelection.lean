/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/TagSelection.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Submission.Lib.BR3PacketFinite.Composition

/-!
The finite weighted tag rule in Section 10. The selected tag has a controlled
probability and a controlled conditional deficit. Its deficit is charged to
the probability of the current event, rather than to one over the number of
tags. The zero-budget case is included.
-/

namespace Submission.Lib.BR3PacketCut

open scoped BigOperators

/-- A current event of mass `p` contains a tag of mass at least `p/(4S)`
whose conditional deficit is at most `4R/p`. -/
theorem exists_tag_with_mass_and_deficit
    {J : Type*} [Fintype J] [Nonempty J]
    (pi deficit : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (hd : ∀ j, 0 ≤ deficit j)
    (B : Finset J) (hpB : 0 < ∑ j ∈ B, pi j)
    {R : ℝ} (hbudget : ∑ j, pi j * deficit j ≤ R) :
    ∃ j ∈ B,
      (∑ j ∈ B, pi j) / (4 * Fintype.card J) ≤ pi j ∧
      deficit j ≤ 4 * R / (∑ j ∈ B, pi j) := by
  classical
  let p : ℝ := ∑ j ∈ B, pi j
  have hp : 0 < p := hpB
  let floor : ℝ := p / (4 * Fintype.card J)
  let A := B.filter fun j => floor ≤ pi j
  have hS : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfloor : 0 < floor := div_pos hpB (mul_pos (by norm_num) hS)
  have hcardB : (B.card : ℝ) ≤ Fintype.card J := by
    exact_mod_cast B.card_le_univ
  have hmass : 3 * p / 4 ≤ ∑ j ∈ A, pi j := by
    have hh : p ≤ (∑ j ∈ A, pi j) + p / 4 := by
      calc
        p ≤ ∑ j ∈ B, ((if floor ≤ pi j then pi j else 0) + floor) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs with hj
          · linarith
          · have hlt : pi j < floor := lt_of_not_ge hj
            linarith
        _ = (∑ j ∈ A, pi j) + (B.card : ℝ) * floor := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∑ j ∈ A, pi j) + (Fintype.card J : ℝ) * floor :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hcardB hfloor.le)
        _ = (∑ j ∈ A, pi j) + p / 4 := by
          dsimp only [floor]
          congr 1
          field_simp [hS.ne']
    linarith
  have hRnonneg : 0 ≤ R :=
    (Finset.sum_nonneg fun j _ => mul_nonneg (hpi j) (hd j)).trans hbudget
  by_cases hR : R = 0
  · rcases Finset.eq_empty_or_nonempty A with hA | ⟨j, hj⟩
    · simp only [hA, Finset.sum_empty] at hmass
      linarith
    · have hjB := (Finset.mem_filter.mp hj).1
      have hjmin := (Finset.mem_filter.mp hj).2
      have hjpos : 0 < pi j := hfloor.trans_le hjmin
      have hsingle := Finset.single_le_sum
        (f := fun j => pi j * deficit j)
        (fun j _ => mul_nonneg (hpi j) (hd j)) (Finset.mem_univ j)
      have hz : deficit j = 0 := by
        rw [hR] at hbudget
        have hprod : pi j * deficit j = 0 :=
          le_antisymm (hsingle.trans hbudget) (mul_nonneg (hpi j) (hd j))
        exact (mul_eq_zero.mp hprod).resolve_left hjpos.ne'
      refine ⟨j, hjB, hjmin, ?_⟩
      simp [hz, hR]
  · have hRpos : 0 < R := lt_of_le_of_ne hRnonneg (Ne.symm hR)
    let theta : ℝ := 4 * R / p
    have htheta : 0 < theta := div_pos (mul_pos (by norm_num) hRpos) hpB
    have hbad := Submission.Lib.BR3PacketFinite.weighted_bad_mass_le
      (Finset.univ : Finset J) pi deficit (fun j _ => hpi j) (fun j _ => hd j)
      htheta hbudget
    have hcancel : R / theta = p / 4 := by
      dsimp only [theta]
      field_simp [hR, hp.ne']
    rw [hcancel] at hbad
    have hgood : ∃ j ∈ A, deficit j ≤ theta := by
      by_contra! hnone
      have hsub : A ⊆ Finset.univ.filter (fun j => theta < deficit j) := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnone j hj⟩
      have hA := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hpi j)
      linarith
    obtain ⟨j, hj, hjd⟩ := hgood
    exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, hjd⟩

end Submission.Lib.BR3PacketCut
