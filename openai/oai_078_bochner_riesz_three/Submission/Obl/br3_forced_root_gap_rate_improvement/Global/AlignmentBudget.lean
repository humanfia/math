import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Deficits

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical

namespace CompositionData

variable {T : ScoreTest} (A : CompositionData T)

/-- The pointwise native alignment obstruction is charged to the SAME
current four-deficit budget, retaining its full class distribution. -/
theorem alignment_bad_mass_le {γ β d bstar R α cost : ℝ} {B' : ClassBounds}
    (hℓ : 0 < T.system.ℓ) (hbase : A.IsBase γ B' d bstar R)
    (hbefore : A.Kstar bstar ≤ T.rootBound + β * (T.system.t - d) + 2 * R)
    (hlocal : ∀ j, 0 < A.p j → (A.loc j).nscore γ ≤
      (A.loc j).rootBound + β * d + R)
    (hγ : 0 < γ) (hα : 0 < α) (hcost : cost ≤ γ * α / 4)
    (bad : Fin A.nJ → Prop) [DecidablePred bad]
    (hpoint : ∀ j, 0 < A.p j → bad j →
      γ * α / 2 ≤ A.d1 j + 3 * A.d3 γ β d R j + cost) :
    (∑ j, if bad j then A.p j else 0) ≤ 24 * (T.deficit γ β + 5 * R) / (γ * α) := by
  have hbudget := A.deficit_budget hℓ hbase hbefore hlocal
  let f := fun j => A.d1 j + 3 * A.d3 γ β d R j
  have hf (j : Fin A.nJ) (hj : 0 < A.p j) : 0 ≤ f j := by
    obtain ⟨h1, _, h3⟩ := hbudget.2.1 j hj
    dsimp only [f]
    linarith only [h1, h3]
  have hmean : (∑ j, A.p j * f j) ≤ 3 * (T.deficit γ β + 5 * R) := by
    have hpoint' (j : Fin A.nJ) : A.p j * f j ≤
        3 * (A.p j * (A.d1 j + A.d2 R j + A.d3 γ β d R j)) := by
      rcases (hbase.1 j).eq_or_lt with hz | hp
      · simp only [← hz, zero_mul, mul_zero, le_refl]
      · obtain ⟨h1, h2, _⟩ := hbudget.2.1 j hp
        have hm := mul_le_mul_of_nonneg_left
          (show f j ≤ 3 * (A.d1 j + A.d2 R j + A.d3 γ β d R j) by
            dsimp only [f]; linarith only [h1, h2]) hp.le
        linarith only [hm]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpoint' j
    rw [← Finset.mul_sum] at hs
    linarith only [hs, hbudget.1, hbudget.2.2]
  have hγα : 0 < γ * α := mul_pos hγ hα
  have hθ : 0 < γ * α / 8 := by positivity
  have hmean' : (∑ j ∈ A.positiveLocalizers, A.p j * f j) ≤
      3 * (T.deficit γ β + 5 * R) := by
    rw [A.sum_positiveLocalizers hbase]
    exact hmean
  have hm := Submission.Lib.BR3PacketFinite.weighted_bad_mass_le A.positiveLocalizers A.p f
    (fun j _ => hbase.1 j)
    (fun j hj => hf j (Finset.mem_filter.mp hj).2) hθ hmean'
  have hsub : (∑ j, if bad j then A.p j else 0) ≤
      ∑ j ∈ A.positiveLocalizers.filter (fun j => γ * α / 8 < f j), A.p j := by
    simp only [positiveLocalizers, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    by_cases hp : 0 < A.p j
    · by_cases hb : bad j
      · have hh : γ * α / 8 < f j := by
          have ht := hpoint j hp hb
          dsimp only [f]
          linarith only [ht, hcost, hγα]
        simp only [if_pos hp, if_pos hb, if_pos hh, le_refl]
      · simp only [if_neg hb, if_pos hp]
        split_ifs
        · exact hbase.1 j
        · exact le_rfl
    · have hz : A.p j = 0 := le_antisymm (not_lt.mp hp) (hbase.1 j)
      simp [hz]
  have heq : 3 * (T.deficit γ β + 5 * R) / (γ * α / 8) =
      24 * (T.deficit γ β + 5 * R) / (γ * α) := by ring
  exact hsub.trans (hm.trans_eq heq)

end CompositionData

end Submission.Obl.br3_forced_root_gap_rate_improvement
