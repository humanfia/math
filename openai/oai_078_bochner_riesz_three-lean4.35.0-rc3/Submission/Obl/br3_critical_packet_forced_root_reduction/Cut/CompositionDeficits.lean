import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.Isotropic
import Submission.Lib.BR3PacketFinite.Composition

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace CompositionData

variable {T : ScoreTest} (C : CompositionData T)

/-- Apply the accepted four-deficit budget to the actual positive
current localizers. Zero-probability dummy slots are removed explicitly. -/
theorem local_deficit_budget {γ β d bstar err : ℝ} {B' : ClassBounds}
    (hell : 0 < T.system.ℓ) (hbase : C.IsBase γ B' d bstar err)
    (hbefore : C.Kstar bstar ≤ T.rootBound + β * (T.system.t - d) + 2 * err)
    (hlocal : ∀ j, 0 < C.p j →
      (C.loc j).nscore γ ≤ (C.loc j).rootBound + β * d + err) :
    (∀ j, 0 < C.p j → 0 ≤ (C.loc j).deficit γ β + err) ∧
      (∑ j ∈ Finset.univ.filter (fun j => 0 < C.p j),
        C.p j * ((C.loc j).deficit γ β + err)) ≤ T.deficit γ β + 5 * err := by
  classical
  let s := Finset.univ.filter (fun j => 0 < C.p j)
  have hsum (f : Fin C.nJ → ℝ) :
      (∑ j ∈ s, C.p j * f j) = ∑ j, C.p j * f j := by
    simp only [s, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < C.p j
    · simp only [if_pos hj]
    · have hz : C.p j = 0 := le_antisymm (not_lt.mp hj) (hbase.1 j)
      simp [hz]
  have hprob : (∑ j ∈ s, C.p j) = 1 := by
    simpa only [mul_one, hbase.2.1] using hsum (fun _ => 1)
  have hd : T.system.t - (T.system.t - d) = d := by ring
  have hb := Submission.Lib.BR3PacketFinite.finite_composition_deficit_budget s
    C.p C.Aall C.A (fun j => (C.loc j).rootBound) (fun j => (C.loc j).nscore γ) hprob
    T.rootBound β (T.system.t - d) T.system.t C.Hloc bstar err (T.nscore γ)
    (by rw [hsum]; exact hbefore)
    (fun j hj => C.A_le_Aall hell hbase j (Finset.mem_filter.mp hj).2)
    (fun j hj => (hbase.2.2.1 j (Finset.mem_filter.mp hj).2).2.2.2.2.2.2)
    (fun j hj => by rw [hd]; exact hlocal j (Finset.mem_filter.mp hj).2)
    (by rw [hsum]; exact hbase.2.2.2)
  dsimp only at hb
  have heq (j : Fin C.nJ) (hj : j ∈ s) :
      (C.loc j).deficit γ β + err =
        (C.loc j).rootBound + β * (T.system.t - (T.system.t - d)) -
          (C.loc j).nscore γ + err := by
    unfold ScoreTest.deficit
    rw [(hbase.2.2.1 j (Finset.mem_filter.mp hj).2).2.1, hd]
  refine ⟨?_, ?_⟩
  · intro j hj
    have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [heq j hjs]
    exact (hb.2.1 j hjs).2.2
  · have hmon : (∑ j ∈ s, C.p j * ((C.loc j).deficit γ β + err)) ≤
        ∑ j ∈ s, C.p j *
          (C.Aall j - C.A j + (C.A j - (C.loc j).rootBound + err) +
            ((C.loc j).rootBound + β * (T.system.t - (T.system.t - d)) -
              (C.loc j).nscore γ + err)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [heq j hj]
      exact mul_le_mul_of_nonneg_left (by linarith [(hb.2.1 j hj).1, (hb.2.1 j hj).2.1])
        (hbase.1 j)
    change _ ≤ T.rootBound + β * T.system.t - T.nscore γ + 5 * err
    linarith [hb.1, hb.2.2]

/-- Current bad cap bins are controlled by their local deficits, using
the actual event probability and the accepted finite Markov inequality. -/
theorem bad_localizer_mass_le {γ β d bstar err η : ℝ} {B' : ClassBounds}
    (hell : 0 < T.system.ℓ) (hbase : C.IsBase γ B' d bstar err)
    (hbefore : C.Kstar bstar ≤ T.rootBound + β * (T.system.t - d) + 2 * err)
    (hlocal : ∀ j, 0 < C.p j →
      (C.loc j).nscore γ ≤ (C.loc j).rootBound + β * d + err)
    (hθ : 0 < η * d + err) (bad : Fin C.nJ → Prop) [DecidablePred bad]
    (hbad : ∀ j, 0 < C.p j → bad j → η * d < (C.loc j).deficit γ β) :
    (∑ j, if bad j then C.p j else 0) ≤ (T.deficit γ β + 5 * err) / (η * d + err) := by
  classical
  obtain ⟨hnonneg, hbudget⟩ := C.local_deficit_budget hell hbase hbefore hlocal
  let s := Finset.univ.filter (fun j => 0 < C.p j)
  have hm := Submission.Lib.BR3PacketFinite.weighted_bad_mass_le s C.p
    (fun j => (C.loc j).deficit γ β + err) (fun j _ => hbase.1 j)
    (fun j hj => hnonneg j (Finset.mem_filter.mp hj).2) hθ hbudget
  refine le_trans ?_ hm
  simp only [s, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases hp : 0 < C.p j
  · rw [if_pos hp]
    by_cases hb : bad j
    · have hh : η * d + err < (C.loc j).deficit γ β + err := by linarith [hbad j hp hb]
      simp only [if_pos hb, if_pos hh, le_refl]
    · simp only [if_neg hb]
      split_ifs
      · exact hbase.1 j
      · exact le_rfl
  · have hz : C.p j = 0 := le_antisymm (not_lt.mp hp) (hbase.1 j)
    simp [hz]

/-- The current good cap event has at least half the mass when the
four-deficit budget is smaller than half the local saturation threshold. -/
theorem good_cap_mass_ge_half {γ β d err η ζ : ℝ} {B' : ClassBounds}
    (hell : 0 < T.system.ℓ) (hbase : C.IsBase γ B' d 0 err)
    (hbefore : C.Kstar 0 ≤ T.rootBound + β * (T.system.t - d) + 2 * err)
    (hlocal : ∀ j, 0 < C.p j →
      (C.loc j).nscore γ ≤ (C.loc j).rootBound + β * d + err)
    (hcap : ∀ j, 0 < C.p j → (C.loc j).deficit γ β ≤ η * d →
      C.g j ≤ T.system.HP - (T.system.t - d) + ζ)
    (hθ : 0 < η * d + err)
    (hbudget : T.deficit γ β + 5 * err ≤ (η * d + err) / 2) :
    (1 / 2 : ℝ) ≤ ∑ j,
      if C.g j ≤ T.system.HP - (T.system.t - d) + ζ then C.p j else 0 := by
  classical
  let good := fun j => C.g j ≤ T.system.HP - (T.system.t - d) + ζ
  have hbad : (∑ j, if ¬ good j then C.p j else 0) ≤ (1 / 2 : ℝ) := by
    have hh := C.bad_localizer_mass_le hell hbase hbefore hlocal hθ (fun j => ¬ good j)
      (fun j hj hbad => by
        by_contra hn
        exact hbad (hcap j hj (le_of_not_gt hn)))
    exact hh.trans ((div_le_iff₀ hθ).mpr (by linarith only [hbudget]))
  have hsplit : (∑ j, if good j then C.p j else 0) +
      (∑ j, if ¬ good j then C.p j else 0) = 1 := by
    rw [← hbase.2.1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : good j <;> simp [hj]
  linarith

end CompositionData

end Submission.Obl.br3_critical_packet_forced_root_reduction
