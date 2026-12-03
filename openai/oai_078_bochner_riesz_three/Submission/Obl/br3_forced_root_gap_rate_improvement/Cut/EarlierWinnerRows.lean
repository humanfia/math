import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentAssignedEarlier
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.UniformRows

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

theorem earlierSite_earlierRoot (O : Fin (Fintype.card F.EarlierIndex)) :
    F.earlierSite (F.earlierRoot O).1 (F.earlierRoot O).2 = O :=
  (Fintype.equivFin F.EarlierIndex).apply_symm_apply O

variable {q : ℕ}
  (prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q)

noncomputable def earlierPreparedTag (O : Fin (Fintype.card F.EarlierIndex)) :
    GeometricIndex S r bstar × Fin q :=
  ((F.earlierRoot O).1, prep (F.earlierRoot O).1 (F.earlierRoot O).2)

noncomputable def earlierPreparedClass (j : GeometricIndex S r bstar × Fin q) :
    Finset (Fin (Fintype.card F.EarlierIndex)) :=
  (Finset.univ.filter (fun i => prep j.1 i = j.2)).image (F.earlierSite j.1)

@[simp] theorem earlierPreparedClass_card (j : GeometricIndex S r bstar × Fin q) :
    (F.earlierPreparedClass prep j).card =
      (Finset.univ.filter (fun i => prep j.1 i = j.2)).card :=
  Finset.card_image_of_injective _ (F.earlierSite_injective j.1)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem mem_earlierPreparedClass (O : Fin (Fintype.card F.EarlierIndex))
    (j : GeometricIndex S r bstar × Fin q) :
    O ∈ F.earlierPreparedClass prep j ↔ F.earlierPreparedTag prep O = j := by
  constructor
  · intro hO
    obtain ⟨i, hi, hOi⟩ := Finset.mem_image.mp hO
    subst O
    have hp : prep j.1 i = j.2 := (Finset.mem_filter.mp hi).2
    calc F.earlierPreparedTag prep (F.earlierSite j.1 i) = (j.1, prep j.1 i) :=
        congrArg (fun z : F.EarlierIndex => (z.1, prep z.1 z.2))
          (F.earlierRoot_earlierSite j.1 i)
      _ = j := by rw [hp]
  · intro hj
    rcases j with ⟨g, z⟩
    have hg : (F.earlierRoot O).1 = g := congrArg Prod.fst hj
    subst g
    have hz : prep (F.earlierRoot O).1 (F.earlierRoot O).2 = z := congrArg Prod.snd hj
    exact Finset.mem_image.mpr ⟨(F.earlierRoot O).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, F.earlierSite_earlierRoot O⟩

namespace CurrentWinnerData

variable {F} {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

set_option backward.isDefEq.respectTransparency false in
/-- Convert the exact retained earlier rows into one uniform mixture over
the original current winner classes, without duplicating physical rows. -/
theorem earlier_row_mixture {N : ℕ}
    (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
    (hrow : ∀ O, (∑ a, p O a) = ∑ z, W.currentProb ((F.earlierRoot O).1, z) *
      (if (F.earlierRoot O).2 ∈ W.retained ((F.earlierRoot O).1, z) then
        1 / ((W.retained ((F.earlierRoot O).1, z)).card : ℝ) else 0)) :
    ∀ O, (∑ a, p O a) = ∑ j, W.currentProb j *
      (if O ∈ F.earlierPreparedClass prep j then
        1 / ((F.earlierPreparedClass prep j).card : ℝ) else 0) := by
  intro O
  rw [hrow, Finset.sum_eq_single (F.earlierPreparedTag prep O).2]
  · rw [Finset.sum_eq_single (F.earlierPreparedTag prep O)]
    · simp only [F.mem_earlierPreparedClass, F.earlierPreparedClass_card, if_pos rfl]
      have hm : (F.earlierRoot O).2 ∈ W.retained
          ((F.earlierRoot O).1, (F.earlierPreparedTag prep O).2) := by
        simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and,
          earlierPreparedTag]
      rw [if_pos hm]
      rfl
    · intro j _ hj
      rw [if_neg (fun h => hj ((F.mem_earlierPreparedClass prep O j).mp h).symm), mul_zero]
    · simp
  · intro z _ hz
    have hn : (F.earlierRoot O).2 ∉ W.retained ((F.earlierRoot O).1, z) := by
      intro hm
      exact hz (Finset.mem_filter.mp hm).2.symm
    rw [if_neg hn, mul_zero]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Every earlier winner event has exactly its CURRENT probability. This
is the law used for assigned depth and alignment selection. -/
theorem earlierPreparedTag_fiberMass {N : ℕ}
    (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
    (hrow : ∀ O, (∑ a, p O a) = ∑ z, W.currentProb ((F.earlierRoot O).1, z) *
      (if (F.earlierRoot O).2 ∈ W.retained ((F.earlierRoot O).1, z) then
        1 / ((W.retained ((F.earlierRoot O).1, z)).card : ℝ) else 0))
    (j : GeometricIndex S r bstar × Fin q) :
    fiberMass (fun O => ∑ a, p O a) (F.earlierPreparedTag prep) j = W.currentProb j := by
  apply FiniteCut.fiberMass_uniform_tagged_rows _ _ _ _ _ _ (W.earlier_row_mixture p hrow) j
  · intro z hz
    have hnn : 0 ≤ W.currentProb z := by
      unfold currentProb fiberMass
      exact Finset.sum_nonneg (fun ω _ => by
        split_ifs
        · exact x.nonneg ω
        · exact le_rfl)
    have hp : 0 < W.currentProb z := lt_of_le_of_ne hnn hz.symm
    obtain ⟨i, hi⟩ := W.retained_nonempty z hp
    exact Finset.image_nonempty.mpr ⟨i, hi⟩
  · intro z O hO
    exact (F.mem_earlierPreparedClass prep O z).mp hO

end CurrentWinnerData

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
