import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PreparedClasses

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketPreparation

/-- A fixed geometric mark and two numerical fiber tags. The mark may
record assigned cap depths and alignment before choosing any winner. -/
abbrev PreparedSliceTag (nm ng N : ℕ) (A : Type*) :=
  ((Fin nm × Fin ng) × A) × (Fin (Nat.log 2 N + 1) × Fin (Nat.log 2 N + 1))

namespace GreedyCoefficientClasses

variable {n nm ng N : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
  {ε ℓ γ H ξ : ℝ}
  (M : GreedyCoefficientClasses V X co Finset.univ ε ℓ γ H ξ nm ng)
  {A P W : Type*} [Fintype A] [DecidableEq A] [DecidableEq P] [DecidableEq W]

noncomputable def markedWhole (mark : Fin n → A) (j : (Fin nm × Fin ng) × A) :
    Finset (Fin n) := (M.whole j.1).filter (fun i => mark i = j.2)

noncomputable def preparedSliceTag (mark : Fin n → A)
    (coarse : Fin n → P) (fine : Fin n → W) (hn : n ≤ N) (i : Fin n) :
    PreparedSliceTag nm ng N A :=
  let F := M.markedWhole mark (M.tag i, mark i)
  have hFN : F.card ≤ N := (F.card_le_univ.trans (by simpa using hn))
  ((M.tag i, mark i),
    (⟨FiberSubdivision.sizeLevel 2 F coarse fine i,
      Nat.lt_succ_of_le ((FiberSubdivision.levels_le_log_card 2 F coarse fine i).1.trans
        (Nat.log_mono_right hFN))⟩,
     ⟨FiberSubdivision.countLevel 2 F coarse fine i,
      Nat.lt_succ_of_le ((FiberSubdivision.levels_le_log_card 2 F coarse fine i).2.trans
        (Nat.log_mono_right hFN))⟩))

theorem preparedSliceTag_fiber (mark : Fin n → A)
    (coarse : Fin n → P) (fine : Fin n → W) (hn : n ≤ N)
    (j : PreparedSliceTag nm ng N A) :
    Finset.univ.filter (fun i => M.preparedSliceTag mark coarse fine hn i = j) =
      FiberSubdivision.subclass 2 (M.markedWhole mark j.1) coarse fine
        j.2.1.val j.2.2.val := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    FiberSubdivision.subclass, Finset.mem_filter, markedWhole, M.whole_eq_filter,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change ((M.tag i, mark i),
    (⟨FiberSubdivision.sizeLevel 2 (M.markedWhole mark (M.tag i, mark i)) coarse fine i, _⟩,
     ⟨FiberSubdivision.countLevel 2 (M.markedWhole mark (M.tag i, mark i)) coarse fine i, _⟩)) = j ↔ _
  rcases j with ⟨⟨t, a⟩, u, v⟩
  simp only [Prod.mk.injEq]
  by_cases ht : M.tag i = t <;> by_cases ha : mark i = a
  · simp only [ht, ha, true_and, Fin.ext_iff, markedWhole, M.whole_eq_filter]
  · simp only [ha, and_false, false_and]
  · simp only [ht, false_and]
  · simp only [ht, false_and]

noncomputable def encodedPreparedSliceTag (mark : Fin n → A)
    (coarse : Fin n → P) (fine : Fin n → W) (hn : n ≤ N) (i : Fin n) :
    Fin (Fintype.card (PreparedSliceTag nm ng N A)) :=
  (Fintype.equivFin (PreparedSliceTag nm ng N A)) (M.preparedSliceTag mark coarse fine hn i)

theorem encodedPreparedSliceTag_fiber (mark : Fin n → A)
    (coarse : Fin n → P) (fine : Fin n → W) (hn : n ≤ N)
    (j : Fin (Fintype.card (PreparedSliceTag nm ng N A))) :
    Finset.univ.filter (fun i => M.encodedPreparedSliceTag mark coarse fine hn i = j) =
      let t := (Fintype.equivFin (PreparedSliceTag nm ng N A)).symm j
      FiberSubdivision.subclass 2 (M.markedWhole mark t.1) coarse fine t.2.1.val t.2.2.val := by
  rw [← M.preparedSliceTag_fiber mark coarse fine hn]
  congr 1
  funext i
  exact propext (Equiv.apply_eq_iff_eq_symm_apply _)

theorem preparedSlice_retained_subset (mark : Fin n → A)
    (coarse : Fin n → P) (fine : Fin n → W) (hn : n ≤ N)
    (j : Fin (Fintype.card (PreparedSliceTag nm ng N A))) :
    Finset.univ.filter (fun i => M.encodedPreparedSliceTag mark coarse fine hn i = j) ⊆
      M.whole ((Fintype.equivFin (PreparedSliceTag nm ng N A)).symm j).1.1 := by
  rw [M.encodedPreparedSliceTag_fiber mark coarse fine hn]
  exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

end GreedyCoefficientClasses

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
