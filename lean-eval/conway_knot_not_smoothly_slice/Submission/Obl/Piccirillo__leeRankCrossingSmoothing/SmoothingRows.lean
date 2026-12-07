import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.EraseEnhancements

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

variable {d : Diagram}

noncomputable section

attribute [local instance] smoothCircleFintype

private def orientedColumn (d : Diagram) : Circle (oriented d) → Fin d.strands :=
  Quot.lift Prod.snd (by
    rintro p q ⟨k, hk⟩
    exact hk.elim (fun h => h.2.2.1) (fun h => (h.1 rfl).elim))

private theorem column_at_zero (h : 0 < d.word.length) (k : Crossing d) (i : Fin d.strands) :
    circleOf (oriented d) (k, i) = circleOf (oriented d) (⟨0, h⟩, i) := by
  suffices H : ∀ (n : ℕ) (hn : n < d.word.length),
      circleOf (oriented d) (⟨n, hn⟩, i) = circleOf (oriented d) (⟨0, h⟩, i) from H k k.isLt
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    let prev : Crossing d := ⟨n, by omega⟩
    have edge : joined (oriented d) (prev, i) (⟨n + 1, hn⟩, i) :=
      ⟨prev, Or.inl ⟨rfl, (Nat.mod_eq_of_lt hn).symm, rfl, Or.inl rfl⟩⟩
    exact (Quot.sound edge).symm.trans (ih prev.isLt)

/-- In the oriented resolution every strand is one circle. -/
def orientedColumns (d : Diagram) (h : 0 < d.word.length) : Circle (oriented d) ≃ Fin d.strands where
  toFun := orientedColumn d
  invFun i := circleOf (oriented d) (⟨0, h⟩, i)
  left_inv c := by
    induction c using Quot.inductionOn with
    | _ p => exact (column_at_zero h p.1 p.2).symm
  right_inv _ := rfl

def rowEigen {n : ℕ} (o : Bool) (i : Fin n) : ℚ :=
  if (i.val + o.toNat) % 2 = 1 then -1 else 1

theorem rowEigen_sq {n : ℕ} (o : Bool) (i : Fin n) : rowEigen o i ^ 2 = 1 := by
  unfold rowEigen
  split <;> norm_num

theorem character_flip {n : ℕ} (o : Bool) (l : Fin n → Bool) (i : Fin n) :
    character o (flipLabel i l) = rowEigen o i * character o l := by
  classical
  let factor (v : Fin n → Bool) (k : Fin n) : ℚ :=
    if v k && ((k.val + o.toNat) % 2 == 1) then -1 else 1
  change (∏ k, factor (flipLabel i l) k) = rowEigen o i * ∏ k, factor l k
  rw [← Finset.mul_prod_erase Finset.univ (factor (flipLabel i l)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (factor l) (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · cases hx : l i <;> by_cases ho : (i.val + o.toNat) % 2 = 1 <;>
      simp [factor, flipLabel, rowEigen, hx, ho]
  · apply Finset.prod_congr rfl
    intro k hk
    simp [factor, flipLabel, (Finset.mem_erase.mp hk).1]

/-- Alternating orientation evaluations on the full set of generators. Restriction
to homological degree zero gives the rows used in LeeMovieRank.rank. -/
def totalRows (d : Diagram) (h : 0 < d.word.length) : Matrix Bool (Enhancement d) ℚ :=
  fun o a => if a.1 = oriented d then character o (fun i => a.2 (circleOf a.1 (⟨0,h⟩,i))) else 0

theorem totalRows_basis (h : 0 < d.word.length) :
    (totalRows d h).submatrix id (Subtype.val : Basis d 0 → _) = orientationRows d h := rfl

theorem totalRows_dot (h : 0 < d.word.length) (o : Bool) (a : Enhancement d) (p : Node d) :
    totalRows d h o (dot p a) = rowEigen o p.2 * totalRows d h o a := by
  rcases a with ⟨s, l⟩
  by_cases hs : s = oriented d
  · subst s
    let e := orientedColumns d h
    have hflip : (fun i : Fin d.strands =>
        flipLabel (circleOf (oriented d) p) l (circleOf (oriented d) (⟨0,h⟩,i))) =
        flipLabel p.2 (fun i : Fin d.strands => l (circleOf _ (⟨0,h⟩,i))) := by
      funext i
      have he : circleOf (oriented d) (⟨0,h⟩,i) = circleOf (oriented d) p ↔ i = p.2 :=
        e.injective.eq_iff.symm
      by_cases hi : i = p.2
      · simp only [flipLabel, ite_eq_left hi, ite_eq_left (he.mpr hi)]
      · simp only [flipLabel, ite_eq_right hi, ite_eq_right (he.not.mpr hi)]
    simpa only [totalRows, dot, ite_true, hflip] using
      (character_flip o (fun i : Fin d.strands => l (circleOf _ (⟨0,h⟩,i))) p.2)
  · simp [totalRows, dot, hs]

def saddleScale (hd : d.Valid) (j : Crossing d) (o : Bool) : ℚ :=
  rowEigen o (leftStrand hd j) - rowEigen o (rightStrand hd j)

theorem saddleScale_ne_zero (hd : d.Valid) (j : Crossing d) (o : Bool) : saddleScale hd j o ≠ 0 := by
  have hv : (rightStrand hd j).val = (leftStrand hd j).val + 1 := (leftStrand_succ hd j).symm
  unfold saddleScale rowEigen
  rw [hv]
  split_ifs <;> norm_num <;> omega

theorem totalRows_crossingDots (hd : d.Valid) (h : 0 < d.word.length) (j : Crossing d) :
    totalRows d h * crossingDots hd j = Matrix.diagonal (saddleScale hd j) * totalRows d h := by
  ext o a
  simp only [crossingDots, Matrix.mul_sub, Matrix.sub_apply, mul_dotMatrix, totalRows_dot,
    Matrix.diagonal_mul, saddleScale, sub_mul]

theorem erase_oriented (j : Crossing d) (h : 1 < d.word.length) (a : Face j (oriented d j)) :
    (eraseEnhancement j h a).1 = oriented (eraseCrossing d j) ↔ a.val.1 = oriented d := by
  have ho : restrictResolution (j := j) (oriented d) = oriented (eraseCrossing d j) :=
    funext (keep_oriented j)
  rw [eraseEnhancement_fst, ← ho]
  exact ⟨fun he => congrArg Subtype.val ((faceResEquiv j h (oriented d j)).injective
    (a₁ := ⟨a.val.1, a.property⟩) (a₂ := ⟨oriented d, rfl⟩) he), congrArg restrictResolution⟩

theorem totalRows_erase (j : Crossing d) (h : 1 < d.word.length) (o : Bool)
    (a : Face j (oriented d j)) :
    totalRows (eraseCrossing d j) (by rw [erase_length]; omega) o (eraseEnhancement j h a) =
      totalRows d (by omega) o a.val := by
  have hsmall : 0 < (eraseCrossing d j).word.length := by rw [erase_length]; omega
  have hc (i : Fin d.strands) : collapseNode j h (⟨0, by omega⟩, i) = (⟨0,hsmall⟩,i) := by
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change (if 0 < j.val then 0 else if j.val < 0 then 0-1 else if j.val + 1 < d.word.length then j.val else 0) = 0
    split_ifs <;> omega
  have hl (i : Fin d.strands) : (eraseEnhancement j h a).2 (circleOf _ (⟨0,hsmall⟩,i)) =
      a.val.2 (circleOf _ (⟨0, by omega⟩,i)) := (hc i) ▸ eraseEnhancement_label j h a _
  by_cases hs : a.val.1 = oriented d
  · simp only [totalRows, (erase_oriented j h a).mpr hs, hs, ite_true]
    exact congrArg (character o) (funext hl)
  · simp only [totalRows, ite_eq_right hs, ite_eq_right ((erase_oriented j h a).not.mpr hs)]

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
