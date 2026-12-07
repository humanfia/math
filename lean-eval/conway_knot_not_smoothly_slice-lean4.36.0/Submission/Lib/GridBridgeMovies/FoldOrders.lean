import Submission.Lib.GridBridgeMovies.FoldPlacement

namespace Submission.Lib.GridBridgeMovies.Bands.Fold

open Function Set Equiv Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

variable {A C R : Type*} {k : ℕ} {N : ℕ+} (D : Incidence C R)

theorem weak_symm (r : R ≃ Fin N.val) {a b : C} (h : D.weakCompatible r a b) :
    D.weakCompatible r b a := by
  rcases h with h | ⟨s,he⟩
  · left
    unfold Incidence.compatible noninterleaved at *
    tauto
  · right
    exact ⟨!s,by simpa using he.symm⟩

theorem weak_gap (r : R ≃ Fin N.val) {a b : C} (ne : a ≠ b)
    (gap : ∀ i : R, ¬ (r (D.o a) < r i ∧ r i < r (D.x a)))
    (order : r (D.o a) < r (D.x a)) : D.weakCompatible r a b := by
  by_cases shared : ∃ s t, D.markRow s a = D.markRow t b
  · obtain ⟨s,t,he⟩ := shared
    exact weak_shared D ne r he
  have diff (s t) : (r (D.markRow s a)).val ≠ (r (D.markRow t b)).val :=
    fun eq => shared ⟨s,t,r.injective (Fin.ext eq)⟩
  have hxx := diff true true
  have hxo := diff true false
  have hox := diff false true
  have hoo := diff false false
  have gx := gap (D.x b)
  have go := gap (D.o b)
  left
  unfold Incidence.compatible noninterleaved
  simp only [Incidence.markRow,ite_true,ite_false,Bool.false_eq_true,Fin.lt_def] at *
  omega

theorem cap_end (a : R) (s : Bool) :
    (diagram D (k+1)).transpose.markRow s (.inl a) = added (topTrack D a s) := by
  have tr : (diagram D (k+1)).transpose.markRow s = ((diagram D (k+1)).markRow s).symm := by cases s <;> rfl
  rw [tr,symm_apply_eq,diagram_mark]
  have hm := mark_colAt D (Fin.last (k+1)) (topTrack D a s)
  rw [← Fin.succ_last,colAt_succ] at hm
  simpa only [topTrack,Fin.succ_last,rowAt_last,apply_symm_apply,added] using hm.symm

theorem top_owner (a : R) (s : Bool) : owner D (topTrack D a s) = a :=
  (D.markRow s).apply_symm_apply a

variable (c : BandAxis C C k ≃ Fin N.val) (r : BandAxis R C k ≃ Fin N.val)

noncomputable abbrev tempX := extend (old c) (newX D r)
noncomputable abbrev tempY := extend (old r) (newY D r)

theorem tempX_inj : Injective (tempX D c r) :=
  extend_injective _ _ (old_inj c) (newX_inj D r) (fun i m => (old_lt_newX D r c i m).ne)

theorem tempY_inj : Injective (tempY D r) :=
  extend_injective _ _ (old_inj r) (newY_inj D r) (newY_fresh D r)

/-- A cap row occupies two consecutive integer column positions. -/
theorem cap_commutes {P : ℕ+} {cr : BandAxis C C (k+1) ≃ Fin P.val}
    (rank : Refines (tempX D c r) cr) (a : R) (b : BandAxis R C (k+1)) (ne : Sum.inl a ≠ b) :
    (diagram D (k+1)).transpose.weakCompatible cr (.inl a) b := by
  let E := (diagram D (k+1)).transpose
  have cap (s : Bool) : tempX D c r (E.markRow s (.inl a)) =
      ((4 * ((N.val : ℤ) + index r (.inl a)) + flag s : ℤ) : ℝ) := by
    rw [cap_end D,tempX,extend_added]
    unfold newX capIndex
    rw [top_owner]
    rfl
  have lattice (i : BandAxis C C (k+1)) : ∃ z : ℤ, tempX D c r i = z := by
    rcases axis_cases i with ⟨j,rfl⟩ | ⟨m,rfl⟩
    · rw [tempX,extend_keep]; exact ⟨_,rfl⟩
    · rw [tempX,extend_added]; exact ⟨_,rfl⟩
  apply weak_gap E cr ne
  · rintro i ⟨hl,hr⟩
    obtain ⟨z,hz⟩ := lattice i
    have low := (ranked_lt (tempX_inj D c r) rank).mp hl
    have high := (ranked_lt (tempX_inj D c r) rank).mp hr
    change tempX D c r (E.markRow false (.inl a)) < _ at low
    change _ < tempX D c r (E.markRow true (.inl a)) at high
    rw [cap,hz] at low
    rw [cap,hz] at high
    have hl' := Int.cast_lt.mp low
    have hh' := Int.cast_lt.mp high
    simp only [flag,Bool.false_eq_true,ite_false,ite_true] at hl' hh'
    omega
  · apply rank
    change tempX D c r (E.markRow false (.inl a)) < tempX D c r (E.markRow true (.inl a))
    rw [cap,cap]
    exact Int.cast_lt.mpr (by simp [flag])

/-- Reverse all the old cap ranks above the intermediate rows. -/
noncomputable def finalY : BandAxis R C (k+1) → ℝ
  | .inl a => ((16 * (N.val : ℤ) - 4 * index r (.inl a) : ℤ) : ℝ)
  | .inr (j,m) => tempY D r (.inr (j,m))

theorem rows {P : ℕ+} {cr : BandAxis C C (k+1) ≃ Fin P.val}
    {rr sr : BandAxis R C (k+1) ≃ Fin P.val} (hc : Refines (tempX D c r) cr)
    (hr : Refines (tempY D r) rr) (hs : Refines (finalY D r) sr) :
    Relation.EqvGen Move ((diagram D (k+1)).grid cr rr) ((diagram D (k+1)).grid cr sr) := by
  apply (diagram D (k+1)).reorder_rows_with_ends
  rintro (a | ⟨i,m⟩) (b | ⟨j,l⟩) hab hba
  · exact cap_commutes D c r hc a _ (fun he => hab.ne (congrArg rr he))
  · exact cap_commutes D c r hc a _ (by simp)
  · exact weak_symm _ cr (cap_commutes D c r hc b _ (by simp))
  · exact (hba.asymm (hs _ _ ((ranked_lt (tempY_inj D r) hr).mp hab))).elim

theorem lower_than_cap (i : Fin (k+1)) (m : Track C) (a : R) :
    finalY D r (.inr (i,m)) < finalY D r (.inl a) := by
  have ha := (r (.inl a)).isLt
  induction i using Fin.lastCases with
  | last =>
    change extend _ _ (.inr (Fin.last k,m)) < _
    rw [extend_inr_last]
    apply Int.cast_lt.mpr
    have hm := (r (.inl (owner D m))).isLt
    have hs := flag_bounds m.2
    unfold capIndex index
    omega
  | cast j =>
    change extend _ _ (.inr (j.castSucc,m)) < _
    rw [extend_inr_cast]
    apply Int.cast_lt.mpr
    have hi := (r (.inr (j,m))).isLt
    unfold index
    omega

/-- The spans of two columns in the last band are nested, or meet the
same cap. -/
theorem added_commute {P : ℕ+} {rr : BandAxis R C (k+1) ≃ Fin P.val}
    (rank : Refines (finalY D r) rr) (m l : Track C) (hne : m ≠ l) :
    (diagram D (k+1)).weakCompatible rr (added m) (added l) := by
  have lo (m : Track C) : (diagram D (k+1)).markRow (!m.2) (added m) = added m :=
    (diagram_mark D _ ▸ mark_intermediate D (Fin.last k) m)
  have hi (m : Track C) : (diagram D (k+1)).markRow m.2 (added m) = .inl (owner D m) := by
    have he := mark_colAt D (Fin.last (k+1)) m
    rw [rowAt_last,← Fin.succ_last,colAt_succ] at he
    rw [diagram_mark]; exact he
  have ne : (added m : BandAxis C C (k+1)) ≠ added l :=
    fun he => hne (congrArg Prod.snd (Sum.inr.inj he))
  by_cases eq : owner D m = owner D l
  · apply weak_shared _ ne rr (s := m.2) (t := l.2)
    rw [hi,hi,eq]
  have diff : capIndex D r m ≠ capIndex D r l := fun e => eq (capIndex_inj D r e)
  apply weak_nested _ rank (!m.2) (!l.2)
  all_goals simp only [Bool.not_not,lo,hi]
  · exact lower_than_cap D r _ _ _
  · exact lower_than_cap D r _ _ _
  · have low (m : Track C) : finalY D r (added m) = newY D r m := extend_added _ _ m
    simp only [low,newY]
    simp only [finalY,Int.cast_lt]
    change (_ ∧ 16 * (N.val : ℤ) - 4 * capIndex D r l < 16 * N.val - 4 * capIndex D r m) ∨
      (_ ∧ 16 * (N.val : ℤ) - 4 * capIndex D r m < 16 * N.val - 4 * capIndex D r l)
    have hm := flag_bounds m.2
    have hl := flag_bounds l.2
    omega

end Submission.Lib.GridBridgeMovies.Bands.Fold
