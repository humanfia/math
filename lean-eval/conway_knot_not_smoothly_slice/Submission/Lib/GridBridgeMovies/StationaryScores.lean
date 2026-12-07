import Submission.Lib.GridBridgeMovies.FoldOrders

namespace Submission.Lib.GridBridgeMovies.Bands.Fold

open Function Set Equiv Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

variable {C R : Type*} {N : ℕ+} {k : ℕ} (D : Incidence C R)

noncomputable def stationaryX (x : C → ℝ) (k : ℕ) : BandAxis C C k → ℝ
  | .inl c => key 0 (x c)
  | .inr (j,m) => key (j.val+1) (x m.1)

noncomputable def stationaryY (y : R → ℝ) (k : ℕ) : BandAxis R C k → ℝ
  | .inl a => key k (y a)
  | .inr (j,m) => key j.val (y (owner D m))

noncomputable def finalX (c : BandAxis C C k ≃ Fin N.val) (x : C → ℝ) :
    BandAxis C C (k+1) → ℝ :=
  extend (fun i => key 0 (c i).val) (fun m => key 1 (-key (k+1) (x m.1)))

private theorem odd_one : ¬ Even (1 : ℕ) := by decide
private theorem even_zero : Even (0 : ℕ) := by decide

private theorem stat_keep (x : C → ℝ) (a : BandAxis C C k) :
    stationaryX x (k+1) (keep a) = stationaryX x k a := by
  rcases a with c | ⟨j,m⟩ <;> rfl

private theorem stat_lt_added (x : C → ℝ) (a : BandAxis C C k) (m : Track C) :
    stationaryX x k a < stationaryX x (k+1) (added m) := by
  rcases a with c | ⟨j,l⟩
  · exact key_separated (Nat.succ_pos k) _ _
  · exact key_separated (Nat.succ_lt_succ j.isLt) _ _

theorem finalX_order (c : BandAxis C C k ≃ Fin N.val) (x : C → ℝ) (hc : Refines (stationaryX x k) c)
    (a b : BandAxis C C (k+1)) (hab : stationaryX x (k+1) a < stationaryX x (k+1) b) :
    finalX c x a < finalX c x b := by
  rcases axis_cases a with ⟨a,rfl⟩ | ⟨m,rfl⟩ <;> rcases axis_cases b with ⟨b,rfl⟩ | ⟨l,rfl⟩
  · simp only [finalX,extend_keep,key_lt_even even_zero]
    exact_mod_cast hc a b (by simpa only [stat_keep] using hab)
  · simp only [finalX,extend_keep,extend_added]
    exact key_separated (by decide : 0 < 1) _ _
  · exact ((stat_lt_added x b m).not_gt (stat_keep x b ▸ hab)).elim
  · simp only [finalX,extend_added,key_lt_odd odd_one,neg_lt_neg_iff]
    exact hab

theorem reorder_added {P : ℕ+} (c : BandAxis C C k ≃ Fin N.val) (r : BandAxis R C k ≃ Fin N.val)
    (x : C → ℝ) {cr sc : BandAxis C C (k+1) ≃ Fin P.val} {sr : BandAxis R C (k+1) ≃ Fin P.val}
    (hc : Refines (tempX D c r) cr) (hs : Refines (finalX c x) sc) (hr : Refines (finalY D r) sr) :
    Relation.EqvGen Move ((diagram D (k+1)).grid cr sr) ((diagram D (k+1)).grid sc sr) := by
  apply (diagram D (k+1)).reorder_columns_with_ends
  intro a b hab hba
  rcases axis_cases a with ⟨a,rfl⟩ | ⟨m,rfl⟩ <;> rcases axis_cases b with ⟨b,rfl⟩ | ⟨l,rfl⟩
  · have he := (ranked_lt (tempX_inj D c r) hc).mp hab
    simp only [tempX,extend_keep] at he
    apply (hba.asymm (hs _ _ ?_)).elim
    simp only [finalX,extend_keep,key_lt_even even_zero]
    exact_mod_cast old_refines c a b he
  · apply (hba.asymm (hs _ _ ?_)).elim
    simp only [finalX,extend_keep,extend_added]
    exact key_separated (by decide : 0 < 1) _ _
  · apply (hab.asymm (hc _ _ ?_)).elim
    simp only [tempX,extend_keep,extend_added]
    exact old_lt_newX D r c b m
  · exact added_commute D r hr m l (fun eq => hab.ne (eq ▸ rfl))

theorem key_reverse {u v : ℝ} (eq : key (k+1) u < key (k+1) v) : key k v < key k u := by
  by_cases h : Even k
  · exact (key_lt_even h).mpr ((key_lt_odd (fun he => (Nat.even_add_one.mp he) h)).mp eq)
  · exact (key_lt_odd h).mpr ((key_lt_even (Nat.even_add_one.mpr h)).mp eq)

theorem finalY_order (r : BandAxis R C k ≃ Fin N.val) (y : R → ℝ) (hr : Refines (stationaryY D y k) r)
    (a b : BandAxis R C (k+1)) (hab : stationaryY D y (k+1) a < stationaryY D y (k+1) b) :
    finalY D r a < finalY D r b := by
  have idx {a b} (he : stationaryY D y k a < stationaryY D y k b) : index r a < index r b := by
    unfold index
    exact_mod_cast (show (r a).val < (r b).val from hr a b he)
  have midCap (j : Fin k) (m l : Track C) :
      index r (.inr (j,m)) < capIndex D r l := idx (key_separated j.isLt _ _)
  rcases a with a | ⟨i,m⟩ <;> rcases b with b | ⟨j,l⟩
  · have rev : index r (.inl b) < index r (.inl a) := idx (key_reverse hab)
    change ((16 * (N.val : ℤ) - 4 * index r (.inl a) : ℤ) : ℝ) < _
    apply Int.cast_lt.mpr
    omega
  · exact ((key_separated j.isLt _ _).not_gt hab).elim
  · exact lower_than_cap D r i m b
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        have he : capIndex D r m < capIndex D r l := idx (a := .inl (owner D m)) (b := .inl (owner D l)) hab
        have hm := flag_bounds m.2
        have hl := flag_bounds l.2
        change extend _ _ (.inr (Fin.last k,m)) < extend _ _ (.inr (Fin.last k,l))
        rw [extend_inr_last,extend_inr_last]
        apply Int.cast_lt.mpr
        omega
      | cast j => exact ((key_separated j.isLt _ _).not_gt hab).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        change extend _ _ (.inr (i.castSucc,m)) < extend _ _ (.inr (Fin.last k,l))
        rw [extend_inr_cast,extend_inr_last]
        have he := midCap i m l
        have hl := flag_bounds l.2
        apply Int.cast_lt.mpr
        omega
      | cast j =>
        change extend _ _ (.inr (i.castSucc,m)) < extend _ _ (.inr (j.castSucc,l))
        rw [extend_inr_cast,extend_inr_cast]
        have he := idx (a := .inr (i,m)) (b := .inr (j,l)) hab
        apply Int.cast_lt.mpr
        omega

end Submission.Lib.GridBridgeMovies.Bands.Fold
