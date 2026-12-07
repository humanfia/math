-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/PackedComparison.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.CountedCheck

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.PackedComparison

open DiskReplay Counted

private theorem matches_sound {t : Table} {z k i d : ℕ} {c : ℤ}
    (h : slotMatches t z k i d c = true) : (rowAccess t).read z k = some ⟨i,d,c⟩ := by
  by_cases e : z = t.size
  · simpa only [slotMatches,beq_iff_eq,e,ite_true,decide_eq_true_eq,rowAccess] using h
  · simp only [slotMatches,beq_iff_eq,ite_eq_right e,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨⟨hn,hi⟩,hd⟩,hc⟩ := h
    let w := entry t.rows z
    have nz : w ≠ 0 := by
      intro zw
      change w >>> (24*k) ≠ 0 at hn
      simp [zw] at hn
    have pow : 2^(24*k) ≤ w := by
      have q : 0 < w / 2^(24*k) := by
        rw [← Nat.shiftRight_eq_div_pow]
        exact Nat.pos_of_ne_zero hn
      exact (Nat.div_pos_iff.mp q).2
    have bound : k < w.log2 / 24 + 1 := by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 24)).2
      simpa only [Nat.mul_comm k 24] using (Nat.le_log2 nz).2 pow
    change (if z = t.size then (view t).mark[k]? else incomingAt w k) = some _
    rw [ite_eq_right e]
    simp only [incomingAt,ite_eq_right nz,pickIncoming,bound,ite_true]
    exact congrArg some (Term.mk.injEq .. |>.mpr ⟨hi,hd,hc⟩)

private theorem count_sound {t : Table} {keep : ℕ → Bool} {limit i : ℕ} {xs : Row} {p c : ℕ}
    (h : count t keep limit i xs p = some c) :
    countHits (rowAccess t) keep limit i xs p = some c := by
  induction xs generalizing p c with
  | nil => exact h
  | cons a xs ih =>
    by_cases ka : keep a.dest = true
    · by_cases ok : (a.dest < limit && slotMatches t a.dest (p%256) i a.dots a.coeff) = true
      · obtain ⟨bound,hm⟩ := Bool.and_eq_true_iff.mp ok
        have hit := matches_sound hm
        simp only [count,ka,ite_true,ok] at h
        simp only [countHits,ka,ite_true,bound,hit,decide_true,Bool.true_and]
        cases q : count t keep limit i xs (p >>> 8) with
        | none => simp [q] at h
        | some v =>
          have hq := ih q
          simpa only [hq,Option.map_some,q] using h
      · simp only [count,ka,ite_true,ite_eq_right ok,reduceCtorEq] at h
    · have f := Bool.eq_false_iff.mpr ka
      simp only [count,f,Bool.false_eq_true,ite_false] at h
      simpa only [countHits,f,Bool.false_eq_true,ite_false] using ih h

private theorem column_sound {S : Stage} {f : Bool} {t : Table} {b : Balance} {n c : ℕ}
    (h : column S f t b (S.keepColumn f) (S.keepRow f) n = some c) :
    colCount S f (view t) (rowAccess t) b n = some c := by
  by_cases hs : n < S.size ∧ S.keepColumn f n = true
  · by_cases hq : sorted (S.columnsAt f n) = true
    · simp only [column,hs.1,hs.2,and_self,hq,ite_true] at h
      simpa only [colCount,hs.1,hs.2,and_self,hq,ite_true] using count_sound h
    · simp only [column,hs.1,hs.2,and_self,ite_true,ite_eq_right hq,reduceCtorEq] at h
  · simpa only [column,colCount,ite_eq_right hs] using h

private theorem body_sound {S : Stage} {f : Bool} {t : Table} {b : Balance} {n : ℕ}
    (h : body S f t b (S.keepColumn f) (S.keepRow f) n = true) :
    Counted.atRow S f (view t) (rowAccess t) b n = true := by
  obtain ⟨checks,bal⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨checks,?_⟩
  cases q : column S f t b (S.keepColumn f) (S.keepRow f) n with
  | none => simp only [q,Bool.false_eq_true] at bal
  | some c =>
    rw [column_sound q]
    exact (by simpa only [q,inCount] using bal)

theorem checked (S : Stage) (f : Bool) (t : Table) (b : Balance) (m : Masks)
    (size : t.size = S.size) (width : t.boundary.length = S.boundarySize)
    (orientation : t.oriented = S.rawMatching S.size)
    (same : readBank b.prefixes 0 = readBank b.prefixes (S.size+1))
    (len blocks : ℕ) (pos : 0 < len) (enough : S.size < blocks*len)
    (pages : ∀ k : Fin blocks, page S f t b m (len*k.val) len = true) :
    S.ViewChecked f (view t) := by
  have all (n : ℕ) (hn : n ≤ S.size) : atRow S f t b m n = true := by
    let k : Fin blocks := ⟨n/len,(Nat.div_lt_iff_lt_mul pos).2 (lt_of_le_of_lt hn enough)⟩
    have ok := List.all_eq_true.mp (pages k) (n%len) (List.mem_range.mpr (Nat.mod_lt _ pos))
    have eq : len*k.val + n%len = n := Nat.div_add_mod _ _
    simpa only [eq,hn,ite_true] using ok
  have both (n : ℕ) : allowed S.size m.columns n = S.keepColumn f n ∧
      allowed S.size m.rows n = S.keepRow f n := by
    by_cases hn : n < S.size
    · have h := (Bool.and_eq_true_iff.mp (all n hn.le)).1
      exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1,
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩
    · cases f <;> simp [allowed,Stage.keepColumn,Stage.keepRow,Stage.role,hn]
  have cols := funext fun n => (both n).1
  have rows := funext fun n => (both n).2
  apply Counted.tableChecked S f t b size width orientation same len blocks pos enough
  intro k
  apply List.all_eq_true.mpr
  intro j hj
  by_cases hn : len*k.val+j ≤ S.size
  · rw [ite_eq_left hn]
    have h := (Bool.and_eq_true_iff.mp (all _ hn)).2
    change body S f t b (allowed S.size m.columns) (allowed S.size m.rows) _ = true at h
    rw [cols,rows] at h
    exact body_sound h
  · rw [ite_eq_right hn]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.PackedComparison
