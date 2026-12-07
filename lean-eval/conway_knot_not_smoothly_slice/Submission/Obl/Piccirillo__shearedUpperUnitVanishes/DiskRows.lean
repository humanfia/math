-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRows.lean.
-- Integer row dependencies from LOT o145/x0319, f731037d, DiskRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTable
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskRows.lean. -/

/-! The sparse incoming rows accumulate coefficients with a tree map. Their
sum is unchanged under combination of like terms or deletion of zero terms. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
namespace Rows

variable {F : Type*} [CommRing F]

/-- Evaluate a row with prescribed values at each source and dot mask. -/
def eval (w : ℕ → ℕ → F) (ts : List Term) :=
  (ts.map (fun u => (u.coeff : F) * w u.src u.dots)).sum

private abbrev Key := ℕ × ℕ
local instance : Ord Key := lexOrd
private abbrev Dict := Std.TreeMap Key ℤ

private def mass (w : ℕ → ℕ → F) (p : Key × ℤ) : F := p.2 * w p.1.1 p.1.2
private def total (w : ℕ → ℕ → F) (m : Dict) := (m.toList.map (mass w)).sum
private def rest (k : Key) (m : Dict) := m.toList.filter (fun p => decide (¬(k == p.1) = true))

private theorem total_insert (w : ℕ → ℕ → F) (m : Dict) (k : Key) (v : ℤ) :
    total w (m.insert k v) = (v : F)*w k.1 k.2 + ((rest k m).map (mass w)).sum := by
  exact ((Std.TreeMap.toList_insert_perm (t := m) (k := k) (v := v)).map (mass w)).sum_eq

private theorem total_split (w : ℕ → ℕ → F) (m : Dict) (k : Key) :
    total w m = (m.getD k 0 : F)*w k.1 k.2 + ((rest k m).map (mass w)).sum := by
  cases h : m[k]? with
  | none =>
    have he : rest k m = m.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨k',v⟩ hv
      have hn : k ≠ k' := by
        rintro rfl
        have hh := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hv
        simp [h] at hh
      simp [hn]
    simp [total,Std.TreeMap.getD_eq_getD_getElem?,h,he]
  | some v =>
    have e : (m.insert k v).Equiv m := by
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro j
      simp only [Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq]
      split <;> rename_i hj
      · subst j
        exact h.symm
      · rfl
    have eq := congrArg (fun v : List (Key × ℤ) => (v.map (mass w)).sum)
      (Std.TreeMap.equiv_iff_toList_eq.mp e)
    change total w (m.insert k v) = total w m at eq
    rw [← eq,total_insert,Std.TreeMap.getD_eq_getD_getElem?,h]
    rfl

private def add (m : Dict) (a : Term) := m.insert (a.src,a.dots) (m.getD (a.src,a.dots) 0 + a.coeff)

private theorem total_add (w : ℕ → ℕ → F) (m : Dict) (a : Term) :
    total w (add m a) = (a.coeff : F)*w a.src a.dots + total w m := by
  rw [add,total_insert,total_split w m (a.src,a.dots)]
  push_cast
  ring

private theorem total_fold (w : ℕ → ℕ → F) (m : Dict) (ts : List Term) :
    total w (ts.foldl add m) = total w m + eval w ts := by
  induction ts generalizing m with
  | nil => simp [eval]
  | cons a ts ih =>
    rw [List.foldl_cons,ih,total_add]
    simp [eval,add_assoc,add_left_comm]

private theorem filtered (w : ℕ → ℕ → F) (ts : List (Key × ℤ)) :
    eval w (ts.filterMap (fun ((i,d),z) => if z == 0 then none else some ⟨i,d,z⟩)) =
      (ts.map (mass w)).sum := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨⟨i,d⟩,z⟩ := a
    by_cases h : z = 0 <;> simp [eval,h,mass] at ih ⊢ <;> rw [ih]

theorem eval_collect (w : ℕ → ℕ → F) (ts : List Term) : eval w (collect ts) = eval w ts := by
  rw [collect,filtered]
  change total w (ts.foldl add ∅) = _
  rw [total_fold]
  change (0 : F) + _ = _
  exact zero_add _

end Rows
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
