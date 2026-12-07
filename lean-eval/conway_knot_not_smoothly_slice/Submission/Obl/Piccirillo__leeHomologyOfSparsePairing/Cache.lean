import Submission.Lib.SparseLeePairing

namespace Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

open Submission.Lib BraidLee SparseLeePairing

abbrev Layouts := Std.TreeMap ℕ Layout

private def remember (b : KnotBraid) (t : Layouts) (k : ℕ) : Layouts :=
  if !t.contains k then t.insert k (layout b k) else t

def masks (b : KnotBraid) (m : ℕ) :=
  m :: (List.range b.word.length).map (fun j => m ^^^ 2 ^ j)

private def cache (b : KnotBraid) (v : Chain) : Layouts :=
  (v.flatMap (fun t => masks b t.1.1)).foldl (remember b) ∅

private theorem remember_lookup (b : KnotBraid) (t : Layouts) (m k : ℕ) :
    (remember b t m)[k]? = t[k]?.or (if k = m then some (layout b k) else none) := by
  by_cases e : k = m
  · subst m
    rw [remember, Std.TreeMap.contains_eq_isSome_getElem?]
    cases h : t[k]? <;> simp [h]
  · simp only [remember, ite_eq_right e, Option.or_none]
    split
    · simp [Std.TreeMap.getElem?_insert, Ne.symm e]
    · rfl

private theorem fold_lookup (b : KnotBraid) (ms : List ℕ) (t : Layouts) (k : ℕ) :
    (ms.foldl (remember b) t)[k]? =
      t[k]?.or (if k ∈ ms then some (layout b k) else none) := by
  induction ms generalizing t with
  | nil => simp
  | cons m ms ih =>
    rw [List.foldl_cons, ih, remember_lookup]
    by_cases he : k = m <;> by_cases hm : k ∈ ms <;> cases t[k]? <;> simp [he,hm]

def Covers (b : KnotBraid) (t : Layouts) (v : Chain) : Prop :=
  ∀ x ∈ v, ∀ m ∈ masks b x.1.1, t.getD m default = layout b m

private theorem cache_covers (b : KnotBraid) (v : Chain) : Covers b (cache b v) v := by
  intro x hx m hm
  have h : m ∈ v.flatMap (fun x => masks b x.1.1) := List.mem_flatMap.mpr ⟨x,hx,hm⟩
  simp only [Std.TreeMap.getD_eq_getD_getElem?, cache, fold_lookup, h, ite_true,
    Std.TreeMap.getElem?_emptyc, Option.none_or, Option.getD_some]

theorem Covers.mono {b : KnotBraid} {t : Layouts} {v w : Chain} (h : Covers b t v)
    (hw : w ⊆ v) : Covers b t w := fun x hx => h x (hw hx)

private theorem cross_cache (b : KnotBraid) (t : Layouts) (m : ℕ) :
    (forIn (m := Id) [:b.word.length] t (fun j acc =>
      if !(acc.contains (m ^^^ 2 ^ j)) then
        pure (.yield (acc.insert (m ^^^ 2 ^ j) (layout b (m ^^^ 2 ^ j))))
      else pure (.yield acc))) =
      ((List.range b.word.length).map (fun j => m ^^^ 2 ^ j)).foldl (remember b) t := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hf : ∀ (j : ℕ) (acc : Layouts),
      (if !(acc.contains (m ^^^ 2 ^ j)) then
        (pure (.yield (acc.insert (m ^^^ 2 ^ j) (layout b (m ^^^ 2 ^ j)))) : Id (ForInStep Layouts))
       else pure (.yield acc)) = pure (.yield (remember b acc (m ^^^ 2 ^ j))) := by
    intro j acc
    unfold remember
    split <;> rfl
  simp only [hf, List.forIn_pure_yield_eq_foldl, List.foldl_map]
  simp [Std.Legacy.Range.size, List.range_eq_range']
  rfl

private theorem cache_loop (b : KnotBraid) (v : Chain) (t : Layouts) :
    (forIn (m := Id) v t (fun x acc =>
      let next (acc : Layouts) : Id (ForInStep Layouts) := do
        let acc ← forIn [:b.word.length] acc (fun j acc =>
          if !(acc.contains (x.1.1 ^^^ 2 ^ j)) then
            pure (.yield (acc.insert (x.1.1 ^^^ 2 ^ j) (layout b (x.1.1 ^^^ 2 ^ j))))
          else pure (.yield acc))
        pure (.yield acc)
      if !acc.contains x.1.1 then next (acc.insert x.1.1 (layout b x.1.1)) else next acc)) =
    (v.flatMap (fun x => masks b x.1.1)).foldl (remember b) t := by
  induction v generalizing t with
  | nil => rfl
  | cons x v ih =>
    simp only [List.forIn_cons, cross_cache, List.flatMap_cons, List.foldl_append, masks,
      List.foldl_cons]
    simp only [cross_cache] at ih
    unfold remember at *
    split <;> exact ih _

def detTest (c : Certificate) : Prop :=
  pair (coefficients c.f₀) c.z₀ * pair (coefficients c.f₁) c.z₁ ≠
  pair (coefficients c.f₀) c.z₁ * pair (coefficients c.f₁) c.z₀

theorem check_spec {b : KnotBraid} {c : Certificate} (h : check b c = true) :
    detTest c ∧ ∃ t : Layouts, Covers b t (c.z₀ ++ c.z₁ ++ c.f₀ ++ c.f₁) ∧
      checkChain b t c.lowDual false c.z₀ = true ∧ checkChain b t c.lowDual false c.z₁ = true ∧
      checkChain b t c.lowDual true c.f₀ = true ∧ checkChain b t c.lowDual true c.f₁ = true := by
  unfold check at h
  dsimp only at h
  split at h
  · contradiction
  rename_i hd
  refine ⟨by simpa [detTest] using hd, cache b _, cache_covers b _, ?_⟩
  rw [cache_loop] at h
  simpa only [Id.run, bind, pure, cache, Bool.and_eq_true, and_assoc] using h

end Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
