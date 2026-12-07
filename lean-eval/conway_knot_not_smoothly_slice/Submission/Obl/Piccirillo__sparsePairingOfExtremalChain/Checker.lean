import Submission.Lib.LeeExtremal
import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing.Differential

namespace Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

open Submission.Lib BraidLee SparseLeePairing LeeExtremal
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
open scoped SparseLeePairing

variable {b : KnotBraid}

private def recordLayout (b : KnotBraid) (t : Layouts) (m : ℕ) :=
  if t.contains m then t else t.insert m (layout b m)

private theorem record_find (t : Layouts) (k m : ℕ) :
    (recordLayout b t m)[k]? =
      (t[k]?).or (if k = m then some (layout b k) else none) := by
  by_cases h : k = m
  · subst m
    cases e : t[k]? <;> simp [recordLayout, Std.TreeMap.contains_eq_isSome_getElem?, e]
  · cases e : t[k]? <;> simp [recordLayout, apply_ite (fun t : Layouts => t[k]?),
      Std.TreeMap.getElem?_insert, h, Ne.symm h, e]

theorem layouts_covers (b : KnotBraid) (v : Chain) : Covers b (layouts b v) v := by
  intro x hx k hk
  let ms := v.flatMap (fun t => masks b t.1.1)
  have mem : k ∈ ms := List.mem_flatMap.mpr ⟨x,hx,hk⟩
  have fold (ns : List ℕ) (t : Layouts) :
      (ns.foldl (recordLayout b) t)[k]? =
        (t[k]?).or (if k ∈ ns then some (layout b k) else none) := by
    induction ns generalizing t with
    | nil => simp
    | cons m ns ih =>
      rw [List.foldl_cons, ih, record_find]
      by_cases h : k = m <;> by_cases h' : k ∈ ns <;> cases t[k]? <;> simp [h,h']
  change (ms.foldl (recordLayout b) ∅).getD k default = _
  simp [Std.TreeMap.getD_eq_getD_getElem?, fold, mem]

private theorem yield_fold {α β : Type*} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (h : ∀ x a, f x a = .yield (g a x)) :
    forIn (m := Id) xs init f = xs.foldl g init := by
  rw [show f = fun x a => pure (.yield (g a x)) from funext fun x => funext (h x)]
  exact List.forIn_pure_yield_eq_foldl _ _

private def neighborCache (b : KnotBraid) (m : ℕ) (t : Layouts) : Layouts :=
  forIn (m := Id) [:b.word.length] t fun j acc =>
    let k := m ^^^ 2 ^ j
    if !acc.contains k then pure (.yield (acc.insert k (layout b k))) else pure (.yield acc)

private theorem neighborCache_eq (m : ℕ) (t : Layouts) :
    neighborCache b m t = (List.range b.word.length).foldl
      (fun acc j => recordLayout b acc (m ^^^ 2 ^ j)) t := by
  unfold neighborCache
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  apply yield_fold
  intro j acc
  cases h : acc.contains (m ^^^ 2 ^ j) <;> simp [recordLayout, h, pure]

private def cacheStep (b : KnotBraid) (x : Key × ℤ) (t : Layouts) : Id (ForInStep Layouts) :=
  let m := x.1.1
  if !t.contains m then .yield (neighborCache b m (t.insert m (layout b m)))
  else .yield (neighborCache b m t)

private theorem check_cache (b : KnotBraid) (v : Chain) :
    forIn (m := Id) v ∅ (cacheStep b) = layouts b v := by
  change _ = (v.flatMap (fun x => masks b x.1.1)).foldl (recordLayout b) ∅
  rw [List.foldl_flatMap]
  apply yield_fold
  intro x t
  cases h : t.contains x.1.1 <;>
    simp [cacheStep, masks, List.foldl_map, recordLayout, h, neighborCache_eq]

theorem check_of_chains {c : Certificate} (hd : detTest c)
    (hs : ∀ t, Covers b t (c.z₀ ++ c.z₁ ++ c.f₀ ++ c.f₁) →
      checkChain b t c.lowDual false c.z₀ = true ∧ checkChain b t c.lowDual false c.z₁ = true ∧
      checkChain b t c.lowDual true c.f₀ = true ∧ checkChain b t c.lowDual true c.f₁ = true) :
    SparseLeePairing.check b c = true := by
  unfold SparseLeePairing.check
  dsimp only
  rw [ite_eq_right (mt beq_iff_eq.mp hd)]
  let v := c.z₀ ++ c.z₁ ++ c.f₀ ++ c.f₁
  let t := forIn (m := Id) v ∅ (cacheStep b)
  have h : Covers b t v := by simpa only [t, check_cache] using layouts_covers b v
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hs t h
  change (checkChain b t c.lowDual false c.z₀ && checkChain b t c.lowDual false c.z₁ &&
    checkChain b t c.lowDual true c.f₀ && checkChain b t c.lowDual true c.f₁) = true
  simp only [h₀,h₁,h₂,h₃, Bool.and_self]

private abbrev addEntry (acc : Coefficients) (x : Key × ℤ) :=
  addCoeff acc x.1 x.2

private def updateCrossing (t : Layouts) (d : Bool) (x : Key × ℤ)
    (j : Crossing b) (acc : Coefficients) : Id (ForInStep Coefficients) := do
  if x.1.1.testBit j.val == d then
    let m := x.1.1 ^^^ 2 ^ j.val
    let ls := neighborLabels b j d (t.getD x.1.1 default) (t.getD m default) x.1.2
    let acc ← forIn ls acc fun l a => pure (.yield (addCoeff a (m,l) (signed x.1.1 j.val x.2)))
    pure (.yield acc)
  else pure (.yield acc)

private theorem crossing_updates (t : Layouts) (d : Bool) (x : Key × ℤ) (acc : Coefficients) :
    forIn (m := Id) (List.finRange b.word.length) acc (updateCrossing t d x (b := b)) =
      (terms b t d x).foldl addEntry acc := by
  unfold terms
  rw [List.foldl_flatMap]
  apply yield_fold
  intro j u
  unfold updateCrossing crossTerms
  split <;> simp [List.forIn_pure_yield_eq_foldl, List.foldl_map, *] <;> rfl

private def scanStep (b : KnotBraid) (t : Layouts) (low d : Bool) (x : Key × ℤ)
    (p : Option Bool × Coefficients) : Id (ForInStep (Option Bool × Coefficients)) :=
  if !compatible b (t.getD x.1.1 default) low d x.1 then .done (some false, p.2)
  else .yield (none, forIn (m := Id) (List.finRange b.word.length) p.2 (updateCrossing t d x))

private theorem scan_updates {t : Layouts} {low d : Bool} (v : Chain) (acc : Coefficients)
    (hc : ∀ x ∈ v, compatible b (t.getD x.1.1 default) low d x.1 = true) :
    forIn (m := Id) v (none, acc) (scanStep b t low d) =
      (none, (v.flatMap (terms b t d)).foldl addEntry acc) := by
  induction v generalizing acc with
  | nil => rfl
  | cons x v ih =>
    simp only [List.forIn_cons, scanStep, hc x List.mem_cons_self, Bool.not_true, Bool.false_eq_true,
      ite_false, crossing_updates, List.flatMap_cons, List.foldl_append]
    apply ih _ (fun y hy => hc y (List.mem_cons_of_mem _ hy))

theorem checkChain_of_sums {v : Chain} {t : Layouts} {low d : Bool} (ht : Covers b t v)
    (hc : ∀ x ∈ v, compatible b (layout b x.1.1) low d x.1 = true)
    (hz : ∀ k, sumAt (v.flatMap (terms b t d)) k = 0) : checkChain b t low d v = true := by
  have hv := scan_updates v ∅ (fun x hx => (ht x hx _ List.mem_cons_self).symm ▸ hc x hx)
  unfold checkChain
  dsimp only
  erw [hv]
  change ((coefficients (v.flatMap (terms b t d))).toList.all fun x => x.2 == 0) = true
  apply List.all_eq_true.mpr
  rintro ⟨k,n⟩ hn
  let w := v.flatMap (terms b t d)
  have he : (coefficients w)[k]? = some n :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hn
  have h := coefficients_lookup w k
  rw [Std.TreeMap.getD_eq_getD_getElem?, he, hz k] at h
  exact beq_iff_eq.mpr h

end Submission.Obl.Piccirillo__sparsePairingOfExtremalChain
