import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing.Cache

namespace Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

open Submission.Lib BraidLee SparseLeePairing
open scoped SparseLeePairing

def sumAt (v : Chain) (k : Key) : ℤ :=
  (v.map fun t => if t.1 = k then t.2 else 0).sum

theorem sumAt_append (v w : Chain) (k : Key) : sumAt (v ++ w) k = sumAt v k + sumAt w k := by
  simp [sumAt]

private def addTerms (v : Chain) (out : Coefficients) : Coefficients :=
  v.foldl (fun t x => addCoeff t x.1 x.2) out

private theorem get_add (out : Coefficients) (x k : Key) (a : ℤ) :
    (addCoeff out x a).getD k 0 = out.getD k 0 + (if x = k then a else 0) := by
  rw [addCoeff, Std.TreeMap.getD_insert]
  by_cases h : x = k <;> simp [h]

private theorem get_terms (v : Chain) (out : Coefficients) (k : Key) :
    (addTerms v out).getD k 0 = out.getD k 0 + sumAt v k := by
  induction v generalizing out with
  | nil => simp [addTerms, sumAt]
  | cons x v ih =>
    change (addTerms v (addCoeff out x.1 x.2)).getD k 0 = _
    rw [ih, get_add]
    simp [sumAt, add_assoc]

theorem coefficients_lookup (v : Chain) (k : Key) : (coefficients v).getD k 0 = sumAt v k := by
  simpa only [coefficients, addTerms, Std.TreeMap.getD_emptyc, zero_add] using get_terms v ∅ k

theorem pair_sum (f : Coefficients) (v : Chain) :
    pair f v = (v.map fun t => t.2 * f.getD t.1 0).sum := by
  suffices ∀ a : ℤ, v.foldl (fun acc t => acc + t.2 * f.getD t.1 0) a =
      a + (v.map fun t => t.2 * f.getD t.1 0).sum by simpa [pair] using this 0
  induction v with
  | nil => simp
  | cons x v ih => simp [ih, add_assoc]

private theorem all_zero {out : Coefficients} (h : out.toList.all (fun e => e.2 == 0) = true)
    (k : Key) : out.getD k 0 = 0 := by
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases e : out[k]? with
  | none => rfl
  | some n =>
    exact beq_iff_eq.mp ((List.all_eq_true.mp h) (k,n)
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr e))

def signed (m j : ℕ) (a : ℤ) : ℤ := if onesBefore m j % 2 == 0 then a else -a

def crossTerms {b : KnotBraid} (t : Layouts) (d : Bool) (x : Key × ℤ) (j : Crossing b) : Chain :=
  if x.1.1.testBit j.val == d then
    let m := x.1.1 ^^^ 2 ^ j.val
    (neighborLabels b j d (t.getD x.1.1 default) (t.getD m default) x.1.2).map
      (fun ls => ((m,ls), signed x.1.1 j.val x.2))
  else []

def terms (b : KnotBraid) (t : Layouts) (d : Bool) (x : Key × ℤ) : Chain :=
  (List.finRange b.word.length).flatMap (crossTerms t d x (b := b))

private def crossStep {b : KnotBraid} (t : Layouts) (d : Bool) (x : Key × ℤ) (j : Crossing b)
    (out : Coefficients) : Id (ForInStep Coefficients) := do
  if x.1.1.testBit j.val == d then
    let m := x.1.1 ^^^ 2 ^ j.val
    let out ← forIn (neighborLabels b j d (t.getD x.1.1 default) (t.getD m default) x.1.2) out
      (fun ls out => pure (.yield (addCoeff out (m,ls) (signed x.1.1 j.val x.2))))
    pure (.yield out)
  else pure (.yield out)

private theorem crossStep_eq {b : KnotBraid} (t : Layouts) (d : Bool) (x : Key × ℤ)
    (j : Crossing b) (out : Coefficients) :
    crossStep t d x j out = pure (.yield (addTerms (crossTerms t d x j) out)) := by
  unfold crossStep crossTerms
  split <;> simp only [List.forIn_pure_yield_eq_foldl, addTerms, List.foldl_map] <;> rfl

private theorem crossLoop_eq (b : KnotBraid) (t : Layouts) (d : Bool) (x : Key × ℤ)
    (out : Coefficients) : forIn (List.finRange b.word.length) out (crossStep t d x (b := b)) =
    addTerms (terms b t d x) out := by
  rw [show crossStep t d x (b := b) = (fun j out => pure (.yield (addTerms (crossTerms t d x j) out)))
      from funext fun j => funext fun out => crossStep_eq t d x j out]
  simp only [List.forIn_pure_yield_eq_foldl, terms, addTerms, List.foldl_flatMap]
  rfl

private def scan (b : KnotBraid) (t : Layouts) (low d : Bool) (v : Chain)
    (out : Coefficients) : Bool := Id.run do
  let result ← forIn v (none, out) (fun (x,a) state =>
    if !compatible b (t.getD x.1 default) low d x then
      pure (.done (some false, state.2))
    else do
      let out ← forIn (List.finRange b.word.length) state.2 (crossStep t d (x,a) (b := b))
      pure (.yield (none, out)))
  match result.1 with
  | some r => return r
  | none => return result.2.toList.all (fun e => e.2 == 0)

private theorem scan_cons (b : KnotBraid) (t : Layouts) (low d : Bool) (x : Key × ℤ) (v : Chain)
    (out : Coefficients) :
    scan b t low d (x :: v) out =
      if compatible b (t.getD x.1.1 default) low d x.1 then
        scan b t low d v (addTerms (terms b t d x) out) else false := by
  unfold scan
  simp only [List.forIn_cons, crossLoop_eq]
  cases compatible b (t.getD x.1.1 default) low d x.1 <;> rfl

private theorem scan_spec {b : KnotBraid} {t : Layouts} {low d : Bool} {v : Chain} {out : Coefficients}
    (h : scan b t low d v out = true) :
    (∀ x ∈ v, compatible b (t.getD x.1.1 default) low d x.1 = true) ∧
      ∀ k, out.getD k 0 + sumAt (v.flatMap (terms b t d)) k = 0 := by
  induction v generalizing out with
  | nil => exact ⟨by simp, fun k => by simpa [sumAt] using all_zero (out := out) h k⟩
  | cons x v ih =>
    rw [scan_cons] at h
    split at h
    · rename_i he
      obtain ⟨hv,hz⟩ := ih h
      refine ⟨by simpa [he] using hv, fun k => ?_⟩
      simpa only [List.flatMap_cons, sumAt_append, get_terms, add_assoc] using hz k
    · contradiction

theorem checkChain_spec {b : KnotBraid} {t : Layouts} {low d : Bool} {v : Chain}
    (hc : Covers b t v) (h : checkChain b t low d v = true) :
    (∀ x ∈ v, compatible b (layout b x.1.1) low d x.1 = true) ∧
      ∀ k, sumAt (v.flatMap (terms b t d)) k = 0 := by
  have e : checkChain b t low d v = scan b t low d v ∅ := by
    unfold checkChain scan crossStep signed
    dsimp only
    congr 4
    funext result
    rcases result with ⟨_ | _, out⟩ <;> rfl
  have hh := e ▸ h
  obtain ⟨hv,hz⟩ := scan_spec hh
  exact ⟨fun x hx => (hc x hx _ List.mem_cons_self) ▸ hv x hx,
    fun k => by simpa using hz k⟩

end Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
