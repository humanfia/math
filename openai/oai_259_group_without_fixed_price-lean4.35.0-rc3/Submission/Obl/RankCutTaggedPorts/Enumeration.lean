import Mathlib

namespace Submission.Obl.RankCutTaggedPorts

abbrev Boundary (K : ℕ) (b : Option (Fin K) → ℕ) := Σ v, Fin (b v)

abbrev Tag (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ) :=
  Boundary K b ⊕ (Σ i : Fin K, Fin (c i) × Bool)

variable {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)

def boundaryList (v : Option (Fin K)) : List (Tag K b c) :=
  List.ofFn (fun j : Fin (b v) => Sum.inl ⟨v, j⟩)

def seamList (i : Fin K) (s : Bool) : List (Tag K b c) :=
  List.ofFn (fun j : Fin (c i) => Sum.inr ⟨i, (j, s)⟩)

def blockList (i : Fin K) : List (Tag K b c) :=
  seamList b c i false ++ boundaryList b c (some i) ++ (seamList b c i true).reverse

def tagList : List (Tag K b c) :=
  boundaryList b c none ++ (List.finRange K).reverse.flatMap (blockList b c)

/-- The boundary/spoke block containing a tag. -/
def vertex : Tag K b c → Option (Fin K)
  | Sum.inl t => t.1
  | Sum.inr t => some t.1

theorem boundaryList_nodup (v : Option (Fin K)) : (boundaryList b c v).Nodup := by
  apply List.nodup_ofFn.mpr
  intro j k h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2

theorem seamList_nodup (i : Fin K) (s : Bool) : (seamList b c i s).Nodup := by
  apply List.nodup_ofFn.mpr
  intro j k h
  have h' : (j, s) = (k, s) := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
  exact congrArg Prod.fst h'

theorem blockList_nodup (i : Fin K) : (blockList b c i).Nodup := by
  simp only [blockList, List.nodup_append, List.nodup_reverse]
  refine ⟨⟨seamList_nodup b c i false, boundaryList_nodup b c (some i), ?_⟩,
    seamList_nodup b c i true, ?_⟩
  · simp [seamList, boundaryList]
  · simp [seamList, boundaryList]

theorem vertex_of_mem_boundaryList (v : Option (Fin K)) {t : Tag K b c}
    (ht : t ∈ boundaryList b c v) : vertex b c t = v := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  rfl

theorem vertex_of_mem_blockList (i : Fin K) {t : Tag K b c}
    (ht : t ∈ blockList b c i) : vertex b c t = some i := by
  simp only [blockList, List.mem_append, List.mem_reverse] at ht
  rcases ht with (h | h) | h
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    rfl
  · exact vertex_of_mem_boundaryList b c (some i) h
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    rfl

/-- Distinct blocks have distinct vertex tags, so the polygon has no repeated tag. -/
theorem tagList_nodup : (tagList b c).Nodup := by
  apply (boundaryList_nodup b c none).append
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => blockList_nodup b c i, ?_⟩
    apply List.Pairwise.imp _ (List.nodup_reverse.mpr (List.nodup_finRange K))
    intro i j hij
    apply List.disjoint_left.mpr
    intro t hi hj
    apply hij
    exact Option.some.inj ((vertex_of_mem_blockList b c i hi).symm.trans
      (vertex_of_mem_blockList b c j hj))
  · apply List.disjoint_left.mpr
    intro t ht hh
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hh
    have h := (vertex_of_mem_boundaryList b c none ht).symm.trans
      (vertex_of_mem_blockList b c i hi)
    cases h

/-- Every boundary and every side of a seam occurs in the polygon. -/
theorem mem_tagList (t : Tag K b c) : t ∈ tagList b c := by
  rcases t with ⟨v, j⟩ | ⟨i, j, s⟩
  · cases v with
    | none =>
      apply List.mem_append_left
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    | some i =>
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨i, by simp, ?_⟩
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, ?_⟩
    cases s with
    | false =>
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    | true =>
      apply List.mem_append_right
      apply List.mem_reverse.mpr
      exact List.mem_ofFn.mpr ⟨j, rfl⟩

/-- A complete list without repetition supplies an enumeration that preserves every label. -/
theorem labelled_enumeration {T X : Type*} (P : List T) (hn : P.Nodup)
    (ha : ∀ t : T, t ∈ P) (L : T → X) :
    ∃ (W : List X) (u : T ≃ Fin W.length),
      W = P.map L ∧ List.ofFn u.symm = P ∧ ∀ t, W.get (u t) = L t := by
  classical
  let W := P.map L
  let e : Fin P.length ≃ T := List.Nodup.getEquivOfForallMemList P hn ha
  let u : T ≃ Fin W.length := e.symm.trans (finCongr (by simp [W]))
  refine ⟨W, u, rfl, ?_, ?_⟩
  · change List.ofFn (fun i : Fin (P.map L).length =>
      P.get (Fin.cast (by simp) i)) = P
    simp
  · intro t
    change (P.map L).get (Fin.cast (by simp) (e.symm t)) = L t
    have he : P.get (e.symm t) = t := e.apply_symm_apply t
    simpa [List.get_eq_getElem] using congrArg L he

end Submission.Obl.RankCutTaggedPorts
