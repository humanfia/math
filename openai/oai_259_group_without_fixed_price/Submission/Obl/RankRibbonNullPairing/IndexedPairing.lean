import Submission.Obl.RankRibbonNullPairing.NullWord

/-! A null word has an opposite-letter noncrossing pairing of its exact positions. -/

set_option autoImplicit false

namespace Submission.Obl.RankRibbonNullPairing.IndexedPairing

variable {u v : ℕ}

/-- The opening and closing endpoints of the first pair. -/
def first (u v : ℕ) : Fin (u + v + 2) := ⟨0, by omega⟩
def middle (u v : ℕ) : Fin (u + v + 2) := ⟨u + 1, by omega⟩

/-- The two intervals inside and after the first pair. -/
def inside (v : ℕ) (i : Fin u) : Fin (u + v + 2) := ⟨i.val + 1, by omega⟩
def after (u : ℕ) (i : Fin v) : Fin (u + v + 2) := ⟨u + 2 + i.val, by omega⟩

/-- Combine two pairings, enclosing the first interval in one additional pair. -/
def mate (f : Equiv.Perm (Fin u)) (g : Equiv.Perm (Fin v))
    (i : Fin (u + v + 2)) : Fin (u + v + 2) :=
  if h0 : i.val = 0 then middle u v
  else if h1 : i.val < u + 1 then inside v (f ⟨i.val - 1, by omega⟩)
  else if h2 : i.val = u + 1 then first u v
  else after u (g ⟨i.val - u - 2, by omega⟩)

@[simp] theorem mate_first (f : Equiv.Perm (Fin u)) (g : Equiv.Perm (Fin v)) :
    mate f g (first u v) = middle u v := by simp [mate, first]

@[simp] theorem mate_middle (f : Equiv.Perm (Fin u)) (g : Equiv.Perm (Fin v)) :
    mate f g (middle u v) = first u v := by simp [mate, middle]

@[simp] theorem mate_inside (f : Equiv.Perm (Fin u)) (g : Equiv.Perm (Fin v)) (i : Fin u) :
    mate f g (inside v i) = inside v (f i) := by
  simp [mate, inside, i.isLt]

@[simp] theorem mate_after (f : Equiv.Perm (Fin u)) (g : Equiv.Perm (Fin v)) (i : Fin v) :
    mate f g (after u i) = after u (g i) := by
  simp [mate, after, show ¬ u + 2 + i.val < u + 1 by omega,
    show u + 2 + i.val ≠ u + 1 by omega,
    show u + 2 + i.val - u - 2 = i.val by omega]

/-- Every position is one endpoint or belongs to exactly one of the two intervals. -/
theorem index_cases (i : Fin (u + v + 2)) :
    i = first u v ∨ (∃ j, i = inside v j) ∨ i = middle u v ∨ ∃ j, i = after u j := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : i.val < u + 1
  · exact Or.inr (Or.inl ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp [inside]; omega)⟩)
  by_cases h2 : i.val = u + 1
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨i.val - u - 2, by omega⟩,
      Fin.ext (by dsimp [after]; omega)⟩))

theorem mate_involutive (f : Equiv.Perm (Fin u)) (g : Equiv.Perm (Fin v))
    (hf : ∀ i, f (f i) = i) (hg : ∀ i, g (g i) = i) :
    Function.Involutive (mate f g) := by
  intro i
  rcases index_cases i with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ <;> simp [hf, hg]

/-- The induced permutation on all positions. -/
def pairPerm (f : Equiv.Perm (Fin u)) (g : Equiv.Perm (Fin v))
    (hf : ∀ i, f (f i) = i) (hg : ∀ i, g (g i) = i) :
    Equiv.Perm (Fin (u + v + 2)) :=
  (mate_involutive f g hf hg).toPerm

/-- The interval construction cannot introduce a crossing. -/
theorem mate_noncrossing (f : Equiv.Perm (Fin u)) (g : Equiv.Perm (Fin v))
    (hf : ∀ i j, ¬ (i < j ∧ j < f i ∧ f i < f j))
    (hg : ∀ i j, ¬ (i < j ∧ j < g i ∧ g i < g j)) :
    ∀ i j, ¬ (i < j ∧ j < mate f g i ∧ mate f g i < mate f g j) := by
  intro i j h
  rcases index_cases i with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ <;>
    rcases index_cases j with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ <;>
    simp only [mate_first, mate_middle, mate_inside, mate_after] at h
  all_goals simp only [Fin.lt_def, first, middle, inside, after] at h
  all_goals first
    | omega
    | exact hf i j ⟨by omega, by omega, by omega⟩
    | exact hg i j ⟨by omega, by omega, by omega⟩

end Submission.Obl.RankRibbonNullPairing.IndexedPairing

namespace Submission.Obl.RankRibbonNullPairing.IndexedPairing

variable {A : Type*}

/-- Read the concatenated spelling on its arithmetic position type. -/
def spellingGet (x : A × Bool) (U V : List (A × Bool))
    (i : Fin (U.length + V.length + 2)) : A × Bool :=
  (x :: U ++ (x.1, !x.2) :: V)[i.val]'(by simp; omega)

@[simp] theorem spellingGet_first (x : A × Bool) (U V : List (A × Bool)) :
    spellingGet x U V (first U.length V.length) = x := by
  simp [spellingGet, first]

@[simp] theorem spellingGet_inside (x : A × Bool) (U V : List (A × Bool)) (i : Fin U.length) :
    spellingGet x U V (inside V.length i) = U.get i := by
  simp [spellingGet, inside, List.getElem_append_left i.isLt, List.get_eq_getElem]

@[simp] theorem spellingGet_middle (x : A × Bool) (U V : List (A × Bool)) :
    spellingGet x U V (middle U.length V.length) = (x.1, !x.2) := by
  simp [spellingGet, middle, List.getElem_append_right]

@[simp] theorem spellingGet_after (x : A × Bool) (U V : List (A × Bool)) (i : Fin V.length) :
    spellingGet x U V (after U.length i) = V.get i := by
  dsimp only [spellingGet, after]
  rw [List.getElem_append_right (as := x :: U) (by simp; omega)]
  simp only [List.length_cons,
    show U.length + 2 + i.val - (U.length + 1) = i.val + 1 by omega,
    List.getElem_cons_succ, List.get_eq_getElem]


/-- Opposite-letter pairing is preserved by nesting and concatenation. -/
theorem mate_spelling (x : A × Bool) (U V : List (A × Bool))
    (f : Equiv.Perm (Fin U.length)) (g : Equiv.Perm (Fin V.length))
    (hf : ∀ i, U.get (f i) = ((U.get i).1, !(U.get i).2))
    (hg : ∀ i, V.get (g i) = ((V.get i).1, !(V.get i).2)) :
    ∀ i, spellingGet x U V (mate f g i) =
      ((spellingGet x U V i).1, !(spellingGet x U V i).2) := by
  intro i
  rcases index_cases i with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · simp
  · simpa only [mate_inside, spellingGet_inside] using hf i
  · simp
  · simpa only [mate_after, spellingGet_after] using hg i


/-- A nested cancellation scheme yields a noncrossing pairing of exact positions. -/
theorem matching_of_nullWord {W : List (A × Bool)} (h : NullWord W) :
    ∃ β : Equiv.Perm (Fin W.length),
      (∀ i, β (β i) = i) ∧
      (∀ i, W.get (β i) = ((W.get i).1, !(W.get i).2)) ∧
      (∀ i j, ¬ (i < j ∧ j < β i ∧ β i < β j)) := by
  induction h with
  | nil =>
    refine ⟨1, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | @pair x U V hU hV ihU ihV =>
    obtain ⟨f, hf, hl, hn⟩ := ihU
    obtain ⟨g, hg, hm, ho⟩ := ihV
    have he : (x :: U ++ (x.1, !x.2) :: V).length = U.length + V.length + 2 := by
      simp
      omega
    let e := (finCongr he).symm
    let b := pairPerm f g hf hg
    refine ⟨Equiv.permCongr e b, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      simpa [Equiv.permCongr_apply, b, pairPerm] using
        congrArg e (mate_involutive f g hf hg j)
    · intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      change spellingGet x U V (mate f g j) =
        ((spellingGet x U V j).1, !(spellingGet x U V j).2)
      exact mate_spelling x U V f g hl hm j
    · intro i j
      obtain ⟨k, rfl⟩ := e.surjective i
      obtain ⟨l, rfl⟩ := e.surjective j
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      change ¬ (k < l ∧ l < mate f g k ∧ mate f g k < mate f g l)
      exact mate_noncrossing f g hn ho k l


/-- The exact cancellation-pairing contract used by the ribbon construction. -/
theorem exists_noncrossing_pairing (W : List (A × Bool)) (hW : FreeGroup.mk W = 1) :
    ∃ β : Equiv.Perm (Fin W.length),
      (∀ i, β (β i) = i) ∧ (∀ i, β i ≠ i) ∧
      (∀ i, W.get (β i) = ((W.get i).1, !(W.get i).2)) ∧
      (∀ i j, ¬ (i < j ∧ j < β i ∧ β i < β j)) := by
  obtain ⟨β, hi, hl, hn⟩ := matching_of_nullWord (nullWord_iff_mk_eq_one.mpr hW)
  refine ⟨β, hi, ?_, hl, hn⟩
  intro i he
  have hb : (W.get i).2 = !(W.get i).2 := by
    simpa [he] using congrArg Prod.snd (hl i)
  cases (W.get i).2 <;> simp at hb

end Submission.Obl.RankRibbonNullPairing.IndexedPairing
