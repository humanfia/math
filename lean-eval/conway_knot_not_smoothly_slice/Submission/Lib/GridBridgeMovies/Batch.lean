import Submission.Lib.GridBridgeMovies.Placed

namespace Submission.Lib.GridBridgeMovies

open Set Function Submission.Lib.RectangularDiagrams

namespace Batch

variable {A : Type*} {M : Marks} (s : A → Bool) (p q : A → ℝ × ℝ)

/-- The replacement corners contributed by one mark. -/
def piece (a : A) (b : Bool) (w : ℝ × ℝ) : Prop :=
  if s a = b then w = ((q a).1,(p a).2) ∨ w = ((p a).1,(q a).2) else w = q a

def picture (M : Marks) (S : Finset A) : Marks := fun b => {w |
  (w ∈ M b ∧ ∀ a ∈ S, s a = b → w ≠ p a) ∨ ∃ a ∈ S, piece s p q a b w}

theorem picture_empty (M : Marks) : picture s p q M ∅ = M := by
  ext b w
  simp [picture]

/-- The new abscissas and ordinates are distinct on each axis, and fresh
relative to all old marks. -/
structure Fresh (M : Marks) : Prop where
  marked : ∀ a, p a ∈ M (s a)
  different : Injective p
  newX : ∀ a b, (q a).1 ∉ Prod.fst '' M b
  newY : ∀ a b, (q a).2 ∉ Prod.snd '' M b
  distinctX : Injective (Prod.fst ∘ q)
  distinctY : Injective (Prod.snd ∘ q)

variable {s p q}

private theorem Fresh.oldX (h : Fresh s p q M) (a i : A) : (p a).1 ≠ (q i).1 :=
  fun eq => h.newX i (s a) ⟨p a,h.marked a,eq⟩

private theorem Fresh.oldY (h : Fresh s p q M) (a i : A) : (p a).2 ≠ (q i).2 :=
  fun eq => h.newY i (s a) ⟨p a,h.marked a,eq⟩

private theorem Fresh.not_piece (h : Fresh s p q M) (i a : A) (b : Bool) :
    ¬ piece s p q i b (p a) := by
  unfold piece
  split
  · rintro (eq|eq)
    · apply h.oldX a i
      simpa only using congrArg Prod.fst eq
    · apply h.oldY a i
      simpa only using congrArg Prod.snd eq
  · exact fun eq => h.oldX a i (congrArg Prod.fst eq)

theorem picture_insert [DecidableEq A] (h : Fresh s p q M) (S : Finset A) (a : A) :
    picture s p q M (insert a S) = cornerChange (picture s p q M S) (s a) (p a) (q a) := by
  funext b
  ext w
  by_cases eq : b = s a
  · subst b
    simp only [picture,mem_ofPred_eq,Finset.forall_mem_insert,Finset.exists_mem_insert,
      cornerChange,ite_true,mem_insert_iff,mem_sdiff,mem_singleton_iff]
    rw [show piece s p q a (s a) w ↔ (w = ((q a).1,(p a).2) ∨ w = ((p a).1,(q a).2)) by simp [piece]]
    have old : (∃ i ∈ S, piece s p q i (s a) w) → w ≠ p a := by
      rintro ⟨i,_,hi⟩ rfl
      exact h.not_piece i a (s a) hi
    simp only [true_implies,ne_eq]
    constructor
    · rintro (⟨mem,ne,rest⟩ | (left | right) | prev)
      · exact .inr (.inr ⟨.inl ⟨mem,rest⟩,ne⟩)
      · exact .inl left
      · exact .inr (.inl right)
      · exact .inr (.inr ⟨.inr prev,old prev⟩)
    · rintro (left | right | ⟨(⟨mem,rest⟩ | prev),ne⟩)
      · exact .inr (.inl (.inl left))
      · exact .inr (.inl (.inr right))
      · exact .inl ⟨mem,ne,rest⟩
      · exact .inr (.inr prev)
  · have ne := Ne.symm eq
    simp only [picture,mem_ofPred_eq,Finset.forall_mem_insert,Finset.exists_mem_insert,ne,
      false_implies,true_and,cornerChange,ite_eq_right eq,mem_insert_iff]
    rw [show piece s p q a b w ↔ w = q a by simp [piece,ne]]
    tauto

private theorem newX_outside (h : Fresh s p q M) {S : Finset A} {a : A} (ha : a ∉ S) (b : Bool) :
    (q a).1 ∉ Prod.fst '' picture s p q M S b := by
  rintro ⟨w,hw,eq⟩
  rcases hw with ⟨hw,_⟩ | ⟨i,hi,hp⟩
  · exact h.newX a b ⟨w,hw,eq⟩
  have ne : (q i).1 ≠ (q a).1 := fun e => ha (h.distinctX e ▸ hi)
  unfold piece at hp
  split at hp
  · rcases hp with rfl | rfl
    · exact ne eq
    · exact h.oldX i a eq
  · exact ne (hp ▸ eq)

private theorem newY_outside (h : Fresh s p q M) {S : Finset A} {a : A} (ha : a ∉ S) (b : Bool) :
    (q a).2 ∉ Prod.snd '' picture s p q M S b := by
  rintro ⟨w,hw,eq⟩
  rcases hw with ⟨hw,_⟩ | ⟨i,hi,hp⟩
  · exact h.newY a b ⟨w,hw,eq⟩
  have ne : (q i).2 ≠ (q a).2 := fun e => ha (h.distinctY e ▸ hi)
  unfold piece at hp
  split at hp
  · rcases hp with rfl | rfl
    · exact h.oldY i a eq
    · exact ne eq
  · exact ne (hp ▸ eq)

/-- Split any finite set of marks. The row gap of each replacement may
contain neither old levels nor any of the other newly inserted levels. -/
theorem fold (h : Fresh s p q M) {G : Grid} (hg : Placed G M)
    (oldGap : ∀ a b w, w ∈ M b → ¬ strictlyBetween (p a).2 w.2 (q a).2)
    (newGap : ∀ a i, ¬ strictlyBetween (p a).2 (q i).2 (q a).2) (S : Finset A) :
    ∃ H, Relation.EqvGen Move G H ∧ Placed H (picture s p q M S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨G,.refl _,(picture_empty s p q M).symm ▸ hg⟩
  | @insert a S ha ih =>
    obtain ⟨U,walk,hu⟩ := ih
    have hp : p a ∈ picture s p q M S (s a) := .inl ⟨h.marked a,
      fun i hi _ eq => ha (h.different eq ▸ hi)⟩
    obtain ⟨V,mv,hv⟩ := hu.split (s a) hp (newX_outside h ha _) (newY_outside h ha _)
      (by
        intro b w hw _
        rcases hw with ⟨hw,_⟩ | ⟨i,_,hi⟩
        · exact oldGap a b w hw
        unfold piece at hi
        split at hi
        · rcases hi with rfl | rfl
          · exact oldGap a (s i) (p i) (h.marked i)
          · exact newGap a i
        · exact hi ▸ newGap a i)
    exact ⟨V,.trans _ _ _ walk mv,picture_insert h S a ▸ hv⟩

end Batch

end Submission.Lib.GridBridgeMovies
