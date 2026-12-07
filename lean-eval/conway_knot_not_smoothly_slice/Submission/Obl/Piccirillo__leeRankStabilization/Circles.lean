import Submission.Obl.Piccirillo__leeRankStabilization.Cut

namespace Submission.Obl.Piccirillo__leeRankStabilization

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
noncomputable section
open scoped Classical

structure Curl where
  d : Diagram
  g : ℤ
  valid : d.Valid
  active : g.natAbs = d.strands

namespace Curl
variable (C : Curl)

abbrev new : Diagram := ⟨C.d.strands + 1, C.d.word ++ [C.g]⟩
def lev : Level C.d ≃ Crossing C.new := finCongr (by simp)
abbrev old (j : Crossing C.d) := C.lev j.castSucc
abbrev tip : Crossing C.new := C.lev (Fin.last _)
def neg := decide (C.g < 0)
def lastBit (v : Bool) := if v then C.neg else !C.neg
def extRes (s : Resolution C.d) (v : Bool) : Resolution C.new :=
  fun j => Fin.lastCases (C.lastBit v) s (C.lev.symm j)

@[simp] theorem ext_old (s : Resolution C.d) (v : Bool) (j : Crossing C.d) :
    C.extRes s v (C.old j) = s j := by simp [extRes,old]
@[simp] theorem ext_tip (s : Resolution C.d) (v : Bool) :
    C.extRes s v C.tip = C.lastBit v := by simp [extRes,tip]

@[simp] theorem letter_old (j : Crossing C.d) : C.new.word[C.old j] = C.d.word[j] := by
  change (C.d.word ++ [C.g])[j.val] = _
  exact List.getElem_append_left j.isLt

@[simp] theorem letter_tip : C.new.word[C.tip] = C.g := by
  change (C.d.word ++ [C.g])[C.d.word.length] = _
  simp

@[simp] theorem oriented_old (j : Crossing C.d) : oriented C.new (C.old j) = oriented C.d j := by
  delta oriented
  rw [C.letter_old]
@[simp] theorem oriented_tip : oriented C.new C.tip = C.neg := by delta oriented neg; rw [C.letter_tip]

@[simp] theorem bit_eq (v : Bool) : C.lastBit v = C.neg ↔ v = true := by
  cases v <;> simp [lastBit]
@[simp] theorem bit_inj (u v : Bool) : C.lastBit u = C.lastBit v ↔ u = v := by
  cases u <;> cases v <;> simp [lastBit]

def next {e : Diagram} (j : Crossing e) : Crossing e :=
  ⟨nextLevel j,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

@[simp] theorem next_old (j : Crossing C.d) : next (C.old j) = C.lev j.succ := by
  apply Fin.ext
  change (j.val + 1) % C.new.word.length = j.val + 1
  apply Nat.mod_eq_of_lt
  simp

@[simp] theorem next_tip : next C.tip = C.lev 0 := by
  apply Fin.ext
  change (C.d.word.length + 1) % C.new.word.length = 0
  simp

@[simp] theorem at_old (j : Crossing C.d) (k : Fin C.d.strands) :
    atCrossing (C.old j) k.castSucc ↔ atCrossing j k := by delta atCrossing; rw [C.letter_old]; rfl
@[simp] theorem far_old (j : Crossing C.d) : ¬ atCrossing (C.old j) (Fin.last _) := by
  have h : C.d.word[j].natAbs < C.d.strands := (C.valid.2 _ (List.getElem_mem j.isLt)).2
  delta atCrossing
  rw [C.letter_old]
  change ¬(C.d.strands+1 = _ ∨ C.d.strands = _)
  omega

def right : Fin C.d.strands := ⟨C.d.strands-1, by have := C.valid.1; omega⟩

@[simp] theorem right_succ : C.right.val + 1 = C.d.strands := by
  have := C.valid.1
  change C.d.strands - 1 + 1 = _
  omega

@[simp] theorem at_tip (k : Fin C.d.strands) : atCrossing C.tip k.castSucc ↔ k = C.right := by
  delta atCrossing
  rw [C.letter_tip,C.active]
  simp only [Fin.val_castSucc]
  have := C.right_succ
  constructor
  · intro h; apply Fin.ext; omega
  · rintro rfl; exact Or.inl this

@[simp] theorem at_tip_last : atCrossing C.tip (Fin.last _) := Or.inr (by rw [C.letter_tip,C.active]; rfl)

def markNode : CutNode C.d := (0,C.right)
def mark (s : Resolution C.d) := cut s C.markNode

abbrev Code (s : Resolution C.d) (v : Bool) := CutCircle s ⊕ {_u : Unit // v = true}

def extraCode (s : Resolution C.d) (v : Bool) : C.Code s v :=
  if hv : v = true then .inr ⟨(),hv⟩ else .inl (C.mark s)

def node (i : Level C.d) (k : Fin (C.d.strands+1)) : Node C.new := (C.lev i,k)

def project (s : Resolution C.d) (v : Bool) (p : Node C.new) : C.Code s v :=
  Fin.lastCases (C.extraCode s v) (fun k => Sum.inl (cut s (C.lev.symm p.1,k))) p.2

@[simp] theorem project_old (s : Resolution C.d) (v : Bool) (i : Level C.d) (k : Fin C.d.strands) :
    C.project s v (C.node i k.castSucc) = .inl (cut s (i,k)) := by simp [project,node]
@[simp] theorem project_last (s : Resolution C.d) (v : Bool) (i : Level C.d) :
    C.project s v (C.node i (Fin.last _)) = C.extraCode s v := by simp [project,node]

theorem through_eq {d : Diagram} (s : Resolution d) (j : Crossing d) (k : Fin d.strands)
    (hv : s j = oriented d j ∨ ¬atCrossing j k) :
    circleOf s (j,k) = circleOf s (next j,k) :=
  Quot.sound ⟨j, Or.inl ⟨rfl,rfl,rfl,hv⟩⟩

theorem across_eq {d : Diagram} (s : Resolution d) (j : Crossing d) (k l : Fin d.strands)
    (hv : s j ≠ oriented d j) (hk : k.val+1 = d.word[j].natAbs) (hl : l.val = d.word[j].natAbs)
    (i : Crossing d) (hi : i = j ∨ i = next j) :
    circleOf s (i,k) = circleOf s (i,l) := by
  refine Quot.sound ⟨j,Or.inr ⟨hv,hk,hl,?_⟩⟩
  rcases hi with rfl | rfl
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

private theorem project_through (s : Resolution C.d) (v : Bool) (j : Crossing C.new)
    (k : Fin C.new.strands) (hv : C.extRes s v j = oriented C.new j ∨ ¬atCrossing j k) :
    C.project s v (j,k) = C.project s v (next j,k) := by
  obtain ⟨i,rfl⟩ := C.lev.surjective j
  induction i using Fin.lastCases with
  | last =>
    rw [show next (C.lev (Fin.last _)) = _ from C.next_tip]
    induction k using Fin.lastCases with
    | last => simp [project]
    | cast k =>
      exact (C.project_old s v _ _).trans ((congrArg Sum.inl (cut_seam s k)).trans
        (C.project_old s v _ _).symm)
  | cast j =>
    rw [show next (C.lev j.castSucc) = _ from C.next_old j]
    induction k using Fin.lastCases with
    | last => simp [project]
    | cast k =>
      change C.extRes s v (C.old j) = oriented _ (C.old j) ∨ ¬atCrossing (C.old j) k.castSucc at hv
      simp only [ext_old,oriented_old,at_old] at hv
      exact (C.project_old s v _ _).trans ((congrArg Sum.inl (Quot.sound (CutEdge.through j k hv))).trans
        (C.project_old s v _ _).symm)

private theorem project_across (s : Resolution C.d) (v : Bool) (j : Crossing C.new)
    (k l : Fin C.new.strands) (hv : C.extRes s v j ≠ oriented C.new j)
    (hk : k.val+1 = C.new.word[j].natAbs) (hl : l.val = C.new.word[j].natAbs)
    (i : Crossing C.new) (hi : i = j ∨ i = next j) : C.project s v (i,k) = C.project s v (i,l) := by
  obtain ⟨t,rfl⟩ := C.lev.surjective j
  induction t using Fin.lastCases with
  | last =>
    change _ ≠ oriented _ C.tip at hv
    change _ = C.new.word[C.tip].natAbs at hk hl
    simp only [ext_tip,oriented_tip,bit_eq,ne_eq] at hv
    rw [C.letter_tip,C.active] at hk hl
    have hk' : k = C.right.castSucc := Fin.ext (by have := C.right_succ; change k.val = C.right.val; omega)
    have hl' : l = Fin.last _ := Fin.ext hl
    subst k l
    rcases hi with rfl | rfl
    · change C.project s v (C.node (Fin.last _) _) = C.project s v (C.node (Fin.last _) _)
      simp [extraCode,hv,mark,markNode,cut_seam]
    · rw [show next (C.lev (Fin.last _)) = _ from C.next_tip]
      change C.project s v (C.node 0 _) = C.project s v (C.node 0 _)
      simp [extraCode,hv,mark,markNode]
  | cast j =>
    change _ ≠ oriented _ (C.old j) at hv
    change _ = C.new.word[C.old j].natAbs at hk hl
    simp only [ext_old,oriented_old] at hv
    rw [C.letter_old] at hk hl
    have hg : C.d.word[j].natAbs < C.d.strands := (C.valid.2 _ (List.getElem_mem j.isLt)).2
    let k' : Fin C.d.strands := ⟨k.val,by omega⟩
    let l' : Fin C.d.strands := ⟨l.val,by omega⟩
    have lift (t : Level C.d) (ht : t = j.castSucc ∨ t = j.succ) :
        C.project s v (C.lev t,k) = C.project s v (C.lev t,l) :=
      (C.project_old s v t k').trans ((congrArg Sum.inl (Quot.sound (CutEdge.across j k' l' hv hk hl t ht))).trans
        (C.project_old s v t l').symm)
    rcases hi with rfl | rfl
    · exact lift _ (Or.inl rfl)
    · rw [show next (C.lev j.castSucc) = _ from C.next_old j]
      exact lift _ (Or.inr rfl)

def projectCircle (s : Resolution C.d) (v : Bool) : Circle (C.extRes s v) → C.Code s v :=
  Quot.lift (C.project s v) (by
    rintro ⟨i,k⟩ ⟨t,l⟩ ⟨j,hj⟩
    rcases hj with ⟨hi,ht,hk,hv⟩ | ⟨hv,hk,hl,⟨hi,ht⟩ | ⟨hi,ht⟩⟩
    · have ht' : t = next j := Fin.ext ht
      change i = j at hi
      change k = l at hk
      subst i t l
      exact C.project_through s v j k hv
    · change i = j at hi
      change t = j at ht
      subst i t
      exact C.project_across s v j k l hv hk hl j (Or.inl rfl)
    · have hi' : i = next j := Fin.ext hi
      have ht' : t = next j := Fin.ext ht
      subst i t
      exact C.project_across s v j k l hv hk hl _ (Or.inr rfl))
def placed (s : Resolution C.d) (v : Bool) (i : Level C.d) (k : Fin C.new.strands) :=
  circleOf (C.extRes s v) (C.node i k)

theorem extra_constant (s : Resolution C.d) (v : Bool) (i : Level C.d) :
    C.placed s v 0 (Fin.last _) = C.placed s v i (Fin.last _) := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Crossing C.d := ⟨i,by omega⟩
    refine (ih (by omega)).trans ?_
    have hh := through_eq (C.extRes s v) (C.old j) (Fin.last _) (Or.inr (C.far_old j))
    rw [C.next_old] at hh
    exact hh

theorem tip_across (s : Resolution C.d) {v : Bool} (hv : v = false) (i : Level C.d)
    (hi : i = Fin.last _ ∨ i = 0) :
    C.placed s v i C.right.castSucc = C.placed s v i (Fin.last _) := by
  apply across_eq _ C.tip
  · simp [hv]
  · rw [C.letter_tip,C.active]; exact C.right_succ
  · rw [C.letter_tip,C.active]; rfl
  · rcases hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr C.next_tip.symm

theorem placed_seam (s : Resolution C.d) (v : Bool) (k : Fin C.d.strands) :
    C.placed s v (Fin.last _) k.castSucc = C.placed s v 0 k.castSucc := by
  by_cases hv : v = false ∧ k = C.right
  · rcases hv with ⟨rfl,rfl⟩
    exact (C.tip_across s rfl _ (Or.inl rfl)).trans ((C.extra_constant s false _).symm.trans
      (C.tip_across s rfl _ (Or.inr rfl)).symm)
  · have h := through_eq (C.extRes s v) C.tip k.castSucc (by simpa using (by cases v <;> simp_all : v = true ∨ k ≠ C.right))
    rw [C.next_tip] at h
    exact h

def embedCircle (s : Resolution C.d) (v : Bool) : CutCircle s → Circle (C.extRes s v) :=
  Quot.lift (fun p => C.placed s v p.1 p.2.castSucc) (by
    intro p q he
    cases he with
    | through j k hj =>
      have h := through_eq (C.extRes s v) (C.old j) k.castSucc (by simpa only [ext_old,oriented_old,at_old] using hj)
      rw [C.next_old] at h
      exact h
    | across j k l hv hk hl i hi =>
      apply across_eq _ (C.old j)
      · simpa only [ext_old,oriented_old] using hv
      · rw [C.letter_old]; exact hk
      · rw [C.letter_old]; exact hl
      · rcases hi with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (C.next_old j).symm
    | seam k => exact C.placed_seam s v k)

/-- In the horizontal smoothing the extra strand goes around the marked circle.
In the vertical smoothing it is a separate circle. -/
def chart (s : Resolution C.d) (v : Bool) : Circle (C.extRes s v) ≃ C.Code s v where
  toFun := C.projectCircle s v
  invFun := Sum.elim (C.embedCircle s v) (fun _ => C.placed s v 0 (Fin.last _))
  left_inv := by
    rintro ⟨j,k⟩
    obtain ⟨i,rfl⟩ := C.lev.surjective j
    induction k using Fin.lastCases with
    | cast k =>
      change Sum.elim _ _ (C.project s v (C.node i k.castSucc)) = _
      rw [C.project_old]; rfl
    | last =>
      change Sum.elim _ _ (C.project s v (C.node i (Fin.last _))) = _
      rw [C.project_last]
      cases v
      · exact (C.tip_across s rfl _ (Or.inr rfl)).trans (C.extra_constant s false i)
      · exact C.extra_constant s true i
  right_inv := by
    rintro (⟨i,k⟩ | ⟨u,hv⟩)
    · exact C.project_old s v i k
    · subst v; exact (C.project_last s true 0).trans rfl

@[simp] theorem chart_old (s : Resolution C.d) (v : Bool) (i : Level C.d) (k : Fin C.d.strands) :
    C.chart s v (C.placed s v i k.castSucc) = .inl (cut s (i,k)) := C.project_old s v i k
@[simp] theorem chart_last (s : Resolution C.d) (v : Bool) (i : Level C.d) :
    C.chart s v (C.placed s v i (Fin.last _)) = C.extraCode s v := C.project_last s v i

theorem inc_old (j : Crossing C.d) (i : Level C.d) (k : Fin C.d.strands) :
    incident (C.old j) (C.node i k.castSucc) ↔ cutIncident j (i,k) := by
  change (C.lev i = C.lev j.castSucc ∨ (C.lev i).val = (next (C.old j)).val) ∧ atCrossing (C.old j) k.castSucc ↔ _
  rw [C.next_old,← Fin.ext_iff,C.lev.injective.eq_iff,C.lev.injective.eq_iff,C.at_old]
  rfl

theorem inc_extra_far (j : Crossing C.d) (i : Level C.d) : ¬incident (C.old j) (C.node i (Fin.last _)) :=
  fun h => C.far_old j h.2

theorem inc_tip (i : Level C.d) (k : Fin C.new.strands) :
    incident C.tip (C.node i k) ↔ (i = Fin.last _ ∨ i = 0) ∧ atCrossing C.tip k := by
  change (C.lev i = C.lev (Fin.last _) ∨ (C.lev i).val = (next C.tip).val) ∧ atCrossing C.tip k ↔ _
  rw [C.next_tip,← Fin.ext_iff,C.lev.injective.eq_iff,C.lev.injective.eq_iff]

end Curl
end
end Submission.Obl.Piccirillo__leeRankStabilization
