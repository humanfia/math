import Submission.Obl.RankMinimalGraph.Core

namespace Submission.Obl.RankMinimalGraph

noncomputable section

variable {α G : Type} [Group G]

namespace Graph

def dartStart (H : Graph α) (d : H.E × Bool) : H.V := if d.2 then H.s d.1 else H.t d.1

def dartEnd (H : Graph α) (d : H.E × Bool) : H.V := if d.2 then H.t d.1 else H.s d.1

def dartWord (H : Graph α) (d : H.E × Bool) : List (α × Bool) :=
  if d.2 then H.word d.1 else inverseWord (H.word d.1)

def pathWord (H : Graph α) (P : List (H.E × Bool)) : List (α × Bool) :=
  (P.map H.dartWord).flatten

def Trace (H : Graph α) (a : H.V) (P : List (H.E × Bool)) (b : H.V) : Prop :=
  List.IsChain (fun u z : H.V × H.V => u.2 = z.1)
    ([(a,a)] ++ P.map (fun d => (H.dartStart d, H.dartEnd d)) ++ [(b,b)])

@[simp] theorem trace_nil (H : Graph α) (a b : H.V) : H.Trace a [] b ↔ a = b := by
  simp [Trace]

@[simp] theorem trace_cons (H : Graph α) (a b : H.V) (d : H.E × Bool)
    (P : List (H.E × Bool)) :
    H.Trace a (d :: P) b ↔ a = H.dartStart d ∧ H.Trace (H.dartEnd d) P b := by
  cases P <;> simp [Trace, List.isChain_cons_cons]

@[simp] theorem pathWord_nil (H : Graph α) : H.pathWord [] = [] := rfl

@[simp] theorem pathWord_cons (H : Graph α) (d : H.E × Bool) (P : List (H.E × Bool)) :
    H.pathWord (d :: P) = H.dartWord d ++ H.pathWord P := by simp [pathWord]

@[simp] theorem pathWord_append (H : Graph α) (P Q : List (H.E × Bool)) :
    H.pathWord (P ++ Q) = H.pathWord P ++ H.pathWord Q := by simp [pathWord]

@[simp] theorem dartWord_value (H : Graph α) (x : α → G) (d : H.E × Bool) :
    wordValue x (H.dartWord d) =
      if d.2 then wordValue x (H.word d.1) else (wordValue x (H.word d.1))⁻¹ := by
  cases d with | mk e b => cases b <;> simp [dartWord]

theorem Trace.append {H : Graph α} {a b c : H.V} {P Q : List (H.E × Bool)}
    (hP : H.Trace a P b) (hQ : H.Trace b Q c) : H.Trace a (P ++ Q) c := by
  induction P generalizing a with
  | nil => simp_all
  | cons d P ih =>
    obtain ⟨ha, hTail⟩ := (trace_cons ..).mp hP
    subst a
    exact (trace_cons ..).mpr ⟨rfl, ih hTail⟩

theorem trace_single_inverse {H : Graph α} (d : H.E × Bool) :
    H.Trace (H.dartEnd d) [(d.1, !d.2)] (H.dartStart d) := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [dartStart, dartEnd]

theorem Trace.inverse {H : Graph α} {a b : H.V} {P : List (H.E × Bool)}
    (hP : H.Trace a P b) : H.Trace b (inverseWord P) a := by
  induction P generalizing a with
  | nil => simp_all [inverseWord]
  | cons d P ih =>
    obtain ⟨ha, hTail⟩ := (trace_cons ..).mp hP
    subst a
    simpa [inverseWord] using (ih hTail).append (trace_single_inverse d)

@[simp] theorem pathWord_inverse_value (H : Graph α) (x : α → G)
    (P : List (H.E × Bool)) :
    wordValue x (H.pathWord (inverseWord P)) = (wordValue x (H.pathWord P))⁻¹ := by
  induction P with
  | nil => simp [inverseWord]
  | cons d P ih =>
    rw [show inverseWord (d :: P) = inverseWord P ++ [(d.1, !d.2)] by simp [inverseWord]]
    rw [pathWord_append, wordValue_append, ih]
    rcases d with ⟨e,b⟩
    cases b <;> simp [dartWord]

theorem Path.exists_trace {H : Graph α} {x : α → G} {a b : H.V} {g : G}
    (hP : H.Path x a b g) :
    ∃ P : List (H.E × Bool), H.Trace a P b ∧ wordValue x (H.pathWord P) = g := by
  induction hP with
  | refl a => exact ⟨[], by simp, by simp⟩
  | edge e => exact ⟨[(e,true)], by simp [dartStart, dartEnd], by simp [dartWord]⟩
  | symm P ih =>
    obtain ⟨L,hL,hVal⟩ := ih
    exact ⟨inverseWord L, hL.inverse, by simp [hVal]⟩
  | trans P Q ihP ihQ =>
    obtain ⟨L,hL,hLVal⟩ := ihP
    obtain ⟨M,hM,hMVal⟩ := ihQ
    exact ⟨L ++ M, hL.append hM, by simp [hLVal, hMVal]⟩

theorem Trace.path {H : Graph α} (x : α → G) {a b : H.V} {P : List (H.E × Bool)}
    (hP : H.Trace a P b) : H.Path x a b (wordValue x (H.pathWord P)) := by
  induction P generalizing a with
  | nil =>
    have : a = b := (trace_nil ..).mp hP
    subst b
    simpa using Path.refl (H := H) (x := x) a
  | cons d P ih =>
    obtain ⟨ha, hTail⟩ := (trace_cons ..).mp hP
    subst a
    have hd : H.Path x (H.dartStart d) (H.dartEnd d) (wordValue x (H.dartWord d)) := by
      rcases d with ⟨e,b⟩
      cases b
      · simpa [dartStart, dartEnd, dartWord] using (Path.edge (H := H) (x := x) e).symm
      · simpa [dartStart, dartEnd, dartWord] using Path.edge (H := H) (x := x) e
    simpa using hd.trans (ih hTail)

theorem connected_iff_eqvGen (H : Graph α) (x : α → G) : H.Connected x ↔
    ∀ a b : H.V, Relation.EqvGen (fun u z => ∃ e : H.E, H.s e = u ∧ H.t e = z) a b := by
  constructor
  · intro hc a b
    obtain ⟨g,P⟩ := hc a b
    induction P with
    | refl a => exact Relation.EqvGen.refl a
    | edge e => exact Relation.EqvGen.rel _ _ ⟨e,rfl,rfl⟩
    | symm P ih => exact Relation.EqvGen.symm _ _ ih
    | trans P Q ihP ihQ => exact Relation.EqvGen.trans _ _ _ ihP ihQ
  · intro hc a b
    induction hc a b with
    | rel a b hab =>
      obtain ⟨e,rfl,rfl⟩ := hab
      exact ⟨_, Path.edge e⟩
    | refl a => exact ⟨_, Path.refl a⟩
    | symm a b h ih =>
      obtain ⟨g,P⟩ := ih
      exact ⟨_, P.symm⟩
    | trans a b c h h' ih ih' =>
      obtain ⟨g,P⟩ := ih
      obtain ⟨g',P'⟩ := ih'
      exact ⟨_, P.trans P'⟩

end Graph
end
end Submission.Obl.RankMinimalGraph
