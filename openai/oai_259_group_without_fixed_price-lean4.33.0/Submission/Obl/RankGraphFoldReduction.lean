import Mathlib
import ChallengeDeps

/-!
# Shortest loops and the slide/fold reduction

Original proof developed for o009 in x0042, then offered for its exact folding
child o020. Empty-labelled competitor arcs implement the fold without changing
the vertex or edge counts.
-/


set_option autoImplicit false

namespace Submission.Obl.RankGraphFoldReduction

abbrev Letter (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (Letter n)
abbrev Dart (m : ℕ) := Fin m × Bool

def evaluate {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (W : Word n) : G :=
  (W.map (fun d => if d.2 then x d.1 else (x d.1)⁻¹)).prod

def inverseWord {n : ℕ} (W : Word n) : Word n :=
  W.reverse.map (fun d => (d.1, !d.2))

def exterior {n : ℕ} (A : Finset (Fin n)) (W : Word n) : Word n :=
  W.filter (fun d => decide (d.1 ∉ A))

def isWalk {v m : ℕ} (s t : Fin m → Fin v) (P : List (Dart m))
    (a b : Fin v) : Prop :=
  List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1)
    ([(a, a)] ++ P.map (fun d => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++
      [(b, b)])

def readWalk {n m : ℕ} (w : Fin m → Word n) (P : List (Dart m)) : Word n :=
  (P.map (fun d => if d.2 then w d.1 else inverseWord (w d.1))).flatten

def readLetters {n m : ℕ} (l : Fin m → Letter n) (P : List (Dart m)) : Word n :=
  readWalk (fun e => [l e]) P

def graphConnected {v m : ℕ} (s t : Fin m → Fin v) : Prop :=
  ∀ a b : Fin v,
    Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b

def graphCost {n m : ℕ} (w : Fin m → Word n) : ℕ :=
  (List.ofFn (fun e => (w e).length)).sum

def admissible {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ) {v m : ℕ}
    (s t : Fin m → Fin v) (w : Fin m → Word n) (p : Fin v) : Prop :=
  graphConnected s t ∧ m + 1 ≤ v + k ∧
    ∀ g : G, ∃ P : List (Dart m), isWalk s t P p p ∧ evaluate x (readWalk w P) = g

def minimumGraph {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ)
    {m : ℕ} (w : Fin m → Word n) : Prop :=
  ∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
    admissible x k s₂ t₂ w₂ p₂ → graphCost w ≤ graphCost w₂

def unitAdmissible {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ)
    {v m : ℕ} (s t : Fin m → Fin v) (l : Fin m → Letter n) (p : Fin v) : Prop :=
  admissible x k s t (fun e => [l e]) p

def minimumCost {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k c : ℕ) : Prop :=
  ∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
    admissible x k s₂ t₂ w₂ p₂ → c ≤ graphCost w₂

def linearlyReduced {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (A : Finset (Fin n)) (W : Word n) : Prop :=
  ∀ (before inside after : Word n) (u : Fin n) (b : Bool),
    W = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A →
      (∀ d ∈ inside, d.1 ∈ A) → evaluate x inside ≠ 1

def nonbacktracking {m : ℕ} (P : List (Dart m)) : Prop :=
  List.IsChain (fun d e : Dart m => d ≠ (e.1, !e.2)) P

def foldReductionContract : Prop :=
  ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ)
    (s t : Fin m → Fin v) (l : Fin m → Letter n) (p : Fin v)
    (A : Finset (Fin n)) (g : G),
    unitAdmissible x k s t l p → minimumCost x k m →
    ∃ P : List (Dart m), isWalk s t P p p ∧ evaluate x (readLetters l P) = g ∧
      nonbacktracking P ∧ linearlyReduced x A (readLetters l P)


end Submission.Obl.RankGraphFoldReduction


set_option autoImplicit false

namespace Submission.Obl.RankGraphFoldReduction.Core

abbrev Letter (α : Type*) := α × Bool
abbrev Word (α : Type*) := List (Letter α)

def flip {α : Type*} (d : Letter α) : Letter α := (d.1, !d.2)

def inverseWord {α : Type*} (W : Word α) : Word α := W.reverse.map flip

def evaluate {α G : Type*} [Group G] (x : α → G) (W : Word α) : G :=
  (W.map (fun d => if d.2 then x d.1 else (x d.1)⁻¹)).prod

def source {V E : Type*} (s t : E → V) (d : Letter E) : V :=
  if d.2 then s d.1 else t d.1

def target {V E : Type*} (s t : E → V) (d : Letter E) : V :=
  if d.2 then t d.1 else s d.1

def orientedWord {E α : Type*} (w : E → Word α) (d : Letter E) : Word α :=
  if d.2 then w d.1 else inverseWord (w d.1)

def readWalk {E α : Type*} (w : E → Word α) (P : Word E) : Word α :=
  (P.map (orientedWord w)).flatten

/-- A recursive form of the chain predicate in the frozen statement. -/
def Walk {V E : Type*} (s t : E → V) : Word E → V → V → Prop
  | [], a, b => a = b
  | d :: P, a, b => a = source s t d ∧ Walk s t P (target s t d) b

def Connected {V E : Type*} (s t : E → V) : Prop :=
  ∀ a b : V, Relation.EqvGen (fun u z => ∃ e : E, s e = u ∧ t e = z) a b

def ValuePath {V E α G : Type*} [Group G] (x : α → G)
    (s t : E → V) (w : E → Word α) (a b : V) (g : G) : Prop :=
  ∃ P : Word E, Walk s t P a b ∧ evaluate x (readWalk w P) = g

def cost {E α : Type*} [Fintype E] (w : E → Word α) : ℕ :=
  ∑ e, (w e).length

def Admissible {V E α G : Type*} [Group G] [Fintype V] [Fintype E]
    (x : α → G) (k : ℕ) (s t : E → V) (w : E → Word α) (p : V) : Prop :=
  Connected s t ∧ Fintype.card E + 1 ≤ Fintype.card V + k ∧
    ∀ g : G, ValuePath x s t w p p g

def Minimum {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k C : ℕ) : Prop :=
  ∀ (v m : ℕ) (s t : Fin m → Fin v) (w : Fin m → Word (Fin n)) (p : Fin v),
    Admissible x k s t w p → C ≤ cost w

def exterior {α : Type*} [DecidableEq α] (A : Finset α) (W : Word α) : Word α :=
  W.filter (fun d => decide (d.1 ∉ A))

def LinearlyReduced {α G : Type*} [Group G] (x : α → G)
    (A : Finset α) (W : Word α) : Prop :=
  ∀ (before inside after : Word α) (u : α) (b : Bool),
    W = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A →
    (∀ d ∈ inside, d.1 ∈ A) → evaluate x inside ≠ 1

def ShortSegment {α G : Type*} [Group G] [DecidableEq α]
    (x : α → G) (A : Finset α) (W : Word α) : Prop :=
  ∃ pre Q post z : Word α, W = pre ++ Q ++ post ∧
    88 ≤ (exterior A Q).length ∧ ((exterior A Q).map Prod.fst).Nodup ∧
    (∀ d : Letter α, Q.head? = some d → d.1 ∉ A) ∧
    (∀ d : Letter α, Q.getLast? = some d → d.1 ∉ A) ∧
    1 ≤ z.length ∧ z.length ≤ 12 ∧ evaluate x z = evaluate x Q

end Submission.Obl.RankGraphFoldReduction.Core


set_option autoImplicit false

namespace Submission.Obl.RankGraphFoldReduction.Core

variable {α V E G : Type*} [Group G]

@[simp] theorem flip_flip (d : Letter α) : flip (flip d) = d := by
  rcases d with ⟨a, b⟩
  cases b <;> rfl

@[simp] theorem inverseWord_nil : inverseWord ([] : Word α) = [] := rfl

@[simp] theorem inverseWord_cons (d : Letter α) (W : Word α) :
    inverseWord (d :: W) = inverseWord W ++ [flip d] := by
  simp [inverseWord]

@[simp] theorem inverseWord_append (U W : Word α) :
    inverseWord (U ++ W) = inverseWord W ++ inverseWord U := by
  simp [inverseWord]

@[simp] theorem inverseWord_inverseWord (W : Word α) :
    inverseWord (inverseWord W) = W := by
  simp [inverseWord, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem evaluate_nil (x : α → G) : evaluate x [] = 1 := rfl

@[simp] theorem evaluate_append (x : α → G) (U W : Word α) :
    evaluate x (U ++ W) = evaluate x U * evaluate x W := by
  simp [evaluate]

@[simp] theorem evaluate_singleton (x : α → G) (d : Letter α) :
    evaluate x [d] = if d.2 then x d.1 else (x d.1)⁻¹ := by
  simp [evaluate]

@[simp] theorem evaluate_flip (x : α → G) (d : Letter α) :
    evaluate x [flip d] = (evaluate x [d])⁻¹ := by
  rcases d with ⟨a, b⟩
  cases b <;> simp [flip]

@[simp] theorem evaluate_inverseWord (x : α → G) (W : Word α) :
    evaluate x (inverseWord W) = (evaluate x W)⁻¹ := by
  induction W with
  | nil => simp
  | cons d W ih =>
      rw [inverseWord_cons, evaluate_append, ih, evaluate_flip]
      rcases d with ⟨a, b⟩
      cases b <;> simp [evaluate]

@[simp] theorem source_flip (s t : E → V) (d : Letter E) :
    source s t (flip d) = target s t d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

@[simp] theorem target_flip (s t : E → V) (d : Letter E) :
    target s t (flip d) = source s t d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

@[simp] theorem orientedWord_flip (w : E → Word α) (d : Letter E) :
    orientedWord w (flip d) = inverseWord (orientedWord w d) := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [orientedWord, flip]

@[simp] theorem readWalk_nil (w : E → Word α) : readWalk w [] = [] := rfl

@[simp] theorem readWalk_cons (w : E → Word α) (d : Letter E) (P : Word E) :
    readWalk w (d :: P) = orientedWord w d ++ readWalk w P := rfl

@[simp] theorem readWalk_append (w : E → Word α) (P R : Word E) :
    readWalk w (P ++ R) = readWalk w P ++ readWalk w R := by
  simp [readWalk]

@[simp] theorem readWalk_inverseWord (w : E → Word α) (P : Word E) :
    readWalk w (inverseWord P) = inverseWord (readWalk w P) := by
  induction P with
  | nil => simp
  | cons d P ih => simp [ih]

@[simp] theorem walk_nil (s t : E → V) (a b : V) : Walk s t [] a b ↔ a = b := Iff.rfl

@[simp] theorem walk_cons (s t : E → V) (d : Letter E) (P : Word E) (a b : V) :
    Walk s t (d :: P) a b ↔ a = source s t d ∧ Walk s t P (target s t d) b := Iff.rfl

theorem walk_append_iff (s t : E → V) (P R : Word E) (a b : V) :
    Walk s t (P ++ R) a b ↔ ∃ c, Walk s t P a c ∧ Walk s t R c b := by
  induction P generalizing a with
  | nil => simp
  | cons d P ih => simp only [List.cons_append, walk_cons, ih]; aesop

theorem Walk.append {s t : E → V} {P R : Word E} {a b c : V}
    (hP : Walk s t P a b) (hR : Walk s t R b c) : Walk s t (P ++ R) a c :=
  (walk_append_iff s t P R a c).mpr ⟨b, hP, hR⟩

theorem Walk.reverse {s t : E → V} {P : Word E} {a b : V}
    (hP : Walk s t P a b) : Walk s t (inverseWord P) b a := by
  induction P generalizing a with
  | nil => exact hP.symm
  | cons d P ih =>
      rcases hP with ⟨rfl, hP⟩
      rw [inverseWord_cons]
      apply (ih hP).append
      simp

theorem Walk.single (s t : E → V) (d : Letter E) :
    Walk s t [d] (source s t d) (target s t d) := by simp

theorem walk_iff_chain (s t : E → V) (P : Word E) (a b : V) :
    Walk s t P a b ↔ List.IsChain (fun u z : V × V => u.2 = z.1)
      ([(a, a)] ++ P.map (fun d => (source s t d, target s t d)) ++ [(b, b)]) := by
  induction P generalizing a with
  | nil => simp
  | cons d P ih =>
      simp only [List.map_cons, List.cons_append, List.nil_append]
      rw [List.isChain_cons_cons]
      simpa [walk_cons, ih] using
        (show (a = source s t d ∧ Walk s t P (target s t d) b) ↔
          a = source s t d ∧ List.IsChain (fun u z : V × V => u.2 = z.1)
            ((source s t d, target s t d) ::
              P.map (fun d => (source s t d, target s t d)) ++ [(b, b)]) from by
          rw [ih]
          cases P <;> simp [List.isChain_cons_cons])

theorem ValuePath.refl (x : α → G) (s t : E → V) (w : E → Word α) (a : V) :
    ValuePath x s t w a a 1 := ⟨[], rfl, rfl⟩

theorem ValuePath.single (x : α → G) (s t : E → V) (w : E → Word α)
    (e : E) : ValuePath x s t w (s e) (t e) (evaluate x (w e)) :=
  ⟨[(e, true)], by simp [source, target], by simp [orientedWord]⟩

theorem ValuePath.trans {x : α → G} {s t : E → V} {w : E → Word α}
    {a b c : V} {g h : G} (hP : ValuePath x s t w a b g)
    (hR : ValuePath x s t w b c h) : ValuePath x s t w a c (g * h) := by
  rcases hP with ⟨P, hP, rfl⟩
  rcases hR with ⟨R, hR, rfl⟩
  exact ⟨P ++ R, hP.append hR, by simp⟩

theorem ValuePath.symm {x : α → G} {s t : E → V} {w : E → Word α}
    {a b : V} {g : G} (hP : ValuePath x s t w a b g) :
    ValuePath x s t w b a g⁻¹ := by
  rcases hP with ⟨P, hP, rfl⟩
  exact ⟨inverseWord P, hP.reverse, by simp⟩

theorem Walk.connected {s t : E → V} {P : Word E} {a b : V}
    (hP : Walk s t P a b) :
    Relation.EqvGen (fun u z => ∃ e : E, s e = u ∧ t e = z) a b := by
  induction P generalizing a with
  | nil => subst b; exact Relation.EqvGen.refl _
  | cons d P ih =>
      rcases hP with ⟨rfl, hP⟩
      apply Relation.EqvGen.trans _ _ _ ?_ (ih hP)
      rcases d with ⟨e, b⟩
      cases b
      · exact (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩).symm
      · exact Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩

theorem connected_iff_walk (s t : E → V) :
    Connected s t ↔ ∀ a b : V, ∃ P : Word E, Walk s t P a b := by
  constructor
  · intro h a b
    have hab := h a b
    induction hab with
    | rel a b h =>
        rcases h with ⟨e, rfl, rfl⟩
        exact ⟨[(e, true)], by simp [source, target]⟩
    | refl a => exact ⟨[], rfl⟩
    | symm a b _ ih => rcases ih with ⟨P, hP⟩; exact ⟨inverseWord P, hP.reverse⟩
    | trans a b c _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨P, hP⟩
        rcases ih₂ with ⟨R, hR⟩
        exact ⟨P ++ R, hP.append hR⟩
  · intro h a b
    rcases h a b with ⟨P, hP⟩
    exact hP.connected

end Submission.Obl.RankGraphFoldReduction.Core


set_option autoImplicit false

namespace Submission.Obl.RankGraphFoldReduction.Core

variable {α G V E V' E' : Type*} [Group G]

theorem ValuePath.map {x : α → G} {s t : E → V} {w : E → Word α}
    {s' t' : E' → V'} {w' : E' → Word α} (f : V → V')
    (hEdge : ∀ e : E, ValuePath x s' t' w' (f (s e)) (f (t e)) (evaluate x (w e)))
    {a b : V} {g : G} (h : ValuePath x s t w a b g) :
    ValuePath x s' t' w' (f a) (f b) g := by
  rcases h with ⟨P, hP, rfl⟩
  induction P generalizing a with
  | nil =>
      subst b
      exact ValuePath.refl x s' t' w' (f a)
  | cons d P ih =>
      rcases hP with ⟨rfl, hP⟩
      have hd : ValuePath x s' t' w' (f (source s t d)) (f (target s t d))
          (evaluate x (orientedWord w d)) := by
        rcases d with ⟨e, b⟩
        cases b
        · simpa [source, target, orientedWord] using (hEdge e).symm
        · exact hEdge e
      simpa using hd.trans (ih hP)

theorem Connected.map {s t : E → V} {s' t' : E' → V'} (h : Connected s t)
    (f : V → V') (hf : Function.Surjective f)
    (hEdge : ∀ e : E, Relation.EqvGen (fun u z => ∃ e' : E', s' e' = u ∧ t' e' = z)
      (f (s e)) (f (t e))) : Connected s' t' := by
  intro a' b'
  obtain ⟨a, rfl⟩ := hf a'
  obtain ⟨b, rfl⟩ := hf b'
  have hab := h a b
  induction hab with
  | rel a b hab => rcases hab with ⟨e, rfl, rfl⟩; exact hEdge e
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem Admissible.map [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    {x : α → G} {k : ℕ} {s t : E → V} {w : E → Word α} {p : V}
    {s' t' : E' → V'} {w' : E' → Word α} (h : Admissible x k s t w p)
    (f : V → V') (hf : Function.Surjective f)
    (hRank : Fintype.card E' + 1 ≤ Fintype.card V' + k)
    (hEdge : ∀ e : E, ValuePath x s' t' w' (f (s e)) (f (t e)) (evaluate x (w e))) :
    Admissible x k s' t' w' (f p) := by
  refine ⟨h.1.map f hf (fun e => (hEdge e).choose_spec.1.connected), hRank, ?_⟩
  intro g
  exact (h.2.2 g).map f hEdge

theorem Minimum.le {n : ℕ} {G : Type} [Group G] {x : Fin n → G} {k C : ℕ}
    (hmin : Minimum x k C) [Fintype V] [Fintype E]
    {s t : E → V} {w : E → Word (Fin n)} {p : V}
    (hadm : Admissible x k s t w p) : C ≤ cost w := by
  classical
  let ev := Fintype.equivFin V
  let ee := Fintype.equivFin E
  let s' : Fin (Fintype.card E) → Fin (Fintype.card V) := fun e => ev (s (ee.symm e))
  let t' : Fin (Fintype.card E) → Fin (Fintype.card V) := fun e => ev (t (ee.symm e))
  let w' : Fin (Fintype.card E) → Word (Fin n) := fun e => w (ee.symm e)
  have hadm' : Admissible x k s' t' w' (ev p) := by
    apply hadm.map ev ev.surjective
    · simpa using hadm.2.1
    · intro e
      simpa [s', t', w'] using ValuePath.single x s' t' w' (ee e)
  have hc : cost w' = cost w := by
    exact Equiv.sum_comp ee.symm (fun e => (w e).length)
  rw [← hc]
  exact hmin _ _ s' t' w' (ev p) hadm'

theorem cost_update [Fintype E] [DecidableEq E] (w : E → Word α) (e : E) (z : Word α) :
    cost (Function.update w e z) + (w e).length = cost w + z.length := by
  classical
  simp only [cost]
  have h := Finset.sum_erase_add Finset.univ (fun a : E => (w a).length)
    (Finset.mem_univ e)
  have hu : (fun a => ((Function.update w e z) a).length) =
      Function.update (fun a => (w a).length) e z.length := by
    funext a
    by_cases h : a = e <;> simp [h]
  rw [hu, Finset.sum_update_of_mem (Finset.mem_univ e), Finset.sdiff_singleton_eq_erase]
  omega

end Submission.Obl.RankGraphFoldReduction.Core


set_option autoImplicit false

namespace Submission.Obl.RankGraphFoldReduction.Core

variable {α V E G : Type*} [Group G]

@[simp] theorem length_inverseWord (W : Word α) : (inverseWord W).length = W.length := by
  simp [inverseWord]

def Avoids (e : E) (P : Word E) : Prop := ∀ d ∈ P, d.1 ≠ e

@[simp] theorem avoids_append (e : E) (P R : Word E) :
    Avoids e (P ++ R) ↔ Avoids e P ∧ Avoids e R := by
  simp only [Avoids, List.mem_append, or_imp, forall_and]

@[simp] theorem avoids_inverseWord (e : E) (P : Word E) :
    Avoids e (inverseWord P) ↔ Avoids e P := by
  constructor
  · intro h d hd
    exact h (flip d) (List.mem_map.mpr ⟨d, List.mem_reverse.mpr hd, rfl⟩)
  · intro h d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd
    exact h f (List.mem_reverse.mp hf)

theorem Walk.update [DecidableEq E] {s t : E → V} {P : Word E} {a b : V}
    (h : Walk s t P a b) {e : E} (havoid : Avoids e P) (a' b' : V) :
    Walk (Function.update s e a') (Function.update t e b') P a b := by
  induction P generalizing a with
  | nil => exact h
  | cons d P ih =>
      rcases h with ⟨ha, hP⟩
      have hd : d.1 ≠ e := havoid d (by simp)
      have ht : target (Function.update s e a') (Function.update t e b') d =
          target s t d := by simp [target, hd]
      rw [walk_cons, ht]
      exact ⟨by simpa [source, hd] using ha,
        ih hP (fun d hd => havoid d (by simp [hd]))⟩

theorem readWalk_update [DecidableEq E] (w : E → Word α) {P : Word E} {e : E}
    (havoid : Avoids e P) (z : Word α) :
    readWalk (Function.update w e z) P = readWalk w P := by
  induction P with
  | nil => rfl
  | cons d P ih =>
      have hd : d.1 ≠ e := havoid d (by simp)
      simp only [readWalk_cons]
      rw [show orientedWord (Function.update w e z) d = orientedWord w d by
        simp [orientedWord, hd]]
      rw [ih (fun d hd => havoid d (by simp [hd]))]

/-- Sliding an arc along two avoiding paths is an admissible change of marking.
The new arc joins the outer endpoints and carries the value of their concatenation. -/
theorem replacement_admissible [Fintype V] [Fintype E] [DecidableEq E]
    {x : α → G} {k : ℕ} {s t : E → V} {w : E → Word α} {p : V}
    (hadm : Admissible x k s t w p) (e : E) (a b : V) (P R : Word E) (z : Word α)
    (hP : Walk s t P a (s e)) (hR : Walk s t R (t e) b)
    (haP : Avoids e P) (haR : Avoids e R)
    (hz : evaluate x z = evaluate x (readWalk w P) * evaluate x (w e) *
      evaluate x (readWalk w R)) :
    Admissible x k (Function.update s e a) (Function.update t e b)
      (Function.update w e z) p := by
  let s' := Function.update s e a
  let t' := Function.update t e b
  let w' := Function.update w e z
  have hp : ValuePath x s' t' w' a (s e) (evaluate x (readWalk w P)) := by
    refine ⟨P, hP.update haP a b, ?_⟩
    rw [readWalk_update w haP z]
  have hr : ValuePath x s' t' w' (t e) b (evaluate x (readWalk w R)) := by
    refine ⟨R, hR.update haR a b, ?_⟩
    rw [readWalk_update w haR z]
  have he : ValuePath x s' t' w' a b (evaluate x z) := by
    simpa [s', t', w'] using ValuePath.single x s' t' w' e
  apply hadm.map id Function.surjective_id hadm.2.1
  intro f
  by_cases hfe : f = e
  · subst f
    have hh := (hp.symm.trans he).trans hr.symm
    simpa only [id_eq, hz, inv_mul_cancel_left, mul_assoc, mul_inv_cancel, mul_one] using hh
  · simpa [s', t', w', hfe] using ValuePath.single x s' t' w' f

theorem Minimum.replacement_bound {n : ℕ} {G : Type} [Group G]
    [Fintype V] [Fintype E] [DecidableEq E] {x : Fin n → G} {k : ℕ}
    {s t : E → V} {w : E → Word (Fin n)} {p : V}
    (hmin : Minimum x k (cost w)) (hadm : Admissible x k s t w p)
    (e : E) (a b : V) (P R : Word E) (z : Word (Fin n))
    (hP : Walk s t P a (s e)) (hR : Walk s t R (t e) b)
    (haP : Avoids e P) (haR : Avoids e R)
    (hz : evaluate x z = evaluate x (readWalk w P) * evaluate x (w e) *
      evaluate x (readWalk w R)) : (w e).length ≤ z.length := by
  have hnew := replacement_admissible hadm e a b P R z hP hR haP haR hz
  have hle := hmin.le hnew
  have hcost := cost_update w e z
  omega

theorem Minimum.oriented_replacement_bound {n : ℕ} {G : Type} [Group G]
    [Fintype V] [Fintype E] [DecidableEq E] {x : Fin n → G} {k : ℕ}
    {s t : E → V} {w : E → Word (Fin n)} {p : V}
    (hmin : Minimum x k (cost w)) (hadm : Admissible x k s t w p)
    (d : Letter E) (a b : V) (P R : Word E) (z : Word (Fin n))
    (hP : Walk s t P a (source s t d)) (hR : Walk s t R (target s t d) b)
    (haP : Avoids d.1 P) (haR : Avoids d.1 R)
    (hz : evaluate x z = evaluate x (readWalk w P) * evaluate x (orientedWord w d) *
      evaluate x (readWalk w R)) : (w d.1).length ≤ z.length := by
  rcases d with ⟨e, c⟩
  cases c
  · have hz' : evaluate x (inverseWord z) =
        evaluate x (readWalk w (inverseWord R)) * evaluate x (w e) *
          evaluate x (readWalk w (inverseWord P)) := by
      simp only [evaluate_inverseWord, readWalk_inverseWord]
      rw [hz]
      simp [orientedWord, mul_assoc]
    have h := hmin.replacement_bound hadm e b a (inverseWord R) (inverseWord P)
      (inverseWord z) hR.reverse hP.reverse
      ((avoids_inverseWord e R).mpr haR) ((avoids_inverseWord e P).mpr haP) hz'
    simpa using h
  · exact hmin.replacement_bound hadm e a b P R z hP hR haP haR hz

end Submission.Obl.RankGraphFoldReduction.Core


set_option autoImplicit false

namespace Submission.Obl.RankGraphFoldReduction.Core

variable {α V E G : Type*} [Group G]

def orientedLetter (lab : E → Letter α) (d : Letter E) : Letter α :=
  if d.2 then lab d.1 else flip (lab d.1)

@[simp] theorem orientedLetter_fst (lab : E → Letter α) (d : Letter E) :
    (orientedLetter lab d).1 = (lab d.1).1 := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

@[simp] theorem orientedLetter_flip (lab : E → Letter α) (d : Letter E) :
    orientedLetter lab (flip d) = flip (orientedLetter lab d) := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [orientedLetter, flip]

@[simp] theorem orientedWord_unit (lab : E → Letter α) (d : Letter E) :
    orientedWord (fun e => [lab e]) d = [orientedLetter lab d] := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

@[simp] theorem readWalk_unit (lab : E → Letter α) (P : Word E) :
    readWalk (fun e => [lab e]) P = P.map (orientedLetter lab) := by
  induction P with
  | nil => rfl
  | cons d P ih => simp [ih]

@[simp] theorem cost_unit [Fintype E] (lab : E → Letter α) :
    cost (fun e => [lab e]) = Fintype.card E := by simp [cost]

theorem orientedLetter_inverse_same_edge (lab : E → Letter α) (d f : Letter E)
    (he : d.1 = f.1) (hl : orientedLetter lab f = flip (orientedLetter lab d)) :
    f = flip d := by
  rcases d with ⟨e, b⟩
  rcases f with ⟨f, c⟩
  dsimp at he
  subst f
  cases b <;> cases c <;> cases h : (lab e).2 <;>
    simp_all [orientedLetter, flip, Prod.ext_iff]

def Shortest {V E α G : Type*} [Group G] (x : α → G) (s t : E → V)
    (w : E → Word α) (P : Word E) (a b : V) : Prop :=
  Walk s t P a b ∧ ∀ R : Word E, Walk s t R a b →
    evaluate x (readWalk w R) = evaluate x (readWalk w P) → P.length ≤ R.length

theorem exists_shortest {x : α → G} {s t : E → V} {w : E → Word α}
    {a b : V} {g : G} (h : ValuePath x s t w a b g) :
    ∃ P : Word E, Shortest x s t w P a b ∧ evaluate x (readWalk w P) = g := by
  classical
  have hex : ∃ L : ℕ, ∃ P : Word E,
      Walk s t P a b ∧ evaluate x (readWalk w P) = g ∧ P.length = L := by
    rcases h with ⟨P, hP, hv⟩
    exact ⟨P.length, P, hP, hv, rfl⟩
  obtain ⟨P, hP, hv, hlen⟩ := Nat.find_spec hex
  refine ⟨P, ⟨hP, ?_⟩, hv⟩
  intro R hR hval
  rw [hlen]
  exact Nat.find_min' hex ⟨R, hR, hval.trans hv, rfl⟩

theorem Shortest.nonbacktracking {x : α → G} {s t : E → V} {w : E → Word α}
    {a b : V} {P : Word E} (hshort : Shortest x s t w P a b) :
    List.IsChain (fun d f : Letter E => d ≠ flip f) P := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro d f pre post heq hdf
  subst P
  have hf : f = flip d := by rw [hdf, flip_flip]
  obtain ⟨c, hpre, hrest⟩ := (walk_append_iff s t pre _ a b).mp hshort.1
  rcases hrest with ⟨rfl, _, hpost⟩
  have hnew : Walk s t (pre ++ post) a b := by
    apply hpre.append
    simpa only [hf, target_flip] using hpost
  have hval : evaluate x (readWalk w (pre ++ post)) =
      evaluate x (readWalk w (pre ++ d :: f :: post)) := by
    simp only [readWalk_append, readWalk_cons, evaluate_append, hf,
      orientedWord_flip, evaluate_inverseWord]
    group
  have hlen := hshort.2 (pre ++ post) hnew hval
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- The slide/fold step for a shortest loop, using an empty arc as the folded
competitor so that vertex and arc counts remain unchanged. -/
theorem shortest_unit_linearlyReduced {n : ℕ} {G : Type} [Group G]
    [Fintype V] [Fintype E] [DecidableEq E]
    {x : Fin n → G} {k : ℕ} {s t : E → V} (lab : E → Letter (Fin n)) {p : V}
    (hmin : Minimum x k (Fintype.card E))
    (hadm : Admissible x k s t (fun e => [lab e]) p)
    (A : Finset (Fin n)) {P : Word E}
    (hshort : Shortest x s t (fun e => [lab e]) P p p) :
    LinearlyReduced x A (readWalk (fun e => [lab e]) P) := by
  intro before inside after u b heq hu hinside htrivial
  simp only [readWalk_unit, List.append_assoc, List.singleton_append] at heq
  obtain ⟨pre, rest, rfl, hpre, hrest⟩ := List.map_eq_append_iff.mp heq
  obtain ⟨d, tail, rfl, hd, htail⟩ := List.map_eq_cons_iff.mp hrest
  obtain ⟨mid, suf, rfl, hmid, hsuf⟩ := List.map_eq_append_iff.mp htail
  obtain ⟨f, post, rfl, hf, hpost⟩ := List.map_eq_cons_iff.mp hsuf
  obtain ⟨a, hwalkpre, hwalkrest⟩ := (walk_append_iff s t pre _ p p).mp hshort.1
  rcases hwalkrest with ⟨rfl, hwalkrest⟩
  obtain ⟨c, hwalkmid, hwalkrest⟩ := (walk_append_iff s t mid _ _ p).mp hwalkrest
  rcases hwalkrest with ⟨rfl, hwalkpost⟩
  have hmidval : evaluate x (readWalk (fun e => [lab e]) mid) = 1 := by
    simpa only [readWalk_unit, hmid] using htrivial
  have hfindex : (lab f.1).1 = u := by
    simpa only [orientedLetter_fst] using congrArg Prod.fst hf
  have havoid : Avoids f.1 mid := by
    intro c hc hcf
    have hcA := hinside (orientedLetter lab c) (by
      rw [← hmid]
      exact List.mem_map_of_mem hc)
    simp only [orientedLetter_fst] at hcA
    rw [hcf, hfindex] at hcA
    exact hu hcA
  have hlabel : orientedLetter lab f = flip (orientedLetter lab d) := by
    rw [hd, hf]
    rfl
  by_cases hef : d.1 = f.1
  · have hfd := orientedLetter_inverse_same_edge lab d f hef hlabel
    have hnew : Walk s t (pre ++ post) p p := by
      apply hwalkpre.append
      simpa only [hfd, target_flip] using hwalkpost
    have hval : evaluate x (readWalk (fun e => [lab e]) (pre ++ post)) =
        evaluate x (readWalk (fun e => [lab e]) (pre ++ d :: (mid ++ f :: post))) := by
      simp only [readWalk_append, readWalk_cons, evaluate_append, hmidval,
        hfd, orientedWord_flip, evaluate_inverseWord]
      group
    have hlen := hshort.2 (pre ++ post) hnew hval
    simp only [List.length_append, List.length_cons] at hlen
    omega
  · have hmin' : Minimum x k (cost fun e => [lab e]) := by simpa only [cost_unit] using hmin
    have hbound := hmin'.oriented_replacement_bound hadm f
      (source s t d) (target s t f) (d :: mid) [] []
      (by exact ⟨rfl, hwalkmid⟩) rfl
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hef
        · exact havoid c hc)
      (by simp [Avoids])
      (by
        simp only [readWalk_cons, evaluate_append, hmidval, mul_one,
          readWalk_nil, evaluate_nil, orientedWord_unit, hlabel, evaluate_flip]
        simp)
    simpa using hbound

theorem exists_reduced_unit_loop {n : ℕ} {G : Type} [Group G]
    [Fintype V] [Fintype E] [DecidableEq E]
    {x : Fin n → G} {k : ℕ} {s t : E → V} (lab : E → Letter (Fin n)) {p : V}
    (hmin : Minimum x k (Fintype.card E))
    (hadm : Admissible x k s t (fun e => [lab e]) p)
    (A : Finset (Fin n)) (g : G) :
    ∃ P : Word E, Shortest x s t (fun e => [lab e]) P p p ∧
      evaluate x (readWalk (fun e => [lab e]) P) = g ∧
      LinearlyReduced x A (readWalk (fun e => [lab e]) P) := by
  obtain ⟨P, hP, hval⟩ := exists_shortest (hadm.2.2 g)
  exact ⟨P, hP, hval, shortest_unit_linearlyReduced lab hmin hadm A hP⟩

end Submission.Obl.RankGraphFoldReduction.Core


set_option autoImplicit false

namespace Submission.Obl.RankGraphFoldReduction

theorem isWalk_iff_core {v m : ℕ} (s t : Fin m → Fin v) (P : List (Dart m))
    (a b : Fin v) : isWalk s t P a b ↔ Core.Walk s t P a b := by
  have he : (fun d : Dart m => (Core.source s t d, Core.target s t d)) =
      (fun d => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) := by
    funext d
    rcases d with ⟨e, c⟩
    cases c <;> rfl
  rw [Core.walk_iff_chain, he]
  rfl

theorem graphCost_eq_core {n m : ℕ} (w : Fin m → Word n) : graphCost w = Core.cost w := by
  exact List.sum_ofFn

theorem admissible_iff_core {n : ℕ} {G : Type} [Group G]
    (x : Fin n → G) (k : ℕ) {v m : ℕ} (s t : Fin m → Fin v)
    (w : Fin m → Word n) (p : Fin v) :
    admissible x k s t w p ↔ Core.Admissible x k s t w p := by
  constructor
  · rintro ⟨hc, hr, hv⟩
    refine ⟨hc, by simpa using hr, ?_⟩
    intro g
    obtain ⟨P, hP, hg⟩ := hv g
    exact ⟨P, (isWalk_iff_core s t P p p).mp hP, hg⟩
  · rintro ⟨hc, hr, hv⟩
    refine ⟨hc, by simpa using hr, ?_⟩
    intro g
    obtain ⟨P, hP, hg⟩ := hv g
    exact ⟨P, (isWalk_iff_core s t P p p).mpr hP, hg⟩

/-- The folding contract is discharged by the checked generic graph API. -/
theorem foldReduction_proved : foldReductionContract := by
  intro n G instG x k v m s t l p A g hadm hmin
  have hmin' : Core.Minimum x k m := by
    intro v₂ m₂ s₂ t₂ w₂ p₂ h₂
    rw [← graphCost_eq_core]
    exact hmin v₂ m₂ s₂ t₂ w₂ p₂ ((admissible_iff_core x k s₂ t₂ w₂ p₂).mpr h₂)
  obtain ⟨P, hP, hg, hred⟩ := Core.exists_reduced_unit_loop l (by simpa using hmin')
    ((admissible_iff_core x k s t (fun e => [l e]) p).mp hadm) A g
  exact ⟨P, (isWalk_iff_core s t P p p).mpr hP.1, hg, hP.nonbacktracking, hred⟩

end Submission.Obl.RankGraphFoldReduction

theorem Submission.RankGraphFoldReduction : ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ) (s t : Fin m → Fin v) (l : Fin m → Fin n × Bool) (p : Fin v) (A : Finset (Fin n)) (g : G), ((∀ a b : Fin v, Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b) ∧ m + 1 ≤ v + k ∧ (∀ g : G, ∃ P : List (Fin m × Bool), (List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(p, p)] ++ (P).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(p, p)])) ∧ ((((((P).map (fun d : Fin m × Bool => if d.2 then (fun e : Fin m => [l e]) d.1 else (((fun e : Fin m => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) = g)) → (∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → List (Fin n × Bool)) (p₂ : Fin v₂), ((∀ a b : Fin v₂, Relation.EqvGen (fun u z : Fin v₂ => ∃ e : Fin m₂, s₂ e = u ∧ t₂ e = z) a b) ∧ m₂ + 1 ≤ v₂ + k ∧ (∀ g : G, ∃ P : List (Fin m₂ × Bool), (List.IsChain (fun u z : Fin v₂ × Fin v₂ => u.2 = z.1) ([(p₂, p₂)] ++ (P).map (fun d : Fin m₂ × Bool => if d.2 then (s₂ d.1, t₂ d.1) else (t₂ d.1, s₂ d.1)) ++ [(p₂, p₂)])) ∧ ((((((P).map (fun d : Fin m₂ × Bool => if d.2 then (w₂) d.1 else (((w₂) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) = g)) → m ≤ ((List.ofFn (fun e : Fin m₂ => ((w₂) e).length)).sum)) → ∃ P : List (Fin m × Bool), (List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(p, p)] ++ (P).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(p, p)])) ∧ ((((((P).map (fun d : Fin m × Bool => if d.2 then (fun e : Fin m => [l e]) d.1 else (((fun e : Fin m => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) = g ∧ (List.IsChain (fun d e : Fin m × Bool => d ≠ (e.1, !e.2)) (P)) ∧ (∀ (before inside after : List (Fin n × Bool)) (u : Fin n) (b : Bool), ((((P).map (fun d : Fin m × Bool => if d.2 then (fun e : Fin m => [l e]) d.1 else (((fun e : Fin m => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)) = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A → (∀ d ∈ inside, d.1 ∈ A) → (((inside).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) ≠ 1) := by
  exact Submission.Obl.RankGraphFoldReduction.foldReduction_proved
