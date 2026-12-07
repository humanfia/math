import Mathlib
import ChallengeDeps

set_option linter.unusedVariables false

namespace Submission.Obl.RankMinimalGraph

noncomputable section

variable {α G : Type} [Group G]

def inverseWord (w : List (α × Bool)) : List (α × Bool) :=
  w.reverse.map (fun d => (d.1, !d.2))

def wordValue (x : α → G) (w : List (α × Bool)) : G :=
  (w.map (fun d => if d.2 then x d.1 else (x d.1)⁻¹)).prod

@[simp] theorem wordValue_nil (x : α → G) : wordValue x [] = 1 := rfl

@[simp] theorem wordValue_append (x : α → G) (u v : List (α × Bool)) :
    wordValue x (u ++ v) = wordValue x u * wordValue x v := by
  simp [wordValue]

@[simp] theorem wordValue_inverseWord (x : α → G) (w : List (α × Bool)) :
    wordValue x (inverseWord w) = (wordValue x w)⁻¹ := by
  induction w with
  | nil => simp [inverseWord, wordValue]
  | cons d w ih =>
    rcases d with ⟨a, b⟩
    cases b <;> simp_all [inverseWord, wordValue, List.map_append, List.prod_append]

@[simp] theorem length_inverseWord (w : List (α × Bool)) :
    (inverseWord w).length = w.length := by simp [inverseWord]

structure Graph (α : Type) where
  V : Type
  E : Type
  vertexFintype : Fintype V
  edgeFintype : Fintype E
  s : E → V
  t : E → V
  word : E → List (α × Bool)
  point : V

scoped instance (H : Graph α) : Fintype H.V := H.vertexFintype
scoped instance (H : Graph α) : Fintype H.E := H.edgeFintype

namespace Graph

def vertices (H : Graph α) : ℕ := Fintype.card H.V

def edges (H : Graph α) : ℕ := Fintype.card H.E

def cost (H : Graph α) : ℕ := ∑ e : H.E, (H.word e).length

inductive Path (H : Graph α) (x : α → G) : H.V → H.V → G → Prop
  | refl (a : H.V) : Path H x a a 1
  | edge (e : H.E) : Path H x (H.s e) (H.t e) (wordValue x (H.word e))
  | symm {a b : H.V} {g : G} : Path H x a b g → Path H x b a g⁻¹
  | trans {a b c : H.V} {g h : G} :
      Path H x a b g → Path H x b c h → Path H x a c (g * h)

def Connected (H : Graph α) (x : α → G) : Prop :=
  ∀ a b : H.V, ∃ g : G, H.Path x a b g

def Admissible (H : Graph α) (x : α → G) (k : ℕ) : Prop :=
  H.Connected x ∧ H.edges + 1 ≤ H.vertices + k ∧ ∀ g : G, H.Path x H.point H.point g

theorem Path.map {H K : Graph α} {x : α → G} (f : H.V → K.V) (h : H.V → G)
    (he : ∀ e : H.E, K.Path x (f (H.s e)) (f (H.t e))
      (h (H.s e) * wordValue x (H.word e) * (h (H.t e))⁻¹))
    {a b : H.V} {g : G} (P : H.Path x a b g) :
    K.Path x (f a) (f b) (h a * g * (h b)⁻¹) := by
  induction P with
  | refl a => simpa using Path.refl (H := K) (x := x) (f a)
  | edge e => exact he e
  | symm P ih => simpa [mul_inv_rev, mul_assoc] using ih.symm
  | trans P Q ihP ihQ => simpa [mul_assoc] using ihP.trans ihQ

theorem Path.map_plain {H K : Graph α} {x : α → G} (f : H.V → K.V)
    (he : ∀ e : H.E, K.Path x (f (H.s e)) (f (H.t e)) (wordValue x (H.word e)))
    {a b : H.V} {g : G} (P : H.Path x a b g) : K.Path x (f a) (f b) g := by
  simpa using P.map f (fun _ => 1) (by simpa using he)

theorem connected_of_map {H K : Graph α} {x : α → G} (f : H.V → K.V)
    (hf : Function.Surjective f) (h : H.V → G)
    (he : ∀ e : H.E, K.Path x (f (H.s e)) (f (H.t e))
      (h (H.s e) * wordValue x (H.word e) * (h (H.t e))⁻¹))
    (hc : H.Connected x) : K.Connected x := by
  intro a b
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  obtain ⟨g, P⟩ := hc a b
  exact ⟨_, P.map f h he⟩

theorem surjective_loops_of_map {H K : Graph α} {x : α → G} (f : H.V → K.V)
    (h : H.V → G) (hp : f H.point = K.point)
    (he : ∀ e : H.E, K.Path x (f (H.s e)) (f (H.t e))
      (h (H.s e) * wordValue x (H.word e) * (h (H.t e))⁻¹))
    (hs : ∀ g : G, H.Path x H.point H.point g) :
    ∀ g : G, K.Path x K.point K.point g := by
  intro g
  have P := (hs ((h H.point)⁻¹ * g * h H.point)).map f h he
  simpa [hp, mul_assoc] using P

end Graph
end
end Submission.Obl.RankMinimalGraph
