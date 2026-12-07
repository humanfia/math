import Submission.Lib.RectangularDiagrams
import Submission.Lib.InteriorStabilization

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov

abbrev Related := Relation.EqvGen BraidMove

theorem related_conj (n : ℕ+) {a b : Braid n.val} (h : IsConj a b) :
    Related ⟨n,a⟩ ⟨n,b⟩ := .rel _ _ (.markov (.conjugate _ h))

/-- Evaluate integer lists at a specified index. On valid words this is the Artin reading. -/
def letter (n : ℕ) (g : ℤ) : Braid n :=
  if h : 0 < g.natAbs ∧ g.natAbs < n then crossing ⟨g,h⟩ else 1

def word (n : ℕ) (w : List ℤ) : Braid n := (w.map (letter n)).prod

theorem word_spell {n : ℕ} (a : Word n) : word n (spell a) = braidValue a := by
  induction a using FreeMonoid.inductionOn with
  | one => simp [word, spell]
  | of a => simp [word, spell, braidValue_of, letter, a.property]
  | mul a b ha hb => simp_all [spell_mul, word, List.prod_append]

def factors (n : ℕ) (G : Grid) : List (Braid n) :=
  List.ofFn fun c : G.Slot => word n (G.columnWord c)

theorem word_flatMap {A} (n : ℕ) (l : List A) (f : A → List ℤ) :
    word n (l.flatMap f) = (l.map fun c => word n (f c)).prod := by
  induction l with
  | nil => rfl
  | cons a t ih => simpa [word, List.prod_append] using congrArg (word n (f a) * ·) ih

theorem grid_value (G : Grid) (n : ℕ+) (h : G.index = n.val) :
    G.value = ⟨n, (factors n.val G).prod⟩ := by
  obtain ⟨n, hn⟩ := n
  dsimp at h
  subst n
  unfold Grid.value toBraid
  congr 1
  change braidValue (readWord (n := G.index) G.diagram.word _) = (factors G.index G).prod
  rw [← word_spell, spell_readWord (n := G.index) G.diagram.word G.diagram_valid.2]
  exact (word_flatMap G.index (List.finRange _) G.columnWord).trans (by rw [factors, List.ofFn_eq_map])

theorem conj_rotate {A : Type*} [Group A] (l : List A) (k : ℕ) :
    IsConj l.prod (l.rotate k).prod := by
  let i := k % l.length
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append]
  change IsConj _ ((l.drop i).prod * (l.take i).prod)
  conv_lhs => rw [← List.take_append_drop i l, List.prod_append]
  exact isConj_iff.mpr ⟨_, show (l.take i).prod⁻¹ * _ * _ = _ by group⟩

/-- Reindex columns and rows independently. -/
def reindex (G : Grid) (c r : Equiv.Perm G.Slot) : Grid where
  size := G.size
  xRow := (c.symm.trans G.xRow).trans r
  oRow := (c.symm.trans G.oRow).trans r
  separate i := fun h => G.separate (c.symm i) (r.injective h)

theorem marks_ext {G H : Grid} (hs : H.size = G.size) (h : ∀ b, H.marks b = G.marks b) :
    H = G := by
  cases G with | mk n x o sep =>
  cases H with | mk m y p distinct =>
  change m = n at hs
  subst m
  have extMarks {f g : Equiv.Perm (Fin n.val)}
      (e : Set.range (fun c : Fin n.val => (c.val, (f c).val)) =
           Set.range (fun c : Fin n.val => (c.val, (g c).val))) : f = g := by
    ext i
    have mem : (i.val,(f i).val) ∈ Set.range (fun c : Fin n.val => (c.val, (g c).val)) :=
      e ▸ Set.mem_range_self i
    obtain ⟨j,hj⟩ := mem
    have hij : j = i := Fin.ext (congrArg Prod.fst hj)
    subst j
    exact (congrArg Prod.snd hj).symm
  have hy : y = x := extMarks (h true)
  have hp : p = o := extMarks (h false)
  subst y
  subst p
  rfl

theorem reindex_marks (G : Grid) (C R : Equiv.Perm G.Slot) (f g : ℕ → ℕ)
    (hc : ∀ i, (C i).val = f i.val) (hr : ∀ i, (R i).val = g i.val) (b : Bool) :
    (reindex G C R).marks b = (fun p : ℕ × ℕ => (f p.1,g p.2)) '' G.marks b := by
  have hm (p : Equiv.Perm G.Slot) :
      Set.range (fun i : G.Slot => (i.val,(R (p (C.symm i))).val)) =
        (fun t : ℕ × ℕ => (f t.1,g t.2)) '' Set.range (fun i => (i.val,(p i).val)) := by
    rw [← Set.range_comp]
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨C.symm i, by simp [← hc, ← hr]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨C i, by simp [hc, hr]⟩
  cases b
  · exact hm G.oRow
  · exact hm G.xRow
theorem transpose_inj {G H : Grid} (h : G.transpose = H.transpose) : G = H :=
  congrArg Grid.transpose h

end Submission.Obl.Piccirillo__braidReadingOfGridMove
