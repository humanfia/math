import Submission.Lib.LeeFiltered

namespace Submission.Lib.RibbonPresentation

open Submission.Lib.BraidLee

/-- A word and its strand count. Intermediate closures can have several components. -/
structure Diagram where
  strands : ℕ
  word : List ℤ

def Diagram.Valid (d : Diagram) : Prop :=
  0 < d.strands ∧ ∀ g ∈ d.word, 0 < g.natAbs ∧ g.natAbs < d.strands

/-- A braid isotopy or Markov move has cost zero. Inserting a crossing in the
place of its oriented smoothing is an oriented band surgery and has cost one. -/
inductive Move : Diagram → Diagram → ℕ → Prop where
  | cancel (n : ℕ) (u v : List ℤ) (g : ℤ) :
      Move ⟨n, u ++ [g, -g] ++ v⟩ ⟨n, u ++ v⟩ 0
  | commute (n : ℕ) (u v : List ℤ) (g h : ℤ) (far : g.natAbs + 1 < h.natAbs) :
      Move ⟨n, u ++ [g, h] ++ v⟩ ⟨n, u ++ [h, g] ++ v⟩ 0
  | braid (n : ℕ) (u v : List ℤ) (i : ℕ) :
      Move ⟨n, u ++ [(i : ℤ), i + 1, i] ++ v⟩
        ⟨n, u ++ [(i : ℤ) + 1, i, i + 1] ++ v⟩ 0
  | cyclic (n : ℕ) (u v : List ℤ) :
      Move ⟨n, u ++ v⟩ ⟨n, v ++ u⟩ 0
  | stabilize (n : ℕ) (w : List ℤ) (g : ℤ) (last : g.natAbs = n) :
      Move ⟨n, w⟩ ⟨n + 1, w ++ [g]⟩ 0
  | band (n : ℕ) (u v : List ℤ) (g : ℤ) :
      Move ⟨n, u ++ v⟩ ⟨n, u ++ [g] ++ v⟩ 1

/-- A finite sequence of moves in either direction, through valid diagrams.
The last index counts band surgeries. -/
inductive Movie : Diagram → Diagram → ℕ → Prop where
  | refl (a : Diagram) (ha : a.Valid) : Movie a a 0
  | snoc {a b c : Diagram} {s t : ℕ} (movie : Movie a b s)
      (move : Move b c t ∨ Move c b t) (hc : c.Valid) : Movie a c (s + t)

/-- Endpoints for the incoming knot of a fusion presentation. The round
unknot has its crossingless presentation on one strand. -/
inductive KnotEnd where
  | unknot
  | braid (b : KnotBraid)

def KnotEnd.diagram : KnotEnd → Diagram
  | .unknot => ⟨1, []⟩
  | .braid b => ⟨b.strands, b.word⟩

/-- Adding m unused strands supplies m split unknot components. Since the
target is a knot, all m surgeries in this presentation merge components. -/
def Fusion (e : KnotEnd) (j : KnotBraid) : Prop :=
  ∃ m : ℕ, Movie ⟨e.diagram.strands + m, e.diagram.word⟩ (.mk j.strands j.word) m

/-- Degree-zero Lee homology at an endpoint. On the crossingless circle
the two coordinates are the coefficients of 1 and X. -/
noncomputable def KnotEnd.homology : KnotEnd → ModuleCat.{0} ℚ
  | .unknot => ModuleCat.of ℚ (ℚ × ℚ)
  | .braid b => ModuleCat.of ℚ (LeeFiltered.homology b)

/-- The subspace represented by cycles of filtration at least one. -/
noncomputable def KnotEnd.high (e : KnotEnd) : Submodule ℚ e.homology :=
  match e with
  | .unknot => LeeFiltered.unknotHigh
  | .braid b => LeeFiltered.filteredHomology b

end Submission.Lib.RibbonPresentation
