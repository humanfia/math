import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.lower_bound`

Every Nordic square of order `n` has at least `answer n = 2n² - 2n + 1` uphill
paths.

The proof follows the last-step decomposition: for a cell `c` let `g(c)` be the
number of uphill paths whose last cell is `c`.  Every cell is the end of at
least one uphill path (walk down to a smaller neighbour until reaching a
valley), and every unordered adjacent pair of cells is, in exactly one
orientation `(a, b)` with `ns a < ns b`, the last step of `g(a) ≥ 1` distinct
uphill paths.  Since the grid has `n(n-1)` horizontal and `n(n-1)` vertical
edges, this yields at least `1 + 2n(n-1) = 2n² - 2n + 1` paths: the singleton
path at the value-`1` valley, and one path for each edge.

Formally we build an injection from
`Option (HIdx ⊕ VIdx)` (with `HIdx = VIdx = Fin n × Fin (n-1)`) into
`ns.UphillPath`: the `none` index maps to the singleton valley path (its last
two cells are undefined), and an edge index maps to the uphill path whose last
two cells are the edge oriented from the smaller to the larger value.  The
last-two-cells map separates the cases.
-/

open Imo2022P6

namespace Submission.Obl.lower_bound

variable {n : ℕ}

/-! ### Extending an uphill path by one cell -/

section Append

variable (ns : NordicSquare n)

/-- The last two cells of an uphill path, if it has at least two. -/
def lastTwo? (p : ns.UphillPath) : Option (Cell n × Cell n) :=
  match p.cells.dropLast.getLast? with
  | some a => p.cells.getLast?.map fun b => (a, b)
  | none => none

/-- Append a larger cell adjacent to the last cell of an uphill path. -/
def snoc (p : ns.UphillPath) (c d : Cell n)
    (hlast : p.cells.getLast p.nonempty = c)
    (hadj : Adjacent c d) (hlt : (ns c : ℕ) < (ns d : ℕ)) : ns.UphillPath where
  cells := p.cells ++ [d]
  nonempty := by simp [p.nonempty]
  first_valley := by
    have hhead : (p.cells ++ [d]).head (by simp [p.nonempty]) = p.cells.head p.nonempty :=
      List.head_append_of_ne_nil p.nonempty
    rw [hhead]
    exact p.first_valley
  adjacent := by
    rw [List.isChain_append]
    refine ⟨p.adjacent, List.IsChain.singleton d, ?_⟩
    intro x hx y hy
    have hx' : c = x := by
      rw [List.getLast?_eq_getLast_of_ne_nil p.nonempty, hlast] at hx
      simpa using hx
    have hy' : d = y := by simpa using hy
    subst hx'
    subst hy'
    exact hadj
  increasing := by
    rw [List.isChain_append]
    refine ⟨p.increasing, List.IsChain.singleton d, ?_⟩
    intro x hx y hy
    have hx' : c = x := by
      rw [List.getLast?_eq_getLast_of_ne_nil p.nonempty, hlast] at hx
      simpa using hx
    have hy' : d = y := by simpa using hy
    subst hx'
    subst hy'
    exact hlt

lemma snoc_getLast? (p : ns.UphillPath) (c d : Cell n)
    (hlast : p.cells.getLast p.nonempty = c)
    (hadj : Adjacent c d) (hlt : (ns c : ℕ) < (ns d : ℕ)) :
    (snoc ns p c d hlast hadj hlt).cells.getLast? = some d := by
  simp [snoc]

lemma snoc_lastTwo? (p : ns.UphillPath) (c d : Cell n)
    (hlast : p.cells.getLast p.nonempty = c)
    (hadj : Adjacent c d) (hlt : (ns c : ℕ) < (ns d : ℕ)) :
    lastTwo? ns (snoc ns p c d hlast hadj hlt) = some (c, d) := by
  have h1 : p.cells.getLast? = some c := by
    rw [List.getLast?_eq_getLast_of_ne_nil p.nonempty, hlast]
  simp only [lastTwo?, snoc]
  rw [show (p.cells ++ [d]).dropLast = p.cells by simp, h1]
  simp

/-- Every cell is the last cell of some uphill path. -/
theorem exists_path_ending (c : Cell n) :
    ∃ p : ns.UphillPath, p.cells.getLast p.nonempty = c := by
  suffices H : ∀ m, ∀ c : Cell n, (ns c : ℕ) = m →
      ∃ p : ns.UphillPath, p.cells.getLast p.nonempty = c from H _ c rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hc
    by_cases hv : ns.Valley c
    · refine ⟨⟨[c], by simp, ?_, .singleton c, .singleton c⟩, by simp⟩
      simpa using hv
    · have hv' : ∃ c' : Cell n, Adjacent c c' ∧ ¬ (ns c : ℕ) < (ns c' : ℕ) := by
        simpa [NordicSquare.Valley] using hv
      obtain ⟨c', hadj, hle⟩ := hv'
      have hne : c' ≠ c := by
        intro h; subst h
        simp [Adjacent] at hadj
      have hlt : (ns c' : ℕ) < (ns c : ℕ) := by
        have h1 : (ns c' : ℕ) ≤ (ns c : ℕ) := not_lt.1 hle
        have h2 : (ns c' : ℕ) ≠ (ns c : ℕ) := by
          intro h
          exact hne (ns.injective (Subtype.ext h))
        omega
      obtain ⟨p, hp⟩ := ih (ns c' : ℕ) (by omega) c' rfl
      refine ⟨snoc ns p c' c hp (by simpa [Adjacent, Nat.dist_comm, Nat.add_comm] using hadj) hlt, ?_⟩
      have h := snoc_getLast? ns p c' c hp (by simpa [Adjacent, Nat.dist_comm, Nat.add_comm] using hadj) hlt
      rw [List.getLast?_eq_getLast_of_ne_nil (snoc ns p c' c hp _ hlt).nonempty] at h
      exact Option.some.inj h

/-- A path consisting of a single valley cell. -/
def valleyPath (c : Cell n) (hv : ns.Valley c) : ns.UphillPath where
  cells := [c]
  nonempty := by simp
  first_valley := by simpa using hv
  adjacent := .singleton c
  increasing := .singleton c

lemma valleyPath_lastTwo? (c : Cell n) (hv : ns.Valley c) :
    lastTwo? ns (valleyPath ns c hv) = none := by
  simp [lastTwo?, valleyPath]

end Append

/-! ### The grid edges, indexed -/

section Edges

variable (hn : 1 ≤ n)

/-- Left cell of the horizontal edge indexed by `(i, j)`. -/
def hleft (i : Fin n) (j : Fin (n - 1)) : Cell n := (i, ⟨j.val, by omega⟩)

/-- Right cell of the horizontal edge indexed by `(i, j)`. -/
def hright (i : Fin n) (j : Fin (n - 1)) : Cell n := (i, ⟨j.val + 1, by omega⟩)

/-- Top cell of the vertical edge indexed by `(i, j)`. -/
def vtop (i : Fin (n - 1)) (j : Fin n) : Cell n := (⟨i.val, by omega⟩, j)

/-- Bottom cell of the vertical edge indexed by `(i, j)`. -/
def vbot (i : Fin (n - 1)) (j : Fin n) : Cell n := (⟨i.val + 1, by omega⟩, j)

@[simp] lemma hleft_fst (i : Fin n) (j : Fin (n - 1)) : (hleft hn i j).1 = i := rfl
@[simp] lemma hleft_snd_val (i : Fin n) (j : Fin (n - 1)) : (hleft hn i j).2.val = j.val := rfl
@[simp] lemma hright_fst (i : Fin n) (j : Fin (n - 1)) : (hright hn i j).1 = i := rfl
@[simp] lemma hright_snd_val (i : Fin n) (j : Fin (n - 1)) : (hright hn i j).2.val = j.val + 1 := rfl
@[simp] lemma vtop_fst_val (i : Fin (n - 1)) (j : Fin n) : (vtop hn i j).1.val = i.val := rfl
@[simp] lemma vtop_snd (i : Fin (n - 1)) (j : Fin n) : (vtop hn i j).2 = j := rfl
@[simp] lemma vbot_fst_val (i : Fin (n - 1)) (j : Fin n) : (vbot hn i j).1.val = i.val + 1 := rfl
@[simp] lemma vbot_snd (i : Fin (n - 1)) (j : Fin n) : (vbot hn i j).2 = j := rfl

lemma adjacent_h (i : Fin n) (j : Fin (n - 1)) :
    Adjacent (hleft hn i j) (hright hn i j) := by
  simp [Adjacent, hleft, hright, Nat.dist]

lemma adjacent_v (i : Fin (n - 1)) (j : Fin n) :
    Adjacent (vtop hn i j) (vbot hn i j) := by
  simp [Adjacent, vtop, vbot, Nat.dist]

lemma hleft_ne_hright (i : Fin n) (j : Fin (n - 1)) : hleft hn i j ≠ hright hn i j := by
  intro h
  have := congrArg (fun c : Cell n => c.2.val) h
  simp at this

lemma vtop_ne_vbot (i : Fin (n - 1)) (j : Fin n) : vtop hn i j ≠ vbot hn i j := by
  intro h
  have := congrArg (fun c : Cell n => c.1.val) h
  simp at this

/-- The horizontal edge `(i,j) -- (i,j+1)` as an ordered pair. -/
def hEdge (i : Fin n) (j : Fin (n - 1)) : Cell n × Cell n := (hleft hn i j, hright hn i j)

/-- The vertical edge `(i,j) -- (i+1,j)` as an ordered pair. -/
def vEdge (i : Fin (n - 1)) (j : Fin n) : Cell n × Cell n := (vtop hn i j, vbot hn i j)

/-- All edges of the grid, with the fixed orientation left-to-right / top-to-bottom. -/
def edgePair : (Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n) → Cell n × Cell n
  | .inl (i, j) => hEdge hn i j
  | .inr (i, j) => vEdge hn i j

lemma edgePair_adjacent (x : (Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n)) :
    Adjacent (edgePair hn x).1 (edgePair hn x).2 := by
  rcases x with ⟨i, j⟩ | ⟨i, j⟩
  · exact adjacent_h hn i j
  · exact adjacent_v hn i j

lemma edgePair_ne (x : (Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n)) :
    (edgePair hn x).1 ≠ (edgePair hn x).2 := by
  rcases x with ⟨i, j⟩ | ⟨i, j⟩
  · exact hleft_ne_hright hn i j
  · exact vtop_ne_vbot hn i j

lemma edgePair_injective : Function.Injective (edgePair hn) := by
  intro x y h
  rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases y with ⟨i', j'⟩ | ⟨i', j'⟩
  · simp only [edgePair, hEdge, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [hleft, hright, Prod.mk.injEq, Fin.ext_iff] at h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨-, h2b⟩ := h2
    have hi : i = i' := Fin.ext h1a
    have hj : j = j' := Fin.ext h1b
    subst hi
    subst hj
    rfl
  · simp only [edgePair, hEdge, vEdge, hleft, hright, vtop, vbot, Prod.mk.injEq,
      Fin.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  · simp only [edgePair, hEdge, vEdge, hleft, hright, vtop, vbot, Prod.mk.injEq,
      Fin.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  · simp only [edgePair, vEdge, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [vtop, vbot, Prod.mk.injEq, Fin.ext_iff] at h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨-, h2b⟩ := h2
    have hi : i = i' := Fin.ext h1a
    have hj : j = j' := Fin.ext h1b
    subst hi
    subst hj
    rfl

lemma edgePair_swap_impossible (x y : (Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n)) :
    ¬ ((edgePair hn x).1 = (edgePair hn y).2 ∧ (edgePair hn x).2 = (edgePair hn y).1) := by
  rintro ⟨h1, h2⟩
  rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases y with ⟨i', j'⟩ | ⟨i', j'⟩
  · simp only [edgePair, hEdge, hleft, hright, Prod.mk.injEq, Fin.ext_iff] at h1 h2
    obtain ⟨-, h1b⟩ := h1
    obtain ⟨-, h2b⟩ := h2
    omega
  · simp only [edgePair, hEdge, vEdge, hleft, hright, vtop, vbot, Prod.mk.injEq,
      Fin.ext_iff] at h1 h2
    obtain ⟨h1a, -⟩ := h1
    obtain ⟨h2a, -⟩ := h2
    omega
  · simp only [edgePair, hEdge, vEdge, hleft, hright, vtop, vbot, Prod.mk.injEq,
      Fin.ext_iff] at h1 h2
    obtain ⟨h1a, -⟩ := h1
    obtain ⟨h2a, -⟩ := h2
    omega
  · simp only [edgePair, vEdge, vtop, vbot, Prod.mk.injEq, Fin.ext_iff] at h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega

variable (ns : NordicSquare n)

/-- Orient an (unordered) edge pair from the smaller value to the larger one. -/
def vor (p : Cell n × Cell n) : Cell n × Cell n :=
  if (ns p.1 : ℕ) < (ns p.2 : ℕ) then (p.1, p.2) else (p.2, p.1)

lemma vor_eq_cases {p q : Cell n × Cell n} (h : vor ns p = vor ns q) :
    p = q ∨ (p.1 = q.2 ∧ p.2 = q.1) := by
  unfold vor at h
  split at h <;> split at h <;> simp_all [Prod.ext_iff]

end Edges

/-! ### Paths attached to edges -/

section Paths

variable (hn : 1 ≤ n) (ns : NordicSquare n)

lemma adjacent_symm {a b : Cell n} (h : Adjacent a b) : Adjacent b a := by
  simpa [Adjacent, Nat.dist_comm, Nat.add_comm] using h

/-- An uphill path whose last two cells are `a` then `b`. -/
noncomputable def pairPath (a b : Cell n) (hadj : Adjacent a b)
    (hlt : (ns a : ℕ) < (ns b : ℕ)) : ns.UphillPath :=
  snoc ns (Classical.choose (exists_path_ending ns a)) a b
    (Classical.choose_spec (exists_path_ending ns a)) hadj hlt

lemma pairPath_lastTwo? (a b : Cell n) (hadj : Adjacent a b)
    (hlt : (ns a : ℕ) < (ns b : ℕ)) :
    lastTwo? ns (pairPath ns a b hadj hlt) = some (a, b) :=
  snoc_lastTwo? ns _ a b _ hadj hlt

/-- The uphill path ending with the edge `p`, oriented from smaller to larger value. -/
noncomputable def edgeUphillPath (p : Cell n × Cell n) (hadj : Adjacent p.1 p.2)
    (hne : p.1 ≠ p.2) : ns.UphillPath :=
  if h : (ns p.1 : ℕ) < (ns p.2 : ℕ) then
    pairPath ns p.1 p.2 hadj h
  else
    pairPath ns p.2 p.1 (adjacent_symm hadj) (by
      have h1 : (ns p.2 : ℕ) ≤ (ns p.1 : ℕ) := not_lt.1 h
      have h2 : (ns p.2 : ℕ) ≠ (ns p.1 : ℕ) := by
        intro he
        exact hne (ns.injective (Subtype.ext he.symm))
      omega)

lemma edgeUphillPath_lastTwo? (p : Cell n × Cell n) (hadj : Adjacent p.1 p.2)
    (hne : p.1 ≠ p.2) :
    lastTwo? ns (edgeUphillPath ns p hadj hne) = some (vor ns p) := by
  by_cases h : (ns p.1 : ℕ) < (ns p.2 : ℕ)
  · simp [edgeUphillPath, vor, h, pairPath_lastTwo?]
  · simp [edgeUphillPath, vor, h, pairPath_lastTwo?]

/-- The value-oriented edge pair of an edge index. -/
def pairOf (x : (Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n)) : Cell n × Cell n :=
  vor ns (edgePair hn x)

lemma pairOf_injective : Function.Injective (pairOf (hn := hn) (ns := ns)) := by
  intro x y h
  rcases vor_eq_cases ns h with hp | hs
  · exact edgePair_injective hn hp
  · exact absurd hs (edgePair_swap_impossible hn x y)

/-- The uphill path attached to an edge index. -/
noncomputable def idxPath (x : (Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n)) :
    ns.UphillPath :=
  edgeUphillPath ns (edgePair hn x) (edgePair_adjacent hn x) (edgePair_ne hn x)

lemma idxPath_lastTwo? (x : (Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n)) :
    lastTwo? ns (idxPath (hn := hn) (ns := ns) x) = some (pairOf (hn := hn) (ns := ns) x) :=
  edgeUphillPath_lastTwo? ns _ _ _

/-- The cell carrying the number `1`. -/
def oneCell : Cell n :=
  ns.symm ⟨1, by
    simp only [Finset.mem_Icc]
    exact ⟨le_rfl, by
      have : 0 < n ^ 2 := Nat.pow_pos (by omega : 0 < n)
      omega⟩⟩

lemma oneCell_val : (ns (oneCell (hn := hn) (ns := ns)) : ℕ) = 1 := by
  simp [oneCell]

lemma valley_oneCell : ns.Valley (oneCell (hn := hn) (ns := ns)) := by
  intro c' hadj
  have hne : c' ≠ oneCell (hn := hn) (ns := ns) := by
    intro h
    subst h
    simp [Adjacent] at hadj
  have hval : (ns c' : ℕ) ≠ 1 := by
    intro h
    have he : ns c' = ns (oneCell (hn := hn) (ns := ns)) := by
      apply Subtype.ext
      rw [oneCell_val (ns := ns) (hn := hn)]
      exact h
    exact hne (ns.injective he)
  have hge : 1 ≤ (ns c' : ℕ) := by
    have hmem := (ns c').2
    simp only [Finset.mem_Icc] at hmem
    exact hmem.1
  have := oneCell_val (ns := ns) (hn := hn)
  omega

/-- A single valley cell as an uphill path. -/
noncomputable def someValleyPath : ns.UphillPath :=
  valleyPath ns (oneCell (hn := hn) (ns := ns)) (valley_oneCell (hn := hn) (ns := ns))

lemma someValleyPath_lastTwo? : lastTwo? ns (someValleyPath (hn := hn) (ns := ns)) = none :=
  valleyPath_lastTwo? ns _ _

/-- Injection from `1 + #edges` indices into the uphill paths. -/
noncomputable def allPaths (x : Option ((Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n))) :
    ns.UphillPath :=
  match x with
  | none => someValleyPath (hn := hn) (ns := ns)
  | some y => idxPath (hn := hn) (ns := ns) y

lemma allPaths_injective : Function.Injective (allPaths (hn := hn) (ns := ns)) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      have hx : lastTwo? ns (allPaths (hn := hn) (ns := ns) none) = none :=
        someValleyPath_lastTwo? (ns := ns) (hn := hn)
      have hy : lastTwo? ns (allPaths (hn := hn) (ns := ns) (some y)) =
          some (pairOf (hn := hn) (ns := ns) y) :=
        idxPath_lastTwo? (hn := hn) (ns := ns) y
      have he : none = some (pairOf (hn := hn) (ns := ns) y) := by rw [← hx, h, hy]
      simp at he
  | some x =>
    cases y with
    | none =>
      have hx : lastTwo? ns (allPaths (hn := hn) (ns := ns) (some x)) =
          some (pairOf (hn := hn) (ns := ns) x) :=
        idxPath_lastTwo? (hn := hn) (ns := ns) x
      have hy : lastTwo? ns (allPaths (hn := hn) (ns := ns) none) = none :=
        someValleyPath_lastTwo? (ns := ns) (hn := hn)
      have he : some (pairOf (hn := hn) (ns := ns) x) = none := by rw [← hx, h, hy]
      simp at he
    | some y =>
      have hx : lastTwo? ns (allPaths (hn := hn) (ns := ns) (some x)) =
          some (pairOf (hn := hn) (ns := ns) x) :=
        idxPath_lastTwo? (hn := hn) (ns := ns) x
      have hy : lastTwo? ns (allPaths (hn := hn) (ns := ns) (some y)) =
          some (pairOf (hn := hn) (ns := ns) y) :=
        idxPath_lastTwo? (hn := hn) (ns := ns) y
      have he : some (pairOf (hn := hn) (ns := ns) x) =
          some (pairOf (hn := hn) (ns := ns) y) := by rw [← hx, h, hy]
      exact congrArg some (pairOf_injective hn ns (Option.some.inj he))

/-- The key lower bound, for a positive side length. -/
theorem lower_bound_nat {m : ℕ} (hm : 1 ≤ m) (ns : NordicSquare m) :
    ((1 + 2 * m * (m - 1) : ℕ) : Cardinal) ≤ Cardinal.mk ns.UphillPath := by
  have h1 : Cardinal.mk (Option ((Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m))) ≤
      Cardinal.mk ns.UphillPath :=
    Cardinal.mk_le_of_injective (allPaths_injective (n := m) (hn := hm) (ns := ns))
  rw [Cardinal.mk_fintype] at h1
  have hcard : Fintype.card (Option ((Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m))) =
      1 + 2 * m * (m - 1) := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rwa [hcard] at h1

end Paths

end Submission.Obl.lower_bound

theorem Submission.lower_bound :
    ∀ (n : ℕ+) (ns : Imo2022P6.NordicSquare ↑n),
      (Imo2022P6.answer n : Cardinal) ≤ Cardinal.mk ns.UphillPath := by
  intro n ns
  have hn : 1 ≤ (↑n : ℕ) := n.2
  have h := Submission.Obl.lower_bound.lower_bound_nat hn ns
  have harith : Imo2022P6.answer n = 1 + 2 * (↑n : ℕ) * ((↑n : ℕ) - 1) := by
    show 2 * (↑n : ℕ) ^ 2 - 2 * (↑n : ℕ) + 1 = 1 + 2 * (↑n : ℕ) * ((↑n : ℕ) - 1)
    have h1 : 2 * (↑n : ℕ) * ((↑n : ℕ) - 1) = 2 * (↑n : ℕ) ^ 2 - 2 * (↑n : ℕ) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      ring_nf
    rw [h1]
    exact Nat.add_comm _ 1
  rw [harith]
  exact h
