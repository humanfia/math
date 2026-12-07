import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.RulerLimits

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Function Submission.Lib.GridMoveCalculus

namespace HeightRanks

variable {n : ℕ} (hn : 0 < n)

private def clip (j : ℕ) : Fin n := ⟨min j (n-1),by omega⟩

/-- Extend the finite sequence above its last term with unit spacing.
Repeated terms are allowed in a limiting sequence. -/
def planes (f : Fin n → ℝ) (j : ℕ) := f (clip hn j) + (j - (n-1) : ℕ)

theorem at_rank (f : Fin n → ℝ) (j : Fin n) : planes hn f j.val = f j := by
  have hi := j.isLt
  have h : clip hn j.val = j := Fin.ext (min_eq_left (by omega))
  simp [planes,h,show j.val-(n-1)=0 by omega]

theorem planes_mono {f : Fin n → ℝ} (hf : Monotone f) : Monotone (planes hn f) :=
  fun _ _ le => add_le_add (hf (min_le_min_right _ le)) (Nat.cast_le.mpr (Nat.sub_le_sub_right le _))

theorem planes_strict {f : Fin n → ℝ} (hf : StrictMono f) : StrictMono (planes hn f) := by
  intro i j h
  by_cases inside : i < n-1
  · apply add_lt_add_of_lt_of_le (hf (show clip hn i < clip hn j by change min i (n-1) < min j (n-1); omega))
    exact Nat.cast_le.mpr (Nat.sub_le_sub_right h.le _)
  · exact add_lt_add_of_le_of_lt (hf.monotone (min_le_min_right _ h.le)) (Nat.cast_lt.mpr (by omega))

theorem planes_unbounded (f : Fin n → ℝ) (i : ℕ) : ∃ j, planes hn f i < planes hn f j := by
  obtain ⟨k,hk⟩ := exists_nat_gt (planes hn f i - f (clip hn (n-1)))
  refine ⟨n-1+k,?_⟩
  have c : clip hn (n-1+k) = clip hn (n-1) := Fin.ext (by change min (n-1+k) (n-1) = min (n-1) (n-1); omega)
  change planes hn f i < f (clip hn (n-1+k)) + ((n-1+k-(n-1) : ℕ) : ℝ)
  rw [c,show n-1+k-(n-1)=k by omega]
  linarith

variable {V : Type*} {s : V → ℝ} {e f : V ≃ Fin n}

theorem monotone_sorted (h : Refines s e) : Monotone (s ∘ e.symm) := by
  intro i j ij
  apply le_of_not_gt
  intro rev
  have := h _ _ rev
  simp [not_lt_of_ge ij] at this

theorem strict_sorted (h : Refines s e) (hinj : Injective s) : StrictMono (s ∘ e.symm) :=
  (monotone_sorted h).strictMono_of_injective (hinj.comp e.symm.injective)

theorem sorted_eq (he : Refines s e) (hf : Refines s f) : s ∘ e.symm = s ∘ f.symm := by
  let σ := f.symm.trans e
  have eq : (s ∘ e.symm) ∘ σ = s ∘ f.symm := by ext j; simp [σ]
  have same := Tuple.unique_monotone (σ := Equiv.refl _) (τ := σ)
    (f := s ∘ e.symm) (monotone_sorted he) (eq ▸ monotone_sorted hf)
  exact same.trans eq

end HeightRanks

/-- Directed spatial vertices without a chosen set of cutting planes. -/
structure Configuration (V : Type*) where
  next : Equiv.Perm V
  long : ∀ v, next (next v) ≠ v
  pos : V → R3
  embedded : Injective (fun p : V × Ico (0:ℝ) 1 => lineMap (pos p.1) (pos (next p.1)) p.2.val)

def SliceFrame.configuration {V : Type*} (A : SliceFrame V) : Configuration V :=
  ⟨A.cycle.next,A.cycle.long,A.pos,A.embedded⟩

namespace Configuration

variable {V : Type*} [Fintype V] [Nonempty V] (P : Configuration V)

def score (h : R3 →L[ℝ] ℝ) := h ∘ P.pos

abbrev Order (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

noncomputable def order (h : R3 →L[ℝ] ℝ) : Order V :=
  (exists_refinement (Fintype.equivFin V) (P.score h)).choose

omit [Nonempty V] in
theorem refines (h : R3 →L[ℝ] ℝ) : Refines (P.score h) (P.order h) :=
  (exists_refinement (Fintype.equivFin V) (P.score h)).choose_spec

def planes (h : R3 →L[ℝ] ℝ) (e : Order V) : ℕ → ℝ :=
  HeightRanks.planes Fintype.card_pos (P.score h ∘ e.symm)

theorem at_rank (h : R3 →L[ℝ] ℝ) (e : Order V) (v : V) :
    P.planes h e (e v).val = h (P.pos v) := by simp [planes,HeightRanks.at_rank,score]

theorem sorted_planes_eq {h : R3 →L[ℝ] ℝ} {e f : Order V} (he : Refines (P.score h) e)
    (hf : Refines (P.score h) f) : P.planes h e = P.planes h f :=
  congrArg (HeightRanks.planes _) (HeightRanks.sorted_eq he hf)

noncomputable def read (h : R3 →L[ℝ] ℝ) (neg : h depthAxis < 0) (regular : Injective (P.score h)) :
    SliceFrame V where
  cycle := {
    next := P.next
    long := P.long
    level := fun v => (P.order h v).val
    sloped := fun v e => P.long v (by have ne := (P.order h).injective (Fin.ext e); rw [ne,ne]) }
  pos := P.pos
  normal := h
  embedded := P.embedded
  transverse := neg.ne
  height := P.planes h (P.order h)
  increasing := HeightRanks.planes_strict _ (HeightRanks.strict_sorted (P.refines h) regular)
  at_vertex := P.at_rank h _

end Configuration

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
