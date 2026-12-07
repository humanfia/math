-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/FilteredProblem.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Leading
import Submission.Lib.LeeCancellation

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Matrix Submission.Lib LeeCancellation
open scoped Classical
noncomputable section

namespace Respects
variable {F I J K : Type*} [Field F] {t : K → ℤ} {r : J → ℤ} {s : I → ℤ}

theorem mul [Fintype J] {A : Matrix K J F} {B : Matrix J I F}
    (a : Respects t r A) (b : Respects r s B) : Respects t s (A * B) := by
  intro k i h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hj
  exact le_trans (b j i hb) (a k j ha)

theorem sub {A B : Matrix J I F} (a : Respects r s A) (b : Respects r s B) :
    Respects r s (A-B) := by
  intro j i h
  by_cases ha : A j i = 0
  · exact b j i fun hb => h (by simp [ha,hb])
  · exact a j i ha

end Respects

variable {I A P : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype P] [DecidableEq P]

/-- A rational based complex with a filtered evaluation in a single target
degree. Its associated graded evaluation is an ordinary cocycle. -/
structure FilteredProblem (I : Type*) [Fintype I] where
  q : I → ℤ
  Q : ℤ
  D : Matrix I I ℚ
  U : Matrix Unit I ℚ
  square : D * D = 0
  differential : Respects q q D
  evaluation : Respects (fun _ => Q) q U
  closed : leading (fun _ => Q) q U * leading q q D = 0

namespace FilteredProblem

def Solved (X : FilteredProblem I) : Prop :=
  ∃ f : Matrix Unit I ℚ, f * leading X.q X.q X.D = leading (fun _ => X.Q) X.q X.U

variable (X : FilteredProblem I) (e : A ⊕ P ⊕ P ≃ I)

private theorem coord_filtered {J : Type*} (f : J → I) :
    Respects X.q (X.q ∘ f) (coord f) := by
  intro j i hn
  have he : j = f i := by simpa [coord, Matrix.one_apply] using hn
  rw [he]
  exact le_rfl

private theorem read_filtered {J : Type*} (f : J → I) :
    Respects (X.q ∘ f) X.q (coord f).transpose := by
  intro j i hn
  have he : i = f j := by simpa [coord, Matrix.one_apply] using hn
  subst i
  exact le_rfl

/-- A simultaneous rational cancellation with grading control on the
coordinate maps and the inverse pivot. -/
structure Cancellation (A : Type*) [Fintype A] [DecidableEq A] where
  degree : A → ℤ
  matching : Matching (A := A) X.D
  embed_filtered : Respects X.q degree matching.embed
  read_filtered : Respects degree X.q matching.read
  hom_filtered : Respects X.q X.q matching.homotopy

namespace Cancellation
variable {X} (p : Cancellation X A)

private theorem incl_filtered : Respects X.q p.degree p.matching.incl := by
  rw [Matching.incl_eq]
  exact p.embed_filtered.sub
    ((p.hom_filtered.mul X.differential).mul p.embed_filtered)

private theorem proj_filtered : Respects p.degree X.q p.matching.proj := by
  rw [Matching.proj_eq]
  exact p.read_filtered.sub
    ((p.read_filtered.mul X.differential).mul p.hom_filtered)

private theorem reduced_filtered :
    Respects p.degree p.degree p.matching.reduced := by
  rw [Matching.reduced_eq _ X.square]
  exact (p.proj_filtered.mul X.differential).mul p.incl_filtered

/-- Cancel a block and transport the ordinary evaluation to the surviving
generators by the chain inclusion. -/
def reduce : FilteredProblem A where
  q := p.degree
  Q := X.Q
  D := p.matching.reduced
  U := X.U * p.matching.incl
  square := p.matching.reduced_sq X.square
  differential := p.reduced_filtered
  evaluation := X.evaluation.mul p.incl_filtered
  closed := by
    rw [leading_mul X.evaluation p.incl_filtered, Matrix.mul_assoc,
      ← leading_mul p.incl_filtered p.reduced_filtered, ← p.matching.chain_incl X.square,
      leading_mul X.differential p.incl_filtered, ← Matrix.mul_assoc, X.closed,
      Matrix.zero_mul]

theorem solved_of_reduce (h : p.reduce.Solved) : X.Solved := by
  obtain ⟨f,hf⟩ := h
  change f * leading p.degree p.degree p.matching.reduced =
    leading (fun _ => X.Q) p.degree (X.U * p.matching.incl) at hf
  rw [leading_mul X.evaluation p.incl_filtered] at hf
  refine ⟨_,rowBoundary_of_retraction (P := leading p.degree X.q p.matching.proj)
    (L := leading X.q p.degree p.matching.incl) (H := leading X.q X.q p.matching.homotopy) ?_ ?_ X.closed hf⟩
  · rw [← leading_mul p.reduced_filtered p.proj_filtered, ← leading_mul p.proj_filtered X.differential,
      p.matching.chain_proj X.square]
  · rw [← leading_mul p.incl_filtered p.proj_filtered, ← leading_mul X.differential p.hom_filtered,
      ← leading_mul p.hom_filtered X.differential, ← leading_add, ← leading_add,
      p.matching.incl_proj X.square]
    simp only [Matching.retract]
    rw [show (1 : Matrix I I ℚ) - X.D * p.matching.homotopy - p.matching.homotopy * X.D +
      (X.D * p.matching.homotopy + p.matching.homotopy * X.D) = 1 by abel]
    exact leading_one X.q

end Cancellation

/-- An invertible block coupling two isomorphic sets of generators. -/
structure Pivot where
  inv : Matrix P P ℚ
  left : inv * X.D.submatrix (upper e) (lower e) = 1
  right : X.D.submatrix (upper e) (lower e) * inv = 1
  grade : Respects (X.q ∘ lower e) (X.q ∘ upper e) inv

namespace Pivot
variable {X e} (p : Pivot X e)

def matching := matchBlocks e X.D p.inv p.left p.right

private theorem hom_filtered : Respects X.q X.q p.matching.homotopy :=
  ((coord_filtered X (lower e)).mul p.grade).mul (read_filtered X (upper e))

def cancellation : Cancellation X A where
  degree := X.q ∘ keep e
  matching := p.matching
  embed_filtered := coord_filtered X (keep e)
  read_filtered := read_filtered X (keep e)
  hom_filtered := p.hom_filtered

def reduce := p.cancellation.reduce

theorem solved_of_reduce (h : p.reduce.Solved) : X.Solved :=
  p.cancellation.solved_of_reduce h

end Pivot

open BraidLee
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain (diagram)
local instance {b : KnotBraid} (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

private theorem leading_unitRow (b : KnotBraid) :
    leading (fun _ => topDegree b) quantumDegree (unitRow b ℚ) = unitRow b ℚ := by
  ext i a
  by_cases ha : a = allUnit b <;> simp [leading, unitRow, ha]

def braidProblem (b : KnotBraid) : FilteredProblem (Enhancement b) where
  q := quantumDegree
  Q := topDegree b
  D z a := coefficient a z
  U := unitRow b ℚ
  square := Submission.Obl.Piccirillo__leeRankCancelFront.flow_square
    (Submission.Obl.Piccirillo__leeRankCancelFront.diagram_laws
      (d := diagram b) ⟨RibbonBoundary.strands_pos b,b.valid⟩ b.nonempty) false
  differential := by
    intro z a h
    have g := LeeSaddles.quantumDegree_of_coefficient_ne_zero h
    omega
  evaluation := by
    rintro i a h
    by_cases ha : a = allUnit b
    · simp [ha]
    · simp [unitRow,ha] at h
  closed := by
    rw [leading_unitRow]
    simpa [ordinaryMatrix] using unitRow_closed b ℚ

theorem rank_of_solved (b : KnotBraid) (h : (braidProblem b).Solved) :
    0 < LeeMovieRank.rank (diagram b) true (4 - topDegree b) := by
  obtain ⟨f,hf⟩ := h
  apply rank_of_field_primitive b ℚ f
  change f * leading quantumDegree quantumDegree (fun z a => coefficient a z) =
    leading (fun _ => topDegree b) quantumDegree (unitRow b ℚ) at hf
  rw [leading_unitRow] at hf
  simpa [ordinaryMatrix] using hf

end FilteredProblem
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
