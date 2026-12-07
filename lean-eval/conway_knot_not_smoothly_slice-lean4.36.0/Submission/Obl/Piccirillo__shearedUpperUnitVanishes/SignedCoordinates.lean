-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SignedCoordinates.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.FilteredProblem

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open Matrix Submission.Lib.LeeCancellation
open scoped Classical
noncomputable section

/-- A signed permutation between the frozen braid coordinates and the
coordinates of the scanned cube. -/
structure SignedChart (A I : Type*) where
  index : A ≃ I
  sign : A → ℚ
  square : ∀ i, sign i * sign i = 1

namespace SignedChart
variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
  (s : SignedChart A I)

def diag : Matrix A A ℚ := Matrix.diagonal s.sign

omit [Fintype I] [DecidableEq I] in
theorem diag_sq : s.diag * s.diag = 1 := by
  rw [diag,Matrix.diagonal_mul_diagonal]
  simp only [s.square]
  exact Matrix.diagonal_one

omit [Fintype A] in
private theorem read_coord : (coord s.index).transpose * coord s.index = 1 := by
  ext i j
  rw [coordTranspose_mul]
  simp [coord,Matrix.one_apply,s.index.injective.eq_iff]

omit [DecidableEq A] in
private theorem coord_read : coord s.index * (coord s.index).transpose = 1 := by
  change (1 : Matrix I I ℚ).submatrix id s.index * (1 : Matrix I I ℚ).transpose.submatrix s.index id = 1
  rw [Matrix.submatrix_mul_equiv,Matrix.transpose_one,Matrix.mul_one,Matrix.submatrix_id_id]

def embed := coord s.index * s.diag
def read := s.diag * (coord s.index).transpose

theorem read_embed : s.read * s.embed = 1 := by
  simp only [read,embed,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ _ s.diag,s.read_coord,Matrix.one_mul,s.diag_sq]

theorem embed_read : s.embed * s.read = 1 := by
  simp only [read,embed,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s.diag,s.diag_sq,Matrix.one_mul,s.coord_read]

def matching (X : FilteredProblem I) : Matching (A := A) X.D where
  embed := s.embed
  read := s.read
  homotopy := 0
  reverse := 0
  read_embed := s.read_embed
  decomposition := by simp [s.embed_read]
  read_homotopy := Matrix.mul_zero _
  homotopy_embed := Matrix.zero_mul _
  homotopy_sq := Matrix.zero_mul _
  pivot := by simp

private theorem grade_embed (X : FilteredProblem I) : Respects X.q (X.q ∘ s.index) s.embed := by
  intro z a hn
  have eq : z = s.index a := by
    by_contra ne
    exact hn (by simp [embed,diag,Matrix.mul_diagonal,coord,ne])
  rw [eq]
  exact le_rfl

private theorem grade_read (X : FilteredProblem I) : Respects (X.q ∘ s.index) X.q s.read := by
  intro z a hn
  have eq : a = s.index z := by
    by_contra ne
    exact hn (by simp [read,diag,Matrix.diagonal_mul,coord,Matrix.submatrix_apply,Ne.symm ne])
  rw [eq]
  exact le_rfl

def cancellation (X : FilteredProblem I) : FilteredProblem.Cancellation X A where
  degree := X.q ∘ s.index
  matching := s.matching X
  embed_filtered := s.grade_embed X
  read_filtered := s.grade_read X
  hom_filtered := fun _ _ hn => (hn rfl).elim

def problem (X : FilteredProblem I) : FilteredProblem A := (s.cancellation X).reduce

theorem differential (X : FilteredProblem I) :
    (s.problem X).D = s.diag * X.D.submatrix s.index s.index * s.diag := by
  change s.read * X.D * s.embed - s.read * X.D * 0 * X.D * s.embed = _
  simp only [Matrix.mul_zero,Matrix.zero_mul,sub_zero]
  rw [read,embed,← block_eq s.index s.index X.D]
  simp only [Matrix.mul_assoc]

theorem evaluation (X : FilteredProblem I) :
    (s.problem X).U = X.U.submatrix id s.index * s.diag := by
  change X.U * (s.matching X).incl = _
  rw [Matching.incl_eq]
  change X.U * (s.embed - 0 * X.D * s.embed) = _
  simp only [Matrix.zero_mul,sub_zero,embed,← Matrix.mul_assoc]
  congr 1
  ext i j
  exact mul_coord _ _ _ _

theorem solved (X : FilteredProblem I) (h : (s.problem X).Solved) : X.Solved :=
  (s.cancellation X).solved_of_reduce h

end SignedChart
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
