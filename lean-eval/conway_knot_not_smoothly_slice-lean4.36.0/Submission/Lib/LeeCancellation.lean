-- Adapted from: here:o025
import Mathlib

/-! Simultaneous Gaussian cancellation of invertible pairs in a square-zero
differential. The inclusion and projection are expressed on the total basis so
that the same identities can be transposed for dual cycles. -/

namespace Submission.Lib.LeeCancellation

open Matrix

section Contraction

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- A partial inverse to the differential on disjoint pairs, together with
the coordinate inclusion and projection on the remaining generators. -/
structure Matching (D : Matrix I I ℚ) where
  embed : Matrix I A ℚ
  read : Matrix A I ℚ
  homotopy : Matrix I I ℚ
  reverse : Matrix I I ℚ
  read_embed : read * embed = 1
  decomposition : embed * read + homotopy * reverse + reverse * homotopy = 1
  read_homotopy : read * homotopy = 0
  homotopy_embed : homotopy * embed = 0
  homotopy_sq : homotopy * homotopy = 0
  pivot : homotopy * D * homotopy = homotopy

namespace Matching
variable {D : Matrix I I ℚ} (C : Matching (A := A) D)

/-- The chain projection associated to the partial inverse. -/
def retract := 1 - D * C.homotopy - C.homotopy * D

def incl := C.retract * C.embed
def proj := C.read * C.retract

/-- The Schur complement on the remaining generators. -/
def reduced := C.read * D * C.embed - C.read * D * C.homotopy * D * C.embed

theorem retract_homotopy : C.retract * C.homotopy = 0 := by
  simp only [retract, sub_mul, one_mul, C.pivot,
    Matrix.mul_assoc D, C.homotopy_sq, Matrix.mul_zero, sub_zero, sub_self]

theorem homotopy_retract : C.homotopy * C.retract = 0 := by
  simp only [retract, mul_sub, mul_one, ← Matrix.mul_assoc, C.pivot, C.homotopy_sq,
    Matrix.zero_mul, sub_self]

theorem commutes (sq : D * D = 0) : D * C.retract = C.retract * D := by
  simp only [retract, mul_sub, sub_mul, one_mul, mul_one,
    ← Matrix.mul_assoc D D, Matrix.mul_assoc C.homotopy D, sq,
    Matrix.zero_mul, Matrix.mul_zero, sub_zero, Matrix.mul_assoc]

theorem idempotent (sq : D * D = 0) : C.retract * C.retract = C.retract := by
  conv_lhs => lhs; rw [retract]
  rw [sub_mul, sub_mul, one_mul, Matrix.mul_assoc, C.homotopy_retract, Matrix.mul_zero,
    Matrix.mul_assoc, C.commutes sq, ← Matrix.mul_assoc, C.homotopy_retract, Matrix.zero_mul]
  simp

theorem incl_eq : C.incl = C.embed - C.homotopy * D * C.embed := by
  rw [incl, retract, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc D,
    C.homotopy_embed, Matrix.mul_zero, sub_zero]

theorem proj_eq : C.proj = C.read - C.read * D * C.homotopy := by
  rw [proj, retract, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    C.read_homotopy, Matrix.zero_mul, sub_zero]

theorem proj_incl (sq : D * D = 0) : C.proj * C.incl = 1 := by
  have h : C.retract * C.incl = C.incl := by
    rw [incl, ← Matrix.mul_assoc, C.idempotent sq]
  rw [proj, Matrix.mul_assoc, h, C.incl_eq, Matrix.mul_sub, C.read_embed,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, C.read_homotopy, Matrix.zero_mul,
    Matrix.zero_mul, sub_zero]

theorem incl_proj (sq : D * D = 0) : C.incl * C.proj = C.retract := by
  have h := congrArg (fun M => C.retract * M * C.retract) C.decomposition
  simp only [mul_add, add_mul, mul_one, C.idempotent sq, ← Matrix.mul_assoc C.retract C.homotopy,
    C.retract_homotopy, Matrix.zero_mul, add_zero] at h
  simp only [Matrix.mul_assoc, C.homotopy_retract, Matrix.mul_zero, add_zero] at h
  simpa only [incl, proj, Matrix.mul_assoc] using h

theorem reduced_eq (sq : D * D = 0) : C.reduced = C.proj * D * C.incl := by
  have h : C.retract * C.incl = C.incl := by
    rw [incl, ← Matrix.mul_assoc, C.idempotent sq]
  rw [proj, Matrix.mul_assoc C.read C.retract D, ← C.commutes sq,
    Matrix.mul_assoc, Matrix.mul_assoc, h, C.incl_eq, Matrix.mul_sub, Matrix.mul_sub,
    reduced]
  simp only [Matrix.mul_assoc]

theorem chain_incl (sq : D * D = 0) : D * C.incl = C.incl * C.reduced := by
  rw [C.reduced_eq sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, C.incl_proj sq,
    ← C.commutes sq, Matrix.mul_assoc, incl, ← Matrix.mul_assoc C.retract, C.idempotent sq]

theorem chain_proj (sq : D * D = 0) : C.reduced * C.proj = C.proj * D := by
  rw [C.reduced_eq sq, Matrix.mul_assoc, C.incl_proj sq, Matrix.mul_assoc, C.commutes sq,
    ← Matrix.mul_assoc, proj, Matrix.mul_assoc C.read C.retract, C.idempotent sq]

theorem reduced_sq (sq : D * D = 0) : C.reduced * C.reduced = 0 := by
  conv_lhs => rhs; rw [C.reduced_eq sq]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C.chain_proj sq, Matrix.mul_assoc _ D D,
    sq, Matrix.mul_zero, Matrix.zero_mul]

end Matching
end Contraction


section Blocks

variable {I A P : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype P] [DecidableEq P]

/-- Inclusion of a coordinate block. Its transpose restricts to the same block. -/
def coord {X : Type*} (f : X → I) : Matrix I X ℚ :=
  (1 : Matrix I I ℚ).submatrix id f

theorem mul_coord {X J : Type*} (M : Matrix J I ℚ) (f : X → I) (j : J) (x : X) :
    (M * coord f) j x = M j (f x) := by
  change (M * (1 : Matrix I I ℚ)) j (f x) = _
  rw [Matrix.mul_one]

theorem coordTranspose_mul {X J : Type*} (f : X → I) (M : Matrix I J ℚ) (x : X) (j : J) :
    ((coord f).transpose * M) x j = M (f x) j := by
  change ((1 : Matrix I I ℚ).transpose * M) (f x) j = _
  rw [Matrix.transpose_one,Matrix.one_mul]

theorem block_eq {X Y : Type*} (f : X → I) (g : Y → I) (D : Matrix I I ℚ) :
    (coord f).transpose * D * coord g = D.submatrix f g := by
  ext
  rw [mul_coord,coordTranspose_mul]
  rfl

private theorem same_block {X : Type*} [DecidableEq X] (f : X → I) (hf : Function.Injective f) :
    (coord f).transpose * coord f = 1 := by
  ext x y
  rw [coordTranspose_mul]
  simp [coord, Matrix.one_apply, hf.eq_iff]

private theorem other_block {X Y : Type*} (f : X → I) (g : Y → I) (h : ∀ x y, f x ≠ g y) :
    (coord f).transpose * coord g = 0 := by
  ext x y
  rw [coordTranspose_mul]
  simp [coord, h]

variable (e : A ⊕ P ⊕ P ≃ I)

def keep (a : A) : I := e (.inl a)
def lower (p : P) : I := e (.inr (.inl p))
def upper (p : P) : I := e (.inr (.inr p))

omit [DecidableEq A] [DecidableEq P] in
private theorem block_sum :
    coord (keep e) * (coord (keep e)).transpose +
    coord (lower e) * (coord (lower e)).transpose +
    coord (upper e) * (coord (upper e)).transpose = 1 := by
  ext i j
  have h := congrFun (congrFun (Matrix.mul_one (1 : Matrix I I ℚ)) i) j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have symm (k : I) : (1 : Matrix I I ℚ) j k = (1 : Matrix I I ℚ) k j :=
    congrFun (congrFun (Matrix.transpose_one (n := I) (α := ℚ)) k) j
  let m := (1 : Matrix I I ℚ)
  change (∑ a, m i (keep e a) * m j (keep e a)) +
      (∑ b, m i (lower e b) * m j (lower e b)) +
      (∑ b, m i (upper e b) * m j (upper e b)) = m i j
  simp_rw [show ∀ k, m j k = m k j from symm, add_assoc]
  exact h

/-- Cancel a whole invertible block of the total differential at once. The
equivalence partitions all generators into remaining, lower, and upper generators.
The middle-to-last block of the differential has inverse U. -/
def matchBlocks (D : Matrix I I ℚ) (U : Matrix P P ℚ)
    (left : U * D.submatrix (upper e) (lower e) = 1)
    (right : D.submatrix (upper e) (lower e) * U = 1) : Matching (A := A) D := by
  let A₀ := coord (keep e)
  let L := coord (lower e)
  let T := coord (upper e)
  let M := D.submatrix (upper e) (lower e)
  have hAA : A₀.transpose * A₀ = 1 := same_block _ (fun _ _ h => Sum.inl.inj (e.injective h))
  have hLL : L.transpose * L = 1 := same_block _
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h)))
  have hTT : T.transpose * T = 1 := same_block _
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj (e.injective h)))
  have hAL : A₀.transpose * L = 0 := other_block _ _ (fun _ _ h => by cases e.injective h)
  have hTA : T.transpose * A₀ = 0 := other_block _ _ (fun _ _ h => by cases e.injective h)
  have hTL : T.transpose * L = 0 := other_block _ _
    (fun _ _ h => by cases Sum.inr.inj (e.injective h))
  have hD : T.transpose * D * L = M := block_eq _ _ _
  refine ⟨A₀,A₀.transpose,L * U * T.transpose,T * M * L.transpose,hAA,?_,?_,?_,?_,?_⟩
  · have h₁ : L * U * T.transpose * (T * M * L.transpose) =
        L * (U * (T.transpose * T) * M) * L.transpose := by simp only [Matrix.mul_assoc]
    have h₂ : T * M * L.transpose * (L * U * T.transpose) =
        T * (M * (L.transpose * L) * U) * T.transpose := by simp only [Matrix.mul_assoc]
    rw [h₁,h₂,hLL,hTT,Matrix.mul_one,Matrix.mul_one,left,right,Matrix.mul_one,Matrix.mul_one]
    exact block_sum e
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hAL,Matrix.zero_mul,Matrix.zero_mul]
  · rw [Matrix.mul_assoc (L * U),hTA,Matrix.mul_zero]
  · calc
      _ = L * U * (T.transpose * L) * U * T.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTL, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · calc
      _ = L * (U * (T.transpose * D * L)) * U * T.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hD,left,Matrix.mul_one]

variable (D : Matrix I I ℚ) (U : Matrix P P ℚ)
    (left : U * D.submatrix (upper e) (lower e) = 1)
    (right : D.submatrix (upper e) (lower e) * U = 1)

theorem matchBlocks_incl :
    (matchBlocks e D U left right).incl =
      coord (keep e) - coord (lower e) * U * D.submatrix (upper e) (keep e) := by
  rw [Matching.incl_eq, ← block_eq]
  change coord (keep e) - coord (lower e) * U * (coord (upper e)).transpose * D * coord (keep e) = _
  simp only [Matrix.mul_assoc]

theorem matchBlocks_proj :
    (matchBlocks e D U left right).proj =
      (coord (keep e)).transpose - D.submatrix (keep e) (lower e) * U * (coord (upper e)).transpose := by
  rw [Matching.proj_eq, ← block_eq]
  change (coord (keep e)).transpose - (coord (keep e)).transpose * D * (coord (lower e) * U * (coord (upper e)).transpose) = _
  simp only [Matrix.mul_assoc]

/-- The differential between the surviving coordinates is its original block
minus the composite through the cancelled block. -/
theorem matchBlocks_reduced :
    (matchBlocks e D U left right).reduced =
      D.submatrix (keep e) (keep e) -
      D.submatrix (keep e) (lower e) * U * D.submatrix (upper e) (keep e) := by
  simp only [← block_eq]
  change (coord (keep e)).transpose * D * coord (keep e) -
      (coord (keep e)).transpose * D * (coord (lower e) * U * (coord (upper e)).transpose) *
      D * coord (keep e) = _
  simp only [Matrix.mul_assoc]

end Blocks
end Submission.Lib.LeeCancellation
