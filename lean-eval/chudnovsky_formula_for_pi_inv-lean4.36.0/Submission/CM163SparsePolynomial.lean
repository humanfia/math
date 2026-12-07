import Mathlib.Tactic.Ring.RingNF
import Submission.CM163EliminationSparseTypes

set_option warningAsError false

namespace CM163SparsePolynomial

open CM163EliminationSparseData

def sparseEval {R : Type*} [CommRing R] (x : R) :
    SparseIntPolynomial → R
  | [] => 0
  | (n, c) :: p => (c : R) * x ^ n + sparseEval x p

def sparseInsert (t : Nat × Int) :
    SparseIntPolynomial → SparseIntPolynomial
  | [] => if t.2 = 0 then [] else [t]
  | u :: p =>
      if t.1 < u.1 then
        if t.2 = 0 then u :: p else t :: u :: p
      else if t.1 = u.1 then
        if t.2 + u.2 = 0 then p else (t.1, t.2 + u.2) :: p
      else u :: sparseInsert t p

def sparseNormalize : SparseIntPolynomial → SparseIntPolynomial
  | [] => []
  | t :: p => sparseInsert t (sparseNormalize p)

def sparseAdd (p q : SparseIntPolynomial) : SparseIntPolynomial :=
  sparseNormalize (p ++ q)

def sparseNeg : SparseIntPolynomial → SparseIntPolynomial
  | [] => []
  | t :: p => (t.1, -t.2) :: sparseNeg p

def sparseSub (p q : SparseIntPolynomial) : SparseIntPolynomial :=
  sparseAdd p (sparseNeg q)

def sparseScaleShift (t : Nat × Int) :
    SparseIntPolynomial → SparseIntPolynomial
  | [] => []
  | u :: p => (t.1 + u.1, t.2 * u.2) :: sparseScaleShift t p

def sparseMulRaw (p q : SparseIntPolynomial) : SparseIntPolynomial :=
  p.flatMap fun t => sparseScaleShift t q

def sparseMul (p q : SparseIntPolynomial) : SparseIntPolynomial :=
  sparseNormalize (sparseMulRaw p q)

def sparseShift (n : Nat) : SparseIntPolynomial → SparseIntPolynomial
  | [] => []
  | t :: p => (n + t.1, t.2) :: sparseShift n p

def bivariateEval {R : Type*} [CommRing R] (x y : R) :
    SparseBivariatePolynomial → R
  | [] => 0
  | p :: ps => sparseEval x p + y * bivariateEval x y ps

def bivariateAdd : SparseBivariatePolynomial → SparseBivariatePolynomial →
    SparseBivariatePolynomial
  | [], q => q
  | p, [] => p
  | p :: ps, q :: qs => sparseAdd p q :: bivariateAdd ps qs

def bivariateNeg : SparseBivariatePolynomial → SparseBivariatePolynomial
  | [] => []
  | p :: ps => sparseNeg p :: bivariateNeg ps

def bivariateSub (p q : SparseBivariatePolynomial) :
    SparseBivariatePolynomial := bivariateAdd p (bivariateNeg q)

def bivariateScale (p : SparseIntPolynomial) :
    SparseBivariatePolynomial → SparseBivariatePolynomial
  | [] => []
  | q :: qs => sparseMul p q :: bivariateScale p qs

def bivariateMul : SparseBivariatePolynomial → SparseBivariatePolynomial →
    SparseBivariatePolynomial
  | [], _ => []
  | p :: ps, q =>
      bivariateAdd (bivariateScale p q) ([] :: bivariateMul ps q)

def bivariateXShift (n : Nat) :
    SparseBivariatePolynomial → SparseBivariatePolynomial
  | [] => []
  | p :: ps => sparseShift n p :: bivariateXShift n ps

def bivariateYShift (n : Nat) (p : SparseBivariatePolynomial) :
    SparseBivariatePolynomial := List.replicate n [] ++ p

/-- Linear merge for already sorted sparse rows.  The certificate tables are
checked separately to be sorted and nonzero. -/
def sparseMerge : SparseIntPolynomial → SparseIntPolynomial →
    SparseIntPolynomial
  | [], q => q
  | p, [] => p
  | (n, c) :: p, (m, d) :: q =>
      if n < m then (n, c) :: sparseMerge p ((m, d) :: q)
      else if m < n then (m, d) :: sparseMerge ((n, c) :: p) q
      else if c + d = 0 then sparseMerge p q
      else (n, c + d) :: sparseMerge p q
termination_by p q => p.length + q.length

def sparseMulFast : SparseIntPolynomial → SparseIntPolynomial →
    SparseIntPolynomial
  | [], _ => []
  | t :: p, q => sparseMerge (sparseScaleShift t q) (sparseMulFast p q)

def bivariateAddFast : SparseBivariatePolynomial →
    SparseBivariatePolynomial → SparseBivariatePolynomial
  | [], q => q
  | p, [] => p
  | p :: ps, q :: qs => sparseMerge p q :: bivariateAddFast ps qs

def bivariateNegFast : SparseBivariatePolynomial → SparseBivariatePolynomial
  | [] => []
  | p :: ps => sparseNeg p :: bivariateNegFast ps

def bivariateSubFast (p q : SparseBivariatePolynomial) :
    SparseBivariatePolynomial := bivariateAddFast p (bivariateNegFast q)

def bivariateScaleFast (p : SparseIntPolynomial) :
    SparseBivariatePolynomial → SparseBivariatePolynomial
  | [] => []
  | q :: qs => sparseMulFast p q :: bivariateScaleFast p qs

def bivariateMulFast : SparseBivariatePolynomial →
    SparseBivariatePolynomial → SparseBivariatePolynomial
  | [], _ => []
  | p :: ps, q =>
      bivariateAddFast (bivariateScaleFast p q)
        ([] :: bivariateMulFast ps q)

def bivariateXShiftFast (n : Nat) :
    SparseBivariatePolynomial → SparseBivariatePolynomial
  | [] => []
  | p :: ps => sparseShift n p :: bivariateXShiftFast n ps

def bivariateYShiftFast (n : Nat) (p : SparseBivariatePolynomial) :
    SparseBivariatePolynomial := List.replicate n [] ++ p

theorem sparseEval_insert {R : Type*} [CommRing R]
    (x : R) (t : Nat × Int) (p : SparseIntPolynomial) :
    sparseEval x (sparseInsert t p) =
      (t.2 : R) * x ^ t.1 + sparseEval x p := by
  induction p with
  | nil =>
      by_cases hc : t.2 = 0
      · simp [sparseInsert, sparseEval, hc]
      · simp [sparseInsert, sparseEval, hc]
  | cons u p ih =>
      rcases t with ⟨n, c⟩
      rcases u with ⟨m, d⟩
      by_cases hnm : n < m
      · by_cases hc : c = 0
        · subst c
          simp [sparseInsert, sparseEval, hnm]
        · simp [sparseInsert, sparseEval, hnm, hc]
      · by_cases heq : n = m
        · subst m
          by_cases hcd : c + d = 0
          · have hcast : (c : R) + (d : R) = 0 := by
              have hc := congrArg (Int.castRingHom R) hcd
              simpa using hc
            simp [sparseInsert, sparseEval, hcd]
            calc
              sparseEval x p = 0 * x ^ n + sparseEval x p := by ring
              _ = ((c : R) + (d : R)) * x ^ n + sparseEval x p := by
                rw [hcast]
              _ = (c : R) * x ^ n + ((d : R) * x ^ n + sparseEval x p) := by
                ring
          · simp [sparseInsert, sparseEval, hcd]
            ring
        · simp [sparseInsert, sparseEval, hnm, heq, ih]
          ring

theorem sparseEval_normalize {R : Type*} [CommRing R]
    (x : R) (p : SparseIntPolynomial) :
    sparseEval x (sparseNormalize p) = sparseEval x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
      rw [sparseNormalize, sparseEval_insert, ih, sparseEval]

theorem sparseEval_append {R : Type*} [CommRing R]
    (x : R) (p q : SparseIntPolynomial) :
    sparseEval x (p ++ q) = sparseEval x p + sparseEval x q := by
  induction p with
  | nil => simp [sparseEval]
  | cons t p ih =>
      rcases t with ⟨n, c⟩
      simp [sparseEval, ih]
      ring

theorem sparseEval_add {R : Type*} [CommRing R]
    (x : R) (p q : SparseIntPolynomial) :
    sparseEval x (sparseAdd p q) = sparseEval x p + sparseEval x q := by
  rw [sparseAdd, sparseEval_normalize, sparseEval_append]

theorem sparseEval_neg {R : Type*} [CommRing R]
    (x : R) (p : SparseIntPolynomial) :
    sparseEval x (sparseNeg p) = -sparseEval x p := by
  induction p with
  | nil => simp [sparseNeg, sparseEval]
  | cons t p ih =>
      rcases t with ⟨n, c⟩
      simp only [sparseNeg, sparseEval, ih]
      push_cast
      ring

theorem sparseEval_sub {R : Type*} [CommRing R]
    (x : R) (p q : SparseIntPolynomial) :
    sparseEval x (sparseSub p q) = sparseEval x p - sparseEval x q := by
  rw [sparseSub, sparseEval_add, sparseEval_neg]
  ring

theorem sparseEval_scaleShift {R : Type*} [CommRing R]
    (x : R) (t : Nat × Int) (p : SparseIntPolynomial) :
    sparseEval x (sparseScaleShift t p) =
      ((t.2 : R) * x ^ t.1) * sparseEval x p := by
  induction p with
  | nil => simp [sparseScaleShift, sparseEval]
  | cons u p ih =>
      rcases t with ⟨n, c⟩
      rcases u with ⟨m, d⟩
      simp only [sparseScaleShift, sparseEval, ih, pow_add]
      push_cast
      ring

theorem sparseEval_flatMap_scaleShift {R : Type*} [CommRing R]
    (x : R) (p q : SparseIntPolynomial) :
    sparseEval x (p.flatMap fun t => sparseScaleShift t q) =
      sparseEval x p * sparseEval x q := by
  induction p with
  | nil => simp [sparseEval]
  | cons t p ih =>
      rw [List.flatMap_cons, sparseEval_append,
        sparseEval_scaleShift, ih]
      simp only [sparseEval]
      ring

theorem sparseEval_mul {R : Type*} [CommRing R]
    (x : R) (p q : SparseIntPolynomial) :
    sparseEval x (sparseMul p q) = sparseEval x p * sparseEval x q := by
  rw [sparseMul, sparseEval_normalize, sparseMulRaw,
    sparseEval_flatMap_scaleShift]

theorem sparseEval_shift {R : Type*} [CommRing R]
    (x : R) (n : Nat) (p : SparseIntPolynomial) :
    sparseEval x (sparseShift n p) = x ^ n * sparseEval x p := by
  induction p with
  | nil => simp [sparseShift, sparseEval]
  | cons t p ih =>
      rcases t with ⟨m, c⟩
      simp only [sparseShift, sparseEval, ih, pow_add]
      ring

theorem bivariateEval_add {R : Type*} [CommRing R]
    (x y : R) (p q : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateAdd p q) =
      bivariateEval x y p + bivariateEval x y q := by
  induction p generalizing q with
  | nil => simp [bivariateAdd, bivariateEval]
  | cons p ps ih =>
      cases q with
      | nil => simp [bivariateAdd, bivariateEval]
      | cons q qs =>
          simp only [bivariateAdd, bivariateEval, sparseEval_add, ih]
          ring

theorem bivariateEval_neg {R : Type*} [CommRing R]
    (x y : R) (p : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateNeg p) = -bivariateEval x y p := by
  induction p with
  | nil => simp [bivariateNeg, bivariateEval]
  | cons p ps ih =>
      simp only [bivariateNeg, bivariateEval, sparseEval_neg, ih]
      ring

theorem bivariateEval_sub {R : Type*} [CommRing R]
    (x y : R) (p q : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateSub p q) =
      bivariateEval x y p - bivariateEval x y q := by
  rw [bivariateSub, bivariateEval_add, bivariateEval_neg]
  ring

theorem bivariateEval_scale {R : Type*} [CommRing R]
    (x y : R) (p : SparseIntPolynomial) (q : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateScale p q) =
      sparseEval x p * bivariateEval x y q := by
  induction q with
  | nil => simp [bivariateScale, bivariateEval]
  | cons q qs ih =>
      simp only [bivariateScale, bivariateEval, sparseEval_mul, ih]
      ring

theorem bivariateEval_mul {R : Type*} [CommRing R]
    (x y : R) (p q : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateMul p q) =
      bivariateEval x y p * bivariateEval x y q := by
  induction p with
  | nil => simp [bivariateMul, bivariateEval]
  | cons p ps ih =>
      rw [bivariateMul, bivariateEval_add, bivariateEval_scale,
        bivariateEval, ih]
      simp only [bivariateEval, sparseEval]
      ring

theorem bivariateEval_xShift {R : Type*} [CommRing R]
    (x y : R) (n : Nat) (p : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateXShift n p) =
      x ^ n * bivariateEval x y p := by
  induction p with
  | nil => simp [bivariateXShift, bivariateEval]
  | cons p ps ih =>
      simp only [bivariateXShift, bivariateEval,
        sparseEval_shift, ih]
      ring

theorem bivariateEval_replicate_nil {R : Type*} [CommRing R]
    (x y : R) (n : Nat) (p : SparseBivariatePolynomial) :
    bivariateEval x y (List.replicate n [] ++ p) =
      y ^ n * bivariateEval x y p := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp [List.replicate_succ, bivariateEval, sparseEval, ih, pow_succ]
      ring

theorem bivariateEval_yShift {R : Type*} [CommRing R]
    (x y : R) (n : Nat) (p : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateYShift n p) =
      y ^ n * bivariateEval x y p := by
  exact bivariateEval_replicate_nil x y n p

theorem sparseEval_merge {R : Type*} [CommRing R]
    (x : R) (p q : SparseIntPolynomial) :
    sparseEval x (sparseMerge p q) = sparseEval x p + sparseEval x q := by
  fun_induction sparseMerge p q <;>
    simp_all only [sparseEval] <;>
    ring_nf
  · rename_i n c p m d q hnm hmn hcd ih
    have heq : n = m :=
      Nat.le_antisymm (Nat.le_of_not_gt hmn) (Nat.le_of_not_gt hnm)
    subst m
    have hcast : (c : R) + (d : R) = 0 := by
      have hc := congrArg (Int.castRingHom R) hcd
      simpa using hc
    rw [show sparseEval x p + sparseEval x q + (c : R) * x ^ n +
        x ^ n * (d : R) = sparseEval x p + sparseEval x q +
          ((c : R) + (d : R)) * x ^ n by ring, hcast]
    ring
  · rename_i n c p m d q hnm hmn hcd ih
    have heq : n = m :=
      Nat.le_antisymm (Nat.le_of_not_gt hmn) (Nat.le_of_not_gt hnm)
    subst m
    rw [Int.cast_add]
    ring

theorem sparseEval_mulFast {R : Type*} [CommRing R]
    (x : R) (p q : SparseIntPolynomial) :
    sparseEval x (sparseMulFast p q) =
      sparseEval x p * sparseEval x q := by
  induction p with
  | nil => simp [sparseMulFast, sparseEval]
  | cons t p ih =>
      rw [sparseMulFast, sparseEval_merge, sparseEval_scaleShift, ih]
      simp only [sparseEval]
      ring

theorem bivariateEval_addFast {R : Type*} [CommRing R]
    (x y : R) (p q : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateAddFast p q) =
      bivariateEval x y p + bivariateEval x y q := by
  induction p generalizing q with
  | nil => simp [bivariateAddFast, bivariateEval]
  | cons p ps ih =>
      cases q with
      | nil => simp [bivariateAddFast, bivariateEval]
      | cons q qs =>
          simp only [bivariateAddFast, bivariateEval, sparseEval_merge, ih]
          ring

theorem bivariateEval_negFast {R : Type*} [CommRing R]
    (x y : R) (p : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateNegFast p) = -bivariateEval x y p := by
  induction p with
  | nil => simp [bivariateNegFast, bivariateEval]
  | cons p ps ih =>
      simp only [bivariateNegFast, bivariateEval, sparseEval_neg, ih]
      ring

theorem bivariateEval_subFast {R : Type*} [CommRing R]
    (x y : R) (p q : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateSubFast p q) =
      bivariateEval x y p - bivariateEval x y q := by
  rw [bivariateSubFast, bivariateEval_addFast, bivariateEval_negFast]
  ring

theorem bivariateEval_scaleFast {R : Type*} [CommRing R]
    (x y : R) (p : SparseIntPolynomial) (q : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateScaleFast p q) =
      sparseEval x p * bivariateEval x y q := by
  induction q with
  | nil => simp [bivariateScaleFast, bivariateEval]
  | cons q qs ih =>
      simp only [bivariateScaleFast, bivariateEval, sparseEval_mulFast, ih]
      ring

theorem bivariateEval_mulFast {R : Type*} [CommRing R]
    (x y : R) (p q : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateMulFast p q) =
      bivariateEval x y p * bivariateEval x y q := by
  induction p with
  | nil => simp [bivariateMulFast, bivariateEval]
  | cons p ps ih =>
      rw [bivariateMulFast, bivariateEval_addFast, bivariateEval_scaleFast,
        bivariateEval, ih]
      simp only [bivariateEval, sparseEval]
      ring

theorem bivariateEval_xShiftFast {R : Type*} [CommRing R]
    (x y : R) (n : Nat) (p : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateXShiftFast n p) =
      x ^ n * bivariateEval x y p := by
  induction p with
  | nil => simp [bivariateXShiftFast, bivariateEval]
  | cons p ps ih =>
      simp only [bivariateXShiftFast, bivariateEval, sparseEval_shift, ih]
      ring

theorem bivariateEval_yShiftFast {R : Type*} [CommRing R]
    (x y : R) (n : Nat) (p : SparseBivariatePolynomial) :
    bivariateEval x y (bivariateYShiftFast n p) =
      y ^ n * bivariateEval x y p := by
  exact bivariateEval_replicate_nil x y n p

end CM163SparsePolynomial
