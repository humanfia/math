import Submission.CM163EliminationSecondFinal

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

def sparseOne : SparseIntPolynomial := [(0, 1)]

def sparsePowFast (p : SparseIntPolynomial) : Nat → SparseIntPolynomial
  | 0 => sparseOne
  | n + 1 => sparseMulFast p (sparsePowFast p n)

def sparseFactorProduct : List (Nat × SparseIntPolynomial) →
    SparseIntPolynomial
  | [] => sparseOne
  | (n, p) :: ps =>
      sparseMulFast (sparsePowFast p n) (sparseFactorProduct ps)

def cofactorProductData : SparseIntPolynomial :=
  sparseNeg (sparseFactorProduct cofactorFactorData)

theorem cofactor_factorization_data :
    cofactorProductData = cofactorData := by
  decide +kernel

def guilleraCubicData : SparseIntPolynomial :=
  [(0, 2), (1, 28), (2, -4), (3, 1)]

def discriminantFactorData : SparseIntPolynomial :=
  sparseShift 116 (sparseMulFast guilleraCubicData cofactorData)

theorem discriminant_factorization_data :
    discriminantFactorData = secondDData := by
  decide +kernel

theorem sparseEval_powFast {R : Type*} [CommRing R]
    (x : R) (p : SparseIntPolynomial) (n : Nat) :
    sparseEval x (sparsePowFast p n) = sparseEval x p ^ n := by
  induction n with
  | zero => norm_num [sparsePowFast, sparseOne, sparseEval]
  | succ n ih =>
      rw [sparsePowFast, sparseEval_mulFast, ih, pow_succ']

theorem sparseEval_factorProduct {R : Type*} [CommRing R]
    (x : R) (ps : List (Nat × SparseIntPolynomial)) :
    sparseEval x (sparseFactorProduct ps) =
      (ps.map fun np => sparseEval x np.2 ^ np.1).prod := by
  induction ps with
  | nil => norm_num [sparseFactorProduct, sparseOne, sparseEval]
  | cons np ps ih =>
      simp only [sparseFactorProduct, sparseEval_mulFast,
        sparseEval_powFast, ih, List.map_cons, List.prod_cons]

theorem cofactor_factorization {R : Type*} [CommRing R] (x : R) :
    sparseEval x cofactorData =
      -((cofactorFactorData.map fun np =>
        sparseEval x np.2 ^ np.1).prod) := by
  have h := congrArg (sparseEval x) cofactor_factorization_data
  simpa [cofactorProductData, sparseEval_neg,
    sparseEval_factorProduct] using h.symm

theorem discriminant_factorization {R : Type*} [CommRing R] (x : R) :
    sparseEval x secondDData =
      x ^ 116 * (x ^ 3 - 4 * x ^ 2 + 28 * x + 2) *
        sparseEval x cofactorData := by
  have h := congrArg (sparseEval x) discriminant_factorization_data
  simp only [discriminantFactorData, sparseEval_shift,
    sparseEval_mulFast] at h
  norm_num [guilleraCubicData, sparseEval] at h
  ring_nf at h ⊢
  exact h.symm

end CM163EliminationCertificate
