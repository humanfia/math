import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.RankMaps

namespace Submission.Obl.Piccirillo__leeRankPositiveTripleFront

open Matrix Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section

/-- A matrix between enhanced bases has a fixed homological degree and
preserves the increasing lower bound on quantum filtration. -/
structure OfDegree {I J : Type} (A : RankModel I) (B : RankModel J)
    (s : ℤ) (M : Matrix J I ℚ) : Prop where
  onEntry : ∀ j i, M j i ≠ 0 → B.hom j = A.hom i + s ∧ A.quant i ≤ B.quant j

theorem OfDegree.mul {I J K : Type} [Fintype J] {A : RankModel I} {B : RankModel J}
    {C : RankModel K} {s t : ℤ} {M : Matrix K J ℚ} {N : Matrix J I ℚ}
    (hM : OfDegree B C t M) (hN : OfDegree A B s N) : OfDegree A C (s+t) (M*N) := by
  constructor
  intro k i h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) h
  obtain ⟨hm,hn⟩ := mul_ne_zero_iff.mp hj
  obtain ⟨h₁,h₂⟩ := hM.onEntry k j hm
  obtain ⟨h₃,h₄⟩ := hN.onEntry j i hn
  exact ⟨by omega,h₄.trans h₂⟩

theorem OfDegree.one {I : Type} (A : RankModel I) : OfDegree A A 0 1 := by
  constructor
  intro j i hi
  by_cases h : j = i
  · simp [h]
  exact (hi (by simp [h])).elim

theorem OfDegree.sub {I J : Type} {A : RankModel I} {B : RankModel J} {s : ℤ}
    {M N : Matrix J I ℚ} (hm : OfDegree A B s M) (hn : OfDegree A B s N) :
    OfDegree A B s (M-N) := by
  constructor
  intro j i hij
  by_cases h : M j i = 0
  · apply hn.onEntry
    intro hh
    exact hij (by simp [h,hh])
  exact hm.onEntry j i h

private theorem rank_le_of_chain {I J : Type} [Fintype I] [Fintype J]
    (A : RankModel I) (B : RankModel J) (dual : Bool) (T : Matrix J I ℚ)
    (hc : B.DualD dual * T = T * A.DualD dual)
    (hg : ∀ j i, T j i ≠ 0 → B.hom j = A.hom i ∧
      signedDegree dual (A.quant i) ≤ signedDegree dual (B.quant j))
    (hr : B.rows * T = A.rows) (k : ℤ) : A.rank dual k ≤ B.rank dual k := by
  let f : RankMap A B dual 0 := {
    T := T
    commutes := hc
    graded := fun j i h => (hg j i h).1
    filtered := fun j i h => by simpa using (hg j i h).2
    scale := fun _ => 1
    scale_ne := fun _ => one_ne_zero
    onRows := by simpa only [Matrix.diagonal_one, Matrix.one_mul] using hr }
  simpa only [add_zero] using f.rank_le k

/-- An ordinary filtered chain map transposes to a comparison of the dual
tests in the opposite direction when it also carries the two test vectors. -/
theorem rank_comparison {I J : Type} [Fintype I] [Fintype J] {A : RankModel I} {B : RankModel J}
    {T : Matrix J I ℚ} (hc : B.D*T = T*A.D) (hg : OfDegree A B 0 T)
    (hr : B.rows*T = A.rows) (hv : T*A.rows.transpose = B.rows.transpose) (k : ℤ) :
    A.rank false k ≤ B.rank false k ∧ B.rank true k ≤ A.rank true k := by
  constructor
  · apply rank_le_of_chain A B false T hc _ hr
    intro j i h
    simpa [signedDegree] using hg.onEntry _ _ h
  · apply rank_le_of_chain B A true T.transpose
    · simpa only [RankModel.DualD, ite_true, transpose_mul] using congrArg transpose hc.symm
    · intro i j h
      obtain ⟨hh,hq⟩ := hg.onEntry j i h
      exact ⟨by omega, neg_le_neg hq⟩
    · simpa only [transpose_mul, transpose_transpose] using congrArg transpose hv

/-- Coordinate inclusion for a selected family of basis elements. -/
def incMatrix {I K : Type} (f : K → I) : Matrix I K ℚ :=
  fun i k => if i = f k then 1 else 0

theorem mul_inc {I K J : Type} [Fintype I] (f : K → I) (T : Matrix J I ℚ) (j : J) (k : K) :
    (T * incMatrix f) j k = T j (f k) := by
  simp [Matrix.mul_apply, incMatrix, mul_ite]

theorem proj_mul {I K J : Type} [Fintype I] (f : K → I) (T : Matrix I J ℚ) (k : K) (j : J) :
    ((incMatrix f).transpose * T) k j = T (f k) j := by
  simp [Matrix.mul_apply, incMatrix, ite_mul]

/-- The coordinates kept and the two ends of a collection of disjoint pivots. -/
structure Partition (I K M : Type) where
  equiv : (K ⊕ (M ⊕ M)) ≃ I

namespace Partition
variable {I K M : Type} (p : Partition I K M)

def keep (k : K) := p.equiv (.inl k)
def low (m : M) := p.equiv (.inr (.inl m))
def high (m : M) := p.equiv (.inr (.inr m))

abbrev U := incMatrix p.keep
abbrev L := incMatrix p.low
abbrev H := incMatrix p.high

private theorem complete [Fintype K] [Fintype M] :
    p.U*p.U.transpose + p.L*p.L.transpose + p.H*p.H.transpose = 1 := by
  ext i j
  obtain ⟨k,rfl⟩ := p.equiv.surjective i
  obtain ⟨l,rfl⟩ := p.equiv.surjective j
  rcases k with k | k | k <;> rcases l with l | l | l <;>
    simp [U,L,H,incMatrix,keep,low,high,Matrix.mul_apply,ite_mul,Matrix.one_apply,eq_comm]

variable [Fintype I] [Fintype K] [Fintype M] (A : RankModel I) (S : Matrix M M ℚ)

/-- The inverse pivot embedded as a partial homotopy. -/
def homotopy := p.L * S * p.H.transpose

/-- The differential left after simultaneous elimination of the pivots. -/
def reduced : RankModel K where
  hom k := A.hom (p.keep k)
  quant k := A.quant (p.keep k)
  rows := A.rows * p.U
  D := p.U.transpose * (A.D - A.D*p.homotopy S*A.D) * p.U

theorem reduced_entry (z a : K) :
    (p.reduced A S).D z a = A.D (p.keep z) (p.keep a) -
      (A.D * p.homotopy S * A.D) (p.keep z) (p.keep a) := by
  simp [reduced,mul_inc,proj_mul]

private theorem uDegree : OfDegree (p.reduced A S) A 0 p.U := by
  constructor
  intro i k h
  by_cases he : i = p.keep k
  · simp [he,reduced]
  exact (h (by simp [U,incMatrix,he])).elim

private theorem uTransposeDegree : OfDegree A (p.reduced A S) 0 p.U.transpose := by
  constructor
  intro k i h
  have he : i = p.keep k := by
    by_contra hn
    exact h (by simp [U,incMatrix,hn])
  simp [he,reduced]

/-- Eliminate a square invertible block. The inverse pivot preserves filtration
and has homological degree minus one. The row and vector hypotheses ensure the
two tests descend through both comparison maps. -/
theorem rank_reduced (dsq : A.D*A.D = 0)
    (sl : S*(p.H.transpose*A.D*p.L) = 1) (sr : (p.H.transpose*A.D*p.L)*S = 1)
    (dg : OfDegree A A 1 A.D) (hg : OfDegree A A (-1) (p.homotopy S))
    (rL : A.rows*p.L = 0) (vH : p.H.transpose*A.rows.transpose = 0)
    (rDL : A.rows*A.D*p.L = 0) (vHD : p.H.transpose*A.D*A.rows.transpose = 0)
    (dual : Bool) (k : ℤ) : A.rank dual k = (p.reduced A S).rank dual k := by
  let D := A.D
  let h := p.homotopy S
  let X := 1 - h*D
  let Y := 1 - D*h
  let i := X*p.U
  let q := p.U.transpose*Y
  have dhd : D*X = Y*D := by simp [X,Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  have xl : X*p.L = 0 := by
    have ht : h*D*p.L = p.L := by
      dsimp only [h,homotopy,D]
      simpa only [Matrix.mul_assoc,Matrix.mul_one] using congrArg (p.L * ·) sl
    simp [X,Matrix.sub_mul,ht]
  have hy : p.H.transpose*Y = 0 := by
    have ht : p.H.transpose*(D*h) = p.H.transpose := by
      dsimp only [h,homotopy,D]
      simpa only [← Matrix.mul_assoc,Matrix.one_mul] using congrArg (· * p.H.transpose) sr
    simp [Y,Matrix.mul_sub,ht]
  have xy : i*q = X*Y := by
    have hh := congrArg (fun T => X*T*Y) p.complete
    simp only [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,xl,Matrix.zero_mul,
      zero_add,add_zero,Matrix.mul_one] at hh
    have he : X*p.H*p.H.transpose*Y = 0 := by rw [Matrix.mul_assoc _ p.H.transpose,hy,Matrix.mul_zero]
    simpa only [he,add_zero,i,q,← Matrix.mul_assoc] using hh
  have xd : X*Y = 1-h*D-D*h := by
    have hh : h*D*(D*h) = 0 := by rw [Matrix.mul_assoc,← Matrix.mul_assoc D,dsq,Matrix.zero_mul,Matrix.mul_zero]
    simp [X,Y,Matrix.mul_sub,Matrix.sub_mul,hh]
  have r : (p.reduced A S).D = p.U.transpose*D*i := by
    simp [reduced,i,X,h,D,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  have ci : D*i = i*(p.reduced A S).D := by
    have r' : (p.reduced A S).D = q*D*p.U := by
      rw [r]
      dsimp only [q,i]
      simp only [Matrix.mul_assoc,← dhd]
    have xyd : X*Y*D = Y*D := by
      rw [xd,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc h D,dsq,
        Matrix.mul_zero,sub_zero]
      simp [Y,Matrix.sub_mul]
    rw [r',← Matrix.mul_assoc i,← Matrix.mul_assoc i,xy,xyd]
    change D*(X*p.U) = _
    rw [← Matrix.mul_assoc,dhd]
  have cq : (p.reduced A S).D*q = q*D := by
    rw [r,Matrix.mul_assoc _ i q,xy,xd]
    have hh : D*(D*h) = 0 := by rw [← Matrix.mul_assoc,dsq,Matrix.zero_mul]
    simp [q,Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hh]
  have iu : OfDegree (p.reduced A S) A 0 i := by
    have hx : OfDegree A A 0 X := (OfDegree.one A).sub (by simpa using hg.mul dg)
    simpa only [add_zero] using hx.mul (p.uDegree A S)
  have qu : OfDegree A (p.reduced A S) 0 q := by
    have hy' : OfDegree A A 0 Y := (OfDegree.one A).sub (by simpa using dg.mul hg)
    simpa only [add_zero] using (p.uTransposeDegree A S).mul hy'
  let R := A.rows
  have rh : R*h = 0 := by simp only [R,h,homotopy,← Matrix.mul_assoc,rL,Matrix.zero_mul]
  have hv : h*R.transpose = 0 := by simp only [R,h,homotopy,Matrix.mul_assoc,vH,Matrix.mul_zero]
  have rdh : R*D*h = 0 := by simp only [R,D,h,homotopy,← Matrix.mul_assoc,rDL,Matrix.zero_mul]
  have hdv : h*(D*R.transpose) = 0 := by
    simp only [Matrix.mul_assoc] at vHD
    simp only [R,D,h,homotopy,Matrix.mul_assoc,vHD,Matrix.mul_zero]
  have hru : R*(p.U*p.U.transpose) = R := by
    have hrh : R*p.H = 0 := by
      simpa only [R,transpose_mul,transpose_transpose,transpose_zero] using congrArg transpose vH
    have hh := congrArg (R * ·) p.complete
    simpa only [Matrix.mul_add,← Matrix.mul_assoc,rL,hrh,Matrix.zero_mul,add_zero,Matrix.mul_one,R] using hh
  have huv : (p.U*p.U.transpose)*R.transpose = R.transpose := by
    simpa only [transpose_mul,transpose_transpose] using congrArg transpose hru
  have ri : A.rows*i = (p.reduced A S).rows := by
    change R*(X*p.U) = R*p.U
    rw [← Matrix.mul_assoc]
    simp [X,Matrix.mul_sub,← Matrix.mul_assoc,rh]
  have iq : i*(p.reduced A S).rows.transpose = R.transpose := by
    change X*p.U*(R*p.U).transpose = R.transpose
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc p.U,huv]
    simp [X,Matrix.sub_mul,Matrix.mul_assoc,hdv]
  have rq : (p.reduced A S).rows*q = R := by
    change R*p.U*(p.U.transpose*Y) = R
    rw [← Matrix.mul_assoc,Matrix.mul_assoc R p.U,hru]
    simp [Y,Matrix.mul_sub,← Matrix.mul_assoc,rdh]
  have qv : q*R.transpose = (p.reduced A S).rows.transpose := by
    change p.U.transpose*Y*R.transpose = (R*p.U).transpose
    rw [transpose_mul,Matrix.mul_assoc]
    simp [Y,Matrix.sub_mul,Matrix.mul_assoc,hv]
  obtain ⟨ip,id'⟩ := rank_comparison ci iu ri iq k
  obtain ⟨qp,qd⟩ := rank_comparison cq qu rq qv k
  cases dual
  · exact le_antisymm qp ip
  · exact le_antisymm id' qd

end Partition
end
end Submission.Obl.Piccirillo__leeRankPositiveTripleFront
