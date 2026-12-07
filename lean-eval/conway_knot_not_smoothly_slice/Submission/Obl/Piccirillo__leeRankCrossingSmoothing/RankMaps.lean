import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SmoothingMaps

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.LeeMovieRank
open scoped Classical

noncomputable section

def signedDegree (dual : Bool) (q : ℤ) : ℤ := if dual then -q else q

private def lowProjection {I : Type} (q : I → ℤ) (dual : Bool) (k : ℤ) :
    (I → ℚ) →ₗ[ℚ] ({i : I // signedDegree dual (q i) < k} → ℚ) :=
  LinearMap.funLeft ℚ ℚ Subtype.val

theorem filteredRank_mono {I J : Type} [Fintype I] [Fintype J]
    (q : I → ℤ) (r : J → ℤ) (U : Matrix Bool I ℚ) (V : Matrix Bool J ℚ)
    (Z : Submodule ℚ (I → ℚ)) (W : Submodule ℚ (J → ℚ)) (dual : Bool) (k s : ℤ)
    (T : Matrix J I ℚ) (hz : ∀ x ∈ Z, T.mulVec x ∈ W)
    (hf : ∀ j i, T j i ≠ 0 → signedDegree dual (q i) + s ≤ signedDegree dual (r j))
    (c : Bool → ℚ) (hc : ∀ i, c i ≠ 0) (hr : V * T = Matrix.diagonal c * U) :
    filteredRank q U Z dual k ≤ filteredRank r V W dual (k+s) := by
  let A := (Z ⊓ (lowProjection q dual k).ker).map U.mulVecLin
  let B := (W ⊓ (lowProjection r dual (k+s)).ker).map V.mulVecLin
  let g := (Matrix.diagonal c).mulVecLin
  have hg : Function.Injective g := by
    intro x y h
    funext i
    apply mul_left_cancel₀ (hc i)
    exact (Matrix.mulVec_diagonal c x i).symm.trans
      ((congrFun h i).trans (Matrix.mulVec_diagonal c y i))
  change Module.finrank ℚ A ≤ Module.finrank ℚ B
  apply (Submodule.equivMapOfInjective g hg A).finrank_eq.le.trans
  apply Submodule.finrank_mono
  rintro _ ⟨_, ⟨x, ⟨hx, hl⟩, rfl⟩, rfl⟩
  refine ⟨T.mulVec x, ⟨hz x hx, ?_⟩, ?_⟩
  · change (lowProjection r dual (k+s)) (T.mulVec x) = 0
    funext j
    change ∑ i, T j.val i * x i = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hzero : T j.val i = 0
    · rw [hzero, zero_mul]
    · have H := hf j.val i hzero
      have hj := j.property
      have hi : signedDegree dual (q i) < k := by omega
      have hx0 := congrFun (show lowProjection q dual k x = 0 from hl) ⟨i, hi⟩
      exact mul_eq_zero.mpr (Or.inr hx0)
  · change V.mulVec (T.mulVec x) = (Matrix.diagonal c).mulVec (U.mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hr]

/-- A finite enhanced basis, its gradings, total differential, and the two
alternating orientation evaluations. -/
structure RankModel (I : Type) where
  hom : I → ℤ
  quant : I → ℤ
  D : Matrix I I ℚ
  rows : Matrix Bool I ℚ

abbrev Grade {I : Type} (A : RankModel I) (i : ℤ) := {a : I // A.hom a = i}

def RankModel.DualD {I : Type} (A : RankModel I) (dual : Bool) : Matrix I I ℚ :=
  if dual then A.D.transpose else A.D

def RankModel.rank {I : Type} [Fintype I] (A : RankModel I) (dual : Bool) (k : ℤ) : ℕ :=
  let out := (A.DualD dual).submatrix (Subtype.val : Grade A (if dual then -1 else 1) → I)
    (Subtype.val : Grade A 0 → I)
  filteredRank (fun a : Grade A 0 => A.quant a.val) (A.rows.submatrix id Subtype.val)
    out.mulVecLin.ker dual k

/-- Data ensuring injectivity on the two tested evaluations and a filtration
shift on cycles. The matrix can act on chains or on dual chains. -/
structure RankMap {I J : Type} [Fintype I] [Fintype J] (A : RankModel I) (B : RankModel J)
    (dual : Bool) (shift : ℤ) where
  T : Matrix J I ℚ
  commutes : B.DualD dual * T = T * A.DualD dual
  graded : ∀ j i, T j i ≠ 0 → B.hom j = A.hom i
  filtered : ∀ j i, T j i ≠ 0 →
    signedDegree dual (A.quant i) + shift ≤ signedDegree dual (B.quant j)
  scale : Bool → ℚ
  scale_ne : ∀ o, scale o ≠ 0
  onRows : B.rows * T = Matrix.diagonal scale * A.rows

theorem RankMap.rank_le {I J : Type} [Fintype I] [Fintype J] {A : RankModel I} {B : RankModel J}
    {dual : Bool} {s : ℤ} (f : RankMap A B dual s) (k : ℤ) :
    A.rank dual k ≤ B.rank dual (k+s) := by
  let g (a b : ℤ) := f.T.submatrix (Subtype.val : Grade B a → J) (Subtype.val : Grade A b → I)
  let DA := A.DualD dual
  let DB := B.DualD dual
  let u : ℤ := if dual then -1 else 1
  let dA := DA.submatrix (Subtype.val : Grade A u → I) (Subtype.val : Grade A 0 → I)
  let dB := DB.submatrix (Subtype.val : Grade B u → J) (Subtype.val : Grade B 0 → J)
  have hcol {X : Type} (M : Matrix X J ℚ) (z : X) (a : Grade A 0) :
      (M * f.T) z a.val = ∑ x : Grade B 0, M z x.val * f.T x.val a.val := by
    rw [Matrix.mul_apply]
    apply sum_on_support
    intro x hx
    have hn : f.T x a.val = 0 := by
      by_contra h
      exact hx ((f.graded _ _ h).trans a.property)
    rw [hn, mul_zero]
  have hrow (z : Grade B u) (a : Grade A 0) :
      (f.T * DA) z.val a.val = ∑ x : Grade A u, f.T z.val x.val * DA x.val a.val := by
    rw [Matrix.mul_apply]
    apply sum_on_support
    intro x hx
    have hn : f.T z.val x = 0 := by
      by_contra h
      exact hx ((f.graded _ _ h).symm.trans z.property)
    rw [hn, zero_mul]
  have chain : dB * g 0 0 = g u u * dA := by
    ext z a
    exact (hcol DB z.val a).symm.trans ((congrFun (congrFun f.commutes z.val) a.val).trans (hrow z a))
  apply filteredRank_mono _ _ _ _ _ _ dual k s (g 0 0)
    (c := f.scale) (hc := f.scale_ne)
  · intro x hx
    change dB.mulVec ((g 0 0).mulVec x) = 0
    rw [Matrix.mulVec_mulVec, chain, ← Matrix.mulVec_mulVec, show dA.mulVec x = 0 from hx]
    exact Matrix.mulVec_zero _
  · exact fun j i h => f.filtered j.val i.val h
  · ext o a
    exact (hcol B.rows o a).symm.trans ((congrFun (congrFun f.onRows o) a.val).trans
      (by rw [Matrix.diagonal_mul, Matrix.diagonal_mul]; rfl))

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
