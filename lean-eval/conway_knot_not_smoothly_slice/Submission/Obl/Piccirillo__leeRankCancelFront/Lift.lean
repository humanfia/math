import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SignedEquiv

namespace Submission.Obl.Piccirillo__leeRankCancelFront

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section
attribute [local instance] smoothCircleFintype

/-- The differential and both orientation tests restricted to selected generators. -/
def restrictModel {I : Type} (A : RankModel I) (V : I → Prop) : RankModel (Subtype V) where
  hom i := A.hom i
  quant i := A.quant i
  D := A.D.submatrix Subtype.val Subtype.val
  rows := A.rows.submatrix id Subtype.val

/-- Filtered maps that intertwine both the row and column forms of the tests. -/
structure Comparison {I J : Type} [Fintype I] [Fintype J] (A : RankModel I) (B : RankModel J)
    (dual : Bool) where
  T : Matrix J I ℚ
  chain : B.DualD dual * T = T * A.DualD dual
  hom : ∀ z a, T z a ≠ 0 → B.hom z = A.hom a
  filt : ∀ z a, T z a ≠ 0 → signedDegree dual (A.quant a) ≤ signedDegree dual (B.quant z)
  rows : B.rows * T = A.rows
  cols : T * A.rows.transpose = B.rows.transpose

variable {I J : Type} [Fintype I] [Fintype J] {A : RankModel I} {B : RankModel J}

theorem Comparison.rank_le {dual : Bool} (F : Comparison A B dual) (k : ℤ) :
    A.rank dual k ≤ B.rank dual k := by
  let f : RankMap A B dual 0 := {
    T := F.T, commutes := F.chain, graded := F.hom
    filtered := by simpa only [add_zero] using F.filt
    scale := fun _ => 1, scale_ne := fun _ => one_ne_zero
    onRows := by rw [Matrix.diagonal_one, Matrix.one_mul]; exact F.rows }
  simpa using f.rank_le k

def Comparison.transpose {dual : Bool} (F : Comparison A B dual) : Comparison B A (!dual) where
  T := F.T.transpose
  chain := by
    have t {K : Type} (M : RankModel K) : M.DualD (!dual) = (M.DualD dual).transpose := by
      cases dual <;> rfl
    rw [t A, t B, ← Matrix.transpose_mul, ← Matrix.transpose_mul, F.chain]
  hom z a h := (F.hom a z h).symm
  filt z a h := by
    have hf := F.filt a z h
    cases dual <;> dsimp [signedDegree] at * <;> omega
  rows := by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose]
      using congrArg Matrix.transpose F.cols
  cols := by rw [← Matrix.transpose_mul, F.rows]

/-- One cancellable block. Columns in V or in the image of f can only leave their
own block through B. There the columns of f have an invertible diagonal block. -/
structure Pivot {I : Type} [Fintype I] (D : Matrix I I ℚ) (V B : I → Prop) where
  place : Subtype B ↪ I
  weight : Subtype B → ℚ
  sq : ∀ b, weight b * weight b = 1
  separate : ∀ b : Subtype B, ¬ V b.val
  place_not_v : ∀ b, ¬ V (place b)
  place_not_b : ∀ b, ¬ B (place b)
  from_v : ∀ z (v : Subtype V), D z v.val ≠ 0 → V z ∨ B z
  from_place : ∀ z b, D z (place b) ≠ 0 → (∃ c, place c = z) ∨ B z
  pivot : ∀ b c : Subtype B, D b.val (place c) * weight c = if b = c then 1 else 0

namespace Pivot

variable {V T : I → Prop} {D : Matrix I I ℚ} (p : Pivot D V T)

private def injectCols {X Y : Type} (f : X ↪ Y) (w : X → ℚ) : Matrix Y X ℚ :=
  fun y x => if y = f x then w x else 0

private theorem inject_mul_at {X Y Z : Type} [Fintype X] (f : X ↪ Y) (w : X → ℚ)
    (M : Matrix X Z ℚ) (x : X) (z : Z) : (injectCols f w * M) (f x) z = w x * M x z := by
  simp [injectCols, Matrix.mul_apply, ite_mul, f.injective.eq_iff]

private theorem inject_mul_off {X Y Z : Type} [Fintype X] (f : X ↪ Y) (w : X → ℚ)
    (M : Matrix X Z ℚ) (y : Y) (hy : ∀ x, y ≠ f x) (z : Z) : (injectCols f w * M) y z = 0 := by
  simp [injectCols, Matrix.mul_apply, hy]

private theorem mul_inject {X Y Z : Type} [Fintype Y] (f : X ↪ Y) (w : X → ℚ)
    (M : Matrix Z Y ℚ) (z : Z) (x : X) : (M * injectCols f w) z x = M z (f x) * w x := by
  simp [injectCols, Matrix.mul_apply, mul_ite]

private abbrev emb (P : I → Prop) : Subtype P ↪ I := Function.Embedding.subtype P
private def incl (P : I → Prop) := injectCols (emb P) (fun _ => 1)

private theorem incl_at (P : I → Prop) {K : Type} (M : Matrix (Subtype P) K ℚ) (x : Subtype P) (k : K) :
    (incl P * M) x.val k = M x k := (inject_mul_at (emb P) _ M x k).trans (one_mul _)

private theorem incl_off (P : I → Prop) {K : Type} (M : Matrix (Subtype P) K ℚ) {y : I} (hy : ¬P y) (k : K) :
    (incl P * M) y k = 0 :=
  inject_mul_off (emb P) _ M y (fun x h => hy (h ▸ x.property)) k

private theorem read_incl (P : I → Prop) {K : Type} (M : Matrix I K ℚ) (x : Subtype P) (k : K) :
    ((incl P).transpose * M) x k = M x.val k := by
  change (∑ y, (if y = x.val then (1 : ℚ) else 0) * M y k) = _
  simp [ite_mul]

private abbrev C (D : Matrix I I ℚ) (T V : I → Prop) : Matrix (Subtype T) (Subtype V) ℚ :=
  D.submatrix Subtype.val Subtype.val

private def sectionCols := injectCols p.place p.weight

/-- Extend a column of the surviving face by the unique pivot coefficients
which cancel its differential on the terminal face. -/
def lift : Matrix I (Subtype V) ℚ := incl V - p.sectionCols * C D T V

include p in
private theorem differential_incl :
    D * incl V = incl V * C D V V + incl T * C D T V := by
  ext z v
  rw [show (D * incl V) z v = D z v.val from (mul_inject _ _ D z v).trans (mul_one _), Matrix.add_apply]
  by_cases hv : V z
  · have ht : ¬ T z := fun h => p.separate ⟨z,h⟩ hv
    rw [incl_off _ _ ht, add_zero, incl_at V _ ⟨z,hv⟩]
    rfl
  rw [incl_off V _ hv, zero_add]
  by_cases ht : T z
  · rw [incl_at T _ ⟨z,ht⟩]
    rfl
  rw [incl_off _ _ ht]
  exact not_ne_iff.mp (fun h => (p.from_v z v h).elim hv ht)

private def internal : Matrix (Subtype T) (Subtype T) ℚ :=
  fun b c => p.weight b * D (p.place b) (p.place c) * p.weight c

private theorem differential_section :
    D * p.sectionCols = p.sectionCols * p.internal + incl T := by
  ext z c
  rw [sectionCols, mul_inject, Matrix.add_apply]
  by_cases hi : ∃ b, p.place b = z
  · obtain ⟨b,rfl⟩ := hi
    rw [inject_mul_at]
    have hn : p.place b ≠ c.val := fun h => p.place_not_b _ (h ▸ c.property)
    change _ = _ * (_ * _ * _) + (if p.place b = c.val then 1 else 0)
    rw [ite_eq_right hn, add_zero, ← mul_assoc, ← mul_assoc, p.sq, one_mul]
  · have hdis : ∀ b, z ≠ p.place b := fun b h => hi ⟨b,h.symm⟩
    rw [inject_mul_off _ _ _ _ hdis, zero_add]
    change _ = if z = c.val then 1 else 0
    by_cases ht : T z
    · simpa only [Subtype.ext_iff] using p.pivot ⟨z,ht⟩ c
    · have hz : D z (p.place c) = 0 := not_ne_iff.mp (fun h => (p.from_place _ _ h).elim hi ht)
      simp [hz, show z ≠ c.val from fun h => ht (h ▸ c.property)]

private theorem cancel_columns {X Y : Type} [Fintype X] [Fintype Y]
    (U : Matrix I X ℚ) (W J : Matrix I Y ℚ) (R : Matrix Y I ℚ)
    (L : Matrix X X ℚ) (M : Matrix Y Y ℚ) (K : Matrix Y X ℚ)
    (sq : D * D = 0) (du : D*U = U*L + J*K) (dw : D*W = W*M + J)
    (ru : R*(D*U) = K) (rw' : R*(D*W) = 1) :
    D*(U-W*K) = (U-W*K)*L := by
  have hU : K*L + (R*(D*J))*K = 0 := calc
    _ = R*(D*(U*L+J*K)) := by
      rw [← ru]
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = 0 := by rw [← du, ← Matrix.mul_assoc D D, sq, Matrix.zero_mul, Matrix.mul_zero]
  have hW : M + R*(D*J) = 0 := calc
    _ = R*(D*(W*M+J)) := by
      conv_lhs => lhs; rw [← Matrix.one_mul M, ← rw']
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = 0 := by rw [← dw, ← Matrix.mul_assoc D D, sq, Matrix.zero_mul, Matrix.mul_zero]
  have hMK : M*K = K*L := by
    rw [eq_neg_of_add_eq_zero_left hW, Matrix.neg_mul, eq_neg_of_add_eq_zero_left hU]
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc D, du, dw, Matrix.add_mul,
    Matrix.mul_assoc W M, hMK, Matrix.mul_assoc W K]
  abel

theorem lift_chain (sq : D * D = 0) : D * p.lift = p.lift * C D V V := by
  apply cancel_columns (incl V) p.sectionCols (incl T) (incl T).transpose _ p.internal _ sq
    p.differential_incl p.differential_section
  · ext b v
    rw [read_incl, incl, mul_inject, mul_one]
    rfl
  · ext b c
    simp only [read_incl, sectionCols, mul_inject, p.pivot, Matrix.one_apply]
    split_ifs <;> rfl

theorem lift_support (z : I) (v : Subtype V) (hn : p.lift z v ≠ 0) :
    z = v.val ∨ ∃ b, z = p.place b ∧ D b.val v.val ≠ 0 := by
  by_cases hz : z = v.val
  · exact Or.inl hz
  right
  have hcol : incl V z v = 0 := ite_eq_right hz
  have hh : (p.sectionCols * C D T V) z v ≠ 0 := fun h =>
    hn (by simp [lift, Matrix.sub_apply, hcol, h])
  by_cases he : ∃ b, p.place b = z
  · obtain ⟨b,rfl⟩ := he
    refine ⟨b,rfl,?_⟩
    exact fun h => hh ((inject_mul_at p.place p.weight _ b v).trans (mul_eq_zero.mpr (.inr h)))
  exact (hh (inject_mul_off p.place p.weight _ z (fun b h => he ⟨b,h.symm⟩) v)).elim

theorem lift_rows (R : Matrix Bool I ℚ) (supported : ∀ o z, ¬ V z → R o z = 0) :
    R * p.lift = R.submatrix id Subtype.val := by
  have hw : R * p.sectionCols = 0 := by
    ext o c
    rw [sectionCols, mul_inject, supported _ _ (p.place_not_v c), zero_mul, Matrix.zero_apply]
  rw [lift, Matrix.mul_sub, ← Matrix.mul_assoc, hw, Matrix.zero_mul, sub_zero]
  ext o v
  rw [incl, mul_inject, mul_one]
  rfl

theorem lift_cols (R : Matrix Bool I ℚ) (supported : ∀ o z, ¬ V z → R o z = 0)
    (killed : C D T V * (R.submatrix id (Subtype.val : Subtype V → I)).transpose = 0) :
    p.lift * (R.submatrix id (Subtype.val : Subtype V → I)).transpose = R.transpose := by
  rw [lift, Matrix.sub_mul, Matrix.mul_assoc, killed, Matrix.mul_zero, sub_zero]
  ext z o
  by_cases hv : V z
  · rw [incl_at V _ ⟨z,hv⟩]
    rfl
  rw [incl_off _ _ hv, Matrix.transpose_apply, supported o z hv]

end Pivot

end
end Submission.Obl.Piccirillo__leeRankCancelFront
