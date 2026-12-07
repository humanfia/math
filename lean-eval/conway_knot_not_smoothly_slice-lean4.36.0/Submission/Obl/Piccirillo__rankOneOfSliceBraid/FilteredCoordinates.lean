import Submission.Obl.Piccirillo__rankOneOfSliceBraid.OrientationCycles

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Module
open scoped Classical

noncomputable section

theorem finrank_map_add_kernel {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W]
    (p : Submodule ℚ V) (f : V →ₗ[ℚ] W) :
    finrank ℚ (p.map f) + finrank ℚ (p ⊓ f.ker : Submodule ℚ V) = finrank ℚ p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq p, Submodule.map_comap_subtype] at h
  exact h

variable {I J L : Type} [Fintype I] [Fintype J]

private theorem matrix_range_le_kernel (A : Matrix I J ℚ) (B : Matrix L I ℚ)
    (h : B * A = 0) : A.mulVecLin.range ≤ B.mulVecLin.ker := by
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]

/-- When two independent rows are cycles and cocycles and homology has dimension
two, their common kernel on cycles is precisely the space of boundaries. -/
theorem cycles_inf_rowKernel (A : Matrix I J ℚ) (B : Matrix L I ℚ) (R : Matrix Bool I ℚ)
    (hBA : A.mulVecLin.range ≤ B.mulVecLin.ker) (hRA : R * A = 0)
    (hBR : B * R.transpose = 0) (hr : R.rank = 2)
    (hd : A.rank + B.rank + 2 = Nat.card I) :
    B.mulVecLin.ker ⊓ R.mulVecLin.ker = A.mulVecLin.range := by
  have hRT := matrix_range_le_kernel R.transpose B hBR
  have hGram : finrank ℚ (R.transpose.mulVecLin.range.map R.mulVecLin) = 2 := by
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← Matrix.rank,
      Matrix.rank_self_mul_transpose, hr]
  have hlo := hGram.ge.trans (Submodule.finrank_mono (Submodule.map_mono hRT))
  have hZ := B.mulVecLin.finrank_range_add_finrank_ker
  change B.rank + _ = _ at hZ
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hZ
  have hquot := finrank_map_add_kernel B.mulVecLin.ker R.mulVecLin
  symm
  refine Submodule.eq_of_le_of_finrank_le (le_inf hBA (matrix_range_le_kernel A R hRA)) ?_
  change _ ≤ A.rank
  omega

/-- Extend a coordinate vector by zero on the rest of the basis. -/
private def extendCoordinates (T : I → Prop) : (Subtype T → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun v i := if h : T i then v ⟨i, h⟩ else 0
  map_add' _ _ := by ext i; dsimp; split <;> simp
  map_smul' _ _ := by ext i; dsimp; split <;> simp

abbrev restrictCoordinates (S : I → Prop) :=
  LinearMap.funLeft ℚ ℚ (Subtype.val : Subtype S → I)

omit [Fintype I] in
private theorem extend_injective (T : I → Prop) : Function.Injective (extendCoordinates T) := by
  intro v w h
  ext i
  simpa [extendCoordinates, i.property] using congrFun h i.val

omit [Fintype I] in
private theorem range_extend (S T : I → Prop) (ht : ∀ i, T i ↔ ¬ S i) :
    (extendCoordinates T).range = (restrictCoordinates S).ker := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    change restrictCoordinates S (extendCoordinates T w) = 0
    ext i
    change (if h : T i.val then w ⟨i.val, h⟩ else 0) = 0
    exact dite_eq_right (fun hi => (ht _).mp hi i.property)
  · intro h
    change restrictCoordinates S v = 0 at h
    refine ⟨fun i => v i.val, ?_⟩
    ext i
    by_cases hi : T i
    · simp [extendCoordinates, hi]
    · have hs : S i := not_not.mp (fun hn => hi ((ht i).mpr hn))
      simpa [extendCoordinates, restrictCoordinates, hi, LinearMap.funLeft] using
        (congrFun h (⟨i,hs⟩ : Subtype S)).symm

private theorem matrix_comp_extend (B : Matrix L I ℚ) (T : I → Prop) [DecidablePred T] :
    B.mulVecLin.comp (extendCoordinates T) =
      (B.submatrix id (Subtype.val : Subtype T → I)).mulVecLin := by
  apply LinearMap.ext
  intro v
  funext z
  change (∑ a : I, B z a * extendCoordinates T v a) = ∑ a : Subtype T, B z a.val * v a
  rw [Submission.Obl.Piccirillo__leeRankCrossingSmoothing.sum_on_support T _ (by
    intro a ha
    simp [extendCoordinates, ha])]
  apply Finset.sum_congr rfl
  intro i _
  simp [extendCoordinates, i.property]

/-- The rank of the two homology evaluations on cycles supported outside S.
T is any presentation of the complementary set of coordinates. -/
theorem coordinate_rank (A : Matrix I J ℚ) (B : Matrix L I ℚ) (R : Matrix Bool I ℚ)
    (S T : I → Prop) [DecidablePred T] (ht : ∀ i, T i ↔ ¬ S i)
    (hker : B.mulVecLin.ker ⊓ R.mulVecLin.ker = A.mulVecLin.range) :
    finrank ℚ ((B.mulVecLin.ker ⊓ (restrictCoordinates S).ker).map R.mulVecLin) +
      (B.submatrix id (Subtype.val : Subtype T → I)).rank + A.rank =
      Nat.card (Subtype T) + (A.submatrix (Subtype.val : Subtype S → I) id).rank := by
  let H := (restrictCoordinates S).ker
  let Z := B.mulVecLin.ker
  let Bd := A.mulVecLin.range
  have hH : finrank ℚ H = Nat.card (Subtype T) := by
    rw [show H = (extendCoordinates T).range from (range_extend S T ht).symm,
      LinearMap.finrank_range_of_inj (extend_injective T), finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card]
  have hB : (B.submatrix id (Subtype.val : Subtype T → I)).rank = finrank ℚ (H.map B.mulVecLin) := by
    rw [Matrix.rank, ← matrix_comp_extend, LinearMap.range_comp, range_extend S T ht]
  have hA : (A.submatrix (Subtype.val : Subtype S → I) id).rank =
      finrank ℚ (Bd.map (restrictCoordinates S)) := by
    change finrank ℚ ((restrictCoordinates S).comp A.mulVecLin).range = _
    rw [LinearMap.range_comp]
  have h₁ := finrank_map_add_kernel H B.mulVecLin
  have h₂ := finrank_map_add_kernel Bd (restrictCoordinates S)
  have h₃ := finrank_map_add_kernel (Z ⊓ H) R.mulVecLin
  rw [show (Z ⊓ H : Submodule ℚ _) ⊓ R.mulVecLin.ker = Bd ⊓ H from
    (inf_right_comm ..).trans (congrArg (· ⊓ H) hker)] at h₃
  change _ + finrank ℚ (H ⊓ Z : Submodule ℚ _) = _ at h₁
  rw [inf_comm H Z] at h₁
  change _ + finrank ℚ (Bd ⊓ H : Submodule ℚ _) = finrank ℚ Bd at h₂
  change finrank ℚ ((Z ⊓ H : Submodule ℚ _).map R.mulVecLin) + _ + finrank ℚ Bd = _
  rw [hB, hA, ← hH]
  omega

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid
