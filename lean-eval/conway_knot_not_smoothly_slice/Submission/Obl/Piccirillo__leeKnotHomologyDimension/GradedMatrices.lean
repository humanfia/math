import Submission.Lib.BraidLee

namespace Submission.Obl.Piccirillo__leeKnotHomologyDimension

open Submission.Lib.BraidLee

noncomputable section

variable {b : KnotBraid}

open scoped Classical

local instance blockCircleFintype {b : KnotBraid} (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _
local instance blockBasisFintype (b : KnotBraid) (i : ℤ) : Fintype (Basis b i) := Fintype.ofFinite _

abbrev TotalMatrix (b : KnotBraid) := Matrix (Enhancement b) (Enhancement b) ℂ

def block (k i : ℤ) (T : TotalMatrix b) : Matrix (Basis b k) (Basis b i) ℂ :=
  T.submatrix Subtype.val Subtype.val

theorem block_mul (k d i : ℤ) (M N : TotalMatrix b)
    (h : ∀ (z : Basis b k) (x : Enhancement b) (a : Basis b i), homDegree x ≠ d →
      M z.val x * N x a.val = 0) :
    block k d M * block d i N = block k i (M * N) := by
  classical
  ext z a
  change (∑ x : Basis b d, M z.val x.val * N x.val a.val) = ∑ x, M z.val x * N x a.val
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Enhancement b => homDegree x = d)]
  have hz (x : {x : Enhancement b // homDegree x ≠ d}) := h z x.val a x.property
  simp only [hz, Finset.sum_const_zero, add_zero]
  congr 2
  exact Subsingleton.elim _ _

open scoped Classical in
theorem block_isUnit {T : TotalMatrix b} (hT : IsUnit T)
    (hg : ∀ z a, T z a ≠ 0 → homDegree z = homDegree a) (i : ℤ) :
    IsUnit (block i i T) := by
  classical
  obtain ⟨u, rfl⟩ := hT
  have hm := block_mul i i i (u : TotalMatrix b) (↑u⁻¹ : TotalMatrix b) (by
    intro z x a hn
    have ht : (u : TotalMatrix b) z.val x = 0 := by
      by_contra h
      exact hn ((hg _ _ h).symm.trans z.property)
    rw [ht, zero_mul])
  rw [Units.mul_inv] at hm
  have h1 : block i i (1 : TotalMatrix b) = 1 := by
    ext a z
    simp [block, Matrix.one_apply, Subtype.ext_iff]
  rw [h1] at hm
  apply (Matrix.isUnit_iff_isUnit_det _).2
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd)

open scoped Classical in
theorem block_rank_of_intertwiner {D C T : TotalMatrix b} (ht : IsUnit T)
    (hg : ∀ z a, T z a ≠ 0 → homDegree z = homDegree a)
    (he : D * T = T * C) (k i : ℤ) :
    (block k i D).rank = (block k i C).rank := by
  classical
  have hDT := block_mul k i i D T (by
    intro z x a hn
    rw [show T x a.val = 0 from not_ne_iff.mp (fun h => hn ((hg _ _ h).trans a.property)), mul_zero])
  have hTC := block_mul k k i T C (by
    intro z x a hn
    rw [show T z.val x = 0 from not_ne_iff.mp (fun h => hn ((hg _ _ h).symm.trans z.property)), zero_mul])
  rw [he, ← hTC] at hDT
  have hr := congrArg Matrix.rank hDT
  rwa [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (block_isUnit ht hg i)),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (block_isUnit ht hg k))] at hr

end

end Submission.Obl.Piccirillo__leeKnotHomologyDimension
