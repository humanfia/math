import Submission.Lib.LeeMovieRank

namespace Submission.Obl.Piccirillo__leeRankBraidRelation

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

open scoped Matrix

noncomputable section

local instance (d : Diagram) (i : ℤ) : Fintype (Basis d i) := Fintype.ofFinite _

private theorem mulVec_reindex {I I' J J' : Type} [Fintype I] [Fintype I']
    (e : I ≃ I') (f : J ≃ J') (M : Matrix J I ℚ) (N : Matrix J' I' ℚ)
    (s : I → ℚ) (t : J → ℚ) (hM : ∀ j i, N (f j) (e i) * s i = t j * M j i)
    {x : I → ℚ} {y : I' → ℚ} (hy : ∀ i, y (e i) = s i * x i) (j : J) :
    (N *ᵥ y) (f j) = t j * (M *ᵥ x) j := by
  classical
  change (∑ i, N (f j) i * y i) = t j * ∑ i, M j i * x i
  rw [← e.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hy, ← mul_assoc, hM]

/-- A signed change of basis conjugating the cycle equations and preserving the two
evaluations identifies their images at each filtration level. -/
theorem filteredRank_kernel_congr {I I' J J' : Type} [Fintype I] [Fintype I']
    (e : I ≃ I') (f : J ≃ J') (M : Matrix J I ℚ) (N : Matrix J' I' ℚ)
    (A : Matrix Bool I ℚ) (B : Matrix Bool I' ℚ) (q : I → ℤ) (r : I' → ℤ)
    (s : I → ℚ) (t : J → ℚ) (hs : ∀ i, s i * s i = 1) (ht : ∀ j, t j ≠ 0)
    (hM : ∀ j i, N (f j) (e i) * s i = t j * M j i)
    (hA : ∀ o i, B o (e i) * s i = A o i) (hq : ∀ i, r (e i) = q i)
    (dual : Bool) (k : ℤ) :
    filteredRank q A M.mulVecLin.ker dual k = filteredRank r B N.mulVecLin.ker dual k := by
  classical
  unfold filteredRank
  apply congrArg (fun W : Submodule ℚ (Bool → ℚ) => Module.finrank ℚ W)
  ext v
  have aux {x : I → ℚ} {y : I' → ℚ} (hy : ∀ i, y (e i) = s i * x i) :
      (x ∈ M.mulVecLin.ker ↔ y ∈ N.mulVecLin.ker) ∧
      ((∀ i, (if dual then -q i else q i) < k → x i = 0) ↔
       (∀ i, (if dual then -r i else r i) < k → y i = 0)) ∧
      B.mulVecLin y = A.mulVecLin x := by
    constructor
    · simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
      constructor
      · intro hx j
        obtain ⟨j, rfl⟩ := f.surjective j
        simp [mulVec_reindex e f M N s t hM hy, hx]
      · intro hy' j
        have h := hy' (f j)
        rw [mulVec_reindex e f M N s t hM hy] at h
        exact (mul_eq_zero.mp h).resolve_left (ht j)
    · constructor
      · rw [← e.forall_congr_right]
        simp only [hy, hq]
        have hne (i : I) : s i ≠ 0 := fun h => by simpa [h] using hs i
        simp [hne]
      · ext o
        exact (mulVec_reindex e (Equiv.refl Bool) A B s (fun _ => 1)
          (fun o i => by simpa using hA o i) hy o).trans (one_mul _)
  have low {U : Type} (d : U → ℤ) (x : U → ℚ) :
      x ∈ (LinearMap.funLeft ℚ ℚ (Subtype.val : {i // (if dual then -d i else d i) < k} → U)).ker ↔
      ∀ i, (if dual then -d i else d i) < k → x i = 0 := by
    simp [LinearMap.mem_ker, funext_iff]
  simp only [Submodule.mem_map, Submodule.mem_inf, low]
  constructor
  · rintro ⟨x, ⟨hx, hlow⟩, rfl⟩
    let y i := s (e.symm i) * x (e.symm i)
    obtain ⟨h₁, h₂, h₃⟩ := aux (x := x) (y := y) (by simp [y])
    exact ⟨y, ⟨h₁.mp hx, h₂.mp hlow⟩, h₃⟩
  · rintro ⟨y, ⟨hy, hlow⟩, rfl⟩
    let x i := s i * y (e i)
    obtain ⟨h₁, h₂, h₃⟩ := aux (x := x) (y := y) (by simp [x, ← mul_assoc, hs])
    exact ⟨x, ⟨h₁.mpr hy, h₂.mpr hlow⟩, h₃.symm⟩

/-- Equality of the Lee rank for a signed bijection of enhancements. The sign is
normalized on the oriented resolution. -/
theorem rank_signed_congr {d d' : Diagram} (hd : 0 < d.word.length) (hd' : 0 < d'.word.length)
    (e : Enhancement d ≃ Enhancement d') (s : Enhancement d → ℚ)
    (hs : ∀ a, s a * s a = 1)
    (hh : ∀ a, homDegree (e a) = homDegree a)
    (hq : ∀ a, quantumDegree (e a) = quantumDegree a)
    (hc : ∀ a z, coefficient (e a) (e z) = s a * s z * coefficient a z)
    (hr : ∀ (a : Basis d 0) o, orientationRows d' hd' o ⟨e a.val, (hh a.val).trans a.property⟩ *
      s a.val = orientationRows d hd o a)
    (dual : Bool) (k : ℤ) : rank d dual k = rank d' dual k := by
  classical
  let ei (i : ℤ) : Basis d i ≃ Basis d' i := e.subtypeEquiv (fun a => by rw [hh])
  have hs' (a : Enhancement d) : s a ≠ 0 := fun h => by simpa [h] using hs a
  simp only [rank, dite_eq_left hd, dite_eq_left hd']
  cases dual
  · unfold cycles
    apply filteredRank_kernel_congr (ei 0) (ei 1) _ _ _ _ _ _
      (fun a => s a.val) (fun z => s z.val) (fun a => hs a.val) (fun z => hs' z.val) _ _ _
    · intro z a
      change coefficient (e a.val) (e z.val) * _ = _
      rw [hc]
      linear_combination s z.val * coefficient a.val z.val * hs a.val
    · exact fun o a => hr a o
    · exact fun a => hq a.val
  · unfold cycles
    apply filteredRank_kernel_congr (ei 0) (ei (-1)) _ _ _ _ _ _
      (fun z => s z.val) (fun a => s a.val) (fun z => hs z.val) (fun a => hs' a.val) _ _ _
    · intro a z
      change coefficient (e a.val) (e z.val) * _ = _
      rw [hc]
      change _ = s a.val * coefficient a.val z.val
      linear_combination s a.val * coefficient a.val z.val * hs z.val
    · exact fun o a => hr a o
    · exact fun a => hq a.val

end
end Submission.Obl.Piccirillo__leeRankBraidRelation
