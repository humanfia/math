import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Prepare

namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory
open Set Function Filter
open scoped Topology ContDiff

noncomputable section

def collarDisks (d : ℕ) := ⋃ i : Fin d, patchDisk i 5

/-- Outside the collars the original height germ is preserved. On each
retained annulus the new height is regular, with its only zero at the inner rim. -/
structure Lowering {K : Knot} (D : TransverseSliceDisk K) (d : ℕ) (g : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  outside : ∀ x ∉ collarDisks d, g =ᶠ[𝓝 x] height D
  annulus : ∀ (i : Fin d) x, x ∈ patchDisk i 5 → 4 * unitLen d ≤ planeDist x (center i) →
    0 ≤ g x ∧ (g x = 0 ↔ planeDist x (center i) = 4 * unitLen d) ∧ fderiv ℝ g x ≠ 0

private theorem lower_one {K : Knot} {D : TransverseSliceDisk K} {d : ℕ} (H : Prepared D d)
    (i : Fin d) : ∃ k : Plane → ℝ, ContDiff ℝ ∞ k ∧ (∀ x ∉ patchDisk i 5, k x = height D x) ∧
      ∀ x ∈ patchDisk i 5, 4 * unitLen d ≤ planeDist x (center i) →
        0 ≤ k x ∧ (k x = 0 ↔ planeDist x (center i) = 4 * unitLen d) ∧ fderiv ℝ k x ≠ 0 := by
  let a := 4 * unitLen d
  let b := 5 * unitLen d
  have ha : 0 < a := by dsimp [a]; positivity [unitLen_pos d]
  have hab : a < b := mul_lt_mul_of_pos_right (by norm_num) (unitLen_pos d)
  have hb := ha.trans hab
  have in_ann (x : Plane) :
      capSquaredDist (center i) x ∈ Icc (a^2) (b^2) ↔
        a ≤ planeDist x (center i) ∧ x ∈ patchDisk i 5 := by
    rw [← planeDist_sq]
    change (a^2 ≤ planeDist x (center i)^2 ∧ planeDist x (center i)^2 ≤ b^2) ↔
      (a ≤ planeDist x (center i) ∧ planeDist x (center i) ≤ b)
    rw [sq_le_sq₀ ha.le (planeDist_nonneg _ _), sq_le_sq₀ (planeDist_nonneg _ _) hb.le]
  obtain ⟨k,hk,kout,kzero,kpos,dk⟩ := exists_lowered_cap_height (sq_pos_of_pos ha)
    ((sq_lt_sq₀ ha.le hb.le).mpr hab) (p := center i) (h := height D) D.smooth.snd
    (fun x hx => height_pos D (patchDisk_interior i (patchDisk_mono i (by norm_num) ((in_ann x).mp hx).2)))
    (fun x hx => H.radial i x ((in_ann x).mp hx).2 (by
      rintro rfl
      have ht := ((in_ann _).mp hx).1
      rw [planeDist_self] at ht
      linarith))
  refine ⟨k,hk,?_,?_⟩
  · intro x hx
    apply kout
    rw [← planeDist_sq, sq_le_sq₀ hb.le (planeDist_nonneg _ _)]
    exact le_of_lt (lt_of_not_ge hx)
  · intro x hx lo
    have hin := (in_ann x).mpr ⟨lo,hx⟩
    have nz : fderiv ℝ k x ≠ 0 := by
      intro eq
      have ht := dk x hin
      rw [eq] at ht
      exact (lt_irrefl 0) ht
    rcases lt_or_eq_of_le lo with lt | eq
    · have hp := kpos x ⟨by rw [← planeDist_sq, sq_lt_sq₀ ha.le (planeDist_nonneg _ _)]; exact lt, hin.2⟩
      exact ⟨hp.le, iff_of_false hp.ne' lt.ne', nz⟩
    · have hz := kzero x (by rw [← planeDist_sq, ← eq])
      exact ⟨hz.ge, iff_of_true hz eq.symm, nz⟩

/-- Sum the changes, using the disjoint closed collars to identify each resulting germ. -/
theorem lower {K : Knot} {D : TransverseSliceDisk K} {d : ℕ} (H : Prepared D d) :
    ∃ g, Lowering D d g := by
  classical
  choose k hs hout hgood using lower_one H
  let g (x : Plane) := height D x + ∑ i : Fin d, (k i x - height D x)
  have goff (x : Plane) (hx : x ∉ collarDisks d) : g x = height D x := by
    dsimp only [g]
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    rw [hout i x (fun h => hx (mem_iUnion.mpr ⟨i,h⟩)), sub_self]
  have closed : IsClosed (collarDisks d) := isClosed_iUnion_of_finite (fun i : Fin d => patchDisk_closed i 5)
  have gin (i : Fin d) (x : Plane) (hx : x ∈ patchDisk i 5) : g =ᶠ[𝓝 x] k i := by
    have sep : ∀ᶠ y in 𝓝 x, ∀ j : Fin d, j ≠ i → y ∉ patchDisk j 5 := by
      apply eventually_all.mpr
      intro j
      by_cases hji : j = i
      · exact Eventually.of_forall fun _ h => (h hji).elim
      have hj : x ∉ patchDisk j 5 := fun hh => Set.disjoint_left.mp (patchDisk_disjoint (Ne.symm hji))
        (patchDisk_mono i (by norm_num) hx) (patchDisk_mono j (by norm_num) hh)
      filter_upwards [(patchDisk_closed j 5).isOpen_compl.mem_nhds hj] with y hy
      exact fun _ => hy
    filter_upwards [sep] with y hy
    dsimp only [g]
    rw [Finset.sum_eq_single i]
    · abel
    · intro j _ hji
      rw [hout j y (hy j hji), sub_self]
    · simp
  refine ⟨g, D.smooth.snd.add (ContDiff.sum (fun i _ => (hs i).sub D.smooth.snd)), ?_, ?_⟩
  · intro x hx
    filter_upwards [closed.isOpen_compl.mem_nhds hx] with y hy
    exact goff y hy
  · intro i x hx lo
    rw [(gin i x hx).eq_of_nhds, (gin i x hx).fderiv_eq]
    exact hgood i x hx lo

end
end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
