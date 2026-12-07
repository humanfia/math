-- Adapted from o004 x0003, 7199164.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimClock
import Submission.Obl.Piccirillo__matchSplitRims.Parameters

open LeanEval.KnotTheory Function Set Complex
open scoped Topology Real

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Lib.RibbonSurface Lib.RibbonBoundary
open Piccirillo__matchSplitRims (unitCircle_range)
open Piccirillo__exciseMinimaOfMorseDisk
  (hole_rim hole_injective patchDisk patchDisk_mono patchDisk_interior patchDisk_disjoint
   circle_iff_dist openDisk_iff_dist)

noncomputable section

/-- The base circle with one turn per unit time. -/
def phase (t : ℝ) : ℂ := equivRealProdCLM.symm (unitCircle t)

theorem phase_exp (t : ℝ) : phase t = exp ((2*π*t : ℝ)*I) := by
  apply Complex.ext
  · exact (exp_ofReal_mul_I_re _).symm
  · exact (exp_ofReal_mul_I_im _).symm

private theorem circle_eq_lifts (s t : ℝ) :
    unitCircle s = unitCircle t ↔ ∃ k : ℤ, s = t + k := by
  rw [show unitCircle s = unitCircle t ↔ ∃ k : ℤ, 2*π*s = 2*π*t + k*(2*π) from
    Piccirillo__existsCollaredSliceDisk.unit_eq_iff ..]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    convert hk using 1
    ring
  · rintro ⟨k,rfl⟩
    exact ⟨k,by ring⟩

theorem phase_eq_iff (s t : ℝ) : phase s = phase t ↔ ∃ k : ℤ, s = t + k :=
  equivRealProdCLM.symm.injective.eq_iff.trans (circle_eq_lifts s t)

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by rw [phase_exp, norm_exp_ofReal_mul_I]

private theorem unit_mem (t : ℝ) : unitCircle t ∈ circle1 := unitCircle_range ▸ mem_range_self t

private theorem inner_member {d : ℕ} (i : Fin d) (t : ℝ) : rimParameter (some i) t ∈ patchDisk i 7 :=
  patchDisk_mono i (by norm_num : (4:ℝ) ≤ 7)
    (((hole_rim i _).mp ⟨_,unit_mem (-t),rfl⟩).le)

private theorem outer_ne_inner {d : ℕ} (i : Fin d) (s t : ℝ) :
    rimParameter (d := d) none s ≠ rimParameter (some i) t := by
  intro h
  have outer := circle_iff_dist.mp (unit_mem s)
  have inner := openDisk_iff_dist.mp (patchDisk_interior i (inner_member i t))
  change _ < 1 at inner
  rw [← h] at inner
  exact inner.ne outer

theorem rimParameter_index {d : ℕ} {i j : Option (Fin d)} {s t : ℝ}
    (h : rimParameter i s = rimParameter j t) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (outer_ne_inner j s t h).elim
  | some i =>
    cases j with
    | none => exact (outer_ne_inner i t s h.symm).elim
    | some j =>
      apply congrArg some
      by_contra hn
      exact disjoint_left.mp (patchDisk_disjoint hn) (inner_member i s) (h ▸ inner_member j t)

theorem rimParameter_eq_iff {d : ℕ} (i : Option (Fin d)) (s t : ℝ) :
    rimParameter i s = rimParameter i t ↔ ∃ k : ℤ, s = t + k := by
  cases i with
  | none => exact circle_eq_lifts s t
  | some i =>
    change hole i (unitCircle (-s)) = hole i (unitCircle (-t)) ↔ _
    rw [(hole_injective i).eq_iff,circle_eq_lifts]
    constructor <;> rintro ⟨k,h⟩ <;> exact ⟨-k,by push_cast; linarith⟩

theorem exists_rimParameter {d : ℕ} {x : Plane} (hx : x ∈ rim d) :
    ∃ i : Option (Fin d), ∃ t, rimParameter i t = x := by
  rcases hx with h | h
  · obtain ⟨t,ht⟩ := unitCircle_range.symm ▸ h
    exact ⟨none,t,ht⟩
  · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
    obtain ⟨t,rfl⟩ := unitCircle_range.symm ▸ hz
    exact ⟨some i,-t,by simp [rimParameter]⟩

theorem drift_int {f : ℝ → ℝ} {d : ℝ} (hf : ∀ t, f (t+1) = f t + d) (k : ℤ) (t : ℝ) :
    f (t+k) = f t + (k:ℝ)*d := by
  have h : Periodic (fun x => f x-x*d) 1 := fun x => by dsimp; rw [hf]; ring
  have hh := h.zsmul k t
  simp only [zsmul_eq_mul,mul_one] at hh
  linarith only [hh]

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
