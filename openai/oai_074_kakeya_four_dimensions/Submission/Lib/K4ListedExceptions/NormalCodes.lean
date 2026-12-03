import Submission.Lib.K4ListedExceptions.FrameCodes
import Submission.Lib.K4VelocityStrips.StripIntersections

/-!
Adapted from: here:o114 (session x0383).
 The accepted projective unit-normal estimate plugs into the finite
normal/center/velocity code lists. -/

namespace Submission.Lib.K4ListedExceptions

open Submission.Lib.K4VelocityStrips (stripWedge unit_normals_dist_le_wedge)

/-- Unit normals with small determinant are close after one of two signs. -/
theorem exists_signed_normal_close (n m : EuclideanSpace ℝ (Fin 2))
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      ‖n - sign • m‖ ≤ 2*|stripWedge n m| := by
  by_cases hi : 0 ≤ inner ℝ n m
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa only [one_smul] using unit_normals_dist_le_wedge hn hm hi
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hm' : ‖-m‖ = 1 := by simpa using hm
    have hi' : 0 ≤ inner ℝ n (-m) := by rw [inner_neg_right]; linarith
    have hw : stripWedge n (-m) = -stripWedge n m := by
      simp only [stripWedge, PiLp.neg_apply]
      ring
    have hh := unit_normals_dist_le_wedge hn hm' hi'
    simpa only [neg_one_smul, hw, abs_neg] using hh

/-- Small projective angle puts the normal floor code in one of the two fixed
witness normal neighborhoods. -/
theorem floor_normal_code_mem (C : ℕ) (n m : EuclideanSpace ℝ (Fin 2))
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) {g : ℝ} (hg : 0 < g)
    (hangle : 2*|stripWedge n m| ≤ (C : ℝ)*g) :
    (fun i => ⌊n i / g⌋) ∈ normalCodeNeighbors C
      (fun i => ⌊m i / g⌋) (fun i => ⌊(-m i) / g⌋) := by
  obtain ⟨sign, hsign, hdist⟩ := exists_signed_normal_close n m hn hm
  have hclose : ∀ i, |n i - (sign • m) i| ≤ (C : ℝ)*g := by
    intro i
    have h := (PiLp.norm_apply_le (n - sign • m) i).trans (hdist.trans hangle)
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h
  have hbin := floor_code_mem_integerCodeBox C (fun i => n i)
    (fun i => (sign • m) i) (fun _ => g) (fun _ => hg) hclose
  change _ ∈ integerCodeBox C _ ∪ integerCodeBox C _
  rcases hsign with rfl | rfl
  · exact Finset.mem_union_left _ (by simpa only [one_smul] using hbin)
  · exact Finset.mem_union_right _ (by simpa only [neg_one_smul, PiLp.neg_apply] using hbin)

/-- The four source center/velocity coordinates may use the frame axes chosen
by its actual normal code. -/
theorem frame_code_mem_of_geometric_bounds (C : ℕ)
    (n m : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    {g : ℝ} (hg : 0 < g) (hangle : 2*|stripWedge n m| ≤ (C : ℝ)*g)
    (u s : Fin 4 → ℝ) (v : (Fin 2 → ℤ) → Fin 4 → ℝ)
    (hs : ∀ i, 0 < s i)
    (hclose : ∀ i, |u i - v (fun j => ⌊n j / g⌋) i| ≤ (C : ℝ)*s i) :
    ((fun i => ⌊n i / g⌋), (fun i => ⌊u i / s i⌋)) ∈
      frameCodeNeighbors C (fun i => ⌊m i / g⌋) (fun i => ⌊(-m i) / g⌋)
        (fun q i => ⌊v q i / s i⌋) := by
  apply (mem_frameCodeNeighbors _ _ _ _ _ _).mpr
  exact ⟨floor_normal_code_mem C n m hn hm hg hangle,
    floor_code_mem_integerCodeBox C u _ s hs hclose⟩

end Submission.Lib.K4ListedExceptions
