/-
Adapted from: here:o204
Original o204 sources and file-level provenance are recorded below.
-/
/- Original provenance: here:o204, session x0706, commit d013eb32;
   original file Submission/Obl/k4_uniform_sampled_isotropic_branches/PotentialInterceptLists.lean. -/
import Submission.Lib.K4OriginalGeometricReference.JointSupport

/-!
Canonical own-line potential intercepts have bounded multiplicity in each
joint base/signal cell. The potential need only have controlled variation
inside a base cell; its absolute height never enters the estimate.
-/

namespace Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells

open Set

noncomputable section

/-- An original own-intercept fit gives a bounded list of intercept bins
at each joint cell. Base and signal meshes stay independent. -/
theorem potential_intercept_lists_from_joint_cells
    {X : Type*} (Z : X → Fin 3 → ℝ) (signal intercept : X → ℝ)
    (P : (Fin 3 → ℝ) → ℝ) (A : Set X)
    {baseMesh signalMesh ε S : ℝ}
    (hsignal : 0 < signalMesh) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hfit : ∀ x ∈ A, |signal x - P (Z x) - intercept x| ≤ ε * signalMesh)
    (hpotential : ∀ x ∈ A, ∀ y ∈ A,
      baseCode baseMesh (Z x) = baseCode baseMesh (Z y) →
      |P (Z x) - P (Z y)| ≤ S * signalMesh) :
    ∃ lists : (Fin 4 → ℤ) → Finset ℤ,
      (∀ b, ((lists b).card : ℝ) ≤ 2 * (2 * ε + S + 1) + 2) ∧
      ∀ x ∈ A, ⌊intercept x / signalMesh⌋ ∈
        lists (jointCode baseMesh signalMesh (Z x) (signal x)) := by
  classical
  let Values (b : Fin 4 → ℤ) : Set ℝ :=
    {v | ∃ x ∈ A, jointCode baseMesh signalMesh (Z x) (signal x) = b ∧ intercept x = v}
  have hdiam (b : Fin 4 → ℤ) : ∀ u ∈ Values b, ∀ v ∈ Values b,
      dist u v ≤ (2 * ε + S + 1) * signalMesh := by
    rintro u ⟨x, hx, hxb, rfl⟩ v ⟨y, hy, hyb, rfl⟩
    have hxy := hxb.trans hyb.symm
    have hbase : baseCode baseMesh (Z x) = baseCode baseMesh (Z y) := by
      simpa only [jointCode, Fin.init_snoc] using congrArg Fin.init hxy
    have hfloor : ⌊signal x / signalMesh⌋ = ⌊signal y / signalMesh⌋ := by
      simpa only [jointCode, Fin.snoc_last] using congrFun hxy (Fin.last 3)
    have hsig : |signal x - signal y| ≤ signalMesh := by
      have hh := Int.abs_sub_lt_one_of_floor_eq_floor hfloor
      rw [← sub_div, abs_div, abs_of_pos hsignal] at hh
      simpa only [one_mul] using ((div_lt_iff₀ hsignal).mp hh).le
    have hpot := hpotential x hx y hy hbase
    have hxfit := hfit x hx
    have hyfit := hfit y hy
    rw [Real.dist_eq]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hxfit).1, (abs_le.mp hxfit).2,
      (abs_le.mp hyfit).1, (abs_le.mp hyfit).2,
      (abs_le.mp hsig).1, (abs_le.mp hsig).2,
      (abs_le.mp hpot).1, (abs_le.mp hpot).2]
  have hvalues (b : Fin 4 → ℤ) :
      ((fun v : ℝ => ⌊v / signalMesh⌋) '' Values b).Finite ∧
      (((fun v : ℝ => ⌊v / signalMesh⌋) '' Values b).ncard : ℝ) ≤
        2 * (2 * ε + S + 1) + 2 := by
    have hh := Submission.Lib.K4QuadraticSublevel.grid_bins_of_pairwise_dist_le
      (Values b) (show 0 ≤ (2 * ε + S + 1) * signalMesh by positivity)
      hsignal 0 (hdiam b)
    have heq : 2 * ((2 * ε + S + 1) * signalMesh) / signalMesh + 2 =
        2 * (2 * ε + S + 1) + 2 := by field_simp
    simpa only [sub_zero, heq] using hh
  let lists (b : Fin 4 → ℤ) := (hvalues b).1.toFinset
  refine ⟨lists, ?_, ?_⟩
  · intro b
    simpa only [lists, Set.ncard_eq_toFinset_card _ (hvalues b).1] using (hvalues b).2
  · intro x hx
    apply (hvalues _).1.mem_toFinset.mpr
    exact ⟨intercept x, ⟨x, hx, rfl, rfl⟩, rfl⟩

end

end Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells
