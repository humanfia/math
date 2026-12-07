import Mathlib
import Submission.Lib.PathFiber
import Submission.Lib.LoopClutching
import Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology
import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
import Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel
import Submission.Obl.Sphere__orientationFiberLowHomology.CoverSequence
import Submission.Obl.Sphere__orientationFiberLowHomology.FirstHomology
import Submission.Obl.Sphere__orientationFiberLowHomology.SecondHomology
import Submission.Obl.Sphere__orientationFiberLowHomology.SphereCover

/-! # Low integral homology of the orientation fiber -/

open Submission.Lib Submission.Obl.Sphere__orientationFiberLowHomology

/-- The degree-two row of Mayer–Vietoris determines the clutching coefficient.
The higher rows then have finite kernel and cokernel at the outside arrows. -/
theorem Submission.Sphere.orientationFiberLowHomology : ∀ (b : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (B : TopCat.{0}) (u : C((Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), B)), SimplyConnectedSpace B → Nonempty ((HomotopyGroup.Pi 3 B (u b)) ≃* Multiplicative ℤ) → (∀ i : ℕ, 2 ≤ i → i ≠ 3 → Subsingleton (HomotopyGroup.Pi i B (u b))) → SimplyConnectedSpace (Submission.Lib.PathFiber.Space u (u b)) → Subsingleton (HomotopyGroup.Pi 2 (Submission.Lib.PathFiber.Space u (u b)) (Submission.Lib.PathFiber.basepoint u b)) → (∀ j : ℕ, 0 < j → j ≤ 6 → Finite (((TopCat.toSSet.obj (TopCat.of (Submission.Lib.PathFiber.Space u (u b)))).chainComplex (ModuleCat.of ℤ ℤ)).homology j)) := by
  classical
  intro b B u hB hℤ hπ hF hπ₂
  let y := u b
  let L := Path y y
  let F := PathFiber.Space u y
  let x : F := PathFiber.basepoint u b
  have : Subsingleton (H F 2) := subsingleton_homology_two F x

  obtain ⟨v, hv⟩ := EilenbergMacLane.projectiveThreeSpaceToLoop B y hB hℤ hπ
  have loopGroups (j : ℕ) (hj : j ≤ 6) :
      (Even j → Nonempty (H L j ≃+ ℤ)) ∧ (Odd j → Subsingleton (H L j)) := by
    let e := (LinearEquiv.ofBijective _ (hv j hj)).toAddEquiv
    obtain ⟨even, odd⟩ := ProjectiveSpace.threeSpaceIntegralHomology j hj
    constructor
    · intro h
      exact (even h).map fun a ↦ e.symm.trans a
    · intro h
      have := odd h
      exact e.symm.injective.subsingleton

  obtain ⟨U, V, τ, eU, eV, eW, hU, hV, hcover, hp, ht⟩ := exists_pathFiber_cover 2 u y
  have row := cover_exact_sequence U V hU hV hcover eU eV eW _ _ hp ht
  have onto : Function.Surjective (LoopClutching.overlap τ 2) := by
    obtain ⟨i, δ, hi, _, _⟩ := row 1
    exact fun z ↦ (hi z).mp (Subsingleton.elim (i z) 0)
  have bounds := LoopSpace.equatorialActionFiniteKernelCokernel B y τ hB loopGroups onto

  intro j hj hj₆
  cases j with
  | zero => omega
  | succ n =>
    obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    · have : Subsingleton (H F 1) := subsingleton_homology_one F x
      exact inferInstanceAs (Finite (H F 1))
    · exact inferInstanceAs (Finite (H F 2))
    · obtain ⟨i, δ, hi, hδ, hend⟩ := row n
      obtain ⟨hker, hcoker⟩ := bounds n hn (by omega)
      have : Finite (_ ⧸ i.ker) := by
        rw [AddMonoidHom.exact_iff.mp hi]
        exact hcoker
      have hr := Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange i).toEquiv
      apply δ.finite_iff_finite_ker_range.mpr
      rw [AddMonoidHom.exact_iff.mp hδ, ← AddMonoidHom.exact_iff.mp hend]
      exact ⟨hr, hker⟩
