import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Seed.HSPort.hs_newman.BallCollapse
import Submission.Seed.HSPort.hs_newman.Degree

/-!
# Domain collapse, compactified ball pinch, and the unit degree of the test

* `domainCollapse W hW : C(OnePoint X, OnePoint W)` is the identity on `W` and sends
  the rest to infinity; `sphereCollapse` precomposes it with the inverse of the seed's
  sphere model `onePointSphereHomeomorph`.
* `isUnit_sphereDegree_pinch_collapse`: the sphere self-map
  `e ∘ f ∘ sphereCollapse` has unit integral degree, for every compactified pinch `f`.

`domainCollapse` and `pinch_comp_domainCollapse` follow x0003's `DomainCollapse.lean`
(o004, branch x0003, commit cbeb87c, namespace `Submission.Obl.hs304_local_exclusion`).
The compactified pinch itself is imported from the accepted o027 helpers.
-/

namespace Submission.Obl.hs304_prepare_signature_test

open Set Topology Metric
open Submission.Seed.HSPort.hs_newman Submission.Lib.HS304LocalInterfaces

section Topological

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- The collapse of the complement of an open set `W` to the point at infinity. -/
noncomputable def domainCollapse (W : Set X) (hW : IsOpen W) :
    C(OnePoint X, OnePoint W) :=
  openSetCollapse (OnePoint.some '' W) (OnePoint.isOpen_image_coe.mpr hW)
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage W).symm

theorem domainCollapse_coe (W : Set X) (hW : IsOpen W) (w : W) :
    domainCollapse W hW (OnePoint.some w.val) = OnePoint.some w := by
  let e := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage W
  change openSetCollapse _ _ e.symm (e w).val = OnePoint.some w
  rw [openSetCollapse_apply, e.symm_apply_apply]

theorem domainCollapse_infty (W : Set X) (hW : IsOpen W) :
    domainCollapse W hW OnePoint.infty = OnePoint.infty := by
  apply openSetCollapse_of_notMem
  exact OnePoint.infty_notMem_image_coe

theorem domainCollapse_of_notMem (W : Set X) (hW : IsOpen W) (x : X) (hx : x ∉ W) :
    domainCollapse W hW (OnePoint.some x) = OnePoint.infty := by
  apply openSetCollapse_of_notMem
  simpa only [OnePoint.coe_injective.mem_set_image] using hx

end Topological

section Ball

variable {E : Type} [NormedAddCommGroup E]

/-- A nonempty open set contains a closed round ball of positive radius. -/
theorem exists_closedBall_subset {W : Set E} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ (z : E) (r : ℝ), 0 < r ∧ closedBall z r ⊆ W := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW z hz
  exact ⟨z, ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεW⟩

end Ball

section Degree

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A ball pinch supported in the open domain gives exactly the ambient ball
pinch after precomposition with the domain collapse. -/
theorem pinch_comp_domainCollapse (W : Set E) (hW : IsOpen W)
    (c : E) (r : ℝ) (hr : 0 < r) (hball : closedBall c r ⊆ W)
    (f : C(OnePoint W, OnePoint E))
    (hf : ∀ w : W, f (OnePoint.some w) = ballCollapse c r w.val)
    (hinfty : f OnePoint.infty = OnePoint.infty) :
    f.comp (domainCollapse W hW) = compactBallCollapse c r hr.ne' := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
      rw [ContinuousMap.comp_apply, domainCollapse_infty, hinfty, compactBallCollapse_infty]
  | coe x =>
      rw [ContinuousMap.comp_apply, compactBallCollapse_coe]
      by_cases hx : x ∈ W
      · rw [domainCollapse_coe W hW ⟨x, hx⟩, hf]
      · rw [domainCollapse_of_notMem W hW x hx, hinfty]
        have hdist : r ≤ dist x c :=
          le_of_not_gt (fun h => hx (hball (mem_closedBall.mpr h.le)))
        exact (ballCollapse_of_le_dist c x r hr hdist).symm

end Degree

section Sphere

variable {n : ℕ}

/-- The sphere model of `OnePoint ℝ^(2n+3)` used in the frozen statement. -/
noncomputable abbrev sphereModel (n : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3))) ≃ₜ Sphere (2 * n + 3) :=
  onePointSphereHomeomorph (2 * n + 2)

/-- The collapse `S^(2n+3) → OnePoint W` of the complement of `W`. -/
noncomputable def sphereCollapse (W : Set (EuclideanSpace ℝ (Fin (2 * n + 3))))
    (hW : IsOpen W) : C(Sphere (2 * n + 3), OnePoint W) :=
  (domainCollapse W hW).comp ((sphereModel n).symm : C(Sphere (2 * n + 3),
    OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3)))))

theorem sphereCollapse_some (W : Set (EuclideanSpace ℝ (Fin (2 * n + 3))))
    (hW : IsOpen W) (x : W) :
    sphereCollapse W hW (sphereModel n (OnePoint.some (x : EuclideanSpace ℝ (Fin (2 * n + 3))))) =
      OnePoint.some x := by
  simp only [sphereCollapse, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
    Homeomorph.symm_apply_apply]
  exact domainCollapse_coe W hW x

theorem sphereCollapse_of_notMem (W : Set (EuclideanSpace ℝ (Fin (2 * n + 3))))
    (hW : IsOpen W) (x : EuclideanSpace ℝ (Fin (2 * n + 3))) (hx : x ∉ W) :
    sphereCollapse W hW (sphereModel n (OnePoint.some x)) = OnePoint.infty := by
  simp only [sphereCollapse, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
    Homeomorph.symm_apply_apply]
  exact domainCollapse_of_notMem W hW x hx

theorem sphereCollapse_infty (W : Set (EuclideanSpace ℝ (Fin (2 * n + 3))))
    (hW : IsOpen W) :
    sphereCollapse W hW (sphereModel n OnePoint.infty) = OnePoint.infty := by
  simp only [sphereCollapse, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
    Homeomorph.symm_apply_apply]
  exact domainCollapse_infty W hW

/-- **Unit degree of the pinch test.** For every compactified ball pinch `f` of a
closed ball in `W`, the sphere map `e ∘ f ∘ sphereCollapse` has unit integral degree. -/
theorem isUnit_sphereDegree_pinch_collapse (W : Set (EuclideanSpace ℝ (Fin (2 * n + 3))))
    (hW : IsOpen W) (z : EuclideanSpace ℝ (Fin (2 * n + 3))) (r : ℝ) (hr : 0 < r)
    (hball : closedBall z r ⊆ W)
    (f : C(OnePoint W, OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3)))))
    (hf : ∀ w : W, f (OnePoint.some w) = ballCollapse z r (w : EuclideanSpace ℝ (Fin (2 * n + 3))))
    (hinfty : f OnePoint.infty = OnePoint.infty) :
    IsUnit (sphereDegree (2 * n + 2)
      ((((sphereModel n : OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3))) ≃ₜ Sphere (2 * n + 3)) :
        C(OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3))), Sphere (2 * n + 3))).comp f).comp
          (sphereCollapse W hW))) := by
  have hassoc : (((sphereModel n : OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3))) ≃ₜ
      Sphere (2 * n + 3)) : C(OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3))),
        Sphere (2 * n + 3))).comp f).comp (sphereCollapse W hW) =
      ((sphereModel n : C(OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3))),
        Sphere (2 * n + 3)))).comp ((f.comp (domainCollapse W hW)).comp
          ((sphereModel n).symm : C(Sphere (2 * n + 3),
            OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3)))))) := by
    ext x
    rfl
  rw [hassoc, pinch_comp_domainCollapse W hW z r hr hball f hf hinfty]
  let eS := sphereHomologyCoordinate (2 * n + 2)
  let eE := euclideanHomologyCoordinate (2 * n + 2)
  change IsUnit (homologicalDegree eS eS _)
  rw [homologicalDegree_comp eS eE eS, homologicalDegree_comp eS eE eE]
  refine (isUnit_homologicalDegree_homeomorph eE eS (sphereModel n)).mul
    ((isUnit_homologicalDegree_compactBallCollapse z r hr.ne' (2 * n + 1) eE).mul
      (isUnit_homologicalDegree_homeomorph eS eE (sphereModel n).symm))

end Sphere

end Submission.Obl.hs304_prepare_signature_test
