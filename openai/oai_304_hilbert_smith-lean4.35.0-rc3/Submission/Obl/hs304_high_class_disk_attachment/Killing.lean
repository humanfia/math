import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.SphereGroups

/-!
# A characteristic disk kills its attaching homotopy class

We use the accepted cube-to-sphere quotient, transfer its sphere map to
Mathlib's lifted disk boundary, and contract an extension over the disk.
-/

namespace Submission.Obl.hs304_high_class_disk_attachment

open scoped Topology unitInterval
open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The sphere representative commutes with postcomposition. -/
theorem genLoopSphereMap_postcomp {m : ℕ} (hm : 0 < m) {x : X}
    (p : GenLoop (Fin m) X x) (f : C(X, Y)) :
    genLoopSphereMap hm (GenLoop.inducedMap m x f p) =
      f.comp (genLoopSphereMap hm p) := by
  ext z
  obtain ⟨t, rfl⟩ := (cubeSphereQuotient_isQuotientMap hm).surjective z
  have hp := ContinuousMap.congr_fun (genLoopSphereMap_comp hm p) t
  have hfp := ContinuousMap.congr_fun
    (genLoopSphereMap_comp hm (GenLoop.inducedMap m x f p)) t
  exact hfp.trans (congrArg f hp.symm)

/-- A based cubical loop, as an attaching map from the lifted disk boundary. -/
def loopBoundaryMap {m : ℕ} (hm : 0 < m) {x : X}
    (p : GenLoop (Fin m) X x) : C(TopCat.diskBoundary.{0} (m + 1), X) :=
  (genLoopSphereMap hm p).comp ⟨ULift.down, continuous_uliftDown⟩

/-- Extending the attaching sphere over a disk makes the induced loop nullhomotopic. -/
theorem inducedLoop_nullhomotopic_of_disk_extension {m : ℕ} (hm : 0 < m)
    {x : X} (p : GenLoop (Fin m) X x) (f : C(X, Y))
    (c : C(TopCat.disk.{0} (m + 1), Y))
    (hc : c.comp (TopCat.diskBoundaryInclusion (m + 1)).hom =
      f.comp (loopBoundaryMap hm p)) :
    GenLoop.Homotopic (GenLoop.inducedMap m x f p) GenLoop.const := by
  let g : C(SphereBall m, Y) := c.comp ⟨ULift.up, continuous_uliftUp⟩
  have hg : g.comp (sphereBallInclusion m) = f.comp (genLoopSphereMap hm p) := by
    ext z
    exact ContinuousMap.congr_fun hc (ULift.up z)
  have hconv : ContractibleSpace (SphereBall m) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).contractibleSpace
      (Metric.nonempty_closedBall.mpr (by norm_num))
  let := hconv
  have hnull : (g.comp (sphereBallInclusion m)).Nullhomotopic := by
    simpa only [ContinuousMap.comp_id] using
      ((id_nullhomotopic (SphereBall m)).comp_right g).comp_left (sphereBallInclusion m)
  apply genLoop_homotopic_const_of_sphereMap_nullhomotopic hm
  rw [genLoopSphereMap_postcomp, ← hg]
  exact hnull

/-- The literal induced homomorphism kills a class whose sphere extends over a disk. -/
theorem inducedMapHom_eq_one_of_disk_extension (n : ℕ) {x : X}
    (p : GenLoop (Fin (n + 2)) X x) (f : C(X, Y))
    (c : C(TopCat.disk.{0} (n + 3), Y))
    (hc : c.comp (TopCat.diskBoundaryInclusion (n + 3)).hom =
      f.comp (loopBoundaryMap (by omega : 0 < n + 2) p)) :
    Submission.Lib.HS304HomotopyMaps.inducedMapHom (n + 1) x f ⟦p⟧ = 1 := by
  rw [HomotopyGroup.one_def]
  change (⟦GenLoop.inducedMap (n + 2) x f p⟧ : HomotopyGroup.Pi (n + 2) Y (f x)) = ⟦GenLoop.const⟧
  exact Quotient.sound (inducedLoop_nullhomotopic_of_disk_extension (by omega) p f c hc)

end

end Submission.Obl.hs304_high_class_disk_attachment
