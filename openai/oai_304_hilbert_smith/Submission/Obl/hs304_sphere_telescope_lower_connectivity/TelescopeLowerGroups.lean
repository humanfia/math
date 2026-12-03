import Submission.Obl.hs304_sphere_telescope_lower_connectivity.SphereGroups
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.TelescopeRetraction

/-!
# Homotopy of sphere telescopes below the sphere dimension
-/

namespace Submission.Obl.hs304_sphere_telescope_lower_connectivity

open Submission.Lib.HS304LocalInterfaces

noncomputable section

/-- A lower-dimensional sphere map into the telescope contracts after deformation
into one sphere stage. No assumption on bonding-map degrees is needed. -/
theorem telescope_lower_sphereMap_nullhomotopic {m n : ℕ}
    (f : ℕ → C(Sphere n, Sphere n)) (hmn : m < n)
    (g : C(Sphere m, Telescope f)) : g.Nullhomotopic := by
  obtain ⟨a, h, hgh⟩ := compact_homotopic_stage f (cubeSpherePoint n) g
  obtain ⟨c, hc⟩ := lowerSphereMap_nullhomotopic hmn h
  refine ⟨telescopeStageInclusion f a c, ?_⟩
  exact hgh.trans ((ContinuousMap.Homotopic.refl (telescopeStageInclusion f a)).comp hc)

/-- Every homotopy group of a sphere telescope below the sphere dimension vanishes. -/
theorem telescope_lower_pi_subsingleton {m n : ℕ}
    (f : ℕ → C(Sphere n, Sphere n)) (hmn : m < n) (t : Telescope f) :
    Subsingleton (HomotopyGroup.Pi m (Telescope f) t) := by
  by_cases hm : m = 0
  · subst m
    let := spherePathConnectedSpace n (by omega)
    exact telescope_pi_zero_subsingleton f t
  · have hc : ∀ a : HomotopyGroup.Pi m (Telescope f) t,
        a = (⟦GenLoop.const⟧ : HomotopyGroup.Pi m (Telescope f) t) := by
      intro a
      induction a using Quotient.inductionOn with
      | h p =>
        exact Quotient.sound
          (genLoop_homotopic_const_of_sphereMap_nullhomotopic (by omega) p
            (telescope_lower_sphereMap_nullhomotopic f hmn (genLoopSphereMap (by omega) p)))
    exact ⟨fun a b => (hc a).trans (hc b).symm⟩

end

end Submission.Obl.hs304_sphere_telescope_lower_connectivity
