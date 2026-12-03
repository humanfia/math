import Submission.Obl.hs304_sphere_telescope_lower_connectivity.SphereGroups
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.TelescopeRetraction

/-!
# Eventual contraction of sphere maps implies vanishing telescope homotopy

This isolates the topological part of the higher-degree torsion argument. Its
premise concerns actual finite composites of the bonding maps.
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

universe u

variable {X : Type u} [TopologicalSpace X]

theorem telescopeCollapse_stageInclusion (f : ℕ → C(X, X)) {k a : ℕ} (hka : k ≤ a) :
    (telescopeCollapse f a).comp (telescopeStageInclusion f k) =
      (telescopeStageInclusion f a).comp (forwardComposite f k a) := by
  ext x
  change telescopeCollapse f a (Quot.mk _ (k, 0, x)) =
    cylinderInclusion f a (0, forwardComposite f k a x)
  by_cases hk : k < a
  · simp only [telescopeCollapse_mk, ite_eq_left hk]
  · have hkeq : k = a := by omega
    subst k
    simp [telescopeCollapse_mk, forwardComposite_self]

theorem telescopeStageInclusion_homotopic_forward (f : ℕ → C(X, X))
    {k a : ℕ} (hka : k ≤ a) :
    (telescopeStageInclusion f k).Homotopic
      ((telescopeStageInclusion f a).comp (forwardComposite f k a)) := by
  simpa only [ContinuousMap.id_comp, telescopeCollapse_stageInclusion f hka] using
    (telescopeCollapse_homotopic f a).comp
      (ContinuousMap.Homotopic.refl (telescopeStageInclusion f k))

theorem telescope_sphereMap_nullhomotopic_of_eventually_null {m : ℕ}
    (f : ℕ → C(X, X)) (x₀ : X)
    (hkill : ∀ (k : ℕ) (h : C(Sphere m, X)),
      ∃ a : ℕ, k ≤ a ∧ ((forwardComposite f k a).comp h).Nullhomotopic)
    (g : C(Sphere m, Telescope f)) : g.Nullhomotopic := by
  obtain ⟨k, h, hgh⟩ := compact_homotopic_stage f x₀ g
  obtain ⟨a, hka, c, hc⟩ := hkill k h
  refine ⟨telescopeStageInclusion f a c, ?_⟩
  exact hgh.trans
    (((telescopeStageInclusion_homotopic_forward f hka).comp (ContinuousMap.Homotopic.refl h)).trans
      ((ContinuousMap.Homotopic.refl (telescopeStageInclusion f a)).comp hc))

/-- To kill a positive telescope homotopy group, it suffices to kill every sphere
map at some later finite stage. The statement keeps all basepoint changes inside
the proved sphere-map to cubical-loop comparison. -/
theorem telescope_pi_subsingleton_of_eventually_null (m : ℕ) (hm : 0 < m)
    (f : ℕ → C(X, X)) (x₀ : X)
    (hkill : ∀ (k : ℕ) (h : C(Sphere m, X)),
      ∃ a : ℕ, k ≤ a ∧ ((forwardComposite f k a).comp h).Nullhomotopic)
    (t : Telescope f) : Subsingleton (HomotopyGroup.Pi m (Telescope f) t) := by
  have hc : ∀ a : HomotopyGroup.Pi m (Telescope f) t,
      a = (⟦GenLoop.const⟧ : HomotopyGroup.Pi m (Telescope f) t) := by
    intro a
    induction a using Quotient.inductionOn with
    | h p =>
      exact Quotient.sound
        (genLoop_homotopic_const_of_sphereMap_nullhomotopic hm p
          (telescope_sphereMap_nullhomotopic_of_eventually_null f x₀ hkill (genLoopSphereMap hm p)))
  exact ⟨fun a b => (hc a).trans (hc b).symm⟩

end Submission.Obl.hs304_odd_sphere_telescope_groups
