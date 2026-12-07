import Mathlib
import Submission.Lib.HS304HomotopyMaps

/-!
# Explicit homotopy fiber and its kernel lift

The fiber uses the subspace of the product with the compact-open path
space, so currying a based nullhomotopy gives a continuous based lift.
-/

namespace Submission.Obl.hs304_rational_homology_whitehead_injective

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The based mapping-path homotopy fiber over `f x`. -/
abbrev Fiber (f : ContinuousMap X Y) (x : X) :=
  { p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x }

/-- The constant path supplies the distinguished fiber point. -/
def fiberPoint (f : ContinuousMap X Y) (x : X) : Fiber f x :=
  ⟨(x, ContinuousMap.const _ (f x)), rfl, rfl⟩

/-- Projection of the homotopy fiber to the domain. -/
def fiberProjection (f : ContinuousMap X Y) (x : X) : ContinuousMap (Fiber f x) X :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- A class annihilated by `f` lifts to its based homotopy fiber.

Choose a nullhomotopy of the postcomposed generalized loop, and retain
that nullhomotopy as the path coordinate of the lift.
-/
theorem fiber_kernel_lift (m : ℕ) (x : X) (f : ContinuousMap X Y)
    (a : HomotopyGroup.Pi (m + 2) X x)
    (ha : Submission.Lib.HS304HomotopyMaps.inducedMapHom (m + 1) x f a = 1) :
    ∃ b : HomotopyGroup.Pi (m + 2) (Fiber f x) (fiberPoint f x),
      Submission.Lib.HS304HomotopyMaps.inducedMapHom (m + 1)
        (fiberPoint f x) (fiberProjection f x) b = a := by
  revert ha
  refine Quotient.inductionOn a ?_
  intro u hu
  change (Quotient.mk' (GenLoop.inducedMap (m + 2) x f u) :
    HomotopyGroup.Pi (m + 2) Y (f x)) = Quotient.mk' GenLoop.const at hu
  obtain ⟨H⟩ := Quotient.eq.mp hu
  let paths : ContinuousMap (Fin (m + 2) → ↥unitInterval)
      (ContinuousMap ↥unitInterval Y) :=
    (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
  let v : GenLoop (Fin (m + 2)) (Fiber f x) (fiberPoint f x) :=
    ⟨⟨fun t => ⟨(u t, paths t), by
        constructor
        · change H (0, t) = f (u t)
          exact H.apply_zero t
        · change H (1, t) = f x
          exact H.apply_one t⟩,
      by fun_prop⟩,
      by
        intro t ht
        apply Subtype.ext
        apply Prod.ext
        · exact u.property t ht
        · apply ContinuousMap.ext
          intro s
          change H (s, t) = f x
          have h := H.prop' s t ht
          change H (s, t) = f (u t) at h
          exact h.trans (congrArg f (u.property t ht))⟩
  refine ⟨Quotient.mk' v, ?_⟩
  change Quotient.mk' (GenLoop.inducedMap (m + 2) (fiberPoint f x)
    (fiberProjection f x) v) = Quotient.mk' u
  congr 1

end Submission.Obl.hs304_rational_homology_whitehead_injective
