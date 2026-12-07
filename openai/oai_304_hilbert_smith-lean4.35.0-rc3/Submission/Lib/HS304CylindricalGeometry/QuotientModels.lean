-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Mathlib.Topology.ContinuousMap.Basic

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Topology

noncomputable section

/-- Two quotient presentations with exactly the same identifications give a
homeomorphism between their targets, with the prescribed values on generators. -/
def quotientPresentationHomeomorph
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (q : C(A, B)) (r : C(A, C))
    (hq : IsQuotientMap q) (hr : IsQuotientMap r)
    (hker : ∀ a b : A, q a = q b ↔ r a = r b) : B ≃ₜ C := by
  let f : C(B, C) := hq.lift r (fun a b hab => (hker a b).mp hab)
  let g : C(C, B) := hr.lift q (fun a b hab => (hker a b).mpr hab)
  have hf (a : A) : f (q a) = r a := by
    exact congrArg (fun k : C(A, C) => k a) (hq.lift_comp r (fun a b hab => (hker a b).mp hab))
  have hg (a : A) : g (r a) = q a := by
    exact congrArg (fun k : C(A, B) => k a) (hr.lift_comp q (fun a b hab => (hker a b).mpr hab))
  exact
    { toFun := f
      invFun := g
      left_inv := fun b => by
        obtain ⟨a, rfl⟩ := hq.surjective b
        rw [hf, hg]
      right_inv := fun c => by
        obtain ⟨a, rfl⟩ := hr.surjective c
        rw [hg, hf]
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }

@[simp]
theorem quotientPresentationHomeomorph_apply
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (q : C(A, B)) (r : C(A, C))
    (hq : IsQuotientMap q) (hr : IsQuotientMap r)
    (hker : ∀ a b : A, q a = q b ↔ r a = r b) (a : A) :
    quotientPresentationHomeomorph q r hq hr hker (q a) = r a := by
  exact congrArg (fun k : C(A, C) => k a) (hq.lift_comp r (fun a b hab => (hker a b).mp hab))

end

end Submission.Lib.HS304CylindricalGeometry
