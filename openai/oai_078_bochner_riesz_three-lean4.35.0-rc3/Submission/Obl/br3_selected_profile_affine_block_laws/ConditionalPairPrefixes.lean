/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalPairPrefixes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalPairPrefixes.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 8690ffb1ec3ec3377ca7f4b89b5c7094ac264d80.
Source: Submission/Obl/br3_transport_of_cap_bounds/ConditionalPairPrefixes.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalPairEvents

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore (pushTable)
open scoped Classical

variable {Ω J A B : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] {np nl : ℕ}

/-- Every coordinate fiber of the actual pushed pair table is its
original-sample fiber. The coordinate alphabet may be infinite. -/
theorem observationTransportTable_fiber
    (p : Ω → ℝ) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (F : Fin np × Fin nl → A) (a : A) :
    fiberMass (Function.uncurry (observationTransportTable p particle label)) F a =
      fiberMass p (fun ω => F (particle ω, label ω)) a := by
  let φ := fun ω => (particle ω, label ω)
  have heq : Function.uncurry (observationTransportTable p particle label) = fiberMass p φ := by
    funext u
    rcases u with ⟨P, θ⟩
    exact Submission.Lib.BR3ApertureCoherence.pushTable_eq_fiberMass p φ (P, θ)
  rw [heq]
  exact fiberMass_comp p φ F a

/-- The base normalizer is a COMMON factor in every conditional fiber,
including zero child fibers. -/
theorem completeFiberLaw_fiber_factor (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (F : Ω → A) (e : J) (a : A) :
    fiberMass p (fun ω => (base ω, F ω)) (e, a) =
      fiberMass p base e * fiberMass (completeFiberLaw p base e) F a := by
  unfold fiberMass
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  by_cases ha : F ω = a
  · simp only [Prod.mk.injEq, ha, and_true, ite_true]
    have h := completeFiberLaw_information_joint p hp base ω e
    by_cases he : base ω = e <;> simp only [he, ite_true, ite_false] at h ⊢ <;> exact h
  · simp only [Prod.mk.injEq, ha, and_false, ite_false, mul_zero]

/-- Original base-cell mass cancels exactly from conditional prefix
ratios, with no minimum probability for a child or parent. -/
theorem completeFiberLaw_prefix_ratio (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (F : Ω → A) (G : Ω → B) (e : J)
    (he : 0 < fiberMass p base e) (a : A) (b : B) :
    fiberMass (completeFiberLaw p base e) F a / fiberMass (completeFiberLaw p base e) G b =
      fiberMass p (fun ω => (base ω, F ω)) (e, a) /
        fiberMass p (fun ω => (base ω, G ω)) (e, b) := by
  rw [completeFiberLaw_fiber_factor p hp base F e a,
    completeFiberLaw_fiber_factor p hp base G e b, mul_div_mul_left _ _ he.ne']

/-- The ORIGINAL pair law on a selected coarse cell has exactly the
conditional prefix ratios read on the original sample. Every symbol in
this identity is a function of the canonical pair. -/
theorem completeFiberTable_prefix_ratio (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (F : Fin np × Fin nl → A) (G : Fin np × Fin nl → B) (e : J)
    (he : 0 < fiberMass p base e) (a : A) (b : B) :
    fiberMass (Function.uncurry (completeFiberTable p base particle label e)) F a /
      fiberMass (Function.uncurry (completeFiberTable p base particle label e)) G b =
    fiberMass p (fun ω => (base ω, F (particle ω, label ω))) (e, a) /
      fiberMass p (fun ω => (base ω, G (particle ω, label ω))) (e, b) := by
  rw [completeFiberTable, observationTransportTable_fiber, observationTransportTable_fiber]
  exact completeFiberLaw_prefix_ratio p hp base _ _ e he a b

/-- Reassociation of base/label/child symbols preserves the actual mass.
This aligns the canonical conditional ratio with homogeneous joint bins. -/
lemma fiberMass_base_label_child (p : Ω → ℝ) (base : Ω → J) (label : Ω → Fin nl)
    (F : Ω → A) (e : J) (θ : Fin nl) (a : A) :
    fiberMass p (fun ω => (base ω, (label ω, F ω))) (e, (θ, a)) =
      fiberMass p (fun ω => ((base ω, label ω), F ω)) ((e, θ), a) := by
  unfold fiberMass
  apply sum_congr rfl
  intro ω _
  by_cases he : base ω = e <;> by_cases hθ : label ω = θ <;> by_cases ha : F ω = a <;>
    simp only [Prod.mk.injEq, he, hθ, ha, true_and, and_true, false_and, and_false, ite_true, ite_false]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
