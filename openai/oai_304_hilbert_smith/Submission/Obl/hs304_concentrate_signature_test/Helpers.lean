import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces

/-!
# Helpers for concentrating a test (Proposition 5.8)

Restriction of an action to an invariant subset, descent of invariant maps to
the orbit space, and the ball pinch `W⁺ → E⁺` extending the seed's
`ballCollapse` by `∞ ↦ ∞`. (Written by x0032 for o013's Section 5 assembly,
branch x0032 of o013, and moved here.)
-/

namespace Submission.Obl.hs304_concentrate_signature_test

open Set Metric Topology Filter
open Submission.Seed.HSPort.hs_newman

noncomputable section

section SubAction

variable {G X : Type*} [AddGroup G] [AddAction G X]

/-- The restriction of an action to an invariant subset. -/
def subAction (S : Set X) (hS : ∀ (a : G), ∀ x ∈ S, a +ᵥ x ∈ S) : AddAction G ↥S where
  vadd a x := ⟨a +ᵥ (x : X), hS a x x.2⟩
  zero_vadd x := Subtype.ext (zero_vadd G (x : X))
  add_vadd a b x := Subtype.ext (add_vadd a b (x : X))

lemma continuousVAdd_subAction [TopologicalSpace G] [TopologicalSpace X] [ContinuousVAdd G X]
    (S : Set X) (hS : ∀ (a : G), ∀ x ∈ S, a +ᵥ x ∈ S) :
    @ContinuousVAdd G ↥S (subAction S hS).toVAdd _ _ :=
  @ContinuousVAdd.mk _ _ (subAction S hS).toVAdd _ _
    (Continuous.subtype_mk (continuous_vadd.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _)

end SubAction

section Descent

variable {G X Z : Type*} [AddGroup G] [AddAction G X] [TopologicalSpace X] [TopologicalSpace Z]

/-- An invariant continuous map descends to the orbit space. -/
def descend (f : C(X, Z)) (hf : ∀ (a : G) (x : X), f (a +ᵥ x) = f x) :
    C(Quotient (AddAction.orbitRel G X), Z) where
  toFun := Quotient.lift f (by
    intro x y hxy
    obtain ⟨a, rfl⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp hxy)
    exact hf a y)
  continuous_toFun := continuous_quot_lift _ f.continuous

lemma mk_vadd (a : G) (x : X) :
    (Quotient.mk (AddAction.orbitRel G X) (a +ᵥ x)) = Quotient.mk _ x :=
  Quotient.sound (AddAction.orbitRel_apply.mpr (AddAction.mem_orbit_iff.mpr ⟨a, rfl⟩))

end Descent

section Pinch

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The ball pinch `W⁺ → E⁺`, constant `∞` off the open ball `B(z, r)`. -/
def pinch₀ (W : Set E) (z : E) (r : ℝ) (hr : 0 < r) (hzr : closedBall z r ⊆ W) :
    C(OnePoint ↥W, OnePoint E) :=
  OnePoint.continuousMapMk
    ⟨fun w : ↥W => ballCollapse z r (w : E), (ballCollapse z r).continuous.comp continuous_subtype_val⟩
    OnePoint.infty (by
      let C : Set ↥W := Subtype.val ⁻¹' closedBall z r
      have hC : IsCompact C := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hzr]
        exact isCompact_closedBall z r
      have hev : (fun w : ↥W => ballCollapse z r (w : E)) =ᶠ[coclosedCompact ↥W]
          fun _ => OnePoint.infty := by
        filter_upwards [hC.compl_mem_coclosedCompact_of_isClosed hC.isClosed] with w hw
        apply ballCollapse_of_le_dist _ _ _ hr
        simp only [C, mem_compl_iff, mem_preimage, mem_closedBall, not_le] at hw
        exact hw.le
      exact tendsto_const_nhds.congr' hev.symm)

lemma pinch₀_coe (W : Set E) (z : E) (r : ℝ) (hr : 0 < r) (hzr : closedBall z r ⊆ W) (w : ↥W) :
    pinch₀ W z r hr hzr (w : OnePoint ↥W) = ballCollapse z r (w : E) := rfl

lemma pinch₀_infty (W : Set E) (z : E) (r : ℝ) (hr : 0 < r) (hzr : closedBall z r ⊆ W) :
    pinch₀ W z r hr hzr OnePoint.infty = OnePoint.infty := rfl

/-- The pinch is `∞` at every point outside the closed ball. -/
lemma pinch₀_of_notMem (W : Set E) (z : E) (r : ℝ) (hr : 0 < r) (hzr : closedBall z r ⊆ W)
    (x : OnePoint ↥W) (hx : x ∉ OnePoint.some '' (Subtype.val ⁻¹' closedBall z r)) :
    pinch₀ W z r hr hzr x = OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w =>
    rw [pinch₀_coe]
    apply ballCollapse_of_le_dist _ _ _ hr
    have : (w : E) ∉ closedBall z r := fun h => hx ⟨w, h, rfl⟩
    simp only [mem_closedBall, not_le] at this
    exact this.le

end Pinch

end

end Submission.Obl.hs304_concentrate_signature_test
