-- Adapted from this LOT tree, o053/x0123 at 01c702b, Submission/Obl/Piccirillo__finitePLOfOrientedLinkPair/Orientation.lean.
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.PolygonPresentations
import Submission.Obl.Piccirillo__projectVertexStep.CircleLift
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open Function Set LeanEval.KnotTheory
open Submission.Lib.OrientedPolygonMoves Submission.Lib.OrientedBraidClosure
open Submission.Lib.PolygonMotion Submission.Lib.PolygonPresentations

theorem loop_periodic (P : PLKnot) : Periodic (loop P) 1 := by
  intro t
  simpa [loop, add_mul] using pl_periodic P (t * P.vertices.length)

theorem continuous_loop (P : PLKnot) : Continuous (loop P) := by
  have h := (Piccirillo__inscribedPolygonRoundings.parameter_continuous P).comp
    (continuous_id.mul_const (2 * Real.pi))
  change Continuous (fun t : ℝ => plCurve P.vertices (t * P.vertices.length))
  simpa [Function.comp_def, Submission.Lib.KnotMotion.parameter, loop,
    mul_div_cancel_right₀ _ (show 2 * Real.pi ≠ 0 by positivity)] using h

theorem range_loop (P : PLKnot) : range (loop P) = P.image := by
  rw [image_eq_range_curve]
  have hn : (P.vertices.length : ℝ) ≠ 0 := by
    exact_mod_cast (show P.vertices.length ≠ 0 by have := P.three_le; omega)
  exact (Equiv.mulRight₀ (P.vertices.length : ℝ) hn).surjective.range_comp _

private theorem injOn_loop {P : PLKnot} (hs : P.IsSimple) : InjOn (loop P) (Ico 0 1) := by
  have hn : (0 : ℝ) < P.vertices.length := by
    exact_mod_cast (show 0 < P.vertices.length by have := P.three_le; omega)
  have mem {t : ℝ} (ht : t ∈ Ico 0 1) : t * P.vertices.length ∈ Ico (0 : ℝ) P.vertices.length :=
    ⟨mul_nonneg ht.1 hn.le, by simpa using mul_lt_mul_of_pos_right ht.2 hn⟩
  intro s hs' t ht heq
  exact mul_right_cancel₀ hn.ne' (hs _ _ (mem hs') (mem ht) heq)

noncomputable def loopChart (P : PLKnot) (hs : P.IsSimple) : AddCircle (1 : ℝ) ≃ₜ P.image := by
  let p := (loop_periodic P).lift
  have hcoe (x : ℝ) : p x = loop P x := rfl
  have hc : Continuous p :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_loop P)
  have hi : Injective p := by
    intro x y heq
    let e := AddCircle.equivIco (1 : ℝ) 0
    apply e.injective
    apply Subtype.ext
    apply injOn_loop hs (by simpa using (e x).property) (by simpa using (e y).property)
    rw [← hcoe, ← hcoe]
    dsimp only [e]
    rwa [AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  have him : range p = P.image := by
    rw [← range_loop]
    exact (show Surjective (fun t : ℝ => (t : AddCircle (1 : ℝ))) from
      QuotientAddGroup.mk_surjective).range_comp p |>.symm
  exact (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr him)

theorem loopChart_apply (P : PLKnot) (hs : P.IsSimple) (t : ℝ) :
    ((loopChart P hs (t : AddCircle (1 : ℝ))) : R3) = loop P t := rfl

/-- Two further fixed marks on the circle cut at zero rule out a decreasing lift. -/
theorem increasing_lift_of_three_fixed (e : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (h₀ : e 0 = 0) (h₁ : e a = a) (h₂ : e b = b) :
    ∃ s : ℝ ≃o ℝ, (∀ t, s (t + 1) = s t + 1) ∧
      ∀ t : ℝ, (s t : AddCircle (1 : ℝ)) = e t := by
  obtain ⟨f, hc, hm, hp, hf | hf⟩ := Piccirillo__projectVertexStep.oriented_circle_lift e
  · let F : CircleDeg1Lift := ⟨⟨f, hm.monotone⟩, hp⟩
    have hsur : Surjective f := F.continuous_iff_surjective.mp hc
    exact ⟨StrictMono.orderIsoOfSurjective f hm hsur, hp, hf⟩
  · exfalso
    have hz : (f 0 : AddCircle (1 : ℝ)) = 0 := by simpa [h₀] using hf 0
    have hm₁ : f (-1) = f 0 - 1 := by have := hp (-1); norm_num at this; linarith
    have val {x : ℝ} (hx : x ∈ Ioo 0 1) (he : e x = x) : f (-x) - f 0 + 1 = x := by
      apply AddCircle.injOn_coe_Ico (1 : ℝ) 0
      · constructor
        · have := hm (neg_lt_neg hx.2)
          linarith
        · have := hm (neg_neg_of_pos hx.1)
          linarith
      · simpa using Ioo_subset_Ico_self hx
      · rw [AddCircle.coe_add_period, AddCircle.coe_sub, hz, sub_zero, hf, neg_neg, he]
    have x := val ⟨ha, hab.trans hb⟩ h₁
    have y := val ⟨ha.trans hab, hb⟩ h₂
    have := hm (neg_lt_neg hab)
    linarith

/-- Agreement with a component-preserving map on three cyclically distinct marks
suffices to preserve the direction of traversal. -/
theorem carries_of_three_marks {P Q : PLKnot} (hs : P.IsSimple)
    (h g : R3 ≃ₜ R3) (hcarry : Carries h (loop P) (loop Q))
    (him : g '' P.image = h '' P.image) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (h₀ : g (loop P 0) = h (loop P 0)) (h₁ : g (loop P a) = h (loop P a))
    (h₂ : g (loop P b) = h (loop P b)) : Carries g (loop P) (loop Q) := by
  let k := g.trans h.symm
  have hk : k '' P.image = P.image := by
    change (h.symm ∘ g) '' P.image = P.image
    rw [Set.image_comp, him]
    exact h.toEquiv.symm_image_image _
  let C := loopChart P hs
  let e := (C.trans (k.image P.image)).trans ((Homeomorph.setCongr hk).trans C.symm)
  have he (t : ℝ) : (C (e t) : R3) = k (loop P t) := by
    dsimp [e]
    rw [C.apply_symm_apply]
    rfl
  have fixed (t : ℝ) (H : g (loop P t) = h (loop P t)) : e t = (t : AddCircle (1 : ℝ)) := by
    apply C.injective
    apply Subtype.ext
    rw [he, loopChart_apply]
    exact (h.symm_apply_eq).mpr H
  obtain ⟨s, hp, heq⟩ := increasing_lift_of_three_fixed e ha hab hb (by simpa using fixed 0 h₀)
    (fixed a h₁) (fixed b h₂)
  obtain ⟨r, hr, hv⟩ := hcarry
  refine ⟨s.trans r, fun t => ?_, fun t => ?_⟩
  · change r (s (t+1)) = r (s t) + 1
    rw [hp, hr]
  · have hs' := he t
    rw [← heq, loopChart_apply] at hs'
    exact (h.eq_symm_apply.mp hs').symm.trans (hv _)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
