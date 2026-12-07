import Submission.Lib.GermLocalization
import Submission.Lib.RelativeDiskApproximation

open Set Filter Topology Metric LeanEval.KnotTheory
open Submission.Lib.RelativeDiskApproximation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph

/-- Install the translation germ at a vertex inside a prescribed neighborhood.
Adapted from o014/x0025, LocalPatches.lean. The compact translation used here
comes directly from the bounded-displacement theorem. -/
theorem install_vertex_germ (h : R3 ≃ₜ R3) {C U : Set R3} (hc : IsCompact C)
    (hf : EqOn h id Cᶜ) {p : R3} (ho : IsOpen U) (hp : p ∈ U) :
    ∃ (J : R3 ≃ₜ R3) (L : Set R3), IsCompact L ∧ L ⊆ U ∧ EqOn J h Lᶜ ∧ Germ J p := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  let v := h p - p
  let tr : R3 ≃ₜ R3 := Homeomorph.addRight v
  have ep : tr p = h p := by change p + (h p - p) = h p; abel
  have hb : p ∈ ball p r := mem_ball_self hr
  have near : ball p r ∩ tr ⁻¹' (h '' ball p r) ∈ 𝓝 p :=
    (isOpen_ball.inter ((h.isOpenMap _ isOpen_ball).preimage tr.continuous)).mem_nhds
      ⟨hb,by change tr p ∈ h '' ball p r; rw [ep]; exact mem_image_of_mem h hb⟩
  obtain ⟨s,hs,small⟩ := Metric.mem_nhds_iff.mp near
  let A := closedBall p (s/2)
  have sub : A ⊆ ball p r ∩ tr ⁻¹' (h '' ball p r) :=
    (closedBall_subset_ball (half_lt_self hs)).trans small
  obtain ⟨t,T,ht,tf,agree⟩ := Submission.Lib.TorusMotion.localize_bounded_displacement tr A
    (isCompact_closedBall ..) (C := ‖v‖) (fun x => by change ‖x+v-x‖ ≤ ‖v‖; simp)
  let f := t.trans h.symm
  have fix : EqOn f id (T ∪ C)ᶜ := by
    intro x hx
    change h.symm (t x) = x
    rw [tf (fun ht => hx (Or.inl ht))]
    exact h.symm_apply_eq.mpr (hf (fun hc => hx (Or.inr hc))).symm
  have stay : f '' A ⊆ ball p r := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := (sub hx).2
    change h.symm (t x) ∈ ball p r
    rwa [agree hx,← he,h.symm_apply_apply]
  obtain ⟨e,L,hl,lb,off,onA⟩ := Submission.Lib.GermLocalization.restrict_support_to_ball f
    (ht.union hc) fix (isCompact_closedBall ..) p hr (union_subset (sub.trans inter_subset_left) stay)
  refine ⟨e.trans h,L,hl,lb.trans hrU,fun x hx => congrArg h (off hx),?_⟩
  let F := (AffineEquiv.constVAdd ℝ R3 v).toAffineMap
  refine ⟨{F},?_⟩
  filter_upwards [closedBall_mem_nhds p (half_pos hs)] with x hx
  refine ⟨F,Finset.mem_singleton_self _,?_⟩
  change h (e x) = v + x
  rw [onA hx]
  change h (h.symm (t x)) = v+x
  rw [h.apply_symm_apply,agree hx]
  exact add_comm _ _

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph
