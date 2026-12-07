-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/MarkedPatches.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.PlanePatch

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ germ_of_formulas isOpen_germ)

open Set Filter Topology Metric Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates Formulas AffineCharts)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On the central plane the target chart has the specified parametrization. -/
def MarkedAt (h : Coordinates ≃ₜ Y) (c : Plane) : Prop :=
  ∃ e : Y ≃ₜ Coordinates, AffineCharts e ∧ ∀ᶠ w in 𝓝 c, e (h (w,0)) = (w,0)

private theorem choose_box {h : Coordinates ≃ₜ Y} {U : Set Coordinates} (ho : IsOpen U)
    {c : Plane} (hc : (c,0) ∈ U) (mark : MarkedAt h c) :
    ∃ (e : Y ≃ₜ Coordinates) (r : ℝ), AffineCharts e ∧ 0 < r ∧
      (∀ w ∈ ball c (3*r), e (h (w,0)) = (w,0)) ∧
      ∀ w ∈ closedBall c (2*r), (w,0) ∈ U := by
  obtain ⟨e,he,hm⟩ := mark
  have inU : ∀ᶠ w in 𝓝 c, (w,(0:ℝ)) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt (ho.mem_nhds hc)
  obtain ⟨d,hd,good⟩ := Metric.mem_nhds_iff.mp (hm.and inU)
  exact ⟨e,d/4,he,by positivity,fun _ hw => (good (ball_subset_ball (by linarith) hw)).1,
    fun _ hw => (good (closedBall_subset_ball (by linarith) hw)).2⟩

/-- A compact part of a marked planar trace can be made ambiently PL while
fixing the entire trace. Each patch has a fixed two-dimensional footprint.
Only its thickness depends on the ambient homeomorphism at that stage. -/
theorem straighten_marked_trace (h : Coordinates ≃ₜ Y) (A : Set Plane) (U : Set Coordinates)
    (hA : IsCompact A) (hU : IsOpen U) (inside : ∀ w ∈ A, (w,0) ∈ U)
    (marked : ∀ w ∈ A, MarkedAt h w) :
    ∃ (g : Coordinates ≃ₜ Y) (K : Set Coordinates), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ w : Plane, g (w,0) = h (w,0) ∧ (w ∈ A ∨ Germ h (w,0) → Germ g (w,0)) := by
  classical
  choose e r he hr hmark hIn using fun w : A => choose_box hU (inside w w.2) (marked w w.2)
  obtain ⟨T,hT⟩ := hA.elim_finite_subcover (fun w : A => ball w.val (r w)) (fun _ => isOpen_ball)
    (fun w hw => mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball_self (hr _)⟩)
  have assemble (S : Finset A) : ∃ (g : Coordinates ≃ₜ Y) (K : Set Coordinates),
      IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧ ∀ w : Plane, g (w,0) = h (w,0) ∧
        (w ∈ (⋃ u ∈ S, ball u.val (r u)) ∨ Germ h (w,0) → Germ g (w,0)) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨h,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,fun w => ⟨rfl,by simp⟩⟩
    | insert a S _ ih =>
      obtain ⟨g,K,hK,hKU,hoff,hg⟩ := ih
      let F := g.trans (e a)
      obtain ⟨g₁,K₁,hK₁,hK₁U,hout,hplane⟩ :=
        Slab.straighten_box F U hU a.val (hr a) (fun w hw =>
          (congrArg (e a) (hg w).1).trans (hmark a w hw)) (hIn a)
      refine ⟨g₁.trans (e a).symm,K ∪ K₁,hK.union hK₁,union_subset hKU hK₁U,?_,?_⟩
      · intro x hx
        change (e a).symm (g₁ x) = h x
        rw [hout (show x ∈ K₁ᶜ from fun h => hx (Or.inr h))]
        exact ((e a).symm_apply_apply _).trans (hoff (fun h => hx (Or.inl h)))
      · intro w
        obtain ⟨eq,hwork⟩ := hplane (w,0) rfl
        refine ⟨((congrArg (e a).symm eq).trans ((e a).symm_apply_apply _)).trans (hg w).1, ?_⟩
        intro hw
        apply (germ_of_formulas (he a).backward _).comp (hwork ?_) g₁.continuous.continuousAt
        rcases hw with hw | hw
        · obtain ⟨u,hu,hwu⟩ := mem_iUnion₂.mp hw
          rcases Finset.mem_insert.mp hu with rfl | hS
          · exact Or.inl hwu
          · exact Or.inr ((germ_of_formulas (he a).forward _).comp
              ((hg w).2 (Or.inl (mem_iUnion₂.mpr ⟨u,hS,hwu⟩))) g.continuous.continuousAt)
        · exact Or.inr ((germ_of_formulas (he a).forward _).comp
            ((hg w).2 (Or.inr hw)) g.continuous.continuousAt)
  obtain ⟨g,K,hK,hKU,hoff,hg⟩ := assemble T
  exact ⟨g,K,hK,hKU,hoff,fun w => ⟨(hg w).1,fun h => (hg w).2 (h.imp_left (@hT w))⟩⟩

/-- A relative version which needs marked planar charts only at the points of
a compact face lacking an existing ambient germ. -/
theorem straighten_marked_face (h : Coordinates ≃ₜ Y) (D : Set Plane) (U : Set Coordinates)
    (hD : IsCompact D) (hU : IsOpen U)
    (mark : ∀ w ∈ D, ¬ Germ h (w,0) → (w,0) ∈ U ∧ MarkedAt h w) :
    ∃ (g : Coordinates ≃ₜ Y) (K : Set Coordinates), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      (∀ w : Plane, g (w,0) = h (w,0)) ∧ ∀ w ∈ D, Germ g (w,0) := by
  let A := D \ {w | Germ h (w,0)}
  have hA : IsCompact A :=
    hD.diff ((isOpen_germ h).preimage (continuous_id.prodMk continuous_const))
  obtain ⟨g,K,hK,hKU,he,hg⟩ := straighten_marked_trace h A U hA hU
    (fun w hw => (mark w hw.1 hw.2).1) (fun w hw => (mark w hw.1 hw.2).2)
  refine ⟨g,K,hK,hKU,he,fun w => (hg w).1,fun w hw => (hg w).2 ?_⟩
  by_cases ok : Germ h (w,0)
  · exact Or.inr ok
  · exact Or.inl ⟨hw,ok⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
