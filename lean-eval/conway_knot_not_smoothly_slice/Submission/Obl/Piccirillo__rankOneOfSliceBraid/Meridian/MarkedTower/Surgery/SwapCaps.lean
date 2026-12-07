-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/SwapCaps.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/SwapCaps.lean.
-- Adapted from LOT o011, branch x0254, babb4d7, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/SwapCaps.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.NestedReplacement

/-! Switching the fillings of disjoint parameter circles in a singular disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__collarTriangulatedRegion (Formulas)
open scoped Classical

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] {A B : Set X}

def swapCaps (e : A ≃ₜ B) (x : X) : X :=
  if x ∈ A then cutParameter e x else cutParameter e.symm x

theorem swap_first (e : A ≃ₜ B) (x : A) : swapCaps e x.val = (e x).val := by
  rw [swapCaps,ite_eq_left x.property,cut_inside]

theorem swap_second (e : A ≃ₜ B) (disjoint : Disjoint A B) (x : B) :
    swapCaps e x.val = (e.symm x).val := by
  rw [swapCaps,ite_eq_right (fun h => disjoint_left.mp disjoint h x.property),cut_inside]

theorem swap_exterior (e : A ≃ₜ B) {x : X} (outside : x ∉ A ∪ B) : swapCaps e x = x := by
  rw [swapCaps,ite_eq_right (fun h => outside (Or.inl h)),cut_outside e.symm (fun h => outside (Or.inr h))]

theorem swap_involutive (e : A ≃ₜ B) (disjoint : Disjoint A B) : Involutive (swapCaps e) := by
  intro x
  by_cases ha : x ∈ A
  · rw [swap_first e ⟨x,ha⟩,swap_second e disjoint,e.symm_apply_apply]
  · by_cases hb : x ∈ B
    · rw [swap_second e disjoint ⟨x,hb⟩,swap_first,e.apply_symm_apply]
    · have out : x ∉ A ∪ B := fun h => h.elim ha hb
      rw [swap_exterior e out,swap_exterior e out]

theorem swap_formulas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E}
    (e : A ≃ₜ B)
    (fw : ∃ S : Finset (E →ᵃ[ℝ] E), ∀ x : A, ∃ L ∈ S, (e x).val = L x.val)
    (bw : ∃ S : Finset (E →ᵃ[ℝ] E), ∀ x : B, ∃ L ∈ S, (e.symm x).val = L x.val) :
    Formulas (swapCaps e) :=
  (cut_formulas e fw).select (cut_formulas e.symm bw) (fun x => by
    unfold swapCaps
    split <;> simp_all)

theorem continuousAt_swap_away (e : A ≃ₜ B) (cA : IsClosed A) (cB : IsClosed B)
    {x : X} (ra : x ∉ frontier A) (rb : x ∉ frontier B) : ContinuousAt (swapCaps e) x := by
  by_cases ha : x ∈ A
  · have interiorA : x ∈ interior A := by_contra (fun h => ra ⟨subset_closure ha,h⟩)
    apply (continuousAt_cut_off_rim e cA ra).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds interiorA] with y hy
    simp [swapCaps, interior_subset hy]
  · apply (continuousAt_cut_off_rim e.symm cB rb).congr_of_eventuallyEq
    filter_upwards [cA.isOpen_compl.mem_nhds ha] with y hy
    simp [swapCaps, show y ∉ A from hy]

/-- Each new rim joins the former exterior sheet to the partner's cap.
Agreement on the two marked traces makes the two pasted disks continuous. -/
theorem continuous_swap_disk [TopologicalSpace Y] (e : A ≃ₜ B) (disjoint : Disjoint A B)
    (cA : IsClosed A) (cB : IsClosed B) (f : X → Y) (cf : Continuous f)
    (ma : ∀ x : A, x.val ∈ frontier A → f (e x).val = f x.val)
    (mb : ∀ y : B, y.val ∈ frontier B → f (e.symm y).val = f y.val) :
    Continuous (f ∘ swapCaps e) := by
  have ca := continuousOn_univ.mp (continuousOn_cut_disk e f cf.continuousOn cA isClosed_univ
    (subset_univ _) (fun x _ => ma x))
  have cb := continuousOn_univ.mp (continuousOn_cut_disk e.symm f cf.continuousOn cB isClosed_univ
    (subset_univ _) (fun y _ => mb y))
  have eq (x : X) (hx : x ∈ frontier A) : (f ∘ cutParameter e) x = (f ∘ cutParameter e.symm) x := by
    have ha := cA.frontier_subset hx
    rw [comp_apply,comp_apply,cut_inside e ⟨x,ha⟩,
      cut_outside e.symm (fun hb => disjoint_left.mp disjoint ha hb)]
    exact ma ⟨x,ha⟩ hx
  apply (Continuous.if (p := (· ∈ A)) eq ca cb).congr
  intro x
  by_cases hx : x ∈ A <;> simp [swapCaps,hx]

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
