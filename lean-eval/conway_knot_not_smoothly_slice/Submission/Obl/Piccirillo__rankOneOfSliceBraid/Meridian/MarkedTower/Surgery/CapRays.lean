-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/CapRays.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/CapRays.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/CapRays.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.DisjointSurgery

/-! The four halves of the original two sheets before the fillings are interchanged. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open ProjectedTube (sideOf)

noncomputable section

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Y → E} {K P : Set Y} {ε : ℝ}
    {A B H : Set X} (T : ProjectedTube q K P ε)

/-- The signed quadrants use the outside of the first cap and inside of the second
cap in the positive quadrant. Their complementary halves go in the negative quadrant. -/
structure CapAxes (H A B : Set X) (f : X → Y) : Prop where
  first : ∀ x (h : f x ∈ P), x ∈ H → let w := (T.chart.symm ⟨f x,h⟩).val.2
    w.2 = 0 ∧ (x ∈ A → w.1 ≤ 0) ∧ (x ∉ A → 0 ≤ w.1)
  second : ∀ x (h : f x ∈ P), x ∉ H → let w := (T.chart.symm ⟨f x,h⟩).val.2
    w.1 = 0 ∧ (x ∈ B → 0 ≤ w.2) ∧ (x ∉ B → w.2 ≤ 0)

variable {T}

theorem horizontal_ray (u : ℝ × ℝ) (h : u.2 = 0) (s : Bool)
    (signed : if s then 0 ≤ u.1 else u.1 ≤ 0) : ∃ t, u = crossingBranch 0 s t := by
  obtain ⟨v,w⟩ := u
  change w = 0 at h
  subst w
  cases s
  · have h : v ≤ 0 := signed
    refine ⟨-v,?_⟩
    simp [crossingBranch,corner_positive_ray (neg_nonneg.mpr h) (neg_nonneg.mpr h)]
  · have h : 0 ≤ v := signed
    exact ⟨v,(corner_positive_ray h h).symm⟩

theorem vertical_ray (u : ℝ × ℝ) (h : u.1 = 0) (s : Bool)
    (signed : if s then 0 ≤ u.2 else u.2 ≤ 0) : ∃ t, u = crossingBranch 0 s t := by
  obtain ⟨v,w⟩ := u
  change v = 0 at h
  subst v
  cases s
  · have h : w ≤ 0 := signed
    refine ⟨w,?_⟩
    simp [crossingBranch,corner_negative_ray h (neg_nonneg.mpr h)]
  · have h : 0 ≤ w := signed
    refine ⟨-w,?_⟩
    simp [crossingBranch,corner_negative_ray (neg_nonpos.mpr h) (by simpa using h : 0 ≤ - -w)]

theorem CapAxes.switched {f : X → Y} (axes : CapAxes T H A B f) (e : A ≃ₜ B)
    (first : A ⊆ H) (apart : Disjoint H B) : T.OnRays H (f ∘ swapCaps e) := by
  classical
  have disj := apart.mono_left first
  intro x hit
  change f (swapCaps e x) ∈ P at hit
  change ∃ t, (T.chart.symm ⟨f (swapCaps e x),hit⟩).val.2 = crossingBranch 0 (sideOf H x) t
  by_cases ha : x ∈ A
  · let y := e ⟨x,ha⟩
    have eq : swapCaps e x = y.val := swap_first e ⟨x,ha⟩
    have hy : swapCaps e x ∈ B := eq ▸ y.property
    have h := axes.second _ hit (fun hh => disjoint_left.mp apart hh hy)
    simp only [sideOf,decide_eq_true (first ha)]
    exact vertical_ray _ h.1 true (h.2.1 hy)
  · by_cases hb : x ∈ B
    · have eq := swap_second e disj ⟨x,hb⟩
      have hy : swapCaps e x ∈ A := eq ▸ (e.symm ⟨x,hb⟩).property
      have h := axes.first _ hit (first hy)
      simp only [sideOf,decide_eq_false (fun h => disjoint_left.mp apart h hb)]
      exact horizontal_ray _ h.1 false (h.2.1 hy)
    · have eq := swap_exterior e (show x ∉ A ∪ B from fun h => h.elim ha hb)
      by_cases hh : x ∈ H
      · have h := axes.first _ hit (by rwa [eq])
        simp only [sideOf,decide_eq_true hh]
        exact horizontal_ray _ h.1 true (h.2.2 (by rwa [eq]))
      · have h := axes.second _ hit (by rwa [eq])
        simp only [sideOf,decide_eq_false hh]
        exact vertical_ray _ h.1 false (h.2.2 (by rwa [eq]))

omit [TopologicalSpace Y] in
/-- An old double point in the tube has one parameter in each cap. Its switched
preimages therefore have different quadrant labels. -/
theorem switched_fiber_single (f : X → Y) (e : A ≃ₜ B) (first : A ⊆ H) (apart : Disjoint H B)
    (paired : ∀ x y, f x ∈ P → f x = f y → x ≠ y → x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A)
    (x y : X) (hit : (f ∘ swapCaps e) x ∈ P) (eq : (f ∘ swapCaps e) x = (f ∘ swapCaps e) y)
    (same : sideOf H x = sideOf H y) : x = y := by
  classical
  let σ := swapCaps e
  have disj := apart.mono_left first
  have ab (v : X) (hv : σ v ∈ A) : v ∈ B := by
    have h : σ (σ v) = (e ⟨σ v,hv⟩).val := swap_first e ⟨σ v,hv⟩
    rw [show v = σ (σ v) from (swap_involutive e disj v).symm,h]
    exact (e ⟨σ v,hv⟩).property
  have ba (v : X) (hv : σ v ∈ B) : v ∈ A := by
    have h : σ (σ v) = (e.symm ⟨σ v,hv⟩).val := swap_second e disj ⟨σ v,hv⟩
    rw [show v = σ (σ v) from (swap_involutive e disj v).symm,h]
    exact (e.symm ⟨σ v,hv⟩).property
  have iffH : x ∈ H ↔ y ∈ H := by simpa [sideOf] using same
  by_contra neq
  rcases paired (σ x) (σ y) hit eq (fun h => neq ((swap_involutive e disj).injective h)) with h|h
  · exact disjoint_left.mp apart (iffH.mpr (first (ba y h.2))) (ab x h.1)
  · exact disjoint_left.mp apart (iffH.mp (first (ba x h.1))) (ab y h.2)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
