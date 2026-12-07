import Submission.JordanTransport

open Metric

namespace Submission.JordanSignedDistance

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The union of the bounded complementary components of a set. -/
def boundedSide (s : Set Plane) : Set Plane :=
  {x | x ∈ sᶜ ∧ Bornology.IsBounded (connectedComponentIn sᶜ x)}

/-- The union of the bounded complementary components of a closed planar set
is open. -/
theorem boundedSide_isOpen_of_isClosed {s : Set Plane} (hs : IsClosed s) :
    IsOpen (boundedSide s) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxcompl : x ∈ sᶜ := hx.1
  have hopen : IsOpen (connectedComponentIn sᶜ x) :=
    hs.isOpen_compl.connectedComponentIn
  refine Filter.mem_of_superset
    (hopen.mem_nhds (mem_connectedComponentIn hxcompl)) ?_
  intro y hy
  refine ⟨connectedComponentIn_subset sᶜ x hy, ?_⟩
  rw [← connectedComponentIn_eq hy]
  exact hx.2

/-- Boundary points of the bounded complementary side of a closed set lie in
the set itself. -/
theorem frontier_boundedSide_subset {s : Set Plane} (hs : IsClosed s) :
    frontier (boundedSide s) ⊆ s := by
  intro x hx
  rw [frontier, (boundedSide_isOpen_of_isClosed hs).interior_eq] at hx
  by_contra hxs
  have hxcompl : x ∈ sᶜ := hxs
  let C := connectedComponentIn sᶜ x
  have hCopen : IsOpen C := hs.isOpen_compl.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hxcompl
  have hinter : (C ∩ boundedSide s).Nonempty :=
    _root_.mem_closure_iff.mp hx.1 C hCopen hxC
  obtain ⟨y, hyC, hybounded⟩ := hinter
  have hcomponent : C = connectedComponentIn sᶜ y :=
    connectedComponentIn_eq hyC
  have hboundedC : Bornology.IsBounded C := by
    rw [hcomponent]
    exact hybounded.2
  have hxbounded : x ∈ boundedSide s := by
    refine ⟨hxcompl, ?_⟩
    simpa [C] using hboundedC
  exact hx.2 hxbounded

theorem range_isClosed
    (r : Metric.sphere (0 : Plane) 1 → Plane) (hcont : Continuous r) :
    IsClosed (Set.range r) :=
  (isCompact_range hcont).isClosed

theorem range_nonempty
    (r : Metric.sphere (0 : Plane) 1 → Plane) :
    (Set.range r).Nonempty := by
  obtain ⟨z, hz⟩ :=
    (isConnected_sphere
      Submission.Helpers.one_lt_rank_euclideanSpace_fin_two
      (0 : Plane) zero_le_one).nonempty
  exact ⟨r ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩⟩

theorem boundedSide_isOpen
    (r : Metric.sphere (0 : Plane) 1 → Plane) (hcont : Continuous r) :
    IsOpen (boundedSide (Set.range r)) :=
  boundedSide_isOpen_of_isClosed (range_isClosed r hcont)

/-- Distance to a Jordan curve, signed negatively on its bounded
complementary side and positively on the remaining complement. -/
noncomputable def signedDistance
    (r : Metric.sphere (0 : Plane) 1 → Plane) (x : Plane) : ℝ := by
  classical
  exact
    if x ∈ boundedSide (Set.range r) then
      -infDist x (Set.range r)
    else
      infDist x (Set.range r)

theorem continuous_signedDistance
    (r : Metric.sphere (0 : Plane) 1 → Plane) (hcont : Continuous r) :
    Continuous (signedDistance r) := by
  classical
  unfold signedDistance
  apply Continuous.if
  · intro x hx
    have hxrange : x ∈ Set.range r :=
      frontier_boundedSide_subset (range_isClosed r hcont) hx
    have hzero : infDist x (Set.range r) = 0 :=
      ((range_isClosed r hcont).mem_iff_infDist_zero
        (range_nonempty r)).mp hxrange
    simp [hzero]
  · exact (continuous_infDist_pt (Set.range r)).neg
  · exact continuous_infDist_pt (Set.range r)

theorem abs_signedDistance
    (r : Metric.sphere (0 : Plane) 1 → Plane) (x : Plane) :
    |signedDistance r x| = infDist x (Set.range r) := by
  classical
  by_cases hx : x ∈ boundedSide (Set.range r)
  · simp [signedDistance, hx, abs_of_nonneg infDist_nonneg]
  · simp [signedDistance, hx, abs_of_nonneg infDist_nonneg]

theorem signedDistance_eq_zero_iff
    (r : Metric.sphere (0 : Plane) 1 → Plane) (hcont : Continuous r)
    (x : Plane) :
    signedDistance r x = 0 ↔ x ∈ Set.range r := by
  rw [← abs_eq_zero, abs_signedDistance]
  exact ((range_isClosed r hcont).mem_iff_infDist_zero
    (range_nonempty r)).symm

theorem signedDistance_neg_iff
    (r : Metric.sphere (0 : Plane) 1 → Plane) (hcont : Continuous r)
    (x : Plane) :
    signedDistance r x < 0 ↔ x ∈ boundedSide (Set.range r) := by
  classical
  by_cases hx : x ∈ boundedSide (Set.range r)
  · have hpos : 0 < infDist x (Set.range r) :=
      ((range_isClosed r hcont).notMem_iff_infDist_pos
        (range_nonempty r)).mp hx.1
    simp [signedDistance, hx, hpos]
  · have hnonneg : 0 ≤ infDist x (Set.range r) := infDist_nonneg
    simp [signedDistance, hx, hnonneg]

theorem signedDistance_pos_iff
    (r : Metric.sphere (0 : Plane) 1 → Plane) (hcont : Continuous r)
    (x : Plane) :
    0 < signedDistance r x ↔
      x ∉ boundedSide (Set.range r) ∧ x ∉ Set.range r := by
  classical
  by_cases hx : x ∈ boundedSide (Set.range r)
  · have hnonneg : 0 ≤ infDist x (Set.range r) := infDist_nonneg
    simp [signedDistance, hx, hnonneg]
  · have hpos :
        x ∉ Set.range r ↔ 0 < infDist x (Set.range r) :=
      (range_isClosed r hcont).notMem_iff_infDist_pos (range_nonempty r)
    rw [signedDistance, if_neg hx]
    simp only [hx, not_false_eq_true, true_and]
    exact hpos.symm

private theorem connectedComponents_coe_eq_iff
    {s : Set Plane} (x y : (s : Set Plane)) :
    (x : ConnectedComponents (s : Set Plane)) = y ↔
      connectedComponentIn s x = connectedComponentIn s y := by
  rw [ConnectedComponents.coe_eq_coe,
    connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2]
  constructor
  · exact fun h ↦ congrArg (fun t ↦ Subtype.val '' t) h
  · intro h
    exact Set.image_injective.mpr Subtype.val_injective h

/-- The Jordan curve theorem ensures that the bounded side selected above is
nonempty. -/
theorem boundedSide_nonempty
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r) :
    (boundedSide (Set.range r)).Nonempty := by
  let s : Set Plane := (Set.range r)ᶜ
  obtain ⟨x, hx, hxunbounded⟩ :=
    Submission.Helpers.exists_not_isBounded_connectedComponentIn_compl_range
      Submission.Helpers.one_lt_rank_euclideanSpace_fin_two r hcont
  let x' : (s : Set Plane) := ⟨x, hx⟩
  have hcard :
      Nat.card (ConnectedComponents (s : Set Plane)) = 2 := by
    simpa [s] using Submission.Transport.jordan_curve_euclidean
      r hcont hinj
  obtain ⟨c, hcne, _hcunique⟩ :=
    (Nat.card_eq_two_iff' (x' : ConnectedComponents (s : Set Plane))).mp
      hcard
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  refine ⟨y, y.2, ?_⟩
  by_contra hybounded
  have hcomponents :
      connectedComponentIn s x' = connectedComponentIn s y := by
    apply Submission.Helpers.connectedComponentIn_eq_of_not_isBounded
      Submission.Helpers.one_lt_rank_euclideanSpace_fin_two r hcont
    · simpa [s, x'] using hxunbounded
    · exact hybounded
  apply hcne
  exact (connectedComponents_coe_eq_iff x' y).2 hcomponents |>.symm

end Submission.JordanSignedDistance
