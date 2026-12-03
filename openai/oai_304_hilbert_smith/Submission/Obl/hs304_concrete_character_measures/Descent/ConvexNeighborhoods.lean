-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ConvexNeighborhoods.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
-- Reused from this LOT tree, o254/x1308, commit 05915b0b,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ConvexNeighborhoods.lean.
import Mathlib

set_option autoImplicit false

namespace Submission.hs304_concrete_character_measures.Descent

open Set TopologicalSpace Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite cover by compact convex cells, with its union fixed literally. -/
def FiniteConvexCover (S : Set E) : Prop :=
  ∃ F : Finset (Set E), (∀ C ∈ F, Convex ℝ C ∧ IsCompact C) ∧ (⋃ C ∈ F, C) = S

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A compact subset of an open set has a finite cover by open balls whose
closed balls still lie in that open set. Centers are in the compact set. -/
theorem finite_closedBall_cover {W K : Set E} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ (r : K → ℝ) (s : Finset K),
      (∀ x : K, 0 < r x ∧ closedBall (x : E) (r x) ⊆ W) ∧
        K ⊆ ⋃ x ∈ s, ball (x : E) (r x) := by
  classical
  have hr : ∀ x : K, ∃ r : ℝ, 0 < r ∧ closedBall (x : E) r ⊆ W := by
    intro x
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (hKW x.property))
    exact ⟨ε / 2, half_pos hε,
      (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball⟩
  choose r hr using hr
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E) (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _).1⟩)
  exact ⟨r, s, hr, hs⟩

/-- Enclosing a compact connected set in finitely many small closed balls
preserves connectedness, since every chosen ball meets the original set. -/
theorem connected_compact_finiteConvex_neighborhood {W K : Set E}
    (hW : IsOpen W) (hK : IsCompact K) (hc : IsConnected K) (hKW : K ⊆ W) :
    ∃ R : Set E, IsCompact R ∧ IsConnected R ∧ FiniteConvexCover R ∧
      K ⊆ interior R ∧ R ⊆ W := by
  classical
  obtain ⟨r, s, hr, hs⟩ := finite_closedBall_cover hW hK hKW
  let R : Set E := ⋃ x ∈ s, closedBall (x : E) (r x)
  have hball (x : K) (hx : x ∈ s) : closedBall (x : E) (r x) ⊆ R := by
    intro z hz
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hz⟩⟩
  have hKR : K ⊆ interior R := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact interior_mono (hball y hy) (ball_subset_interior_closedBall hxy)
  have hRc : IsCompact R := s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hRW : R ⊆ W := by
    intro x hx
    obtain ⟨y, _, hy⟩ := mem_iUnion₂.mp hx
    exact (hr y).2 hy
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have hRconn : IsConnected R := by
    refine ⟨⟨x₀, interior_subset (hKR hx₀)⟩, isPreconnected_of_forall x₀ ?_⟩
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    refine ⟨K ∪ closedBall (y : E) (r y), ?_, Or.inl hx₀, Or.inr hxy, ?_⟩
    · exact union_subset (hKR.trans interior_subset) (hball y hy)
    · exact hc.isPreconnected.union (y : E) y.property
        (mem_closedBall_self (hr y).1.le) (convex_closedBall _ _).isPreconnected
  refine ⟨R, hRc, hRconn, ?_, hKR, hRW⟩
  refine ⟨s.image (fun x : K => closedBall (x : E) (r x)), ?_, ?_⟩
  · intro C hC
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨convex_closedBall _ _, isCompact_closedBall _ _⟩
  · ext x
    simp only [R, mem_iUnion, exists_prop, Finset.mem_image]
    constructor
    · rintro ⟨C, ⟨y, hy, rfl⟩, hx⟩
      exact ⟨y, hy, hx⟩
    · rintro ⟨y, hy, hx⟩
      exact ⟨_, ⟨y, hy, rfl⟩, hx⟩

/-- In a connected open subset of a finite dimensional real vector space,
finitely many paths connect a finite compact cover to one prescribed point. -/
theorem compact_connected_enclosure {W K : Set E}
    (hW : IsOpen W) (hc : IsConnected W) (hK : IsCompact K) (hKW : K ⊆ W)
    (x₀ : E) (hx₀ : x₀ ∈ W) :
    ∃ M : Set E, IsCompact M ∧ IsConnected M ∧ K ⊆ M ∧ x₀ ∈ M ∧ M ⊆ W := by
  classical
  obtain ⟨r, s, hr, hs⟩ := finite_closedBall_cover hW hK hKW
  have hpath (x : K) : JoinedIn W x₀ (x : E) :=
    (hW.isConnected_iff_isPathConnected.mp hc).joinedIn x₀ hx₀ (x : E) (hKW x.property)
  let γ (x : K) : Path x₀ (x : E) := (hpath x).somePath
  let Q (x : K) : Set E := range (γ x) ∪ closedBall (x : E) (r x)
  have hQcompact (x : K) : IsCompact (Q x) :=
    (isCompact_range (γ x).continuous).union (isCompact_closedBall _ _)
  have hQconn (x : K) : IsPreconnected (Q x) :=
    (isConnected_range (γ x).continuous).isPreconnected.union (x : E)
      ⟨1, (γ x).target⟩ (mem_closedBall_self (hr x).1.le)
      (convex_closedBall _ _).isPreconnected
  have hQbase (x : K) : x₀ ∈ Q x := Or.inl ⟨0, (γ x).source⟩
  have hQW (x : K) : Q x ⊆ W := by
    rintro y (⟨t, rfl⟩ | hy)
    · exact (hpath x).somePath_mem t
    · exact (hr x).2 hy
  let M : Set E := {x₀} ∪ ⋃ x ∈ s, Q x
  have hQM (x : K) (hx : x ∈ s) : Q x ⊆ M := by
    intro y hy
    exact Or.inr (mem_iUnion₂.mpr ⟨x, hx, hy⟩)
  refine ⟨M, isCompact_singleton.union (s.isCompact_biUnion fun x _ => hQcompact x),
    ⟨⟨x₀, Or.inl rfl⟩, isPreconnected_of_forall x₀ ?_⟩, ?_, Or.inl rfl, ?_⟩
  · rintro y (hy | hy)
    · subst y
      exact ⟨{x₀}, subset_union_left, rfl, rfl, isPreconnected_singleton⟩
    · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
      exact ⟨Q x, hQM x hx, hQbase x, hy, hQconn x⟩
  · intro y hy
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hs hy)
    exact hQM x hx (Or.inr (ball_subset_closedBall hy))
  · rintro y (hy | hy)
    · simpa only [mem_singleton_iff] using hy ▸ hx₀
    · obtain ⟨x, _, hy⟩ := mem_iUnion₂.mp hy
      exact hQW x hy

/-- Every compact set in a connected Euclidean open set fits in the
interior of a connected finite compact convex union in the same open set.
The chosen union may also contain any one prescribed chart point. -/
theorem finiteConvex_neighborhood_in_connected_open {W K : Set E}
    (hW : IsOpen W) (hc : IsConnected W) (hK : IsCompact K) (hKW : K ⊆ W)
    (x₀ : E) (hx₀ : x₀ ∈ W) :
    ∃ R : Set E, IsCompact R ∧ IsConnected R ∧ FiniteConvexCover R ∧
      K ⊆ interior R ∧ x₀ ∈ R ∧ R ⊆ W := by
  obtain ⟨M, hM, hMc, hKM, hxM, hMW⟩ := compact_connected_enclosure hW hc hK hKW x₀ hx₀
  obtain ⟨R, hR, hRc, hRf, hMR, hRW⟩ :=
    connected_compact_finiteConvex_neighborhood hW hM hMc hMW
  exact ⟨R, hR, hRc, hRf, hKM.trans hMR, interior_subset (hMR hxM), hRW⟩

end Submission.hs304_concrete_character_measures.Descent
