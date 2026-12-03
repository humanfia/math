import Mathlib

/-!
# Topology of a Hausdorff CW complex read through its characteristic maps

For a Hausdorff space `X` with a CW structure on `univ`:

* `isOpen_of_cellOpen`: a set is open as soon as each characteristic map pulls it back to a
  relatively open subset of the closed ball (`CellOpen`);
* `isQuotientMap_cellSumMap`: `X` is a quotient of the disjoint union of its closed cells;
* `locallyPathConnectedSpace_of_cw`: hence `X` is locally path connected;
* `cellOpen_sphere`: if `A` is `CellOpen` along every cell of dimension `< m`, then every
  `m`-cell pulls `A` back to a relatively open subset of its boundary sphere.
-/

open Set Metric Topology Filter

namespace Submission.Obl.hs304_cw_universal_cover_exists

open Topology.RelCWComplex

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- `A` is relatively open along the closed `n`-cell `j`, read through its characteristic map. -/
def CellOpen (A : Set X) {n : ℕ} (j : cell (univ : Set X) n) : Prop :=
  ∀ z ∈ closedBall (0 : Fin n → ℝ) 1, map n j z ∈ A →
    ∀ᶠ w in 𝓝[closedBall (0 : Fin n → ℝ) 1] z, map n j w ∈ A

omit [T2Space X] in
theorem isCompact_closedCell_diff {A : Set X} {n : ℕ} {j : cell (univ : Set X) n}
    (h : CellOpen A j) : IsCompact (closedCell n j \ A) := by
  set B : Set (Fin n → ℝ) := closedBall 0 1 with hB
  have hK : IsClosed (B ∩ {w | map n j w ∉ A}) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hzB : z ∈ B := isClosed_closedBall.closure_subset (closure_mono inter_subset_left hz)
    refine ⟨hzB, fun hzA => ?_⟩
    have hev := h z hzB hzA
    rw [eventually_nhdsWithin_iff] at hev
    rw [mem_closure_iff_frequently] at hz
    obtain ⟨w, ⟨hwB, hwA⟩, hw⟩ := (hz.and_eventually hev).exists
    exact hwA (hw hwB)
  have heq : closedCell n j \ A = map n j '' (B ∩ {w | map n j w ∉ A}) := by
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hyA⟩
      exact ⟨w, ⟨hw, hyA⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwA⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hwA⟩
  rw [heq]
  exact ((isCompact_closedBall 0 1).of_isClosed_subset hK inter_subset_left).image_of_continuousOn
    ((continuousOn n j).mono inter_subset_left)

/-- The weak topology: a set pulled back to relatively open sets by all characteristic maps is
open. -/
theorem isOpen_of_cellOpen {A : Set X} (h : ∀ n (j : cell (univ : Set X) n), CellOpen A j) :
    IsOpen A := by
  rw [← isClosed_compl_iff, CWComplex.closed (univ : Set X) Aᶜ (subset_univ _)]
  intro n j
  have : Aᶜ ∩ closedCell n j = closedCell n j \ A := by rw [inter_comm, sdiff_eq]
  rw [this]
  exact (isCompact_closedCell_diff (h n j)).isClosed

omit [T2Space X] in
theorem cellOpen_of_isOpen {A : Set X} (hA : IsOpen A) {n : ℕ} (j : cell (univ : Set X) n) :
    CellOpen A j := by
  intro z hz hzA
  exact ((continuousOn n j) z hz).eventually_mem (hA.mem_nhds hzA)

/-- The disjoint union of all closed cells. -/
abbrev CellSum (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ β : (Σ n, cell (univ : Set X) n), closedBall (0 : Fin β.1 → ℝ) 1

/-- The characteristic maps, together on the disjoint union of all closed cells. -/
def cellSumMap : CellSum X → X := fun p => map p.1.1 p.1.2 p.2

omit [T2Space X] in
theorem continuous_cellSumMap : Continuous (cellSumMap (X := X)) :=
  continuous_sigma fun β => (continuousOn β.1 β.2).domRestrict

omit [T2Space X] in
theorem surjective_cellSumMap : Function.Surjective (cellSumMap (X := X)) := by
  intro y
  have hy : y ∈ ⋃ n, ⋃ j, closedCell (C := (univ : Set X)) n j := by
    rw [CWComplex.union]; trivial
  simp only [mem_iUnion] at hy
  obtain ⟨n, j, z, hz, rfl⟩ := hy
  exact ⟨⟨⟨n, j⟩, ⟨z, hz⟩⟩, rfl⟩

/-- A Hausdorff CW complex is the quotient of the disjoint union of its closed cells. -/
theorem isQuotientMap_cellSumMap : IsQuotientMap (cellSumMap (X := X)) := by
  refine (isQuotientMap_iff _).mpr ⟨isCoinducing_iff.mpr fun s =>
    ⟨fun hs => ?_, fun hs => hs.preimage continuous_cellSumMap⟩, surjective_cellSumMap⟩
  apply isOpen_of_cellOpen
  intro n j z hz hzs
  rw [isOpen_sigma_iff] at hs
  have h2 : ∀ᶠ w : closedBall (0 : Fin n → ℝ) 1 in 𝓝 ⟨z, hz⟩, map n j w ∈ s :=
    (hs ⟨n, j⟩).mem_nhds (x := (⟨z, hz⟩ : closedBall (0 : Fin n → ℝ) 1)) hzs
  exact (eventually_nhds_subtype_iff (closedBall (0 : Fin n → ℝ) 1) ⟨z, hz⟩
    (fun w => map n j w ∈ s)).mp h2

local instance : LocallyPathConnectedSpace (CellSum X) := by
  have : ∀ β : (Σ n, cell (univ : Set X) n),
      LocallyPathConnectedSpace (closedBall (0 : Fin β.1 → ℝ) 1) :=
    fun β => (convex_closedBall 0 1).locallyPathConnectedSpace
  infer_instance

/-- A Hausdorff CW complex is locally path connected. -/
theorem locallyPathConnectedSpace_of_cw : LocallyPathConnectedSpace X :=
  isQuotientMap_cellSumMap.locallyPathConnectedSpace

/-- If `A` is relatively open along all cells of dimension `< m`, then an `m`-cell pulls `A`
back to a relatively open subset of its boundary sphere. -/
theorem cellOpen_sphere {A : Set X} {m : ℕ} (γ : cell (univ : Set X) m)
    (hA : ∀ k < m, ∀ j : cell (univ : Set X) k, CellOpen A j) (z : Fin m → ℝ)
    (hz : z ∈ sphere (0 : Fin m → ℝ) 1) (hzA : map m γ z ∈ A) :
    ∀ᶠ w in 𝓝[sphere (0 : Fin m → ℝ) 1] z, map m γ w ∈ A := by
  classical
  obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (univ : Set X)) m γ
  set F : Set X := ⋃ k ∈ {k : ℕ | k < m}, ⋃ j ∈ I k, (closedCell k j \ A) with hFdef
  have hF : IsClosed F := by
    refine (Set.finite_lt_nat m).isClosed_biUnion fun k hk => ?_
    exact isClosed_biUnion_finset fun j _ => (isCompact_closedCell_diff (hA k hk j)).isClosed
  have hzF : map m γ z ∉ F := by
    simp only [hFdef, mem_iUnion, not_exists]
    intro k _ j _ h
    exact h.2 hzA
  have hcont : ContinuousWithinAt (map m γ) (sphere 0 1) z :=
    ((continuousOn m γ).mono sphere_subset_closedBall) z hz
  filter_upwards [hcont.eventually_mem (hF.isOpen_compl.mem_nhds hzF), self_mem_nhdsWithin]
    with w hwF hwS
  by_contra hwA
  have hw := hI hwS
  simp only [mem_iUnion] at hw
  obtain ⟨k, hk, j, hj, hwk⟩ := hw
  exact hwF (mem_iUnion₂.mpr ⟨k, hk, mem_iUnion₂.mpr ⟨j, hj, hwk, hwA⟩⟩)

end

end Submission.Obl.hs304_cw_universal_cover_exists
