-- Adapted from this LOT tree, o241, session x0834, branch x0834 at 511ef044.
-- Original file: Submission/Obl/k4_contact_equal_rate_affine_palettes/OccupiedRegions.lean
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.DiscreteSheet

namespace Submission.Obl.k4_contact_fine_labels_from_coarse_cover

open Set Metric MeasureTheory
open Submission.Obl.k4_algebraic_real_jet_comparison

/-- Spatial cells charged by positive original incidence mass. -/
noncomputable def occupiedRegion {Ω X ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : Set Ω) (cell : ι → Set Ω) (img : ι → Set X) : Set X := by
  classical
  exact ⋃ q, if μ (C ∩ cell q) = 0 then ∅ else img q

/-- Cell caps produce a volume filling estimate for their occupied union.
Only the original masses of the cells enter; the original law may be discrete. -/
theorem occupied_region_filling {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Countable ι]
    (μ : Measure Ω) (τ : Measure X) (C : Set Ω) (cell : ι → Set Ω)
    (hcover : C ⊆ ⋃ q, cell q) (β : ENNReal) (img : ι → Set X)
    (himg : ∀ q, MeasurableSet (img q))
    (hdisj : Pairwise (fun q q' => Disjoint (img q) (img q')))
    (hcap : ∀ q, μ (C ∩ cell q) ≤ β * τ (img q)) :
    μ C ≤ β * τ (occupiedRegion μ C cell img) := by
  classical
  let V : ι → Set X := fun q => if μ (C ∩ cell q) = 0 then ∅ else img q
  have hV : ∀ q, MeasurableSet (V q) := by
    intro q
    dsimp [V]
    split_ifs
    · exact MeasurableSet.empty
    · exact himg q
  have hVsub (q : ι) : V q ⊆ img q := by
    dsimp [V]
    split_ifs <;> simp
  have hVdisj : Pairwise (fun q q' => Disjoint (V q) (V q')) := by
    intro q q' hqq'
    exact (hdisj hqq').mono (hVsub q) (hVsub q')
  calc
    μ C ≤ μ (⋃ q, C ∩ cell q) := by
      apply measure_mono
      intro p hp
      obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hp)
      exact mem_iUnion.mpr ⟨q, hp, hq⟩
    _ ≤ ∑' q, μ (C ∩ cell q) := measure_iUnion_le _
    _ ≤ ∑' q, β * τ (V q) := by
      apply ENNReal.tsum_le_tsum
      intro q
      dsimp [V]
      split_ifs with hq
      · simp [hq]
      · exact hcap q
    _ = β * τ (⋃ q, V q) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hVdisj hV]
    _ = β * τ (occupiedRegion μ C cell img) := rfl

theorem measurableSet_occupiedRegion {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Countable ι]
    (μ : Measure Ω) (C : Set Ω) (cell : ι → Set Ω) (img : ι → Set X)
    (himg : ∀ q, MeasurableSet (img q)) :
    MeasurableSet (occupiedRegion μ C cell img) := by
  classical
  unfold occupiedRegion
  apply MeasurableSet.iUnion
  intro q
  split_ifs
  · exact MeasurableSet.empty
  · exact himg q

/-- An occupied cell supplies an actual original point, with no measurable
choice and no replacement of the original law by volume. -/
theorem occupied_region_witness {Ω X ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : Set Ω) (cell : ι → Set Ω) (img : ι → Set X)
    {x : X} (hx : x ∈ occupiedRegion μ C cell img) :
    ∃ q, μ (C ∩ cell q) ≠ 0 ∧ x ∈ img q ∧ ∃ p, p ∈ C ∩ cell q := by
  classical
  obtain ⟨q, hq⟩ := mem_iUnion.mp hx
  by_cases hmass : μ (C ∩ cell q) = 0
  · simp [hmass] at hq
  · exact ⟨q, hmass, by simpa [hmass] using hq,
      nonempty_of_measure_ne_zero hmass⟩

/-- Discrete mesh caps and actual cell witnesses suffice for the analytic
Remez input, including its quantitative mesh absorption. -/
theorem exists_sheet_bound_from_original_cells (n D : ℕ) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧
      ∀ (Ω ι : Type*) [MeasurableSpace Ω] [Countable ι]
        (μ : Measure Ω) (C : Set Ω) (cell : ι → Set Ω)
        (img : ι → Set (EuclideanSpace ℝ (Fin n)))
        (base : Ω → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℂ (Fin n) → ℂ),
        HasSheetRelation n D f → DifferentiableOn ℂ f (ball 0 4) →
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → (f (realEmbedding n x)).im = 0) →
        ∀ β θ V δ : ℝ, 0 < β → 0 < θ → θ ≤ 1 → 0 ≤ V → 0 ≤ δ →
        (∀ q, MeasurableSet (img q)) →
        Pairwise (fun q q' => Disjoint (img q) (img q')) →
        C ⊆ ⋃ q, cell q →
        (∀ q, μ (C ∩ cell q) ≤ ENNReal.ofReal β * volume (img q)) →
        ENNReal.ofReal β * (ENNReal.ofReal θ *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))) ≤ μ C →
        (∀ q, μ (C ∩ cell q) ≠ 0 → img q ⊆ closedBall 0 (1 / 2)) →
        (∀ p ∈ C, ‖base p‖ ≤ 1 ∧ ‖f (realEmbedding n (base p))‖ ≤ V) →
        (∀ q x p, x ∈ img q → p ∈ C ∩ cell q → ‖x - base p‖ ≤ δ) →
        (4 * A * B * θ ^ (-A)) * δ ≤ 1 / 2 →
        ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 / 2 →
          ‖f (realEmbedding n x)‖ ≤ 2 * A * θ ^ (-A) * V := by
  obtain ⟨A, B, hA, hB, hbound⟩ := exists_discrete_sheet_constants n D
  refine ⟨A, B, hA, hB, ?_⟩
  intro Ω ι instΩ instι μ C cell img base f hrel hf hreal β θ V δ
    hβ hθ hθ1 hV hδ himg hdisj hcover hcap hmass hinside hgood hclose hsmall
  let E := occupiedRegion μ C cell img
  have hfill := occupied_region_filling μ volume C cell hcover (ENNReal.ofReal β)
    img himg hdisj hcap
  have hvolume : ENNReal.ofReal θ *
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) ≤ volume E :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hβ).ne'
      ENNReal.ofReal_ne_top).mp (hmass.trans hfill)
  have hsub : E ⊆ closedBall 0 (1 / 2) := by
    intro x hx
    obtain ⟨q, hq, hxq, _⟩ := occupied_region_witness μ C cell img hx
    exact hinside q hq hxq
  apply hbound f hrel hf hreal E θ V δ
    (measurableSet_occupiedRegion μ C cell img himg) hsub hθ hθ1 hV hδ hvolume ?_ hsmall
  intro x hx
  obtain ⟨q, hq, hxq, p, hp⟩ := occupied_region_witness μ C cell img hx
  exact ⟨base p, (hgood p hp.1).1, hclose q x p hxq hp, (hgood p hp.1).2⟩

end Submission.Obl.k4_contact_fine_labels_from_coarse_cover
