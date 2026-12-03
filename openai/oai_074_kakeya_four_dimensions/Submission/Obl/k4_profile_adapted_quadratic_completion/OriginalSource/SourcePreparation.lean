/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/SourcePreparation.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/SourcePreparation.lean.
   Original-law support and reference floors are retained before any group selection. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalFloors

/-! Actual source support and positive-mass completion of original references. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Source

variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include ha in
theorem AtlasData.Valid.originalSourceLaw_supported (hH : ∀ w, MeasurableSet (H w)) :
    ∀ᵐ z ∂a.originalSourceLaw ω ν H,
      z.2 ∈ a.counted z.1 ∩ H (p.world (a.original z.1)) := by
  have hP : MeasurableSet {z : Fin a.n × Incidence |
      z.2 ∈ a.counted z.1 ∩ H (p.world (a.original z.1))} := by
    have heq : {z : Fin a.n × Incidence |
        z.2 ∈ a.counted z.1 ∩ H (p.world (a.original z.1))} =
        ⋃ b, ({b} ×ˢ (a.counted b ∩ H (p.world (a.original b)))) := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
      constructor
      · exact fun hz => ⟨z.1, rfl, hz⟩
      · rintro ⟨b, hb, hz⟩
        simpa only [hb] using hz
    rw [heq]
    exact MeasurableSet.iUnion (fun b =>
      (measurableSet_singleton b).prod ((ha.counted_measurable b).inter (hH _)))
  unfold AtlasData.originalSourceLaw
  apply Measure.ae_sum_iff.mpr
  intro b
  apply Measure.ae_smul_measure _ _
  have hmap : Measurable (fun z : Incidence => (b, z)) := measurable_const.prodMk measurable_id
  apply (ae_map_iff hmap.aemeasurable hP).mpr
  filter_upwards [ae_restrict_mem ((ha.counted_measurable b).inter (hH _))] with z hz
  exact hz

variable {Mp Dp : ℕ} {κ₁ δ₀ σ : ℝ} {f : ℝ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp ha in
/-- At any admissible deeper level, terminal ancestry covers the actual
source by its admitted original pairs. The original atlas and path supply
the pair menus and the coverage, rather than a separately assumed cover. -/
theorem original_source_pair_cover (hH : ∀ w, MeasurableSet (H w))
    (hHsub : ∀ w, H w ⊆ {z | ∃ b : Fin p.C,
      p.lev b = m - 1 ∧ p.world b = w ∧ z ∈ p.counted b})
    (i : ℕ) (hi : i < m) (hdeep : a.level < i)
    (hclock : (2 : ℝ) ^ p.T a.level * Nk ^ (a.gain * L + |p.nw a.level| + 4 * α) ≤
      (2 : ℝ) ^ p.T i) :
    ∀ᵐ z ∂a.originalSourceLaw ω ν H,
      ∃ b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α),
        p.lev b.1 = i ∧ z ∈ originalPairEvent b := by
  classical
  filter_upwards [ha.originalSourceLaw_supported hH] with z hz
  obtain ⟨bt, hbt, hbtw, hzbt⟩ := hHsub _ hz.2
  let b := Submission.Obl.k4_finite_forest_width_selection.forestAncestor p.lev p.par bt i
  have hanc := hp.ancestor bt i (by omega)
  have hb : p.lev b = i := hanc.1
  have hbw : p.world b = p.world (a.original z.1) := hanc.2.1.trans hbtw
  have hzb : z.2 ∈ p.counted b := hanc.2.2 hzbt
  have hbd : a.deep Nk L α b := by
    constructor
    · simpa only [hb] using hdeep
    · simpa only [hb] using hclock
  have hmenu : z.1 ∈ a.originalMenus Nk L α b := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hbd, hbw.symm, ⟨z.2, hz.1, hzb⟩⟩
  refine ⟨⟨b, z.1, hmenu⟩, hb, ?_⟩
  exact ⟨hzb, rfl⟩

end Source

/-- An explicit deletion cutoff, fixed before choosing an intercept group. -/
def originalFloorCutoff (Nk κ α : ℝ) (m : ℕ) : ENNReal :=
  ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 32) /
    (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ))

section Preparation

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include hp ha in
/-- The actual original source retains half its frozen mass floor while
all admitted packet references are simultaneously completed. The cutoff
and loss contain no atlas-fragment cardinality. -/
theorem exists_prepared_original_source (hNk : 0 < Nk) (hm : 0 < m)
    (hν : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hω1 : ∑ w, ω w = 1) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ a.originalSourceLaw ω ν H ∧
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) ≤ ρ univ ∧
      ∀ z : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α),
        ρ (originalPairEvent z) = 0 ∨
        originalFloorCutoff Nk p.κ α m * originalReference p ω ν z.1 ≤
          ρ (originalPairEvent z) := by
  have hκ : 0 < p.κ := lt_of_lt_of_le zero_lt_one hp.one_le_slack
  have hbudget0 : ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ) ≠ 0 := by
    apply ne_of_gt
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hbudgetTop : ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hcost : originalFloorCutoff Nk p.κ α m *
      (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) =
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) := by
    exact ENNReal.div_mul_cancel hbudget0 hbudgetTop
  obtain ⟨ρ, hρ, hmass, hfloor⟩ := exists_complete_original_floors hp ha hNk.le hν hω hω1
    (a.originalSourceLaw ω ν H) (originalFloorCutoff Nk p.κ α m)
  refine ⟨ρ, hρ, ?_, hfloor⟩
  rw [hcost] at hmass
  have hsource : ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) +
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) ≤ a.originalSourceLaw ω ν H univ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    convert ha.originalSourceLaw_mass using 1
    congr 1
    ring
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hsource.trans hmass)

end Preparation

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
