/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalFloors.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalFloors.lean.
   Original-law support and reference floors are retained before any group selection. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData
import Submission.Obl.k4_finite_affine_parent_sources.SourceBuildWindow
import Submission.Obl.k4_general_compared_layers_velocity_lists.SlicedWitnesses

/-! Simultaneous original-reference floors before selecting an intercept. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_general_compared_layers_velocity_lists

noncomputable section

/-- The unchanged world weight and full original trajectory-time prior. -/
def originalReference {W : ℕ} (p : OriginalPath W) (ω : Fin W → ℝ)
    (ν : Fin W → Measure Trajectory) (b : Fin p.C) : ENNReal :=
  ENNReal.ofReal (ω (p.world b)) * ((ν (p.world b)).prod volume) (p.packet b)

theorem originalReference_eq {W : ℕ} (p : OriginalPath W) (ω : Fin W → ℝ)
    (ν : Fin W → Measure Trajectory) (b : Fin p.C) :
    originalReference p ω ν b = ENNReal.ofReal (ω (p.world b)) *
      ENNReal.ofReal (((2 : ℝ) ^ p.T (p.lev b))⁻¹) * ν (p.world b) (p.assigned b) := by
  unfold originalReference Submission.Obl.k4_finite_affine_parent_sources.PathData.packet
  rw [Measure.prod_prod, Real.volume_Icc]
  rw [show ((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b) -
    (p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b) = ((2 : ℝ) ^ p.T (p.lev b))⁻¹ by ring]
  ac_rfl

section ValidPath

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
/-- Every original level has a unit reference budget; all levels cost at most `m`. -/
theorem original_reference_budget (hν : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hω1 : ∑ w, ω w = 1) :
    (∑ b, originalReference p ω ν b) ≤ ENNReal.ofReal (m : ℝ) := by
  letI : ∀ w, IsProbabilityMeasure (ν w) := hν
  have hreal := Submission.Obl.k4_finite_affine_parent_sources.all_packets_real hp hν hω hω1
  have hfinite (b : Fin p.C) : ((ν (p.world b)).prod volume) (p.packet b) ≠ ⊤ := by
    rw [Submission.Obl.k4_finite_affine_parent_sources.PathData.packet,
      Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  calc
    _ = ENNReal.ofReal (∑ b, ω (p.world b) *
        ((ν (p.world b)).prod volume).real (p.packet b)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hω _) (measureReal_nonneg))]
      apply Finset.sum_congr rfl
      intro b _
      rw [ENNReal.ofReal_mul (hω _), measureReal_def, ENNReal.ofReal_toReal (hfinite b)]
      rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

variable {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

/-- Admitted original packets repeated over actual atlas fragments. -/
abbrev OriginalPair := SliceIndex (a.originalMenus Nk L α)

def originalPairEvent (z : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α)) :
    Set (Fin a.n × Incidence) :=
  sliceEvent (a.originalMenus Nk L α) (fun b => Prod.snd ⁻¹' p.counted b) Prod.fst z

include hp in
theorem originalPairEvent_measurable
    (z : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α)) :
    MeasurableSet (originalPairEvent z) :=
  measurableSet_sliceEvent _ _ (fun b => (hp.counted_measurable b).preimage measurable_snd)
    _ measurable_fst z

include hp ha in
/-- The frozen multiplicity bound charges every admitted pair its FULL original
reference and bounds the sum without using the number of atlas fragments. -/
theorem original_pair_reference_budget (hNk : 0 ≤ Nk)
    (hν : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hω1 : ∑ w, ω w = 1) :
    (∑ z : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α),
      originalReference p ω ν z.1) ≤
      ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ) := by
  rw [slice_reference_sum]
  calc
    _ ≤ ∑ b, ENNReal.ofReal (Nk ^ α) * originalReference p ω ν b := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (ha.originalMenus_card hNk b)
    _ = ENNReal.ofReal (Nk ^ α) * ∑ b, originalReference p ω ν b :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul' le_rfl (original_reference_budget hp hν hω hω1)

include hp ha in
/-- Simultaneously complete all admitted original references under one final
restriction. This is done before any common-intercept group is selected. -/
theorem exists_complete_original_floors (hNk : 0 ≤ Nk)
    (hν : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hω1 : ∑ w, ω w = 1)
    (μ : Measure (Fin a.n × Incidence)) (θ : ENNReal) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ μ ∧
      μ univ ≤ ρ univ + θ * (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ∀ z : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α),
        ρ (originalPairEvent z) = 0 ∨
        θ * originalReference p ω ν z.1 ≤ ρ (originalPairEvent z) := by
  obtain ⟨ρ, hρ, hmass, hfloor⟩ :=
    Submission.Lib.K4FinalLawSelection.exists_simultaneous_floor_measure
      Finset.univ originalPairEvent (originalPairEvent_measurable hp)
      (fun z => θ * originalReference p ω ν z.1) μ
  refine ⟨ρ, hρ, ?_, fun z => hfloor z (Finset.mem_univ _)⟩
  apply hmass.trans
  apply add_le_add le_rfl
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (original_pair_reference_budget hp ha hNk hν hω hω1)

end ValidPath

/-- The original source law tagged by its actual atlas fragment. -/
def AtlasData.originalSourceLaw {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory) (H : Fin W → Set Incidence) :
    Measure (Fin a.n × Incidence) :=
  Measure.sum (fun b => ENNReal.ofReal (ω (p.world (a.original b))) •
    Measure.map (fun z : Incidence => (b, z))
      (((ν (p.world (a.original b))).prod volume).restrict
        (a.counted b ∩ H (p.world (a.original b)))))

theorem AtlasData.originalSourceLaw_univ {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory) (H : Fin W → Set Incidence) :
    a.originalSourceLaw ω ν H univ =
      ∑ b, ENNReal.ofReal (ω (p.world (a.original b))) *
        ((ν (p.world (a.original b))).prod volume)
          (a.counted b ∩ H (p.world (a.original b))) := by
  simp only [AtlasData.originalSourceLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
    Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  have hmap : Measurable (fun z : Incidence => (b, z)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hmap MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

theorem AtlasData.Valid.originalSourceLaw_mass
    {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H) :
    ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 16) ≤ a.originalSourceLaw ω ν H univ := by
  rw [AtlasData.originalSourceLaw_univ]
  exact ha.2.2.2.2.2.2.2.2.2.2

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
