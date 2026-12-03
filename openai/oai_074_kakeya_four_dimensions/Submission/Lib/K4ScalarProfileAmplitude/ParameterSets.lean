/- Adapted from: here:o266
Authors and original obligation source: session x0947, LightPriorBinCleanup.lean (3e1154ad).
The generic light-code definition/measurability is from accepted here:o228,
Submission/Obl/k4_scalar_grid_parameter_preparation/LightCodeRestriction.lean;
the long-prior product floor is from accepted here:o235,
Submission/Obl/k4_critical_derivative_evaluation_lists/ActiveClustering.lean. -/
import Mathlib

namespace Submission.Lib.K4ScalarProfileAmplitude.ParameterSets

open Set MeasureTheory
open scoped ENNReal

noncomputable section

def lightCodeSet {X C : Type*} [MeasurableSpace X] (μ : Measure X) (code : X → C)
    (τ : C → ℝ≥0∞) : Set X := {l | μ {l' | code l' = code l} < τ (code l)}

theorem measurableSet_lightCodeSet {X C : Type*} [MeasurableSpace X] [Countable C]
    (μ : Measure X) (code : X → C) (τ : C → ℝ≥0∞)
    (hcode : ∀ c, MeasurableSet {l | code l = c}) : MeasurableSet (lightCodeSet μ code τ) := by
  have he : lightCodeSet μ code τ = ⋃ c ∈ {c | μ {l | code l = c} < τ c}, {l | code l = c} := by
    ext l
    constructor
    · intro hl
      exact Set.mem_iUnion₂.mpr ⟨code l,hl,rfl⟩
    · intro hl
      obtain ⟨c,hc,hlc⟩ := Set.mem_iUnion₂.mp hl
      change μ {l' | code l' = code l} < τ (code l)
      change code l = c at hlc
      change μ {l' | code l' = c} < τ c at hc
      simpa only [hlc] using hc
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun c _ => hcode c)


section Defs

variable {X : Type*} [MeasurableSpace X]

/-- The scalar coefficient bin of a line at mesh `ξ`. -/
def scalarBin (s : X → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) (l : X) : Fin 3 → ℤ :=
  fun j => ⌊s l j / ξ⌋

theorem measurable_scalarBin {s : X → EuclideanSpace ℝ (Fin 3)} (hs : Measurable s) (ξ : ℝ) :
    Measurable (scalarBin s ξ) := by
  apply measurable_pi_iff.mpr
  intro j
  exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable.comp hs).div_const ξ).floor

theorem measurableSet_scalarBin_eq {s : X → EuclideanSpace ℝ (Fin 3)} (hs : Measurable s)
    (ξ : ℝ) (q : Fin 3 → ℤ) : MeasurableSet {l | scalarBin s ξ l = q} :=
  measurable_scalarBin hs ξ (measurableSet_singleton q)

/-- Lines whose scalar bin has prior mass `< thr`. -/
def lightScalarSet (θ : Measure X) (s : X → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ)
    (thr : ℝ≥0∞) : Set X :=
  lightCodeSet θ (scalarBin s ξ) (fun _ => thr)

theorem measurableSet_lightScalarSet (θ : Measure X) {s : X → EuclideanSpace ℝ (Fin 3)}
    (hs : Measurable s) (ξ : ℝ) (thr : ℝ≥0∞) : MeasurableSet (lightScalarSet θ s ξ thr) :=
  measurableSet_lightCodeSet θ _ _ (measurableSet_scalarBin_eq hs ξ)

/-- Light cells of the full (affine group, scalar bin) code: the cell's prior mass is below
its group's threshold. -/
def lightCellSet {G : Type*} (θ : Measure X) (grp : X → G) (s : X → EuclideanSpace ℝ (Fin 3))
    (ξ : ℝ) (thr : G → ℝ≥0∞) : Set X :=
  {l | θ {l' | grp l' = grp l ∧ scalarBin s ξ l' = scalarBin s ξ l} < thr (grp l)}

/-- A product mass on a set lying over `G` is the same under `ν` and `ν.restrict G`. -/
theorem prod_restrict_apply_of_subset (ν : Measure X) {G : Set X} (hG : MeasurableSet G)
    {A : Set (X × ℝ)} (hA : MeasurableSet A) (hAG : A ⊆ G ×ˢ univ) :
    ((ν.restrict G).prod volume) A = (ν.prod volume) A := by
  rw [Measure.prod_apply hA, Measure.prod_apply hA, ← lintegral_indicator hG]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have hempty : Prod.mk x ⁻¹' A = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht => hx (hAG ht).1
    rw [hempty, measure_empty]

end Defs

theorem product_mass_ge_long_prior_floor {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (E : Set (α × ℝ)) (hE : MeasurableSet E)
    (S : Set α) (hS : MeasurableSet S) (τ m : ℝ≥0∞)
    (hfloor : m ≤ ν {l | l ∈ S ∧ τ ≤ volume {t : ℝ | (l, t) ∈ E}}) :
    τ * m ≤ (ν.prod volume) (E ∩ (S ×ˢ Set.univ)) := by
  let T : Set α := {l | l ∈ S ∧ τ ≤ volume {t : ℝ | (l, t) ∈ E}}
  have hT : MeasurableSet T := hS.inter
    (measurableSet_le measurable_const (measurable_measure_prodMk_left hE))
  calc
    _ ≤ τ * ν T := mul_le_mul_of_nonneg_left hfloor (zero_le : (0 : ℝ≥0∞) ≤ τ)
    _ = ∫⁻ l, T.indicator (fun _ => τ) l ∂ν := (lintegral_indicator_const hT _).symm
    _ ≤ (ν.prod volume) (E ∩ (S ×ˢ Set.univ)) := by
      rw [Measure.prod_apply (hE.inter (hS.prod MeasurableSet.univ))]
      apply lintegral_mono
      intro l
      by_cases hl : l ∈ T
      · rw [Set.indicator_of_mem hl]
        have hpre : Prod.mk l ⁻¹' (E ∩ (S ×ˢ Set.univ)) = Prod.mk l ⁻¹' E := by
          ext t
          simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true]
          exact and_iff_left hl.1
        change τ ≤ volume (Prod.mk l ⁻¹' (E ∩ (S ×ˢ Set.univ)))
        rw [hpre]
        exact hl.2
      · rw [Set.indicator_of_notMem hl]
        exact zero_le


end

end Submission.Lib.K4ScalarProfileAmplitude.ParameterSets
