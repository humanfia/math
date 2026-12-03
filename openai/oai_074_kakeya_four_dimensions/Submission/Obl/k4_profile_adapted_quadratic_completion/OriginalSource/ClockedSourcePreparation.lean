/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/ClockedSourcePreparation.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/ClockedSourcePreparation.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasClock
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OverlapTimePruning
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedDensitySource

/-! Full original reference floors with genuine same-source time witnesses. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_critical_switching_state_preparation.Pruning

noncomputable section

def timeSourceCutoff (Nk κ α : ℝ) : ENNReal :=
  ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 128)

def clockReferenceCutoff (Nk κ α : ℝ) (m : ℕ) : ENNReal :=
  timeSourceCutoff Nk κ α /
    (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ))

theorem sectionMass_le_time_volume {X : Type*} {h : X × ℝ → ENNReal}
    (hh : ∀ z,h z ≤ 1) (G : Set (X × ℝ)) (x : X)
    (hG : MeasurableSet (Prod.mk x ⁻¹' G)) :
    sectionMass h G x ≤ volume (Prod.mk x ⁻¹' G) := by
  calc
    _ ≤ ∫⁻ t : ℝ,(Prod.mk x ⁻¹' G).indicator (fun _ => (1 : ENNReal)) t := by
      apply lintegral_mono
      intro t
      by_cases ht : (x,t) ∈ G
      · simpa only [indicator_of_mem ht,
          indicator_of_mem (show t ∈ Prod.mk x ⁻¹' G from ht)] using hh (x,t)
      · simp only [indicator_of_notMem ht,
          indicator_of_notMem (show t ∉ Prod.mk x ⁻¹' G from ht),le_refl]
    _ = _ := by rw [lintegral_indicator_const hG,one_mul]

section Source

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include hp ha in
/-- Starting with ANY actual atlas sublaw, all admitted original packet
floors and long line-time witnesses survive in one final clocked source.
The only budgets are repeated FULL original references and a unit
trajectory reference, both derived from the literal atlas. -/
theorem exists_clocked_original_time_floors (hNk : 0 ≤ Nk)
    (hν : ∀ w,IsProbabilityMeasure (ν w)) (hω : ∀ w,0 ≤ ω w)
    (hω1 : ∑ w,ω w = 1) (hH : ∀ w,MeasurableSet (H w))
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ a.originalSourceLaw ω ν H)
    (θref θtime : ENNReal) :
    ∃ h : ((Fin a.n × Trajectory) × ℝ) → ENNReal,
      Measurable h ∧ (∀ z,h z ≤ 1) ∧
      ((a.trajectoryReference ω ν).prod volume).withDensity h = ρ.map a.clockEncoding ∧
      ∃ G : Set ((Fin a.n × Trajectory) × ℝ), MeasurableSet G ∧
        G ⊆ univ ×ˢ Icc (0 : ℝ) 1 ∧
        ρ univ ≤ ((a.trajectoryReference ω ν).prod volume).withDensity h G +
          (θref * (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) + θtime) ∧
        (∀ z ∈ G,∀ b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α),
          a.clockEncoding.symm z ∈ originalPairEvent b →
            θref * originalReference p ω ν b.1 ≤
              ((a.trajectoryReference ω ν).prod volume).withDensity h
                (G ∩ a.clockEncoding.symm ⁻¹' originalPairEvent b)) ∧
        ∀ z ∈ G,θtime ≤ sectionMass h G z.1 ∧
          θtime ≤ volume (Prod.mk z.1 ⁻¹' G) := by
  let prior := a.trajectoryReference ω ν
  let μ := ρ.map a.clockEncoding
  let Unit : Set ((Fin a.n × Trajectory) × ℝ) := univ ×ˢ Icc 0 1
  have hprior : prior univ ≤ 1 := ha.trajectoryReference_mass hp hν hω hω1
  have : IsFiniteMeasure prior := ⟨hprior.trans_lt (by simp)⟩
  have hdom : μ ≤ prior.prod volume :=
    (Measure.map_mono hρ a.clockEncoding.measurable).trans (ha.clock_source_domination hν hH)
  have hunit : ∀ᵐ z ∂μ,z ∈ Unit := by
    have hh := (ae_mono (Measure.map_mono hρ a.clockEncoding.measurable))
      (ha.clock_source_supported hH)
    filter_upwards [hh] with z hz
    exact ⟨mem_univ _,hz⟩
  have hUnit : MeasurableSet Unit := MeasurableSet.univ.prod measurableSet_Icc
  have hmassUnit : μ Unit = ρ univ := by
    have hh : μ Unit = μ univ := by
      apply measure_congr
      filter_upwards [hunit] with z hz
      exact propext (iff_true_intro hz)
    rw [hh]
    change ρ.map a.clockEncoding univ = _
    rw [Measure.map_apply a.clockEncoding.measurable MeasurableSet.univ,preimage_univ]
  have hμmass : μ univ ≤ 1 := by
    calc
      μ univ = μ Unit := by
        apply measure_congr
        filter_upwards [hunit] with z hz
        exact propext (iff_true_intro hz).symm
      _ ≤ (prior.prod volume) Unit := hdom _
      _ = prior univ := by simp [Unit,Measure.prod_prod,Real.volume_Icc]
      _ ≤ 1 := hprior
  have : IsFiniteMeasure μ := ⟨hμmass.trans_lt (by simp)⟩
  obtain ⟨h,hh,hbound,hrep⟩ := exists_bounded_density prior μ (C₀ := 1) (by simp)
    (by simpa using hdom)
  let V : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α) →
      Set ((Fin a.n × Trajectory) × ℝ) := fun b => a.clockEncoding.symm ⁻¹' originalPairEvent b
  have hV : ∀ b,MeasurableSet (V b) := fun b =>
    (originalPairEvent_measurable hp b).preimage a.clockEncoding.symm.measurable
  have hsec (x : Fin a.n × Trajectory) : sectionMass h Unit x ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := (1 : ENNReal)) (by simp)
    simpa only [Real.volume_Icc,sub_zero,ENNReal.ofReal_one,one_mul] using
      sectionMass_le_of_subset hbound measurableSet_Icc (subset_refl Unit) x
  obtain ⟨G,hG,hGU,hloss,hfloors,htimes⟩ :=
    OverlapTimePruning.exists_overlap_and_time_floors prior hh V hV
      (fun b => θref * originalReference p ω ν b.1) θtime hUnit
      (by rw [hrep]; exact measure_ne_top _ _) hsec
  refine ⟨h,hh,hbound,hrep,G,hG,hGU,?_,hfloors,?_⟩
  · change ρ univ ≤ ((prior.prod volume).withDensity h) G + _
    rw [hrep]
    rw [hrep,hmassUnit] at hloss
    apply hloss.trans
    apply add_le_add le_rfl
    rw [← Finset.mul_sum]
    exact add_le_add
      (mul_le_mul' le_rfl (original_pair_reference_budget hp ha hNk hν hω hω1))
      ((mul_le_mul' le_rfl hprior).trans_eq (mul_one _))
  · intro z hz
    exact ⟨htimes z hz,(htimes z hz).trans
      (sectionMass_le_time_volume hbound G z.1 (hG.preimage measurable_prodMk_left))⟩

include hp ha in
/-- A density-prepared source with its existing half-floor retains another
half while obtaining genuine time witnesses AND all original pair floors.
Any density or support property of the starting law is preserved by the
restriction of its exact clocked density. -/
theorem exists_positive_clocked_original_source (hNk : 0 < Nk) (hm : 0 < m)
    (hν : ∀ w,IsProbabilityMeasure (ν w)) (hω : ∀ w,0 ≤ ω w)
    (hω1 : ∑ w,ω w = 1) (hH : ∀ w,MeasurableSet (H w))
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ a.originalSourceLaw ω ν H)
    (hmass : ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) ≤ ρ univ) :
    ∃ h : ((Fin a.n × Trajectory) × ℝ) → ENNReal,
      Measurable h ∧ (∀ z,h z ≤ 1) ∧
      ((a.trajectoryReference ω ν).prod volume).withDensity h = ρ.map a.clockEncoding ∧
      ∃ G : Set ((Fin a.n × Trajectory) × ℝ), MeasurableSet G ∧
        G ⊆ univ ×ˢ Icc (0 : ℝ) 1 ∧
        ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 64) ≤
          ((a.trajectoryReference ω ν).prod volume).withDensity h G ∧
        (∀ z ∈ G,∀ b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α),
          a.clockEncoding.symm z ∈ originalPairEvent b →
            clockReferenceCutoff Nk p.κ α m * originalReference p ω ν b.1 ≤
              ((a.trajectoryReference ω ν).prod volume).withDensity h
                (G ∩ a.clockEncoding.symm ⁻¹' originalPairEvent b)) ∧
        ∀ z ∈ G,timeSourceCutoff Nk p.κ α ≤ sectionMass h G z.1 ∧
          timeSourceCutoff Nk p.κ α ≤ volume (Prod.mk z.1 ⁻¹' G) := by
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hbudget0 : ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ) ≠ 0 := by
    apply ne_of_gt
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hbudgetTop : ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hcost : clockReferenceCutoff Nk p.κ α m *
      (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) = timeSourceCutoff Nk p.κ α :=
    ENNReal.div_mul_cancel hbudget0 hbudgetTop
  obtain ⟨h,hh,hbound,hrep,G,hG,hGU,hloss,hfloors,htimes⟩ :=
    exists_clocked_original_time_floors hp ha hNk.le hν hω hω1 hH ρ hρ
      (clockReferenceCutoff Nk p.κ α m) (timeSourceCutoff Nk p.κ α)
  have htwo : timeSourceCutoff Nk p.κ α + timeSourceCutoff Nk p.κ α =
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 64) := by
    rw [timeSourceCutoff,← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hcost,htwo] at hloss
  have hstart : ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 64) +
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 64) ≤ ρ univ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    convert hmass using 1
    congr 1
    ring
  exact ⟨h,hh,hbound,hrep,G,hG,hGU,
    ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hstart.trans hloss),hfloors,htimes⟩

end Source

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
