/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/SourceSlices.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/SourceSlices.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedDensitySource
import Submission.Obl.k4_paired_test_normalization.TaggedPairs

/-! Exact original components of the prepared tagged source. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def sourceSlice {n : ℕ} (ρ : Measure (Fin n × Incidence)) (v : Fin n) : Measure Incidence :=
  (ρ.restrict (Prod.fst ⁻¹' {v})).map Prod.snd

theorem sourceSlice_apply {n : ℕ} (ρ : Measure (Fin n × Incidence)) (v : Fin n)
    {U : Set Incidence} (hU : MeasurableSet U) :
    sourceSlice ρ v U = ρ ({v} ×ˢ U) := by
  rw [sourceSlice,Measure.map_apply measurable_snd hU,
    Measure.restrict_apply (hU.preimage measurable_snd)]
  congr 1
  ext z
  simp only [mem_inter_iff,mem_preimage,mem_prod,mem_singleton_iff,and_comm]

theorem sourceSlice_mono {n : ℕ} {ρ σ : Measure (Fin n × Incidence)}
    (h : ρ ≤ σ) (v : Fin n) : sourceSlice ρ v ≤ sourceSlice σ v :=
  Measure.map_mono (Measure.restrict_mono_measure h _) measurable_snd

theorem sourceSlice_ae {n : ℕ} (ρ : Measure (Fin n × Incidence)) (v : Fin n)
    {P : Incidence → Prop} (hP : MeasurableSet {z | P z})
    (h : ∀ᵐ z ∂ρ,z.1 = v → P z.2) : ∀ᵐ z ∂sourceSlice ρ v,P z := by
  apply (ae_map_iff measurable_snd.aemeasurable hP).mpr
  filter_upwards [ae_restrict_of_ae h,
    ae_restrict_mem ((measurableSet_singleton v).preimage measurable_fst)] with z hz htag
  exact hz htag

theorem AtlasData.originalSourceLaw_slice {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory) (H : Fin W → Set Incidence)
    (v : Fin a.n) :
    sourceSlice (a.originalSourceLaw ω ν H) v =
      ENNReal.ofReal (ω (p.world (a.original v))) •
        (((ν (p.world (a.original v))).prod volume).restrict
          (a.counted v ∩ H (p.world (a.original v)))) := by
  apply Measure.ext
  intro U hU
  rw [sourceSlice_apply _ _ hU,Measure.smul_apply,smul_eq_mul]
  have htagged : a.originalSourceLaw ω ν H =
      Submission.Obl.k4_paired_test_normalization.taggedPairMeasure
        (fun v => (((ν (p.world (a.original v))).prod volume).restrict
          (a.counted v ∩ H (p.world (a.original v)))))
        (fun v => ω (p.world (a.original v))) := by
    simp only [AtlasData.originalSourceLaw,
      Submission.Obl.k4_paired_test_normalization.taggedPairMeasure,Measure.sum_fintype]
  rw [htagged]
  exact Submission.Obl.k4_paired_test_normalization.taggedPairMeasure_slice _ _ v hU

section Actual

variable {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)

include ha in
/-- Each original component keeps its original world weight and is
dominated by that original world law. No normalization is performed. -/
theorem AtlasData.Valid.sourceSlice_domination (ρ : Measure (Fin a.n × Incidence))
    (hρ : ρ ≤ a.originalSourceLaw (d.ω k) (d.ν k) H) (v : Fin a.n) :
    sourceSlice ρ v ≤ ENNReal.ofReal (d.ω k (p.world (a.original v))) •
      d.incidenceMeasure k (p.world (a.original v)) := by
  apply (sourceSlice_mono hρ v).trans
  rw [a.originalSourceLaw_slice]
  apply smul_le_smul_left
  apply Measure.restrict_mono ?_ le_rfl
  intro z hz
  exact ((ha.2.2.2.2.2.2.2.2.1 v).2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1).1

variable {S τ : ℝ} {R U : Finset ℝ}

def PreparedDensitySource.packetLaw (q : PreparedDensitySource d k p a H m α S τ R U)
    (v : Fin a.n) (b : Fin p.C) : Measure Incidence :=
  (sourceSlice q.law v).restrict (p.counted b)

include hp in
theorem PreparedDensitySource.packetLaw_mass
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) :
    q.packetLaw b.2 b.1 univ = q.law (originalPairEvent b) := by
  rw [PreparedDensitySource.packetLaw,Measure.restrict_apply_univ,
    sourceSlice_apply _ _ (hp.counted_measurable _)]
  congr 1
  ext z
  simp only [originalPairEvent,
    Submission.Obl.k4_general_compared_layers_velocity_lists.sliceEvent,
    mem_prod,mem_singleton_iff,mem_inter_iff,mem_preimage,and_comm]

include hp in
theorem PreparedDensitySource.packetLaw_floors
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) :
    q.packetLaw b.2 b.1 univ = 0 ∨
      densityFloorCutoff (d.N k) p.κ α m * originalReference p (d.ω k) (d.ν k) b.1 ≤
        q.packetLaw b.2 b.1 univ := by
  rw [q.packetLaw_mass hp b]
  exact q.floors b

include hp in
/-- Retained pairs never exceed their SAME full original reference. -/
theorem PreparedDensitySource.packetLaw_mass_le_reference
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) :
    q.packetLaw b.2 b.1 univ ≤ originalReference p (d.ω k) (d.ν k) b.1 := by
  have hmem := b.2.property
  simp only [AtlasData.originalMenus,Finset.mem_filter,Finset.mem_univ,true_and] at hmem
  have hw : p.world (a.original b.2) = p.world b.1 := hmem.2.1
  rw [PreparedDensitySource.packetLaw,Measure.restrict_apply_univ]
  apply ((sourceSlice_mono q.dominated b.2) (p.counted b.1)).trans
  rw [a.originalSourceLaw_slice,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hp.counted_measurable _),hw]
  apply mul_le_mul' le_rfl
  apply measure_mono
  intro z hz
  exact ⟨(hp.counted_support b.1 z hz.1).2.1,(hp.counted_support b.1 z hz.1).2.2.1⟩

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
