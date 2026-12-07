-- Adapted from: here:o018
import Submission.Lib.RealEllipticRegularity.GlueRegularity
import Submission.Lib.RealEllipticRegularity.RealSystem

/-! # Weak regularity from coefficients and data defined on an open chart -/

noncomputable section
namespace Submission.Lib.RealEllipticRegularity

open Set Function MeasureTheory Filter Metric
open Submission.Lib.FourierEllipticRegularity
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {d : ℕ}
local notation "X" => CoordinateSpace d

theorem realTest_zero_of_notMem {A : Fin d → X → ι → ι → ℝ} {B : X → ι → ι → ℝ}
    {v : X → ι → ℝ} {q : X → ℝ} {x : X} (hx : x ∉ tsupport q) :
    realTest A B v q x = 0 := by
  have hd : fderiv ℝ q x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h ↦ hx (tsupport_fderiv_subset ℝ h))
  ext i
  simp [realTest, hd, image_eq_zero_of_notMem_tsupport hx]

theorem realTest_support {A : Fin d → X → ι → ι → ℝ} {B : X → ι → ι → ℝ}
    {v : X → ι → ℝ} {q : X → ℝ} : support (realTest A B v q) ⊆ tsupport q :=
  fun _ hx ↦ by_contra fun h ↦ hx (realTest_zero_of_notMem h)

private theorem bump_extend {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContDiffOn ℝ ∞ f U) {p : X}
    (φ : ContDiffBump p) (hφ : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (fun x ↦ φ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact φ.contDiff.contDiffAt.smul ((hf x (hφ hx)).contDiffAt (hU.mem_nhds (hφ hx)))
  · apply (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]

theorem weakRealSystem_local_Ck_on {A : Fin d → X → ι → ι → ℝ} {B : X → ι → ι → ℝ}
    {U : Set X} (hU : IsOpen U) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    {v : X → ι → ℝ} (hv : IntegrableOn v U) (hs : WeakRealSystem A B v U) {p : X} (hp : p ∈ U)
    (he : ∀ (ξ : X) (z : ι → ℝ), ξ ≠ 0 → (∀ i, ∑ j, ξ j * realVec (A j p) z i = 0) → z = 0)
    (k : ℕ) : ∃ f : X → ι → ℝ, ContDiff ℝ k f ∧ ∃ W ∈ 𝓝 p, IsOpen W ∧ W ⊆ U ∧
      v =ᵐ[volume.restrict W] f := by
  classical
  obtain ⟨φ, hφ⟩ := exists_bump_within p (hU.mem_nhds hp)
  let W := ball p φ.rIn
  have hW : W ∈ 𝓝 p := ball_mem_nhds _ φ.rIn_pos
  have hφ1 {x} (hx : x ∈ W) : φ x = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hWU : W ⊆ U := fun x hx ↦ hφ (subset_tsupport _ (by simp [mem_support, hφ1 hx]))
  let A' (j : Fin d) (x : X) := φ x • A j x
  let B' (x : X) := φ x • B x
  let w := U.indicator v
  have hw : Integrable w := hv.integrable_indicator hU.measurableSet
  have hs' : WeakRealSystem A' B' w W := by
    intro q hq hc hsub
    have eq : realTest A' B' w q = realTest A B v q := by
      funext x
      by_cases hx : x ∈ tsupport q
      · have h := hsub hx
        funext i
        simp only [realTest, A', B', w, indicator_of_mem (hWU h), hφ1 h, one_smul]
      · rw [realTest_zero_of_notMem hx, realTest_zero_of_notMem hx]
    rw [eq]
    exact hs q hq hc (hsub.trans hWU)
  have hep : ∀ (ξ : X) (z : ι → ℝ), ξ ≠ 0 → (∀ i, ∑ j, ξ j * realVec (A' j p) z i = 0) → z = 0 := by
    simpa only [A', hφ1 (mem_of_mem_nhds hW), one_smul] using he
  obtain ⟨f,hf,V,hV,hVo,ha⟩ := weakRealSystem_local_Ck (fun j ↦ bump_extend hU (hA j) φ hφ)
    (bump_extend hU hB φ hφ) hw hs' hW hep k
  refine ⟨f,hf,V ∩ U,inter_mem hV (hU.mem_nhds hp),hVo.inter hU,inter_subset_right,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := U)) ha,
    ae_restrict_mem (hVo.inter hU).measurableSet] with x hx hm
  simpa only [w, indicator_of_mem hm.2] using hx

section Coordinates

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

def coordinateTest (e : X ≃L[ℝ] Y) (A : Fin d → Y → ι → ι → ℝ) (B : Y → ι → ι → ℝ)
    (v : Y → ι → ℝ) (q : Y → ℝ) (y : Y) (i : ι) :=
  (∑ j, fderiv ℝ q y (e (EuclideanSpace.single j 1)) * realVec (A j y) (v y) i) +
    q y * realVec (B y) (v y) i

/-- The local regularity statement in any real linear coordinates, for any
Lebesgue normalization on the chart. -/
theorem real_elliptic_regular_in_coordinates (e : X ≃L[ℝ] Y) (μ : Measure Y) [μ.IsAddHaarMeasure]
    {A : Fin d → Y → ι → ι → ℝ} {B : Y → ι → ι → ℝ} {U : Set Y} (hU : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    {v : Y → ι → ℝ} (hv : IntegrableOn v U μ)
    (hs : ∀ (q : Y → ℝ), ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
      Integrable (coordinateTest e A B v q) μ ∧ (∫ y, coordinateTest e A B v q y ∂μ) = 0)
    {p : Y} (hp : p ∈ U) (he : ∀ (ξ : X) (z : ι → ℝ), ξ ≠ 0 →
      (∀ i, ∑ j, ξ j * realVec (A j p) z i = 0) → z = 0) (k : ℕ) :
    ∃ f : Y → ι → ℝ, ContDiff ℝ k f ∧ ∃ W ∈ 𝓝 p, IsOpen W ∧ W ⊆ U ∧ v =ᵐ[μ.restrict W] f := by
  let O := e ⁻¹' U
  let w := v ∘ e
  let A' (j : Fin d) := A j ∘ e
  let B' := B ∘ e
  have ho : IsOpen O := hU.preimage e.continuous
  have hem : MeasurableEmbedding (e : X → Y) := e.toHomeomorph.measurableEmbedding
  have hm := Measure.isAddLeftInvariant_eq_smul (volume.map e) μ
  have hw : IntegrableOn w O := by
    apply hem.integrable_map_iff.mp
    change Integrable v (Measure.map e (volume.restrict (e ⁻¹' U)))
    rw [← Measure.restrict_map e.continuous.measurable hU.measurableSet, hm, Measure.restrict_smul]
    exact hv.smul_measure_nnreal
  have hweak : WeakRealSystem A' B' w O := by
    intro q hq hc hsub
    let q' := q ∘ e.symm
    have hq' : ContDiff ℝ ∞ q' := hq.comp e.symm.contDiff
    have hs' : tsupport q' ⊆ U := by
      rw [show tsupport q' = e.symm ⁻¹' tsupport q from tsupport_comp_eq_preimage q e.symm.toHomeomorph]
      intro y hy
      simpa only [O, mem_preimage, e.apply_symm_apply] using hsub hy
    obtain ⟨hI,hzero⟩ := hs q' hq' (hc.comp_homeomorph e.symm.toHomeomorph) hs'
    have hfun : realTest A' B' w q = coordinateTest e A B v q' ∘ e := by
      funext x i
      have hder (j : Fin d) : fderiv ℝ q' (e x) (e (EuclideanSpace.single j 1)) =
          fderiv ℝ q x (EuclideanSpace.single j 1) := by
        rw [show fderiv ℝ q' (e x) = _ from fderiv_comp (e x)
          (hq.differentiable (by simp) _) e.symm.differentiableAt]
        have hsym : fderiv ℝ (e.symm : Y → X) (e x) = e.symm.toContinuousLinearMap :=
          e.symm.toContinuousLinearMap.fderiv
        simp only [hsym, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
      simp only [realTest, coordinateTest, A', B', w, Function.comp_apply, hder, q', e.symm_apply_apply]
    rw [hfun]
    constructor
    · apply hem.integrable_map_iff.mp
      rw [hm]
      exact hI.smul_measure_nnreal
    · change (∫ x, coordinateTest e A B v q' (e x)) = 0
      rw [← hem.integral_map, hm, integral_smul_nnreal_measure, hzero, smul_zero]
  have hO : e.symm p ∈ O := by simpa only [O, mem_preimage, e.apply_symm_apply]
  have hE : ∀ (ξ : X) (z : ι → ℝ), ξ ≠ 0 →
      (∀ i, ∑ j, ξ j * realVec (A' j (e.symm p)) z i = 0) → z = 0 := by
    simpa only [A', Function.comp_apply, e.apply_symm_apply] using he
  obtain ⟨f,hf,W,hW,hWo,hsub,ha⟩ := weakRealSystem_local_Ck_on ho
    (fun j ↦ (hA j).comp e.contDiff.contDiffOn (mapsTo_preimage _ _))
    (hB.comp e.contDiff.contDiffOn (mapsTo_preimage _ _)) hw hweak hO hE k
  refine ⟨f ∘ e.symm, hf.comp e.symm.contDiff, e.symm ⁻¹' W,
    e.symm.continuous.continuousAt hW, hWo.preimage e.symm.continuous, ?_, ?_⟩
  · intro y hy
    simpa only [O, mem_preimage, e.apply_symm_apply] using hsub hy
  · have hν := Measure.absolutelyContinuous_isAddHaarMeasure (μ.map e.symm) volume
    have hh := (hν.restrict W).ae_le ha
    rw [Measure.restrict_map e.symm.continuous.measurable hWo.measurableSet] at hh
    have h := (Measure.tendsto_ae_map e.symm.continuous.aemeasurable).eventually hh
    simpa only [w, Function.comp_apply, e.apply_symm_apply] using! h

end Coordinates

end Submission.Lib.RealEllipticRegularity
