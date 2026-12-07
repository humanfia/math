-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/WeightedKernel.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.CutoffColumn
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace.ChartWeights

/-! # Jointly smooth localized spin kernels -/

set_option maxHeartbeats 500000
noncomputable section
namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Obl.Weinstein__smallCurvaturePrimitive
open Filter Set Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- A source chart weight times the cutoff column. The weight's support
lies inside the chart, so the arbitrary values of its inverse outside the
chart do not contribute. -/
def weightedKernel (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M)
    (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    (κ : HeatSpace → ℝ) (χ : M → ℝ) (t : ℝ) (x y : M) : SpinEnd :=
  χ x • cutoffKernel f e P F κ t (e.symm x) y

/-- Source weights form a squared partition of unity. The two radii leave
a compact box around the union of target supports in each chart. -/
structure ChartCutoffs (c : BoxCover I M) (f : Frame I M) where
  inner : ℝ
  outer : ℝ
  inner_lt : inner < 1
  outer_lt : outer < 1
  χ : Fin c.size → C(M,ℝ)
  weights_smooth : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (χ i)
  weights_range : ∀ i x, χ i x ∈ Icc 0 1
  weights_support : ∀ i, tsupport ⇑(χ i) ⊆ c.chart i '' ball 0 inner
  weights_one : ∀ x, ∑ i, (χ i x)^2 = 1
  κ : ContDiffBump (0 : HeatSpace)
  room : ∀ i p, ‖p‖ ≤ inner → MapsTo (chartPlace f (c.chart i) p)
    (tsupport ⇑κ) (closedBall 0 outer)

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

theorem exists_chartCutoffs (c : BoxCover I M) (f : Frame I M)
    {ρ R : ℝ} (hρ : ρ < 1) (hR : 0 < R)
    (hcov : ∀ x : M, ∃ i, x ∈ c.chart i '' ball 0 ρ) :
    ∃ l : ChartCutoffs c f, l.inner = ρ ∧ l.κ.rOut < R := by
  obtain ⟨χ,hχ,hrange,hsum⟩ := Trace.squared_chart_weights c hρ.le hcov
  obtain ⟨A,hA,hL⟩ := finite_box_jet_bound (fun i => centerFrameMap f (c.chart i))
    (fun i _ hx => centerFrameMap_smoothAt f (c.smooth i) hx)
  let σ := (1+ρ)/2
  have hρσ : ρ < σ := by dsimp only [σ]; linarith
  have hσ : σ < 1 := by dsimp only [σ]; linarith
  have hAp : 0 < A := zero_lt_one.trans_le hA
  let δ := min (R/2) ((σ-ρ)/A)
  have hδ : 0 < δ := lt_min (half_pos hR) (div_pos (sub_pos.mpr hρσ) hAp)
  let κ : ContDiffBump (0 : HeatSpace) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨{ inner := ρ, outer := σ, inner_lt := hρ, outer_lt := hσ,
            χ := fun i => ⟨χ i,(hχ i).1.continuous⟩,
            weights_smooth := fun i => (hχ i).1, weights_range := hrange,
            weights_support := fun i => (hχ i).2, weights_one := hsum,
            κ := κ, room := ?_ }, rfl, (min_le_left ..).trans_lt (half_lt_self hR)⟩
  intro i p hp z hz
  have hpbox : p ∈ box := box_ball ▸ mem_ball_zero_iff.mpr (hp.trans_lt hρ)
  rw [κ.tsupport_eq] at hz
  have hzδ : ‖z‖ ≤ δ := mem_closedBall_zero_iff.mp hz
  have hAz := (le_div_iff₀ hAp).mp (hzδ.trans (min_le_right ..))
  have hLp := ((centerFrameMap f (c.chart i) p).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hL i p hpbox).1 (norm_nonneg z))
  apply mem_closedBall_zero_iff.mpr
  exact (norm_add_le ..).trans (by linarith only [hp,hLp,hAz])

namespace ChartCutoffs

variable {c : BoxCover I M} {f : Frame I M} (l : ChartCutoffs c f)

theorem small_box : ball (0 : BoxSpace) l.inner ⊆ box :=
  box_ball ▸ ball_subset_ball l.inner_lt.le

theorem large_box : closedBall (0 : BoxSpace) l.outer ⊆ box :=
  box_ball ▸ closedBall_subset_ball l.outer_lt

theorem center_in_box (i : Fin c.size) {x : M} (hx : x ∈ tsupport ⇑(l.χ i)) :
    (c.chart i).symm x ∈ ball 0 l.inner ∧ c.chart i ((c.chart i).symm x) = x := by
  obtain ⟨p,hp,rfl⟩ := l.weights_support i hx
  rw [(c.chart i).left_inv (c.smooth i p (box_in_double (l.small_box hp))).1]
  exact ⟨hp,rfl⟩

def kernel (i : Fin c.size) (P : OneForm I (M := M)) (F : TwoForm I (M := M)) :=
  weightedKernel f (c.chart i) P F l.κ (l.χ i)

theorem kernel_zero_right (i : Fin c.size) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    (t : ℝ) (x y : M) (hy : y ∉ c.chart i '' closedBall 0 l.outer) : l.kernel i P F t x y = 0 := by
  let e := c.chart i
  by_cases hx : x ∈ tsupport ⇑(l.χ i)
  · obtain ⟨hp,_⟩ := l.center_in_box i hx
    let p := e.symm x
    have hpbox := l.small_box hp
    by_cases h : y ∈ e '' box
    · obtain ⟨q,hq,rfl⟩ := h
      let z := displacement f e p q
      have hz := place_displacement f (c.smooth i) hpbox q
      have hκ : z ∉ tsupport ⇑l.κ := fun ha => hy ⟨_,l.room i p (mem_ball_zero_iff.mp hp).le ha,
        congrArg e hz⟩
      change l.χ i x • extendBox e _ (e q) = 0
      rw [extendBox_eq (c.smooth i) _ hq]
      change l.χ i x • boxSpinKernel f e P F l.κ t p q = 0
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply,zero_apply,boxSpinKernel,show displacement f e p q = z from rfl,
        image_eq_zero_of_notMem_tsupport hκ,zero_mul,zero_smul,smul_zero]
    · change l.χ i x • (e '' box).indicator _ y = 0
      rw [indicator_of_notMem h]
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply,zero_apply,smul_zero]
  · change l.χ i x • _ = (0:SpinEnd)
    rw [image_eq_zero_of_notMem_tsupport hx]
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,zero_smul,zero_apply]

theorem kernel_smoothAt (i : Fin c.size) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    {t : ℝ} (ht : 0 < t) (x y : M) :
    ContMDiffAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ,SpinEnd) ∞
      (fun a : ℝ × (M × M) => l.kernel i P F a.1 a.2.1 a.2.2) (t,x,y) := by
  let e := c.chart i
  let u := (t,x,y)
  have hxcont : Continuous (fun a : ℝ × (M × M) => a.2.1) := continuous_fst.comp continuous_snd
  have hycont : Continuous (fun a : ℝ × (M × M) => a.2.2) := continuous_snd.comp continuous_snd
  by_cases hx : x ∈ tsupport ⇑(l.χ i)
  · obtain ⟨hp,hpx⟩ := l.center_in_box i hx
    have hpbox := l.small_box hp
    by_cases hy : y ∈ e '' box
    · obtain ⟨q,hq,rfl⟩ := hy
      have hqsrc := (c.smooth i q (box_in_double hq)).1
      have hinv : ContMDiffAt I 𝓘(ℝ,BoxSpace) ∞ e.symm x := hpx ▸ (c.smooth i _ (box_in_double hpbox)).2.2
      have hfst : ContMDiffAt (𝓘(ℝ).prod (I.prod I)) I ∞ (fun a : ℝ × (M × M) => a.2.1) (t,x,e q) :=
        contMDiffAt_fst.comp _ contMDiffAt_snd
      have hsnd : ContMDiffAt (𝓘(ℝ).prod (I.prod I)) I ∞ (fun a : ℝ × (M × M) => a.2.2) (t,x,e q) :=
        contMDiffAt_snd.comp _ contMDiffAt_snd
      have htime : ContMDiffAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞ (fun a : ℝ × (M × M) => a.1) (t,x,e q) :=
        contMDiffAt_fst
      have hp' : ContMDiffAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ,BoxSpace) ∞
          (fun a : ℝ × (M × M) => e.symm a.2.1) (t,x,e q) := hinv.comp (t,x,e q) hfst
      have hq' : ContMDiffAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ,BoxSpace) ∞
          (fun a : ℝ × (M × M) => e.symm a.2.2) (t,x,e q) :=
        (c.smooth i q (box_in_double hq)).2.2.comp (t,x,e q) hsnd
      have hB₂ := hp'.prodMk_space hq'
      have hB₃ := htime.prodMk_space hB₂
      have hB := boxSpinKernel_joint_smoothAt f (c.smooth i) P F l.κ.contDiff ht hpbox hq
      have heinv := e.left_inv hqsrc
      rw [← heinv] at hB
      have hχ := (l.weights_smooth i x).comp (t,x,e q)
        hfst
      have hcomp := hB.contMDiffAt.comp (t,x,e q) hB₃
      apply (hχ.smul hcomp).congr_of_eventuallyEq
      have hopen := e.isOpen_image_of_subset_source box_open
        (fun z hz => (c.smooth i z (box_in_double hz)).1)
      filter_upwards [(hopen.preimage hycont).mem_nhds (show (t,x,e q) ∈ _ from mem_image_of_mem e hq)] with b hb
      change l.χ i b.2.1 • (e '' box).indicator _ b.2.2 = _
      change b.2.2 ∈ e '' box at hb
      rw [indicator_of_mem hb]; rfl
    · have hclosed : IsClosed (e '' closedBall (0:BoxSpace) l.outer) :=
        ((isCompact_closedBall ..).image_of_continuousOn (e.continuousOn.mono fun z hz =>
          (c.smooth i z (box_in_double (l.large_box hz))).1)).isClosed
      have hnot : y ∉ e '' closedBall 0 l.outer := fun h => hy (image_mono l.large_box h)
      apply (contMDiffAt_const (I := 𝓘(ℝ).prod (I.prod I)) (I' := 𝓘(ℝ,SpinEnd)) (c := (0:SpinEnd))).congr_of_eventuallyEq
      filter_upwards [(hclosed.isOpen_compl.preimage hycont).mem_nhds (show u ∈ _ from hnot)] with b hb
      exact l.kernel_zero_right i P F _ _ _ hb
  · apply (contMDiffAt_const (I := 𝓘(ℝ).prod (I.prod I)) (I' := 𝓘(ℝ,SpinEnd)) (c := (0:SpinEnd))).congr_of_eventuallyEq
    filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage hxcont).mem_nhds (show u ∈ _ from hx)] with b hb
    change l.χ i _ • _ = (0:SpinEnd)
    rw [image_eq_zero_of_notMem_tsupport hb]
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,zero_smul,zero_apply]

end ChartCutoffs
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
