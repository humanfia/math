import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__framedPrimitivePairing.ChartMeasure
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates

-- From the o008 team, x0017 and x0021, FramedVolume.lean on x0024 at 32ca354.

/-! # Volume density of an orthonormal framing in smooth flow boxes -/

namespace Submission.Obl.Weinstein__framedPrimitivePairing

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_in_double box_open chart_inverse_derivatives pullOne_smoothAt)
open Set Metric MeasureTheory Filter
open scoped Manifold ContDiff NNReal ENNReal Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}

private abbrev frameAxes (v : Fin 3 → ℝ) : BoxSpace := ∑ j, v j • Frame.boxAxis j

private theorem frameAxes_injective : Function.Injective frameAxes := by
  intro v w heq
  funext j
  fin_cases j
  · simpa [frameAxes, Frame.boxAxis, Fin.sum_univ_succ] using congrArg Prod.fst heq
  · simpa [frameAxes, Frame.boxAxis, Fin.sum_univ_succ, Complex.add_re] using
      congrArg (fun z : BoxSpace => z.2.re) heq
  · simpa [frameAxes, Frame.boxAxis, Fin.sum_univ_succ, Complex.add_im] using
      congrArg (fun z : BoxSpace => z.2.im) heq

/-- The coordinate volume of a basis is positive since the derivative of the coordinate
map is invertible and the frame covectors recover every tangent vector. -/
theorem frame_boxDensity_pos (he : SmoothChart I e) {p : BoxSpace}
    (hp : p ∈ closedBall 0 2) : 0 < f.boxDensity e p := by
  let D : BoxSpace →L[ℝ] TangentSpace I (e p) := mfderiv 𝓘(ℝ, BoxSpace) I e p
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => f.covec i (e p) (D (Frame.boxAxis j))
  change 0 < |A.det|
  apply abs_pos.mpr
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det A).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have hA (v : Fin 3 → ℝ) (i : Fin 3) :
      A.mulVec v i = f.covec i (e p) (D (frameAxes v)) := by
    let T : BoxSpace →L[ℝ] ℝ := (f.covec i (e p)).comp D
    change (∑ j, T (Frame.boxAxis j) * v j) = T (∑ j, v j • Frame.boxAxis j)
    simp [map_sum, mul_comm]
  intro v w heq
  have hcoord (i : Fin 3) := congrFun heq i
  simp_rw [hA] at hcoord
  have hD : D (frameAxes v) = D (frameAxes w) := by
    calc
      _ = ∑ i, f.covec i (e p) (D (frameAxes v)) • f.vec i (e p) := (f.expand ..).symm
      _ = ∑ i, f.covec i (e p) (D (frameAxes w)) • f.vec i (e p) := by simp_rw [hcoord]
      _ = _ := f.expand ..
  obtain ⟨hs, h₁, h₂⟩ := he p hp
  have hInv := (chart_inverse_derivatives hs h₁ h₂).2
  have hleft (b : BoxSpace) := DFunLike.congr_fun hInv b
  exact frameAxes_injective (((hleft _).symm.trans
    (congrArg (mfderiv I 𝓘(ℝ, BoxSpace) e.symm (e p)) hD)).trans (hleft _))

variable [FiniteDimensional ℝ E]

/-- The density is continuous up to the boundary of the closed double box. -/
theorem frame_boxDensity_continuousOn (he : SmoothChart I e) :
    ContinuousOn (f.boxDensity e) (closedBall (0 : BoxSpace) 2) := by
  intro p hp
  let A (y : BoxSpace) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => f.covec i (e y)
    (mfderiv 𝓘(ℝ, BoxSpace) I e y (Frame.boxAxis j))
  have hA : ContinuousAt A p := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    ((pullOne_smoothAt (f.covec i) (he p hp).2.1).continuousAt.clm_apply continuousAt_const)
  exact (continuous_id.matrix_det.continuousAt.comp hA).abs.continuousWithinAt

/-- Positive lower and finite upper density bounds on the entire coordinate box. -/
theorem frame_boxDensity_bounds (he : SmoothChart I e) :
    ∃ l u : ℝ, 0 < l ∧ ∀ p ∈ box, l ≤ f.boxDensity e p ∧ f.boxDensity e p ≤ u := by
  have hn : (closedBall (0 : BoxSpace) 2).Nonempty := ⟨0, by simp⟩
  obtain ⟨x, hx, hl⟩ := (isCompact_closedBall _ _).exists_isMinOn hn
    (frame_boxDensity_continuousOn f he)
  obtain ⟨y, hy, hu⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn
    (frame_boxDensity_continuousOn f he)
  exact ⟨_, _, frame_boxDensity_pos f he hx, fun p hp =>
    ⟨hl (box_in_double hp), hu (box_in_double hp)⟩⟩

variable [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

/-- The frame volume and coordinate volume dominate each other on each member
of the original cover, with finite constants depending only on that chart. -/
theorem framed_volume_in_chart (i : Fin c.size) :
    ∃ L U : ℝ≥0,
      chartVolume (c.chart i) ≤ (L : ℝ≥0∞) • g.vol.restrict (c.chart i '' box) ∧
        g.vol.restrict (c.chart i '' box) ≤ (U : ℝ≥0∞) • chartVolume (c.chart i) := by
  let e := c.chart i
  let ν : Measure BoxSpace := volume.restrict box
  let w (p : BoxSpace) := ENNReal.ofReal (g.frame.boxDensity e p)
  obtain ⟨l, u, hl, hbound⟩ := frame_boxDensity_bounds g.frame (c.smooth i)
  let L : ℝ≥0 := l⁻¹.toNNReal
  let U : ℝ≥0 := u.toNNReal
  have hu : ν.withDensity w ≤ (U : ℝ≥0∞) • ν := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem box_open.measurableSet] with p hp
    exact ENNReal.ofReal_le_ofReal (hbound p hp).2
  have hlower : ν ≤ (L : ℝ≥0∞) • ν.withDensity w := by
    rw [← withDensity_smul' _ _ ENNReal.coe_ne_top]
    calc
      ν = ν.withDensity (fun _ => 1) := by simp
      _ ≤ _ := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem box_open.measurableSet] with p hp
        change 1 ≤ ENNReal.ofReal l⁻¹ * ENNReal.ofReal (g.frame.boxDensity e p)
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hl.le), ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        calc
          1 = l⁻¹ * l := (inv_mul_cancel₀ hl.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hbound p hp).1 (inv_nonneg.mpr hl.le)
  have hm : AEMeasurable e ν :=
    (e.continuousOn.mono (fun p hp => (c.smooth i p (box_in_double hp)).1)).aemeasurable
      box_open.measurableSet
  have hmw := hm.mono_ac (withDensity_absolutelyContinuous ν w)
  refine ⟨L, U, ?_, ?_⟩ <;> rw [g.volumeInChart i]
  · apply Measure.le_iff.mpr
    intro V hV
    change ν.map e V ≤ ((L : ℝ≥0∞) • (ν.withDensity w).map e) V
    rw [smul_apply, Measure.map_apply_of_aemeasurable hm hV,
      Measure.map_apply_of_aemeasurable hmw hV]
    exact hlower (e ⁻¹' V)
  · apply Measure.le_iff.mpr
    intro V hV
    change (ν.withDensity w).map e V ≤ ((U : ℝ≥0∞) • ν.map e) V
    rw [smul_apply, Measure.map_apply_of_aemeasurable hm hV,
      Measure.map_apply_of_aemeasurable hmw hV]
    exact hu (e ⁻¹' V)

/-- The volume from the adapted framing is finite on the whole manifold. -/
theorem framed_volume_finite : IsFiniteMeasure g.vol := by
  classical
  choose L U hL hU using framed_volume_in_chart g
  let V (i : Fin c.size) := c.chart i '' box
  have huniv : (⋃ i, V i) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (c.covers x)
  let : IsFiniteMeasure (coverVolume c) := coverVolume_finite c
  have hfinite (i : Fin c.size) : g.vol (V i) < ⊤ := by
    have hcoord : chartVolume (c.chart i) ≤ coverVolume c :=
      Finset.single_le_sum (fun j _ => (bot_le : (⊥ : Measure M) ≤ chartVolume (c.chart j))) (Finset.mem_univ i)
    have hbound := hU i univ
    rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul] at hbound
    exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((hcoord univ).trans_lt (measure_lt_top _ _)))
  refine ⟨?_⟩
  calc
    g.vol univ = g.vol (⋃ i, V i) := congrArg _ huniv.symm
    _ ≤ ∑ i, g.vol (V i) := measure_iUnion_fintype_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => hfinite i

/-- The fixed cover measure is bounded above by a finite multiple of frame volume. -/
theorem coverVolume_le_framed_volume : ∃ D : ℝ≥0, coverVolume c ≤ (D : ℝ≥0∞) • g.vol := by
  classical
  choose L U hL hU using framed_volume_in_chart g
  refine ⟨∑ i, L i, ?_⟩
  calc
    coverVolume c ≤ ∑ i, (L i : ℝ≥0∞) • g.vol := Finset.sum_le_sum fun i _ =>
      (hL i).trans (_root_.smul_le_smul_left (L i : ℝ≥0∞) Measure.restrict_le_self)
    _ = _ := by rw [ENNReal.ofNNReal_finsetSum, Finset.sum_smul]

end
end Submission.Obl.Weinstein__framedPrimitivePairing
