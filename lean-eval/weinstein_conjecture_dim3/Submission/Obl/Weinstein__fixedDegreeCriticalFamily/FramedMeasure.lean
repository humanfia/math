import Submission.Lib.FramedMonopole

/-! # Gluing the volume of a smooth framing over a finite chart cover -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.FramedMeasure

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff ENNReal Topology

/-- Assemble compatible local measures. Disjointing an arbitrary enumeration of
the covering sets assigns each point to one chart. Compatibility recovers every restriction. -/
theorem glue_finite_cover {Y : Type*} [MeasurableSpace Y] {n : ℕ} (U : Fin n → Set Y)
    (μ : Fin n → Measure Y) (hU : ∀ i, MeasurableSet (U i)) (hcover : ⋃ i, U i = univ)
    (hsupp : ∀ i, (μ i).restrict (U i) = μ i)
    (hcompat : ∀ i j (t : Set Y), t ⊆ U i → t ⊆ U j → MeasurableSet t → μ i t = μ j t) :
    ∃ ν : Measure Y, ∀ i, ν.restrict (U i) = μ i := by
  classical
  let D := disjointed U
  have hD (i : Fin n) : MeasurableSet (D i) := by
    rw [show D i = U i \ (Finset.Iio i).sup U from rfl, Finset.sup_eq_iSup]
    exact (hU i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hU j)
  have heq : ⋃ i, D i = univ := iUnion_disjointed.trans hcover
  refine ⟨Measure.sum fun j => (μ j).restrict (D j), ?_⟩
  intro i
  rw [Measure.restrict_sum _ (hU i)]
  have hc (j : Fin n) : ((μ j).restrict (D j)).restrict (U i) =
      ((μ i).restrict (U i)).restrict (D j) := by
    rw [Measure.restrict_restrict (hU i), Measure.restrict_restrict (hD j), inter_comm (D j)]
    exact (Measure.restrict_congr_meas ((hU i).inter (hD j))).2 fun t ht hmt =>
      hcompat j i t ((ht.trans inter_subset_right).trans (disjointed_subset U j))
        (ht.trans inter_subset_left) hmt
  simp_rw [hc]
  rw [← Measure.restrict_iUnion (disjoint_disjointed U) hD, heq, Measure.restrict_univ, hsupp]

private def boxCoords : BoxSpace ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.1, x.2.re, x.2.im]
  invFun w := (w 0, ⟨w 1, w 2⟩)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' t x := by funext i; fin_cases i <;> simp

private def boxBasis : Module.Basis (Fin 3) ℝ BoxSpace := (Pi.basisFun ℝ (Fin 3)).map boxCoords.symm

private theorem boxBasis_apply (i : Fin 3) : boxBasis i = Frame.boxAxis i := by
  delta Frame.boxAxis
  fin_cases i <;> simp [boxBasis, boxCoords, Pi.basisFun_apply]
  all_goals rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ, BoxSpace)

private theorem box_in_double {p : BoxSpace} (hp : p ∈ box) : p ∈ closedBall 0 2 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨(abs_lt.mpr hp.1).le.trans (by norm_num),
    (show ‖p.2‖ < 1 by simpa only [mem_ball, dist_zero_right] using hp.2).le.trans (by norm_num)⟩

private theorem box_open : IsOpen box := isOpen_Ioo.prod isOpen_ball

private def frameMatrix (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => f.covec i (e p) (mfderiv IB I e p (Frame.boxAxis j))

set_option backward.isDefEq.respectTransparency false in
private theorem density_chain (f : Frame I M) {e e' : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) (he' : SmoothChart I e') {p q : BoxSpace}
    (hp : p ∈ box) (hq : q ∈ box) (heq : e p = e' q) :
    f.boxDensity e p = |(fderiv ℝ (e'.symm ∘ e) p).det| * f.boxDensity e' q := by
  let T := e'.symm ∘ e
  let D : BoxSpace →L[ℝ] E := mfderiv IB I e p
  let D' : BoxSpace →L[ℝ] E := mfderiv IB I e' q
  let G := fderiv ℝ T p
  obtain ⟨hps, hs, _⟩ := he p (box_in_double hp)
  obtain ⟨hqs, hs', hinv⟩ := he' q (box_in_double hq)
  have hq' : T p = q := (congrArg e'.symm heq).trans (e'.left_inv hqs)
  have hT : ContDiffAt ℝ ∞ T p := ((heq ▸ hinv).comp p hs).contDiffAt
  have hevent : (e' ∘ T) =ᶠ[𝓝 p] e :=
    (hs.continuousAt.eventually (e'.open_target.mem_nhds (heq ▸ e'.map_source hqs))).mono
      fun x hx => e'.right_inv hx
  have hD : D = D'.comp G := by
    have h := mfderiv_comp (I := IB) (I' := IB) (I'' := I) p
      ((hq' ▸ hs').mdifferentiableAt (by simp)) (hT.contMDiffAt.mdifferentiableAt (by simp))
    rw [hevent.mfderiv_eq, mfderiv_eq_fderiv] at h
    change D = (mfderiv IB I e' (T p) : BoxSpace →L[ℝ] E).comp G at h
    rwa [hq'] at h
  let A := LinearMap.toMatrix boxBasis boxBasis G.toLinearMap
  have hmat : frameMatrix f e p = frameMatrix f e' q * A := by
    ext i j
    let P : E →L[ℝ] ℝ := f.covec i (e' q)
    have heval := congrArg (P.comp D') (boxBasis.sum_repr (G (boxBasis j)))
    simp only [map_sum, map_smul, smul_eq_mul] at heval
    change f.covec i (e p) (D (Frame.boxAxis j)) =
      ∑ k, f.covec i (e' q) (D' (Frame.boxAxis k)) * A k j
    rw [hD, ContinuousLinearMap.comp_apply]
    change f.covec i (e p) (D' (G (Frame.boxAxis j))) = _
    rw [heq]
    calc
      _ = ∑ k, A k j * P (D' (Frame.boxAxis k)) := by
        simp only [A, LinearMap.toMatrix_apply]
        simp only [boxBasis_apply, ContinuousLinearMap.comp_apply] at heval ⊢
        dsimp only [P] at heval ⊢
        exact heval.symm
      _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change |(frameMatrix f e p).det| = |G.det| * |(frameMatrix f e' q).det|
  rw [hmat, Matrix.det_mul, abs_mul, mul_comm]
  rw [show A.det = G.det from LinearMap.det_toMatrix boxBasis _]



variable [MeasurableSpace M] [BorelSpace M]

private def chartMeasure (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M) : Measure M :=
  ((volume.restrict box).withDensity (fun p => ENNReal.ofReal (f.boxDensity e p))).map e

private theorem chartMeasure_apply (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {s : Set M} (hs : MeasurableSet s) :
    chartMeasure f e s = ∫⁻ p in box ∩ e ⁻¹' s, ENNReal.ofReal (f.boxDensity e p) := by
  have hc : ContinuousOn e box := e.continuousOn.mono fun p hp => (he p (box_in_double hp)).1
  have haem := hc.aemeasurable (μ := (volume : Measure BoxSpace)) box_open.measurableSet
  rw [chartMeasure, Measure.map_apply_of_aemeasurable
    (haem.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ (haem.nullMeasurableSet_preimage hs),
    Measure.restrict_restrict' box_open.measurableSet, inter_comm]

private theorem chart_compatible (f : Frame I M) {e e' : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) (he' : SmoothChart I e') {s : Set M} (hs : MeasurableSet s)
    (hs₁ : s ⊆ e '' box) (hs₂ : s ⊆ e' '' box) : chartMeasure f e s = chartMeasure f e' s := by
  let S := box ∩ e ⁻¹' s
  let S' := box ∩ e' ⁻¹' s
  let T := e'.symm ∘ e
  have hT {p : BoxSpace} (hp : p ∈ S) : T p ∈ box ∧ e' (T p) = e p := by
    obtain ⟨q, hq, hqp⟩ := hs₂ hp.2
    have heq : T p = q := (congrArg e'.symm hqp.symm).trans (e'.left_inv (he' q (box_in_double hq)).1)
    exact ⟨heq ▸ hq, heq ▸ hqp⟩
  have him : T '' S = S' := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hT hp).1, show e' (T p) ∈ s from (hT hp).2 ▸ hp.2⟩
    · intro hq
      obtain ⟨p, hp, hpq⟩ := hs₁ hq.2
      exact ⟨p, ⟨hp, show e p ∈ s from hpq ▸ hq.2⟩, (congrArg e'.symm hpq).trans (e'.left_inv (he' q (box_in_double hq.1)).1)⟩
  have hinj : InjOn T S := by
    intro p hp q hq h
    apply e.injOn (he p (box_in_double hp.1)).1 (he q (box_in_double hq.1)).1
    exact (hT hp).2.symm.trans ((congrArg e' h).trans (hT hq).2)
  have hsm (p : BoxSpace) (hp : p ∈ S) : ContDiffAt ℝ ∞ T p := by
    have hi := (he' (T p) (box_in_double (hT hp).1)).2.2
    rw [(hT hp).2] at hi
    exact (hi.comp p (he p (box_in_double hp.1)).2.1).contDiffAt
  have hS : MeasurableSet S := by
    rw [show S = Subtype.val '' (Subtype.val ⁻¹' (e ⁻¹' s) : Set (↥box)) from
      (Subtype.image_preimage_val box (e ⁻¹' s)).symm]
    have hc : ContinuousOn e box := e.continuousOn.mono fun p hp => (he p (box_in_double hp)).1
    exact (MeasurableEmbedding.subtype_coe box_open.measurableSet).measurableSet_image.mpr
      (hc.domRestrict.measurable hs)
  let _ : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun p hp => ((hsm p hp).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    hinj (fun q => ENNReal.ofReal (f.boxDensity e' q))
  rw [him] at hcv
  rw [chartMeasure_apply f he hs, chartMeasure_apply f he' hs]
  change (∫⁻ p in S, _) = ∫⁻ q in S', _
  rw [hcv]
  apply setLIntegral_congr_fun hS
  intro p hp
  change ENNReal.ofReal (f.boxDensity e p) = _
  rw [density_chain f he he' hp.1 (hT hp).1 (hT hp).2.symm, ENNReal.ofReal_mul (abs_nonneg _)]

/-- The absolute coordinate determinants of a framing give one globally defined
volume measure with the prescribed change of variables on every covering chart. -/
theorem exists_frame_volume (f : Frame I M) (c : BoxCover I M) :
    ∃ ν : Measure M, ∀ i, ν.restrict (c.chart i '' box) =
      ((volume.restrict box).withDensity (fun p => ENNReal.ofReal (f.boxDensity (c.chart i) p))).map
        (c.chart i) := by
  let U (i : Fin c.size) := c.chart i '' box
  have hU (i : Fin c.size) : MeasurableSet (U i) :=
    ((c.chart i).isOpen_image_of_subset_source box_open fun p hp => (c.smooth i p (box_in_double hp)).1).measurableSet
  have hcov : ⋃ i, U i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (c.covers x)
  have hsup (i : Fin c.size) : (chartMeasure f (c.chart i)).restrict (U i) = chartMeasure f (c.chart i) := by
    ext s hs
    rw [Measure.restrict_apply hs, chartMeasure_apply f (c.smooth i) (hs.inter (hU i)), chartMeasure_apply f (c.smooth i) hs]
    have heq : box ∩ c.chart i ⁻¹' (s ∩ U i) = box ∩ c.chart i ⁻¹' s := by
      ext p
      exact ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun hp => ⟨hp.1, hp.2, mem_image_of_mem _ hp.1⟩⟩
    rw [heq]
  exact glue_finite_cover U _ hU hcov hsup
    (fun i j s hsi hsj hs => chart_compatible f (c.smooth i) (c.smooth j) hs hsi hsj)

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.FramedMeasure
