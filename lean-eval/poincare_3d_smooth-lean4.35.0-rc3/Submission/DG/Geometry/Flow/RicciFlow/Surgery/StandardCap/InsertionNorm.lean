-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ReferenceNormComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/InsertionNorm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.DerivativeENorm
import Submission.DG.Geometry.Metric.Tensor.CompactBounds
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.Riemannian
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.InsertionMetric
import Submission.DG.Geometry.Metric.InterpolationNorm
import Submission.DG.Geometry.Metric.DerivativeScaleENorm
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Flat
import Submission.DG.Geometry.Metric.Convergence.Naturality.PullbackCross
import Submission.DG.Geometry.Metric.Conformal.OfContDiff
import Submission.DG.Geometry.Metric.RoundCylinder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/ReferenceNormComparison.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem exists_tensor_bound_on_open
    (R₀ R₁ : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    (k : ℕ) (A D : ℝ) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (heq : ∀ x ∈ U, ∀ v : TangentSpace I x,
      A⁻¹ * R₀.inner x v v ≤ R₁.inner x v v ∧ R₁.inner x v v ≤ A * R₀.inner x v v)
    (hjet : ∀ j ≤ k, ∀ x ∈ U,
      Real.sqrt (normSq0S R₀ x (2 + j)
        (iterCov R₀ 2 (metricTensorField R₁) j x)) ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Tensor0SField (I := I) (M := M) ∞ 2)
      (x : M), x ∈ U → ∀ (ε : ℝ), 0 ≤ ε →
      (∀ j ≤ k, Real.sqrt (normSq0S R₀ x (2 + j) (iterCov R₀ 2 T j x)) ≤ ε) →
      ∀ j ≤ k, Real.sqrt (normSq0S R₁ x (2 + j) (iterCov R₁ 2 T j x)) ≤ C * ε := by
  classical
  let L : ℝ := (2 * A) ^ (2 + k) * D
  have hL : 0 ≤ L := mul_nonneg (pow_nonneg (by linarith) _) hD
  let C0 : ℝ := Real.sqrt (Module.finrank ℝ E) * 2
  let B : ℕ → ℝ := fun c => inverseContractionRecurrenceConstant C0
    (|(1 / 2 : ℝ)| + |(1 / 2 : ℝ)| + |-(1 / 2 : ℝ)|) L c
  let Cr : ℝ := iteratedRecurrenceConstant B k 2
  have hCr : 0 ≤ Cr := iterated_recurrence_constant_nonneg
    (fun c => inverse_contraction_recurrence_constant_nonneg hL c) _ _
  let C : ℝ := A ^ (2 + k) * (1 + (k : ℝ) * Cr)
  have hC : 0 < C := mul_pos (pow_pos (by linarith) _) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro T x hx ε hε hT j hj
  have hsqrt : ∀ i ≤ k, Real.sqrt (A ^ (2 + i)) ≤ A ^ (2 + k) := by
    intro i hi
    exact (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hA))).trans
      (pow_le_pow_right₀ hA (by omega))
  have hbase : ∀ i ≤ k,
      Real.sqrt (normSq0S R₁ x (2 + i) (iterCov R₀ 2 T i x)) ≤
        A ^ (2 + k) * ε := by
    intro i hi
    exact (sqrt_normSq0S_le_of_metric_equiv R₀ R₁ x (2 + i) hA (heq x hx)
      (iterCov R₀ 2 T i x)).trans
      (mul_le_mul (hsqrt i hi) (hT i hi) (Real.sqrt_nonneg _) (by positivity))
  by_cases hj0 : j = 0
  · subst j
    have hb := hbase 0 (Nat.zero_le k)
    change Real.sqrt (normSq0S R₁ x 2 (T x)) ≤ _ at hb ⊢
    have hcoeff : A ^ (2 + k) ≤ C := by
      dsimp [C]
      have hp : 0 ≤ A ^ (2 + k) := pow_nonneg (by linarith) _
      nlinarith [mul_nonneg hp (mul_nonneg (Nat.cast_nonneg k) hCr)]
    exact hb.trans (mul_le_mul_of_nonneg_right hcoeff hε)
  let e₀ := trivializationAt E (TangentSpace I : M → Type _) x
  obtain ⟨basisE, u', η, hu', hxu', hsub, hη0, hsmall, hnear, hON, hcomp, _⟩ :=
    exists_goodFrame_compBound (I := I) R₁ x
  let frame : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y :=
    fun a y => e₀.localFrame basisE a y
  let W : Set M := u' ∩ U
  have hW : IsOpen W := hu'.inter hU
  have hxW : x ∈ W := ⟨hxu', hx⟩
  have hWsub : W ⊆ e₀.baseSet := fun _ hz => hsub hz.1
  let hframe : IsLocalFrameOn I E 1 frame W :=
    (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hWsub
  have hframeS : ∀ a : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame a y)) W :=
    fun a => (frame_e_mdiffOn e₀ basisE a).mono hWsub
  have hchr₁ : ∀ a b c : Fin (Module.finrank ℝ E), ContMDiffOn I 𝓘(ℝ) ∞
      (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric R₁)
        frame hframe y a b c) W :=
    fun a b c => ((lcChrist_e_mdiffOn e₀ R₁ basisE a b c).mono hWsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric R₁)
        frame (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hWsub hz a b c)
  have hchr₀ : ∀ a b c : Fin (Module.finrank ℝ E), ContMDiffOn I 𝓘(ℝ) ∞
      (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric R₀)
        frame hframe y a b c) W :=
    fun a b c => ((lcChrist_e_mdiffOn e₀ R₀ basisE a b c).mono hWsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric R₀)
        frame (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hWsub hz a b c)
  have hGinv : ∀ z ∈ W, compL2 (ginvCompField e₀ R₁ basisE z) ≤ C0 := by
    intro z hz
    have hb := movingGinv_le e₀ R₁ R₁ basisE 1 zero_lt_one
      (fun v => by simp) η hη0 hsmall (fun a b => hnear z hz.1 a b)
    simpa only [C0, Fintype.card_fin, mul_one] using hb
  have hinv : ∀ z ∈ W, ∀ c e : Fin (Module.finrank ℝ E),
      (∑ l, frameComp0S (metricTensorField R₁) frame z (Fin.snoc (fun _ : Fin 1 => l) c) *
        ginvCompField e₀ R₁ basisE z (Fin.snoc (fun _ : Fin 1 => e) l)) =
          if c = e then 1 else 0 := fun z hz c e => ginv_hinv e₀ R₁ basisE (hWsub hz) c e
  have hmetric : ∀ z ∈ W, ∀ i, 1 ≤ i → i ≤ k →
      compL2 (iterCovComp frame
        (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric R₀) frame hframe y)
        (frameComp0S (metricTensorField R₁) frame) i z) ≤ L * 1 := by
    intro z hz i _ hi
    have ht := compL2_tower_le R₀ R₁ (metricTensorField R₁) frame hframe hW hz
      (fun s V => hcomp z (hWsub hz) hz.1 s V) i
    have hc := sqrt_normSq0S_le_of_metric_equiv R₀ R₁ z (2 + i) hA (heq z hz.2)
      (iterCov R₀ 2 (metricTensorField R₁) i z)
    have hp : Real.sqrt (A ^ (2 + i)) ≤ A ^ (2 + i) :=
      Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hA))
    calc
      _ ≤ 2 ^ (2 + i) * (Real.sqrt (A ^ (2 + i)) * D) :=
        ht.trans (mul_le_mul_of_nonneg_left
          (hc.trans (mul_le_mul_of_nonneg_left (hjet i hi z hz.2) (Real.sqrt_nonneg _)))
          (by positivity))
      _ ≤ 2 ^ (2 + i) * (A ^ (2 + i) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hD) (by positivity)
      _ = (2 * A) ^ (2 + i) * D := by rw [mul_pow]; ring
      _ ≤ (2 * A) ^ (2 + k) * D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hD
      _ = L * 1 := by simp [L]
  have hc := iterated_covariant_derivative_comparison_bound hW R₁ R₀ frame hframe
    hframeS hchr₁ hchr₀ (fun v => (gCompField_mdiffOn e₀ R₁ basisE v).mono hWsub)
    (frameComp0S T frame) (fun v => (tensorComp_mdiffOn e₀ T basisE v).mono hWsub)
    (ginvCompField e₀ R₁ basisE) hinv C0 L 1 hL zero_le_one le_rfl hGinv k hmetric
  have hON' : ∀ a b, R₁.inner x (hframe.toBasisAt hxW a) (hframe.toBasisAt hxW b) =
      if a = b then 1 else 0 := by
    intro a b
    simpa only [IsLocalFrameOn.toBasisAt_coe] using hON a b
  have hf := sqrt_norm_sq_iter_cov_le_of_component_bound hW R₁ R₀ T frame hframe hxW
    (metricInverseInBasis_of_orthonormal R₁ (hframe.toBasisAt hxW) hON') 1 Cr j
    (by simpa only [Cr, B] using hc x hxW j (Nat.pos_of_ne_zero hj0) hj)
  have hsum : (∑ i ∈ Finset.range j,
      Real.sqrt (normSq0S R₁ x (2 + i) (iterCov R₀ 2 T i x))) ≤
      (k : ℝ) * (A ^ (2 + k) * ε) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range j, A ^ (2 + k) * ε :=
        Finset.sum_le_sum fun i hi => hbase i (le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hj)
      _ = (j : ℝ) * (A ^ (2 + k) * ε) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  simp only [one_mul] at hf
  exact hf.trans (by dsimp [C]; nlinarith [hbase j hj, mul_le_mul_of_nonneg_left hsum hCr])

private theorem exists_fixed_jet_bound (R₀ R₁ : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ j ≤ k, ∀ x ∈ K,
      Real.sqrt (normSq0S R₀ x (2 + j)
        (iterCov R₀ 2 (metricTensorField R₁) j x)) ≤ D := by
  classical
  have hb := fun j => DifferentialGeometry.Geometry.Tensor.exists_pos_bound_iterCov_on_compact
    R₀ (metricTensorField R₁) j hK
  choose D hDpos hD using hb
  have hn : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  refine ⟨(Finset.range (k + 1)).sup' hn D,
    (hDpos 0).trans_le (Finset.le_sup' D (Finset.mem_range.mpr (Nat.zero_lt_succ k))), ?_⟩
  intro j hj x hx
  exact (hD j x hx).trans (Finset.le_sup' D (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

private theorem metricDerivNorm_eq_tensor_norm
    (g h R : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    metricDerivNorm j g h R x = Real.sqrt (normSq0S R x (2 + j)
      (iterCov R 2 (metricTensorField g - metricTensorField h) j x)) := by
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis R x
  have hinv : MetricInverseInBasis R x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have hb := metricInverseInBasis_of_orthonormal R basis hON
    intro i l
    simpa [identityInvMetric, diagonalInvMetric] using hb i l
  exact metricDerivNorm_eq_iterCov g h R j basis hinv

theorem exists_metricDerivENormSupOn_reference_comparison
    (R₀ R₁ : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g h : SmoothRiemannianMetric I M,
      metricDerivENormSupOn K k g h R₁ ≤
        ENNReal.ofReal C * metricDerivENormSupOn K k g h R₀ := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨A, hA, heq⟩ := equivOn_compact hK' R₀ R₁
  obtain ⟨D, hD, hjet⟩ := exists_fixed_jet_bound R₀ R₁ hK' k
  obtain ⟨C, hC, hbound⟩ := exists_tensor_bound_on_open R₀ R₁ isOpen_interior k A D hA hD.le
    (fun x hx => heq x (interior_subset hx))
    (fun j hj x hx => hjet j hj x (interior_subset hx))
  refine ⟨C, hC, ?_⟩
  intro g h
  let N := metricDerivENormSupOn K k g h R₀
  have hN : N ≠ ⊤ := by
    rw [show N = metricDerivENormSupOn K k g h R₀ from rfl,
      metricDerivENormSupOn_eq_ofReal_of_isCompact hK]
    exact ENNReal.ofReal_ne_top
  apply (metricDerivENormSupOn_le_iff _ _ _ _ _ _).mpr
  intro j hj x hx
  have hT : ∀ i ≤ k, Real.sqrt (normSq0S R₀ x (2 + i)
      (iterCov R₀ 2 (metricTensorField g - metricTensorField h) i x)) ≤ N.toReal := by
    intro i hi
    rw [← metricDerivNorm_eq_tensor_norm g h R₀ i x]
    exact (ENNReal.ofReal_le_iff_le_toReal hN).mp
      (ofReal_metricDerivNorm_le_sup K k g h R₀ hi hx)
  have hb := hbound (metricTensorField g - metricTensorField h) x (hKK' hx)
    N.toReal ENNReal.toReal_nonneg hT j hj
  rw [← metricDerivNorm_eq_tensor_norm g h R₁ j x] at hb
  calc
    ENNReal.ofReal _ ≤ ENNReal.ofReal (C * N.toReal) := ENNReal.ofReal_le_ofReal hb
    _ = ENNReal.ofReal C * N := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hN]

end DifferentialGeometry.Geometry.Metric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ReferenceNormComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/InsertionNorm.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance (O : Opens (S2 × ℝ)) : SigmaCompactSpace O :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen IC O.isOpen)
private local instance (O : Opens E3) : SigmaCompactSpace O :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) O.isOpen)

private theorem fixed_collar_le_old {A B T : ℝ} (hAB : 2 * A < B) (hTB : T < B) :
    insertionCylinder A T ≤ DifferentialGeometry.Geometry.Neck.openCylinder B := by
  intro q hq
  change -2 * A < q.2 ∧ q.2 < T at hq
  change -B < q.2 ∧ q.2 < B
  constructor <;> linarith [hq.1, hq.2]

private theorem fixed_collar_le_collar {A B T : ℝ} (hTB : T < B) :
    insertionCylinder A T ≤ insertionCylinder A B := by
  intro q hq
  exact ⟨hq.1, lt_trans hq.2 (by linarith)⟩

private theorem fixed_annulus_le_ball {A B T : ℝ} (hT : 0 ≤ T) (hTB : T < B) :
    insertionAnnulus A T ≤ insertionBall B := by
  intro x hx
  change ‖x‖ < transitionEnd + B
  have hu := hx.2
  rw [conformalRadius_cylindrical hT] at hu
  linarith

private theorem inner_le_ball {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    insertionInner A ≤ insertionBall B :=
  le_trans le_sup_left (le_of_eq (insertionInner_sup_annulus hA hAB))

private def collarReference (A T : ℝ) : SmoothRiemannianMetric IC (insertionCylinder A T) :=
  (roundCylinderMetric (E := E3) (n := 2)).restrictOpen (insertionCylinder A T)

private def collarFactor (A T : ℝ) (q : insertionCylinder A T) : ℝ := conformalFactor q.val.2
private theorem smooth_collarFactor (A T : ℝ) : ContMDiff IC 𝓘(ℝ) ∞ (collarFactor A T) :=
  contDiff_conformalFactor.contMDiff.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U := insertionCylinder A T)))

private def collarCutoff (A T : ℝ) (q : insertionCylinder A T) : ℝ := insertionCutoff A q.val.2
private theorem smooth_collarCutoff (A T : ℝ) : ContMDiff IC 𝓘(ℝ) ∞ (collarCutoff A T) := by
  have hc : ContDiff ℝ ∞ (insertionCutoff A) := by unfold insertionCutoff; fun_prop
  exact hc.contMDiff.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U := insertionCylinder A T)))
private theorem collarCutoff_mem (A T : ℝ) (q : insertionCylinder A T) :
    collarCutoff A T q ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private def collarCap (A T : ℝ) : SmoothRiemannianMetric IC (insertionCylinder A T) :=
  conformalMetricOfContDiff (collarReference A T) (collarFactor A T) (smooth_collarFactor A T)

private def collarInterpolation {A B T η : ℝ}
    (hAB : 2 * A < B) (hTB : T < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    SmoothRiemannianMetric IC (insertionCylinder A T) :=
  conformalMetricOfContDiff
    ((h.restrictOpenOfSubset (fixed_collar_le_old hAB hTB)).convexComb
      (scaleMetric η hη (collarReference A T)) (collarCutoff A T)
      (smooth_collarCutoff A T) (collarCutoff_mem A T))
    (collarFactor A T) (smooth_collarFactor A T)

private theorem pullback_cap_fixed_collar (A T : ℝ) :
    Diffeomorph.pullbackMetricCross (metric.restrictOpen (insertionAnnulus A T))
      (insertionChart A T) = collarCap A T := by
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
    collarCap, conformalMetricOfContDiff_inner, collarReference, SmoothRiemannianMetric.restrictOpen_inner]
  have hm := congrArg₂ (fun v w : E3 => metric.inner (conformalMap q.val) v w)
    (conformalChart_mfderiv_eq_ambient q.val v) (conformalChart_mfderiv_eq_ambient q.val w)
  have hp := hm.symm.trans (conformalChart_metric_inner_exp q.val v w)
  simpa only [insertionChart_apply, insertionChart_mfderiv, collarFactor] using! hp

private theorem pullback_inserted_fixed_collar {A B T η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hT : 0 ≤ T) (hTB : T < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    Diffeomorph.pullbackMetricCross
      ((insertedMetric hA hAB hη h).restrictOpenOfSubset (fixed_annulus_le_ball hT hTB))
      (insertionChart A T) = collarInterpolation hAB hTB hη h := by
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictSubset_inner,
    collarInterpolation, conformalMetricOfContDiff_inner, convexComb_inner,
    SmoothRiemannianMetric.restrictSubset_inner, scaleMetric_inner,
    collarReference, SmoothRiemannianMetric.restrictOpen_inner]
  have hp := insertedMetric_interpolation hA hAB hη h
    (Opens.inclusion (fixed_collar_le_collar hTB) q) v w
  erw [insertionMap_mfderiv hA hAB (Opens.inclusion (fixed_collar_le_collar hTB) q) v,
    insertionMap_mfderiv hA hAB (Opens.inclusion (fixed_collar_le_collar hTB) q) w] at hp
  simpa only [insertionChart_mfderiv, collarFactor, collarCutoff, smul_eq_mul, mul_assoc] using! hp

private theorem collar_norm_eq_ball {A B T η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hT : 0 ≤ T) (hTB : T < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (j : ℕ) (q : insertionCylinder A T) :
    metricDerivNorm j (collarInterpolation hAB hTB hη h) (collarCap A T) (collarCap A T) q =
      metricDerivNorm j (insertedMetric hA hAB hη h)
        (metric.restrictOpen (insertionBall B)) (metric.restrictOpen (insertionBall B))
        (Opens.inclusion (fixed_annulus_le_ball hT hTB) (insertionChart A T q)) := by
  have hp := metricDerivNorm_pullbackCross
    ((insertedMetric hA hAB hη h).restrictOpenOfSubset (fixed_annulus_le_ball hT hTB))
    ((metric.restrictOpen (insertionBall B)).restrictOpenOfSubset (fixed_annulus_le_ball hT hTB))
    ((metric.restrictOpen (insertionBall B)).restrictOpenOfSubset (fixed_annulus_le_ball hT hTB))
    (insertionChart A T) j q
  rw [metricDerivNorm_flat, SmoothRiemannianMetric.restrictOpen_flat,
    pullback_inserted_fixed_collar hA hAB hT hTB hη h, pullback_cap_fixed_collar A T] at hp
  exact hp

private theorem pullback_inner_eq_scale {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    (insertedMetric hA hAB hη h).restrictOpenOfSubset (inner_le_ball hA hAB) =
      scaleMetric η hη (metric.restrictOpen (insertionInner A)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [SmoothRiemannianMetric.restrictSubset_inner, scaleMetric_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  exact insertedMetric_inner_of_inner hA hAB hη h
    (Opens.inclusion (inner_le_ball hA hAB) x) x.property v w

private theorem inner_norm {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (j : ℕ) (x : insertionBall B) (hx : ‖(x : E3)‖ < conformalRadius (-7 * A / 4)) :
    metricDerivNorm j (insertedMetric hA hAB hη h)
      (metric.restrictOpen (insertionBall B)) (metric.restrictOpen (insertionBall B)) x =
      if j = 0 then |η - 1| * Real.sqrt 3 else 0 := by
  let y : insertionInner A := ⟨x.val, hx⟩
  have hp := metricDerivNorm_flat (inner_le_ball hA hAB)
    (insertedMetric hA hAB hη h) (metric.restrictOpen (insertionBall B))
    (metric.restrictOpen (insertionBall B)) j y
  rw [pullback_inner_eq_scale, SmoothRiemannianMetric.restrictOpen_flat,
    metricDerivNorm_scaleMetric_self] at hp
  simpa [E3, y] using hp.symm

private def outerBand (A D T : ℝ) : Set (insertionCylinder A T) :=
  {q | q.val.2 ∈ Icc (-7 * A / 4) D}

private theorem compact_outerBand {A D T : ℝ} (hA : 0 < A) (hDT : D < T) : IsCompact (outerBand A D T) := by
  rw [Subtype.isCompact_iff]
  have himage : Subtype.val '' outerBand A D T = (univ : Set S2) ×ˢ Icc (-7 * A / 4) D := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_univ _, hp⟩
    · intro hq
      have hu : q ∈ insertionCylinder A T := by
        change -2 * A < q.2 ∧ q.2 < T
        constructor <;> linarith [hq.2.1, hq.2.2]
      exact ⟨⟨q, hu⟩, hq.2, rfl⟩
  rw [himage]
  exact isCompact_univ.prod isCompact_Icc

private theorem original_error_bound {A B D T : ℝ} (hA : 0 < A) (hAB : 2 * A < B) (hTB : T < B)
    (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B)) (k : ℕ) :
    metricDerivENormSupOn (outerBand A D T) k
      (h.restrictOpenOfSubset (fixed_collar_le_old hAB hTB)) (collarReference A T) (collarReference A T) ≤
    metricDerivENormSupOn {q : DifferentialGeometry.Geometry.Neck.openCylinder B | q.val.2 ∈ Icc (-2 * A) D} k h
      ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B))
      ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B)) := by
  apply (metricDerivENormSupOn_le_iff _ _ _ _ _ _).mpr
  intro j hj q hq
  have hn := metricDerivNorm_flat (fixed_collar_le_old hAB hTB) h
    ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B))
    ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B)) j q
  rw [SmoothRiemannianMetric.restrictOpen_flat] at hn
  rw [show collarReference A T = (roundCylinderMetric (E := E3) (n := 2)).restrictOpen
    (insertionCylinder A T) from rfl, hn]
  apply ofReal_metricDerivNorm_le_sup _ k _ _ _ hj
  change -2 * A ≤ q.val.2 ∧ q.val.2 ≤ D
  exact ⟨by linarith [hq.1], hq.2⟩

private theorem exists_insertedMetric_error_bound_of_lt (A : ℝ) (hA : 0 < A) (D T : ℝ) (hT : 0 ≤ T) (hDT : D < T) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (hAB : 2 * A < B), T < B → ∀ (η : ℝ) (hη : 0 < η)
      (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B)),
    metricDerivENormSupOn {x : insertionBall B | ‖(x : E3)‖ ≤ conformalRadius D} k
      (insertedMetric hA hAB hη h) (metric.restrictOpen (insertionBall B))
      (metric.restrictOpen (insertionBall B)) ≤
    ENNReal.ofReal C *
      (metricDerivENormSupOn {q : DifferentialGeometry.Geometry.Neck.openCylinder B | q.val.2 ∈ Icc (-2 * A) D} k h
        ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B))
        ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B)) +
      ENNReal.ofReal |η - 1|) := by
  obtain ⟨Ci, hCi, hi⟩ := exists_metricDerivENormSupOn_conformal_convexComb_bound
    (collarReference A T) (collarReference A T) (collarFactor A T) (smooth_collarFactor A T)
    (collarCutoff A T) (smooth_collarCutoff A T) (collarCutoff_mem A T) (compact_outerBand hA hDT) k
  obtain ⟨Cr, hCr, hr⟩ := exists_metricDerivENormSupOn_reference_comparison
    (collarReference A T) (collarCap A T) (compact_outerBand hA hDT) k
  let C : ℝ := max (Cr * Ci) (Real.sqrt 3)
  have hC : 0 < C := (mul_pos hCr hCi).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro B hAB hTB η hη h
  let N := metricDerivENormSupOn
    {q : DifferentialGeometry.Geometry.Neck.openCylinder B | q.val.2 ∈ Icc (-2 * A) D} k h
    ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B))
    ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B))
  have houter : metricDerivENormSupOn (outerBand A D T) k
      (collarInterpolation hAB hTB hη h) (collarCap A T) (collarCap A T) ≤
      ENNReal.ofReal C * (N + ENNReal.ofReal |η - 1|) := by
    have hi' := hi (h.restrictOpenOfSubset (fixed_collar_le_old hAB hTB)) η hη
    have hr' := hr (collarInterpolation hAB hTB hη h) (collarCap A T)
    change metricDerivENormSupOn (outerBand A D T) k
      (collarInterpolation hAB hTB hη h) (collarCap A T) (collarReference A T) ≤ _ at hi'
    calc
      _ ≤ ENNReal.ofReal Cr * (ENNReal.ofReal Ci *
          (metricDerivENormSupOn (outerBand A D T) k
            (h.restrictOpenOfSubset (fixed_collar_le_old hAB hTB))
            (collarReference A T) (collarReference A T) + ENNReal.ofReal |η - 1|)) :=
        hr'.trans (by gcongr)
      _ ≤ ENNReal.ofReal Cr * (ENNReal.ofReal Ci * (N + ENNReal.ofReal |η - 1|)) := by
        gcongr
        exact original_error_bound hA hAB hTB h k
      _ = ENNReal.ofReal (Cr * Ci) * (N + ENNReal.ofReal |η - 1|) := by
        rw [ENNReal.ofReal_mul hCr.le, mul_assoc]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  apply (metricDerivENormSupOn_le_iff _ _ _ _ _ _).mpr
  intro j hj x hx
  by_cases hinner : ‖(x : E3)‖ < conformalRadius (-7 * A / 4)
  · rw [inner_norm hA hAB hη h j x hinner]
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hj0, ENNReal.ofReal_zero]
      exact bot_le
  · have hxlow : conformalRadius (-2 * A) < ‖(x : E3)‖ :=
      (strictMono_conformalRadius (by linarith : -2 * A < -7 * A / 4)).trans_le (not_lt.mp hinner)
    have hxhigh : ‖(x : E3)‖ < conformalRadius T :=
      hx.trans_lt (strictMono_conformalRadius hDT)
    let y : insertionAnnulus A T := ⟨x.val, hxlow, hxhigh⟩
    let q : insertionCylinder A T := (insertionChart A T).symm y
    have hv : conformalMap q.val = x.val := by
      exact congrArg Subtype.val ((insertionChart A T).apply_symm_apply y)
    have hn : conformalRadius q.val.2 = ‖(x : E3)‖ := by
      rw [← conformalMap_norm, hv]
    have hq : q ∈ outerBand A D T := by
      constructor
      · apply strictMono_conformalRadius.le_iff_le.mp
        rw [hn]
        exact not_lt.mp hinner
      · apply strictMono_conformalRadius.le_iff_le.mp
        rw [hn]
        exact hx
    have he : Opens.inclusion (fixed_annulus_le_ball hT hTB) (insertionChart A T q) = x :=
      Subtype.ext hv
    have hpoint := ofReal_metricDerivNorm_le_sup (outerBand A D T) k
      (collarInterpolation hAB hTB hη h) (collarCap A T) (collarCap A T) hj hq
    rw [collar_norm_eq_ball hA hAB hT hTB hη h j q, he] at hpoint
    exact hpoint.trans houter

theorem exists_insertedMetric_core_error_bound (A : ℝ) (hA : 0 < A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (hAB : 2 * A < B) (η : ℝ) (hη : 0 < η)
      (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B)),
    metricDerivENormSupOn {x : insertionBall B | ‖(x : E3)‖ ≤ conformalRadius (-A)} k
      (insertedMetric hA hAB hη h) (metric.restrictOpen (insertionBall B))
      (metric.restrictOpen (insertionBall B)) ≤
    ENNReal.ofReal C *
      (metricDerivENormSupOn {q : DifferentialGeometry.Geometry.Neck.openCylinder B | q.val.2 ∈ Icc (-2 * A) (-A)} k h
        ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B))
        ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B)) +
      ENNReal.ofReal |η - 1|) := by
  obtain ⟨C, hC, hb⟩ := exists_insertedMetric_error_bound_of_lt A hA (-A) 0
    (le_refl 0) (by linarith) k
  refine ⟨C, hC, ?_⟩
  intro B hAB η hη h
  exact hb B hAB (by linarith) η hη h

theorem exists_insertedMetric_ball_error_bound (A : ℝ) (hA : 0 < A) (D : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (hAB : 2 * A < B), D + 1 < B → ∀ (η : ℝ) (hη : 0 < η)
      (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B)),
    metricDerivENormSupOn {x : insertionBall B | ‖(x : E3)‖ ≤ transitionEnd + D} k
      (insertedMetric hA hAB hη h) (metric.restrictOpen (insertionBall B))
      (metric.restrictOpen (insertionBall B)) ≤
    ENNReal.ofReal C *
      (metricDerivENormSupOn {q : DifferentialGeometry.Geometry.Neck.openCylinder B | q.val.2 ∈ Icc (-2 * A) D} k h
        ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B))
        ((roundCylinderMetric (E := E3) (n := 2)).restrictOpen (DifferentialGeometry.Geometry.Neck.openCylinder B)) +
      ENNReal.ofReal |η - 1|) := by
  simpa only [conformalRadius_cylindrical hD] using
    exists_insertedMetric_error_bound_of_lt A hA D (D + 1) (by linarith) (by linarith) k

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/InsertionNorm.lean ======
