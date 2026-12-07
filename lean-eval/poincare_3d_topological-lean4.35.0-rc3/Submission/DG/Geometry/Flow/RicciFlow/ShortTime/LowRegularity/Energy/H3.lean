-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/SecondOrderPerIndex.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderPerIndex.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/H3.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Energy.RemainderLadder
import Submission.DG.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ApplicationJetBound
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.ForcingTerms
import Submission.DG.Analysis.Estimates.ProductBounds
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.DeTurckEnergy
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.Energy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/SecondOrderPerIndex.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem operatorFieldApplicationPerIdxL2 (g₀ : SmoothRiemannianMetric I M) (b₀ s₀ q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (Λ : ℕ → ℝ),
        (∀ (i : ℕ) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g₀ b₀ (s₀ + i) x
            ((iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ).toSection x) ≤ Λ i ^ 2) →
        ‖iteratedCovGrad (I := I) g₀ 0 s₀ q
            (operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          C * ∑ i ∈ Finset.range (q + 1), Λ i ^ 2 *
            ∑ l ∈ Finset.range (q + 1 - i),
              ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2 := by
  refine ⟨operatorFieldApplicationGdiag (E := E) q, operatorFieldApplicationGdiag_nonneg (E := E) q, ?_⟩
  intro Φ W Λ hsup
  exact app_jet_sq_le (I := I) (M := M) g₀ b₀ s₀ q Φ W (fun i => Λ i ^ 2)
    (fun i _ => sq_nonneg (Λ i)) (fun i _ x => hsup i x)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem iteratedCovGradWinShift (g : SmoothRiemannianMetric I M) (r s m p : ℕ)
    (Ψ : SmoothCcTensor g r s) :
    (∑ l ∈ Finset.range (p + 1),
      ‖iteratedCovGrad (I := I) g r (s + m) l
        (iteratedCovGrad (I := I) g r s m Ψ)‖ ^ 2) ≤
      ∑ j ∈ Finset.range (p + m + 1),
        ‖iteratedCovGrad (I := I) g r s j Ψ‖ ^ 2 := by
  classical
  rw [show (∑ l ∈ Finset.range (p + 1),
        ‖iteratedCovGrad (I := I) g r (s + m) l
          (iteratedCovGrad (I := I) g r s m Ψ)‖ ^ 2) =
      ∑ l ∈ Finset.range (p + 1),
        ‖iteratedCovGrad (I := I) g r s (m + l) Ψ‖ ^ 2 from
    Finset.sum_congr rfl (fun l _ => by
      rw [DifferentialGeometry.Integral.Connection.iteratedCovGrad_norm_comp
        (I := I) (M := M) g r s m l Ψ])]
  set f : ℕ → ℝ := fun j => ‖iteratedCovGrad (I := I) g r s j Ψ‖ ^ 2 with hf_def
  have hinj : ∀ l₁ ∈ Finset.range (p + 1), ∀ l₂ ∈ Finset.range (p + 1),
      m + l₁ = m + l₂ → l₁ = l₂ := fun l₁ _ l₂ _ h => by omega
  have himg : (Finset.range (p + 1)).image (fun l => m + l) ⊆
      Finset.range (p + m + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨l, hl, rfl⟩ := hi
    rw [Finset.mem_range] at hl ⊢
    omega
  calc (∑ l ∈ Finset.range (p + 1), f (m + l))
      = ∑ j ∈ (Finset.range (p + 1)).image (fun l => m + l), f j :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (p + m + 1), f j :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)

theorem sqrtAdd2 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsq : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have hxx := Real.sq_sqrt hx
    have hyy := Real.sq_sqrt hy
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (by positivity)

theorem sqrtFinSum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine le_trans (sqrtAdd2 _ _ (hf a)
        (Finset.sum_nonneg (fun i _ => hf i))) ?_
      exact add_le_add le_rfl ih

private theorem c2SupJet (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Ks : ℕ → ℝ, (∀ i, 0 ≤ Ks i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g (2 + 2) (2 + i) x
            ((iteratedCovGrad (I := I) g (2 + 2) 2 i
              (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient).toSection x) ≤
          Ks i * (1 + ∑ j ∈ Finset.range (i + 3),
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨Kc, hKc_nn, htower⟩ := secondOrderCoefficient_jet_tower_sharp (I := I) (M := M) g g_bg
  choose Csh hCsh_nn hCsh using fun i : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g (2 + 2) (2 + i)
  refine ⟨fun i => Csh i ^ 2 * ∑ j ∈ Finset.range 3, Kc (i + j),
    fun i => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg (fun j _ => hKc_nn (i + j))), ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ i x
  set C₂ := (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
    (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient with hC₂
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 1),
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ_mono : ∀ {a b : ℕ}, a ≤ b → J a ≤ J b := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  have hwin : Module.finrank ℝ E / 2 + 2 = 3 := by rw [hDim]
  have hemb := hCsh i (iteratedCovGrad (I := I) g (2 + 2) 2 i C₂) x
  rw [hwin] at hemb
  refine hemb.trans ?_
  have hstep : ∀ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g (2 + 2) (2 + i) j
        (iteratedCovGrad (I := I) g (2 + 2) 2 i C₂)‖ ^ 2 ≤
        Kc (i + j) * (1 + J (i + 2)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [DifferentialGeometry.Integral.Connection.iteratedCovGrad_norm_comp
      (I := I) (M := M) g (2 + 2) 2 i j C₂]
    refine (htower T hT hδ0 hδ_le hδg hδZ (i + j)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKc_nn (i + j))
    have := hJ_mono (a := i + j) (b := i + 2) (by omega)
    linarith only [this]
  calc Csh i ^ 2 * ∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g (2 + 2) (2 + i) j
          (iteratedCovGrad (I := I) g (2 + 2) 2 i C₂)‖ ^ 2
      ≤ Csh i ^ 2 * ∑ j ∈ Finset.range 3, Kc (i + j) * (1 + J (i + 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (sq_nonneg _)
    _ = Csh i ^ 2 * (∑ j ∈ Finset.range 3, Kc (i + j)) * (1 + J (i + 2)) := by
        rw [← Finset.sum_mul]; ring

theorem secondOrderAction_perIndex_jet_bound (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Cq K : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {Cδ : ℝ}
        (hfib : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (2 + 2) 2 x
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient.toSection x) ≤
            Cδ ^ 2)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                (I := I) (M := M) T)‖ ^ 2 ≤
          Cq q * (Cδ ^ 2 * ∑ j ∈ Finset.range (q + 3),
              ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 +
            ∑ i ∈ Finset.Icc 1 q, K i *
              (1 + ∑ j ∈ Finset.range (i + 3),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
              ∑ j ∈ Finset.range (q - i + 3),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨Ks, hKs_nn, hsup⟩ := c2SupJet (I := I) (M := M) hDim g g_bg
  choose Cq hCq_nn hCq using fun q : ℕ => operatorFieldApplicationPerIdxL2 (I := I) (M := M) g (2 + 2) 2 q
  refine ⟨Cq, Ks, hCq_nn, hKs_nn, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ Cδ hfib q
  set A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
    (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ with hA
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 1),
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  set Λ : ℕ → ℝ := fun i =>
    if i = 0 then |Cδ| else Real.sqrt (Ks i * (1 + J (i + 2))) with hΛ
  have hΛsup : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g (2 + 2) (2 + i) x
        ((iteratedCovGrad (I := I) g (2 + 2) 2 i A.secondOrderCoefficient).toSection x) ≤ Λ i ^ 2 := by
    intro i x
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      have hΛ0 : Λ 0 ^ 2 = Cδ ^ 2 := by simp only [hΛ]; norm_num [sq_abs]
      rw [hΛ0]
      simpa only [iteratedCovGrad_zero] using hfib x
    · have hne : i ≠ 0 := by omega
      rw [hΛ]
      simp only [ite_eq_right hne]
      rw [Real.sq_sqrt (mul_nonneg (hKs_nn i) (by linarith only [hJ_nn (i + 2)]))]
      exact hsup T hT hδ0 hδ_le hδg hδZ i x
  have hshape : A.secondOrderAction (I := I) (M := M) T =
      operatorFieldApply (I := I) (M := M) g (2 + 2) 2 A.secondOrderCoefficient
        (iteratedCovGrad (I := I) g 0 2 2 T) := rfl
  rw [hshape]
  refine (hCq q A.secondOrderCoefficient (iteratedCovGrad (I := I) g 0 2 2 T) Λ hΛsup).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hCq_nn q)
  have hdata : ∀ i ∈ Finset.range (q + 1),
      (∑ l ∈ Finset.range (q + 1 - i),
        ‖iteratedCovGrad (I := I) g 0 (2 + 2) l
          (iteratedCovGrad (I := I) g 0 2 2 T)‖ ^ 2) ≤ J (q - i + 2) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hq : q + 1 - i = (q - i) + 1 := by omega
    rw [hq]
    simp only [hJ]
    exact iteratedCovGradWinShift (I := I) g 0 2 2 (q - i) T
  have hsplit : Finset.range (q + 1) = insert 0 (Finset.Icc 1 q) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 q := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  refine add_le_add ?_ ?_
  · have h0 : Λ 0 ^ 2 = Cδ ^ 2 := by simp only [hΛ]; norm_num [sq_abs]
    rw [h0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hd := hdata 0 (Finset.mem_range.mpr (by omega))
    simp only [hJ] at hd
    rw [show q - 0 + 2 + 1 = q + 3 from by omega] at hd
    exact hd
  · refine Finset.sum_le_sum (fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    have hne : i ≠ 0 := by omega
    have hΛi : Λ i ^ 2 = Ks i * (1 + J (i + 2)) := by
      simp only [hΛ, ite_eq_right hne]
      exact Real.sq_sqrt (mul_nonneg (hKs_nn i) (by linarith only [hJ_nn (i + 2)]))
    have hd := hdata i (Finset.mem_range.mpr (by omega))
    simp only [hJ] at hΛi hd
    rw [show i + 2 + 1 = i + 3 from by omega] at hΛi
    rw [show q - i + 2 + 1 = q - i + 3 from by omega] at hd
    rw [hΛi]
    refine mul_le_mul_of_nonneg_left hd ?_
    refine mul_nonneg (hKs_nn i) ?_
    have : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 3),
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith only [this]

theorem secondOrderAction_perIndex_linear_bound (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Cq K : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {Cδ : ℝ} (hCδ : 0 ≤ Cδ)
        (hfib : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (2 + 2) 2 x
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient.toSection x) ≤
            Cδ ^ 2)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                (I := I) (M := M) T)‖ ≤
          Cq q * (Cδ * Real.sqrt (∑ j ∈ Finset.range (q + 3),
              ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
            ∑ i ∈ Finset.Icc 1 q, K i *
              (1 + Real.sqrt (∑ j ∈ Finset.range (i + 3),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
              Real.sqrt (∑ j ∈ Finset.range (q - i + 3),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) := by
  classical
  obtain ⟨Cq, K, hCq_nn, hK_nn, hsq⟩ := secondOrderAction_perIndex_jet_bound (I := I) (M := M) hDim g g_bg
  refine ⟨fun q => Real.sqrt (Cq q), fun i => Real.sqrt (K i),
    fun q => Real.sqrt_nonneg _, fun i => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ Cδ hCδ hfib q
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 3),
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hterm_nn : ∀ i, 0 ≤ K i * (1 + J i) * J (q - i) := fun i =>
    mul_nonneg (mul_nonneg (hK_nn i) (by linarith only [hJ_nn i])) (hJ_nn (q - i))
  have hsum_nn : (0 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 q, K i * (1 + J i) * J (q - i) :=
    Finset.sum_nonneg (fun i _ => hterm_nn i)
  have hbase_nn : (0 : ℝ) ≤ Cδ ^ 2 * J q := mul_nonneg (sq_nonneg _) (hJ_nn q)
  have h : ‖iteratedCovGrad (I := I) g 0 2 q
      ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
          (I := I) (M := M) T)‖ ^ 2 ≤
      Cq q * (Cδ ^ 2 * J q +
        ∑ i ∈ Finset.Icc 1 q, K i * (1 + J i) * J (q - i)) :=
    hsq T hT hδ0 hδ_le hδg hδZ hfib q
  have hroot : ‖iteratedCovGrad (I := I) g 0 2 q
      ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction (I := I) (M := M) T)‖ ≤
      Real.sqrt (Cq q) * Real.sqrt (Cδ ^ 2 * J q +
        ∑ i ∈ Finset.Icc 1 q, K i * (1 + J i) * J (q - i)) := by
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (hCq_nn q)] at hs
    exact hs
  refine hroot.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine le_trans (sqrtAdd2 _ _ hbase_nn hsum_nn) ?_
  have hbase : Real.sqrt (Cδ ^ 2 * J q) = Cδ * Real.sqrt (J q) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCδ]
  rw [hbase]
  refine add_le_add le_rfl ?_
  refine le_trans (sqrtFinSum (Finset.Icc 1 q)
    (fun i => K i * (1 + J i) * J (q - i)) hterm_nn) ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h1 : Real.sqrt (K i * (1 + J i) * J (q - i)) =
      Real.sqrt (K i) * Real.sqrt (1 + J i) * Real.sqrt (J (q - i)) := by
    rw [Real.sqrt_mul (mul_nonneg (hK_nn i) (by linarith only [hJ_nn i])),
      Real.sqrt_mul (hK_nn i)]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hle : (1 : ℝ) + J i ≤ (1 + Real.sqrt (J i)) ^ 2 := by
    have := Real.sq_sqrt (hJ_nn i)
    nlinarith [Real.sqrt_nonneg (J i)]
  calc Real.sqrt (1 + J i)
      ≤ Real.sqrt ((1 + Real.sqrt (J i)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 1 + Real.sqrt (J i) := Real.sqrt_sq (by positivity)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/SecondOrderPerIndex.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderPerIndex.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem sumPairLe (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (a b : ℕ) :
    ∑ i ∈ ({a, b} : Finset ℕ), f i ≤ f a + f b := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · have hset : ({a, a} : Finset ℕ) = {a} := by simp
    rw [hset, Finset.sum_singleton]
    linarith only [hf a]
  · exact le_of_eq (Finset.sum_pair hab)

private theorem a1Term0Background (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ C K : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧ (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            (operatorFieldApply (I := I) (M := M) g 2 2
              (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).zeroOrderCoefficient T)‖ ^ 2 ≤
          C q * (∑ i ∈ Finset.range (q - 1), K i *
                (1 + ∑ j ∈ Finset.range 4,
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                (1 + ∑ j ∈ Finset.range (i + 4),
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                (∑ j ∈ Finset.range (q - i + 1),
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
              K (q - 1) *
                (1 + ∑ j ∈ Finset.range 4,
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                (1 + ∑ j ∈ Finset.range (q - 1 + 2),
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                (∑ j ∈ Finset.range 4,
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
              K q *
                (1 + ∑ j ∈ Finset.range 4,
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                (1 + ∑ j ∈ Finset.range (q + 2),
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                (∑ j ∈ Finset.range 3,
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) := by
  classical
  obtain ⟨K0t, K2t, hK0_nn, hK2_nn, htow⟩ :=
    zeroOrderCoefficient_jet_tower_quadratic_background (I := I) (M := M) hDim g g_bg
  choose Cs hCs_nn hCs using fun i : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g 2 (2 + i)
  obtain ⟨Cd0, hCd0_nn, hCd0⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g 0 2
  obtain ⟨Cd1, hCd1_nn, hCd1⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g 0 3
  have hwin : Module.finrank ℝ E / 2 + 2 = 3 := by rw [hDim]
  have hSp_nn : ∀ i : ℕ, (0 : ℝ) ≤
      ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p)) := fun i =>
    Finset.sum_nonneg (fun p _ => add_nonneg (hK0_nn _) (hK2_nn _))
  refine ⟨fun q => operatorFieldApplicationGdiag (E := E) q * (1 + (Cd0 ^ 2 + Cd1 ^ 2)),
    fun i => Cs i ^ 2 * (∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) +
      (K0t i + K2t i),
    fun q => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q) (by positivity),
    fun i => by
      have h1 : (0 : ℝ) ≤ Cs i ^ 2 *
          ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p)) :=
        mul_nonneg (sq_nonneg _) (hSp_nn i)
      have h2 := hK0_nn i
      have h3 := hK2_nn i
      linarith only [h1, h2, h3], ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ q
  set A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
    (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ with hA
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ_mono : ∀ {a b : ℕ}, a ≤ b → J a ≤ J b := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  set K : ℕ → ℝ := fun i => Cs i ^ 2 *
    (∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) +
      (K0t i + K2t i) with hK
  have hKb_le : ∀ i, Cs i ^ 2 *
      (∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) ≤ K i := by
    intro i
    have h := add_nonneg (hK0_nn i) (hK2_nn i)
    rw [hK]
    linarith only [h]
  have hKt_le : ∀ i, K0t i + K2t i ≤ K i := by
    intro i
    have h1 : (0 : ℝ) ≤ Cs i ^ 2 *
        ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p)) :=
      mul_nonneg (sq_nonneg _) (hSp_nn i)
    rw [hK]
    linarith only [h1]
  have hK_nn : ∀ i, 0 ≤ K i := fun i =>
    le_trans (add_nonneg (hK0_nn i) (hK2_nn i)) (hKt_le i)
  have hH3 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2) ≤ J 4 := by
    refine le_trans (le_of_eq ?_) (iteratedCovGradWinShift (I := I) (M := M) g 0 2 1 2 T)
    exact Finset.sum_congr rfl (fun l _ => by
      rw [DifferentialGeometry.Integral.Connection.iteratedCovGrad_norm_comp
        (I := I) (M := M) g 0 2 1 l T])
  have hcoeff : ∀ i : ℕ,
      ‖iteratedCovGrad (I := I) g 2 2 i A.zeroOrderCoefficient‖ ^ 2 ≤
        (K0t i + K2t i) * (1 + J 4) * (1 + J (i + 2)) := by
    intro i
    refine (htow T hT hδ0 hδ_le hδg hδZ i).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hJ_nn (i + 2)])
    have h1 : K2t i * (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2) ≤ K2t i * J 4 :=
      mul_le_mul_of_nonneg_left hH3 (hK2_nn i)
    have h2 : (0 : ℝ) ≤ K0t i * J 4 := mul_nonneg (hK0_nn i) (hJ_nn 4)
    have h3 : (K0t i + K2t i) * (1 + J 4) =
        K0t i + K0t i * J 4 + (K2t i + K2t i * J 4) := by ring
    have h4 : (0 : ℝ) ≤ K2t i := hK2_nn i
    linarith only [h1, h2, h3, h4]
  have hsup : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x
          ((iteratedCovGrad (I := I) g 2 2 i A.zeroOrderCoefficient).toSection x) ≤
        (Cs i ^ 2 * ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) *
          ((1 + J 4) * (1 + J (i + 4))) := by
    intro i x
    have hemb := hCs i (iteratedCovGrad (I := I) g 2 2 i A.zeroOrderCoefficient) x
    rw [hwin] at hemb
    refine hemb.trans ?_
    have hstep : ∀ p ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 2 (2 + i) p
            (iteratedCovGrad (I := I) g 2 2 i A.zeroOrderCoefficient)‖ ^ 2 ≤
          (K0t (i + p) + K2t (i + p)) * ((1 + J 4) * (1 + J (i + 4))) := by
      intro p hp
      rw [Finset.mem_range] at hp
      rw [DifferentialGeometry.Integral.Connection.iteratedCovGrad_norm_comp
        (I := I) (M := M) g 2 2 i p A.zeroOrderCoefficient]
      refine (hcoeff (i + p)).trans ?_
      have hmono : 1 + J (i + p + 2) ≤ 1 + J (i + 4) := by
        have h := hJ_mono (a := i + p + 2) (b := i + 4) (by omega)
        linarith only [h]
      have hnn : (0 : ℝ) ≤ (K0t (i + p) + K2t (i + p)) * (1 + J 4) :=
        mul_nonneg (add_nonneg (hK0_nn _) (hK2_nn _))
          (by linarith only [hJ_nn 4])
      calc (K0t (i + p) + K2t (i + p)) * (1 + J 4) * (1 + J (i + p + 2))
          ≤ (K0t (i + p) + K2t (i + p)) * (1 + J 4) * (1 + J (i + 4)) :=
            mul_le_mul_of_nonneg_left hmono hnn
        _ = (K0t (i + p) + K2t (i + p)) * ((1 + J 4) * (1 + J (i + 4))) := by
            ring
    calc Cs i ^ 2 * ∑ p ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 2 (2 + i) p
            (iteratedCovGrad (I := I) g 2 2 i A.zeroOrderCoefficient)‖ ^ 2
        ≤ Cs i ^ 2 * ∑ p ∈ Finset.range 3,
            (K0t (i + p) + K2t (i + p)) * ((1 + J 4) * (1 + J (i + 4))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (sq_nonneg _)
      _ = (Cs i ^ 2 * ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) *
            ((1 + J 4) * (1 + J (i + 4))) := by
          rw [← Finset.sum_mul]; ring
  have hCd2_nn : (0 : ℝ) ≤ Cd0 ^ 2 + Cd1 ^ 2 := by positivity
  have hdata0 : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x (T.toSection x) ≤
        Cd0 ^ 2 * J 3 := by
    intro x
    have h := hCd0 T x
    rw [hwin] at h
    exact h
  have hdata1 : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) ≤
        Cd1 ^ 2 * J 4 := by
    intro x
    have h := hCd1 (iteratedCovGrad (I := I) g 0 2 1 T) x
    rw [hwin] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left
      (iteratedCovGradWinShift (I := I) (M := M) g 0 2 1 2 T) (sq_nonneg _)
  have hsub : Finset.range (q - 1) ⊆ Finset.range (q + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have hEng := app_jet_sq_split (I := I) (M := M) g 2 2 q A.zeroOrderCoefficient T
    (Finset.range (q - 1)) hsub
    (fun i => (Cs i ^ 2 * ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) *
      ((1 + J 4) * (1 + J (i + 4))))
    (fun i => (Cd0 ^ 2 + Cd1 ^ 2) * J (q + 3 - i))
    (fun i _ x => hsup i x)
    (fun i hi x => by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
      have h0 : riemannianFiberNormSq (I := I) (M := M) g 0 (2 + 0) x
          ((iteratedCovGrad (I := I) g 0 2 0 T).toSection x) ≤
            Cd0 ^ 2 * J 3 := by
        simpa only [Nat.add_zero, iteratedCovGrad_zero] using hdata0 x
      by_cases hlt : i < q
      · rw [show q + 1 - i = 2 from by omega, show q + 3 - i = 4 from by omega,
          Finset.sum_range_succ, Finset.sum_range_one]
        have h1 : riemannianFiberNormSq (I := I) (M := M) g 0 (2 + 1) x
            ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) ≤
              Cd1 ^ 2 * J 4 := hdata1 x
        have h34 : J 3 ≤ J 4 := hJ_mono (by omega)
        nlinarith only [h0, h1, h34, sq_nonneg Cd0]
      · rw [show q + 1 - i = 1 from by omega, show q + 3 - i = 3 from by omega,
          Finset.sum_range_one]
        have hc1 : (0 : ℝ) ≤ Cd1 ^ 2 * J 3 :=
          mul_nonneg (sq_nonneg _) (hJ_nn 3)
        nlinarith only [h0, hc1])
  refine hEng.trans ?_
  have hsdiff : Finset.range (q + 1) \ Finset.range (q - 1) = {q - 1, q} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  rw [hsdiff]
  have hPair := sumPairLe
    (fun i => (Cd0 ^ 2 + Cd1 ^ 2) * J (q + 3 - i) *
      ‖iteratedCovGrad (I := I) g 2 2 i A.zeroOrderCoefficient‖ ^ 2)
    (fun i => mul_nonneg (mul_nonneg hCd2_nn (hJ_nn _)) (sq_nonneg _)) (q - 1) q
  have hSum : (∑ i ∈ Finset.range (q - 1),
      (Cs i ^ 2 * ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) *
        ((1 + J 4) * (1 + J (i + 4))) *
        ∑ l ∈ Finset.range (q + 1 - i),
          ‖iteratedCovGrad (I := I) g 0 2 l T‖ ^ 2) ≤
      (1 + (Cd0 ^ 2 + Cd1 ^ 2)) * ∑ i ∈ Finset.range (q - 1),
        K i * (1 + J 4) * (1 + J (i + 4)) * J (q - i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [show q + 1 - i = q - i + 1 from by omega]
    have hP : (0 : ℝ) ≤ (1 + J 4) * (1 + J (i + 4)) * J (q - i + 1) :=
      mul_nonneg (mul_nonneg (by linarith only [hJ_nn 4])
        (by linarith only [hJ_nn (i + 4)])) (hJ_nn _)
    have hnn : (0 : ℝ) ≤ K i * ((1 + J 4) * (1 + J (i + 4)) * J (q - i + 1)) :=
      mul_nonneg (hK_nn i) hP
    calc (Cs i ^ 2 * ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) *
          ((1 + J 4) * (1 + J (i + 4))) * J (q - i + 1)
        = (Cs i ^ 2 * ∑ p ∈ Finset.range 3, (K0t (i + p) + K2t (i + p))) *
            ((1 + J 4) * (1 + J (i + 4)) * J (q - i + 1)) := by ring
      _ ≤ K i * ((1 + J 4) * (1 + J (i + 4)) * J (q - i + 1)) :=
          mul_le_mul_of_nonneg_right (hKb_le i) hP
      _ ≤ (1 + (Cd0 ^ 2 + Cd1 ^ 2)) *
            (K i * ((1 + J 4) * (1 + J (i + 4)) * J (q - i + 1))) :=
          le_mul_of_one_le_left hnn (by linarith only [hCd2_nn])
      _ = (1 + (Cd0 ^ 2 + Cd1 ^ 2)) *
            (K i * (1 + J 4) * (1 + J (i + 4)) * J (q - i + 1)) := by ring
  have hMid : (Cd0 ^ 2 + Cd1 ^ 2) * J (q + 3 - (q - 1)) *
        ‖iteratedCovGrad (I := I) g 2 2 (q - 1) A.zeroOrderCoefficient‖ ^ 2 ≤
      (1 + (Cd0 ^ 2 + Cd1 ^ 2)) *
        (K (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) * J 4) := by
    have hfac : (0 : ℝ) ≤ (1 + J 4) * (1 + J (q - 1 + 2)) :=
      mul_nonneg (by linarith only [hJ_nn 4])
        (by linarith only [hJ_nn (q - 1 + 2)])
    have hcq : ‖iteratedCovGrad (I := I) g 2 2 (q - 1) A.zeroOrderCoefficient‖ ^ 2 ≤
        K (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) := by
      refine (hcoeff (q - 1)).trans ?_
      calc (K0t (q - 1) + K2t (q - 1)) * (1 + J 4) * (1 + J (q - 1 + 2))
          = (K0t (q - 1) + K2t (q - 1)) * ((1 + J 4) * (1 + J (q - 1 + 2))) := by
            ring
        _ ≤ K (q - 1) * ((1 + J 4) * (1 + J (q - 1 + 2))) :=
            mul_le_mul_of_nonneg_right (hKt_le (q - 1)) hfac
        _ = K (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) := by ring
    have hnn : (0 : ℝ) ≤
        K (q - 1) * ((1 + J 4) * (1 + J (q - 1 + 2)) * J 4) :=
      mul_nonneg (hK_nn (q - 1)) (mul_nonneg hfac (hJ_nn 4))
    calc (Cd0 ^ 2 + Cd1 ^ 2) * J (q + 3 - (q - 1)) *
          ‖iteratedCovGrad (I := I) g 2 2 (q - 1) A.zeroOrderCoefficient‖ ^ 2
        ≤ (Cd0 ^ 2 + Cd1 ^ 2) * J 4 *
            ‖iteratedCovGrad (I := I) g 2 2 (q - 1) A.zeroOrderCoefficient‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hJ_mono (by omega)) hCd2_nn)
            (sq_nonneg _)
      _ ≤ (Cd0 ^ 2 + Cd1 ^ 2) * J 4 *
            (K (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2))) :=
          mul_le_mul_of_nonneg_left hcq (mul_nonneg hCd2_nn (hJ_nn 4))
      _ = (Cd0 ^ 2 + Cd1 ^ 2) *
            (K (q - 1) * ((1 + J 4) * (1 + J (q - 1 + 2)) * J 4)) := by ring
      _ ≤ (1 + (Cd0 ^ 2 + Cd1 ^ 2)) *
            (K (q - 1) * ((1 + J 4) * (1 + J (q - 1 + 2)) * J 4)) :=
          mul_le_mul_of_nonneg_right (by linarith only []) hnn
      _ = (1 + (Cd0 ^ 2 + Cd1 ^ 2)) *
            (K (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) * J 4) := by ring
  have hTop : (Cd0 ^ 2 + Cd1 ^ 2) * J (q + 3 - q) *
        ‖iteratedCovGrad (I := I) g 2 2 q A.zeroOrderCoefficient‖ ^ 2 ≤
      (1 + (Cd0 ^ 2 + Cd1 ^ 2)) * (K q * (1 + J 4) * (1 + J (q + 2)) * J 3) := by
    rw [show q + 3 - q = 3 from by omega]
    have hfac : (0 : ℝ) ≤ (1 + J 4) * (1 + J (q + 2)) :=
      mul_nonneg (by linarith only [hJ_nn 4]) (by linarith only [hJ_nn (q + 2)])
    have hcq : ‖iteratedCovGrad (I := I) g 2 2 q A.zeroOrderCoefficient‖ ^ 2 ≤
        K q * (1 + J 4) * (1 + J (q + 2)) := by
      refine (hcoeff q).trans ?_
      calc (K0t q + K2t q) * (1 + J 4) * (1 + J (q + 2))
          = (K0t q + K2t q) * ((1 + J 4) * (1 + J (q + 2))) := by ring
        _ ≤ K q * ((1 + J 4) * (1 + J (q + 2))) :=
            mul_le_mul_of_nonneg_right (hKt_le q) hfac
        _ = K q * (1 + J 4) * (1 + J (q + 2)) := by ring
    have hnn : (0 : ℝ) ≤ K q * ((1 + J 4) * (1 + J (q + 2)) * J 3) :=
      mul_nonneg (hK_nn q) (mul_nonneg hfac (hJ_nn 3))
    calc (Cd0 ^ 2 + Cd1 ^ 2) * J 3 *
          ‖iteratedCovGrad (I := I) g 2 2 q A.zeroOrderCoefficient‖ ^ 2
        ≤ (Cd0 ^ 2 + Cd1 ^ 2) * J 3 * (K q * (1 + J 4) * (1 + J (q + 2))) :=
          mul_le_mul_of_nonneg_left hcq (mul_nonneg hCd2_nn (hJ_nn 3))
      _ = (Cd0 ^ 2 + Cd1 ^ 2) * (K q * ((1 + J 4) * (1 + J (q + 2)) * J 3)) := by
          ring
      _ ≤ (1 + (Cd0 ^ 2 + Cd1 ^ 2)) *
            (K q * ((1 + J 4) * (1 + J (q + 2)) * J 3)) :=
          mul_le_mul_of_nonneg_right (by linarith only []) hnn
      _ = (1 + (Cd0 ^ 2 + Cd1 ^ 2)) *
            (K q * (1 + J 4) * (1 + J (q + 2)) * J 3) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add hSum (hPair.trans (add_le_add hMid hTop)))
    (operatorFieldApplicationGdiag_nonneg (E := E) q)) (le_of_eq ?_)
  ring

private theorem a1Term1Background (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ C K : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧ (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            (operatorFieldApply (I := I) (M := M) g 3 2
              (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderCoefficient
              (iteratedCovGrad (I := I) g 0 2 1 T))‖ ^ 2 ≤
          C q * (∑ i ∈ Finset.range q, K i *
                (1 + ∑ j ∈ Finset.range (i + 4),
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                (∑ j ∈ Finset.range (q - i + 2),
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
              K q *
                (1 + ∑ j ∈ Finset.range (q + 2),
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                (∑ j ∈ Finset.range 4,
                  ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) := by
  classical
  obtain ⟨Kc, hKc_nn, htow⟩ := firstOrderCoefficient_jet_tower_quadratic_background (I := I) (M := M) g g_bg
  choose Cs hCs_nn hCs using fun i : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g 3 (2 + i)
  obtain ⟨Cd, hCd_nn, hCd⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g 0 3
  have hwin : Module.finrank ℝ E / 2 + 2 = 3 := by rw [hDim]
  have hSp_nn : ∀ i : ℕ, (0 : ℝ) ≤ ∑ p ∈ Finset.range 3, Kc (i + p) := fun i =>
    Finset.sum_nonneg (fun p _ => hKc_nn _)
  refine ⟨fun q => operatorFieldApplicationGdiag (E := E) q * (1 + Cd ^ 2),
    fun i => Cs i ^ 2 * (∑ p ∈ Finset.range 3, Kc (i + p)) + Kc i,
    fun q => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q) (by positivity),
    fun i => by
      have h1 : (0 : ℝ) ≤ Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p) :=
        mul_nonneg (sq_nonneg _) (hSp_nn i)
      linarith only [h1, hKc_nn i], ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ q
  set A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
    (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ with hA
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ_mono : ∀ {a b : ℕ}, a ≤ b → J a ≤ J b := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  set K : ℕ → ℝ := fun i =>
    Cs i ^ 2 * (∑ p ∈ Finset.range 3, Kc (i + p)) + Kc i with hK
  have hKb_le : ∀ i, Cs i ^ 2 * (∑ p ∈ Finset.range 3, Kc (i + p)) ≤ K i := by
    intro i
    rw [hK]
    linarith only [hKc_nn i]
  have hKt_le : ∀ i, Kc i ≤ K i := by
    intro i
    have h1 : (0 : ℝ) ≤ Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p) :=
      mul_nonneg (sq_nonneg _) (hSp_nn i)
    rw [hK]
    linarith only [h1]
  have hK_nn : ∀ i, 0 ≤ K i := fun i => le_trans (hKc_nn i) (hKt_le i)
  have hcoeff : ∀ i : ℕ,
      ‖iteratedCovGrad (I := I) g 3 2 i A.firstOrderCoefficient‖ ^ 2 ≤ Kc i * (1 + J (i + 2)) :=
    fun i => htow T hT hδ0 hδ_le hδg hδZ i
  have hshift : ∀ n : ℕ,
      (∑ p ∈ Finset.range (n + 1),
        ‖iteratedCovGrad (I := I) g 0 3 p
          (iteratedCovGrad (I := I) g 0 2 1 T)‖ ^ 2) ≤ J (n + 2) :=
    fun n => iteratedCovGradWinShift (I := I) (M := M) g 0 2 1 n T
  have hsup : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 3 (2 + i) x
          ((iteratedCovGrad (I := I) g 3 2 i A.firstOrderCoefficient).toSection x) ≤
        (Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p)) * (1 + J (i + 4)) := by
    intro i x
    have hemb := hCs i (iteratedCovGrad (I := I) g 3 2 i A.firstOrderCoefficient) x
    rw [hwin] at hemb
    refine hemb.trans ?_
    have hstep : ∀ p ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 3 (2 + i) p
            (iteratedCovGrad (I := I) g 3 2 i A.firstOrderCoefficient)‖ ^ 2 ≤
          Kc (i + p) * (1 + J (i + 4)) := by
      intro p hp
      rw [Finset.mem_range] at hp
      rw [DifferentialGeometry.Integral.Connection.iteratedCovGrad_norm_comp
        (I := I) (M := M) g 3 2 i p A.firstOrderCoefficient]
      refine (hcoeff (i + p)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKc_nn _)
      have h := hJ_mono (a := i + p + 2) (b := i + 4) (by omega)
      linarith only [h]
    calc Cs i ^ 2 * ∑ p ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 3 (2 + i) p
            (iteratedCovGrad (I := I) g 3 2 i A.firstOrderCoefficient)‖ ^ 2
        ≤ Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p) * (1 + J (i + 4)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (sq_nonneg _)
      _ = (Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p)) * (1 + J (i + 4)) := by
          rw [← Finset.sum_mul]; ring
  have hdata : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) ≤
        Cd ^ 2 * J 4 := by
    intro x
    have h := hCd (iteratedCovGrad (I := I) g 0 2 1 T) x
    rw [hwin] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (hshift 2) (sq_nonneg _)
  have hsub : Finset.range q ⊆ Finset.range (q + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have hEng := app_jet_sq_split (I := I) (M := M) g 3 2 q A.firstOrderCoefficient
    (iteratedCovGrad (I := I) g 0 2 1 T) (Finset.range q) hsub
    (fun i => (Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p)) * (1 + J (i + 4)))
    (fun _ => Cd ^ 2 * J 4)
    (fun i _ x => hsup i x)
    (fun i hi x => by
      have hiq : q + 1 - i = 1 := by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
        omega
      rw [hiq, Finset.sum_range_one]
      simpa only [Nat.add_zero, iteratedCovGrad_zero] using hdata x)
  refine hEng.trans ?_
  have hsdiff : Finset.range (q + 1) \ Finset.range q = {q} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hsdiff, Finset.sum_singleton]
  have hSum : (∑ i ∈ Finset.range q,
      (Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p)) * (1 + J (i + 4)) *
        ∑ l ∈ Finset.range (q + 1 - i),
          ‖iteratedCovGrad (I := I) g 0 3 l
            (iteratedCovGrad (I := I) g 0 2 1 T)‖ ^ 2) ≤
      (1 + Cd ^ 2) * ∑ i ∈ Finset.range q,
        K i * (1 + J (i + 4)) * J (q - i + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hwindow : (∑ l ∈ Finset.range (q + 1 - i),
        ‖iteratedCovGrad (I := I) g 0 3 l
          (iteratedCovGrad (I := I) g 0 2 1 T)‖ ^ 2) ≤ J (q - i + 2) := by
      have h := hshift (q - i)
      rw [show q - i + 1 = q + 1 - i from by omega] at h
      exact h
    have hBnn : (0 : ℝ) ≤
        (Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p)) * (1 + J (i + 4)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (hSp_nn i))
        (by linarith only [hJ_nn (i + 4)])
    have hP : (0 : ℝ) ≤ (1 + J (i + 4)) * J (q - i + 2) :=
      mul_nonneg (by linarith only [hJ_nn (i + 4)]) (hJ_nn _)
    have hnn : (0 : ℝ) ≤ K i * ((1 + J (i + 4)) * J (q - i + 2)) :=
      mul_nonneg (hK_nn i) hP
    calc (Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p)) * (1 + J (i + 4)) *
          ∑ l ∈ Finset.range (q + 1 - i),
            ‖iteratedCovGrad (I := I) g 0 3 l
              (iteratedCovGrad (I := I) g 0 2 1 T)‖ ^ 2
        ≤ (Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p)) * (1 + J (i + 4)) *
            J (q - i + 2) := mul_le_mul_of_nonneg_left hwindow hBnn
      _ = (Cs i ^ 2 * ∑ p ∈ Finset.range 3, Kc (i + p)) *
            ((1 + J (i + 4)) * J (q - i + 2)) := by ring
      _ ≤ K i * ((1 + J (i + 4)) * J (q - i + 2)) :=
          mul_le_mul_of_nonneg_right (hKb_le i) hP
      _ ≤ (1 + Cd ^ 2) * (K i * ((1 + J (i + 4)) * J (q - i + 2))) := by
          nlinarith only [hnn, sq_nonneg Cd]
      _ = (1 + Cd ^ 2) * (K i * (1 + J (i + 4)) * J (q - i + 2)) := by ring
  have hTop : Cd ^ 2 * J 4 * ‖iteratedCovGrad (I := I) g 3 2 q A.firstOrderCoefficient‖ ^ 2 ≤
      (1 + Cd ^ 2) * (K q * (1 + J (q + 2)) * J 4) := by
    have hfac : (0 : ℝ) ≤ 1 + J (q + 2) := by linarith only [hJ_nn (q + 2)]
    have hcq : ‖iteratedCovGrad (I := I) g 3 2 q A.firstOrderCoefficient‖ ^ 2 ≤
        K q * (1 + J (q + 2)) :=
      (hcoeff q).trans (mul_le_mul_of_nonneg_right (hKt_le q) hfac)
    have hnn : (0 : ℝ) ≤ K q * ((1 + J (q + 2)) * J 4) :=
      mul_nonneg (hK_nn q) (mul_nonneg hfac (hJ_nn 4))
    calc Cd ^ 2 * J 4 * ‖iteratedCovGrad (I := I) g 3 2 q A.firstOrderCoefficient‖ ^ 2
        ≤ Cd ^ 2 * J 4 * (K q * (1 + J (q + 2))) :=
          mul_le_mul_of_nonneg_left hcq (mul_nonneg (sq_nonneg _) (hJ_nn 4))
      _ = Cd ^ 2 * (K q * ((1 + J (q + 2)) * J 4)) := by ring
      _ ≤ (1 + Cd ^ 2) * (K q * ((1 + J (q + 2)) * J 4)) := by
          nlinarith only [hnn, sq_nonneg Cd]
      _ = (1 + Cd ^ 2) * (K q * (1 + J (q + 2)) * J 4) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hSum hTop)
    (operatorFieldApplicationGdiag_nonneg (E := E) q)) (le_of_eq ?_)
  ring

private theorem sqAddLe {a b s : ℝ} (h0 : 0 ≤ s) (h : s ≤ a + b) :
    s ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [mul_self_le_mul_self h0 h, sq_nonneg (a - b)]

private theorem combine2 {a b c d u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : a ≤ c * u) (h2 : b ≤ d * v) :
    2 * a + 2 * b ≤ 2 * (c + d) * (u + v) := by
  nlinarith [mul_nonneg hc hv, mul_nonneg hd hu]

theorem firstOrderAction_perIndex_jet_bound_background (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Cq K0 K1 : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ (∀ i, 0 ≤ K0 i) ∧ (∀ i, 0 ≤ K1 i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
                (I := I) (M := M) T)‖ ^ 2 ≤
          Cq q * ((∑ i ∈ Finset.range (q - 1), K0 i *
                  (1 + ∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (1 + ∑ j ∈ Finset.range (i + 4),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range (q - i + 1),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K0 (q - 1) *
                  (1 + ∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (1 + ∑ j ∈ Finset.range (q - 1 + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K0 q *
                  (1 + ∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (1 + ∑ j ∈ Finset.range (q + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range 3,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) +
            (∑ i ∈ Finset.range q, K1 i *
                  (1 + ∑ j ∈ Finset.range (i + 4),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range (q - i + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K1 q *
                  (1 + ∑ j ∈ Finset.range (q + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2))) := by
  classical
  obtain ⟨C0, K0, hC0_nn, hK0_nn, harm0⟩ :=
    a1Term0Background (I := I) (M := M) hDim g g_bg
  obtain ⟨C1, K1, hC1_nn, hK1_nn, harm1⟩ :=
    a1Term1Background (I := I) (M := M) hDim g g_bg
  refine ⟨fun q => 2 * (C0 q + C1 q), K0, K1,
    fun q => by linarith only [hC0_nn q, hC1_nn q], hK0_nn, hK1_nn, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ q
  set A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
    (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ with hA
  have hJ_nn : ∀ n : ℕ, (0 : ℝ) ≤ ∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hshape : A.firstOrderAction (I := I) (M := M) T =
      operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient T +
        operatorFieldApply (I := I) (M := M) g 3 2 A.firstOrderCoefficient
          (iteratedCovGrad (I := I) g 0 2 1 T) := rfl
  rw [hshape, iteratedCovGrad_add]
  refine le_trans (sqAddLe (norm_nonneg _) (norm_add_le _ _)) ?_
  refine combine2 ?_ ?_ (hC0_nn q) (hC1_nn q)
    (harm0 T hT hδ0 hδ_le hδg hδZ q) (harm1 T hT hδ0 hδ_le hδg hδZ q)
  · refine add_nonneg (add_nonneg (Finset.sum_nonneg (fun i _ => ?_)) ?_) ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hK0_nn i)
        (by linarith only [hJ_nn 4])) (by linarith only [hJ_nn (i + 4)]))
        (hJ_nn _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hK0_nn (q - 1))
        (by linarith only [hJ_nn 4])) (by linarith only [hJ_nn (q - 1 + 2)]))
        (hJ_nn _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hK0_nn q)
        (by linarith only [hJ_nn 4])) (by linarith only [hJ_nn (q + 2)]))
        (hJ_nn _)
  · refine add_nonneg (Finset.sum_nonneg (fun i _ => ?_)) ?_
    · exact mul_nonneg (mul_nonneg (hK1_nn i)
        (by linarith only [hJ_nn (i + 4)])) (hJ_nn _)
    · exact mul_nonneg (mul_nonneg (hK1_nn q)
        (by linarith only [hJ_nn (q + 2)])) (hJ_nn _)

theorem firstOrderAction_perIndex_jet_bound (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ Cq K0 K1 : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ (∀ i, 0 ≤ K0 i) ∧ (∀ i, 0 ≤ K1 i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            ((lowerScaleActionCoefficients (I := I) (M := M) g g T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
                (I := I) (M := M) T)‖ ^ 2 ≤
          Cq q * ((∑ i ∈ Finset.range (q - 1), K0 i *
                  (1 + ∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (1 + ∑ j ∈ Finset.range (i + 4),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range (q - i + 1),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K0 (q - 1) *
                  (1 + ∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (1 + ∑ j ∈ Finset.range (q - 1 + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K0 q *
                  (1 + ∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (1 + ∑ j ∈ Finset.range (q + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range 3,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) +
            (∑ i ∈ Finset.range q, K1 i *
                  (1 + ∑ j ∈ Finset.range (i + 4),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range (q - i + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K1 q *
                  (1 + ∑ j ∈ Finset.range (q + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
                  (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2))) :=
  firstOrderAction_perIndex_jet_bound_background (I := I) (M := M) hDim g g

private theorem sqrtOnePlus (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
  have hle : (1 : ℝ) + x ≤ (1 + Real.sqrt x) ^ 2 := by
    have := Real.sq_sqrt hx
    nlinarith [Real.sqrt_nonneg x]
  calc Real.sqrt (1 + x) ≤ Real.sqrt ((1 + Real.sqrt x) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = 1 + Real.sqrt x := Real.sqrt_sq (by positivity)

theorem firstOrderAction_perIndex_linear_bound_background (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Cq K0 K1 : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ (∀ i, 0 ≤ K0 i) ∧ (∀ i, 0 ≤ K1 i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
                (I := I) (M := M) T)‖ ≤
          Cq q * ((∑ i ∈ Finset.range (q - 1), K0 i *
                  (1 + Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (i + 4),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range (q - i + 1),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K0 (q - 1) *
                  (1 + Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (q - 1 + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K0 q *
                  (1 + Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (q + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range 3,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) +
            (∑ i ∈ Finset.range q, K1 i *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (i + 4),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range (q - i + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K1 q *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (q + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2))) := by
  classical
  obtain ⟨Cq, K0, K1, hCq_nn, hK0_nn, hK1_nn, hsq⟩ :=
    firstOrderAction_perIndex_jet_bound_background (I := I) (M := M) hDim g g_bg
  refine ⟨fun q => Real.sqrt (Cq q), fun i => Real.sqrt (K0 i),
    fun i => Real.sqrt (K1 i), fun q => Real.sqrt_nonneg _,
    fun i => Real.sqrt_nonneg _, fun i => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ q
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hterm0 : ∀ i : ℕ,
      0 ≤ K0 i * (1 + J 4) * (1 + J (i + 4)) * J (q - i + 1) := fun i =>
    mul_nonneg (mul_nonneg (mul_nonneg (hK0_nn i)
      (by linarith only [hJ_nn 4])) (by linarith only [hJ_nn (i + 4)]))
      (hJ_nn _)
  have hmid0 : (0 : ℝ) ≤ K0 (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) * J 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hK0_nn (q - 1))
      (by linarith only [hJ_nn 4])) (by linarith only [hJ_nn (q - 1 + 2)]))
      (hJ_nn _)
  have htop0 : (0 : ℝ) ≤ K0 q * (1 + J 4) * (1 + J (q + 2)) * J 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hK0_nn q)
      (by linarith only [hJ_nn 4])) (by linarith only [hJ_nn (q + 2)]))
      (hJ_nn _)
  have hterm1 : ∀ i : ℕ,
      0 ≤ K1 i * (1 + J (i + 4)) * J (q - i + 2) := fun i =>
    mul_nonneg (mul_nonneg (hK1_nn i) (by linarith only [hJ_nn (i + 4)]))
      (hJ_nn _)
  have htop1 : (0 : ℝ) ≤ K1 q * (1 + J (q + 2)) * J 4 :=
    mul_nonneg (mul_nonneg (hK1_nn q) (by linarith only [hJ_nn (q + 2)]))
      (hJ_nn _)
  have hS0_nn : (0 : ℝ) ≤ ∑ i ∈ Finset.range (q - 1),
      K0 i * (1 + J 4) * (1 + J (i + 4)) * J (q - i + 1) :=
    Finset.sum_nonneg (fun i _ => hterm0 i)
  have hS1_nn : (0 : ℝ) ≤ ∑ i ∈ Finset.range q,
      K1 i * (1 + J (i + 4)) * J (q - i + 2) :=
    Finset.sum_nonneg (fun i _ => hterm1 i)
  have hSM0_nn : (0 : ℝ) ≤ (∑ i ∈ Finset.range (q - 1),
      K0 i * (1 + J 4) * (1 + J (i + 4)) * J (q - i + 1)) +
      K0 (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) * J 4 :=
    add_nonneg hS0_nn hmid0
  have hA0_nn : (0 : ℝ) ≤ ((∑ i ∈ Finset.range (q - 1),
      K0 i * (1 + J 4) * (1 + J (i + 4)) * J (q - i + 1)) +
      K0 (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) * J 4) +
      K0 q * (1 + J 4) * (1 + J (q + 2)) * J 3 := add_nonneg hSM0_nn htop0
  have hA1_nn : (0 : ℝ) ≤ (∑ i ∈ Finset.range q,
      K1 i * (1 + J (i + 4)) * J (q - i + 2)) +
      K1 q * (1 + J (q + 2)) * J 4 := add_nonneg hS1_nn htop1
  have h := hsq T hT hδ0 hδ_le hδg hδZ q
  have hroot : ‖iteratedCovGrad (I := I) g 0 2 q
      ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
          (I := I) (M := M) T)‖ ≤
      Real.sqrt (Cq q) * Real.sqrt
        ((((∑ i ∈ Finset.range (q - 1),
              K0 i * (1 + J 4) * (1 + J (i + 4)) * J (q - i + 1)) +
              K0 (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) * J 4) +
            K0 q * (1 + J 4) * (1 + J (q + 2)) * J 3) +
          ((∑ i ∈ Finset.range q,
              K1 i * (1 + J (i + 4)) * J (q - i + 2)) +
            K1 q * (1 + J (q + 2)) * J 4)) := by
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (hCq_nn q)] at hs
    exact hs
  refine hroot.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine le_trans (sqrtAdd2 _ _ hA0_nn hA1_nn) ?_
  refine add_le_add ?_ ?_
  · refine le_trans (sqrtAdd2 _ _ hSM0_nn htop0) ?_
    refine add_le_add (le_trans (sqrtAdd2 _ _ hS0_nn hmid0) ?_) ?_
    · refine add_le_add ?_ ?_
      · refine le_trans (sqrtFinSum (Finset.range (q - 1)) _ hterm0) ?_
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 : Real.sqrt (K0 i * (1 + J 4) * (1 + J (i + 4)) *
              J (q - i + 1)) =
            Real.sqrt (K0 i) * Real.sqrt (1 + J 4) *
              Real.sqrt (1 + J (i + 4)) * Real.sqrt (J (q - i + 1)) := by
          rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (hK0_nn i)
              (by linarith only [hJ_nn 4])) (by linarith only [hJ_nn (i + 4)])),
            Real.sqrt_mul (mul_nonneg (hK0_nn i)
              (by linarith only [hJ_nn 4])),
            Real.sqrt_mul (hK0_nn i)]
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        refine mul_le_mul ?_ (sqrtOnePlus _ (hJ_nn (i + 4)))
          (Real.sqrt_nonneg _) ?_
        · exact mul_le_mul_of_nonneg_left (sqrtOnePlus _ (hJ_nn 4))
            (Real.sqrt_nonneg _)
        · exact mul_nonneg (Real.sqrt_nonneg _)
            (by linarith only [Real.sqrt_nonneg (J 4)])
      · have h1 : Real.sqrt (K0 (q - 1) * (1 + J 4) * (1 + J (q - 1 + 2)) *
              J 4) =
            Real.sqrt (K0 (q - 1)) * Real.sqrt (1 + J 4) *
              Real.sqrt (1 + J (q - 1 + 2)) * Real.sqrt (J 4) := by
          rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (hK0_nn (q - 1))
              (by linarith only [hJ_nn 4]))
              (by linarith only [hJ_nn (q - 1 + 2)])),
            Real.sqrt_mul (mul_nonneg (hK0_nn (q - 1))
              (by linarith only [hJ_nn 4])),
            Real.sqrt_mul (hK0_nn (q - 1))]
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        refine mul_le_mul ?_ (sqrtOnePlus _ (hJ_nn (q - 1 + 2)))
          (Real.sqrt_nonneg _) ?_
        · exact mul_le_mul_of_nonneg_left (sqrtOnePlus _ (hJ_nn 4))
            (Real.sqrt_nonneg _)
        · exact mul_nonneg (Real.sqrt_nonneg _)
            (by linarith only [Real.sqrt_nonneg (J 4)])
    · have h1 : Real.sqrt (K0 q * (1 + J 4) * (1 + J (q + 2)) * J 3) =
          Real.sqrt (K0 q) * Real.sqrt (1 + J 4) *
            Real.sqrt (1 + J (q + 2)) * Real.sqrt (J 3) := by
        rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (hK0_nn q)
            (by linarith only [hJ_nn 4])) (by linarith only [hJ_nn (q + 2)])),
          Real.sqrt_mul (mul_nonneg (hK0_nn q)
            (by linarith only [hJ_nn 4])),
          Real.sqrt_mul (hK0_nn q)]
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      refine mul_le_mul ?_ (sqrtOnePlus _ (hJ_nn (q + 2)))
        (Real.sqrt_nonneg _) ?_
      · exact mul_le_mul_of_nonneg_left (sqrtOnePlus _ (hJ_nn 4))
          (Real.sqrt_nonneg _)
      · exact mul_nonneg (Real.sqrt_nonneg _)
          (by linarith only [Real.sqrt_nonneg (J 4)])
  · refine le_trans (sqrtAdd2 _ _ hS1_nn htop1) ?_
    refine add_le_add ?_ ?_
    · refine le_trans (sqrtFinSum (Finset.range q) _ hterm1) ?_
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h1 : Real.sqrt (K1 i * (1 + J (i + 4)) * J (q - i + 2)) =
          Real.sqrt (K1 i) * Real.sqrt (1 + J (i + 4)) *
            Real.sqrt (J (q - i + 2)) := by
        rw [Real.sqrt_mul (mul_nonneg (hK1_nn i)
            (by linarith only [hJ_nn (i + 4)])), Real.sqrt_mul (hK1_nn i)]
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left (sqrtOnePlus _ (hJ_nn (i + 4)))
        (Real.sqrt_nonneg _)
    · have h1 : Real.sqrt (K1 q * (1 + J (q + 2)) * J 4) =
          Real.sqrt (K1 q) * Real.sqrt (1 + J (q + 2)) *
            Real.sqrt (J 4) := by
        rw [Real.sqrt_mul (mul_nonneg (hK1_nn q)
            (by linarith only [hJ_nn (q + 2)])), Real.sqrt_mul (hK1_nn q)]
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left (sqrtOnePlus _ (hJ_nn (q + 2)))
        (Real.sqrt_nonneg _)

theorem firstOrderAction_perIndex_linear_bound (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ Cq K0 K1 : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ (∀ i, 0 ≤ K0 i) ∧ (∀ i, 0 ≤ K1 i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            ((lowerScaleActionCoefficients (I := I) (M := M) g g T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
                (I := I) (M := M) T)‖ ≤
          Cq q * ((∑ i ∈ Finset.range (q - 1), K0 i *
                  (1 + Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (i + 4),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range (q - i + 1),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K0 (q - 1) *
                  (1 + Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (q - 1 + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K0 q *
                  (1 + Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (q + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range 3,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) +
            (∑ i ∈ Finset.range q, K1 i *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (i + 4),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range (q - i + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
                K1 q *
                  (1 + Real.sqrt (∑ j ∈ Finset.range (q + 2),
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
                  Real.sqrt (∑ j ∈ Finset.range 4,
                    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2))) :=
  firstOrderAction_perIndex_linear_bound_background (I := I) (M := M) hDim g g

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderPerIndex.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/H3.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
private theorem iteratedCovGrad_domDomCongrSection_norm_eq
    (g : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 2))
    (T : SmoothCcTensor g 0 2) (j : ℕ) :
    ‖iteratedCovGrad (I := I) g 0 2 j
        (domDomCongrSection (I := I) g σ T)‖ =
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ := by
  classical
  have hbridge : ∀ W : SmoothCcTensor g 0 2,
      ‖iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2 =
        ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 (2 + j) x
          ((iteratedCovGrad (I := I) g 0 2 j W).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro W
    rw [SmoothCcTensor.norm_def]
    exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
      (I := I) (M := M) g (2 + j) (iteratedCovGrad (I := I) g 0 2 j W)
  have hsq :
      ‖iteratedCovGrad (I := I) g 0 2 j
          (domDomCongrSection (I := I) g σ T)‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := by
    rw [hbridge, hbridge]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x =>
        riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
          (I := I) (M := M) g (s := 2) σ T j x)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedCovGrad_ccTensor02Symm_norm_le
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (j : ℕ) :
    ‖iteratedCovGrad (I := I) g 0 2 j (ccTensor02Symm (I := I) (M := M) g T)‖ ≤
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ := by
  classical
  have hiter :
      iteratedCovGrad (I := I) g 0 2 j (ccTensor02Symm (I := I) (M := M) g T) =
        (1 / 2 : ℝ) • iteratedCovGrad (I := I) g 0 2 j T +
          (1 / 2 : ℝ) • iteratedCovGrad (I := I) g 0 2 j
            (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) T) :=
    iteratedCovGrad_ccTensor02Symm_eq (I := I) (M := M) g T j
  rw [hiter]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by
    rw [Real.norm_eq_abs]; norm_num]
  rw [iteratedCovGrad_domDomCongrSection_norm_eq (I := I) (M := M) g (Equiv.swap (0 : Fin 2) 1) T j]
  linarith [norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T)]

theorem galerkinRepresentation_iteratedCovGrad_sum_le (g₀ : SmoothRiemannianMetric I M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R : ℝ}, 0 ≤ R →
        ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
          (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
          ∑ j ∈ Finset.range (n + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j
                (ccTensor02Symm (I := I) (M := M) g₀
                  (galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ≤
            C * Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i (n : ℝ) * (c i) ^ 2) := by
  obtain ⟨C, hC, hjet⟩ :=
    exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g₀ n
  refine ⟨C, hC, ?_⟩
  intro R hR F c
  set θ : ℝ := min 1 (R / ‖galerkinLowView (I := I) (M := M) g₀ 1
    (finiteEigenComboHs (I := I) (M := M) g₀ F c (((1 : ℕ) : ℝ) + 2))‖) with hθdef
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ0 : 0 ≤ θ := le_min zero_le_one (div_nonneg hR (norm_nonneg _))
  have hrep : ccTensor02Symm (I := I) (M := M) g₀
      (galerkinCoreRep (I := I) (M := M) g₀ R F c) =
        θ • ccTensor02Symm (I := I) (M := M) g₀
          (finiteEigenCombo (I := I) (M := M) g₀ F c) := by
    rw [galerkinCoreRep]
    change ccTensor02Symm (I := I) (M := M) g₀
        (min 1 (R / ‖galerkinLowView (I := I) (M := M) g₀ 1
          (finiteEigenComboHs (I := I) (M := M) g₀ F c
            (((1 : ℕ) : ℝ) + 2))‖) •
          finiteEigenCombo (I := I) (M := M) g₀ F c) =
      θ • ccTensor02Symm (I := I) (M := M) g₀
        (finiteEigenCombo (I := I) (M := M) g₀ F c)
    rw [ccTensor02Symm_smul, ← hθdef]
  have hstep : ∀ j : ℕ,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j
          (ccTensor02Symm (I := I) (M := M) g₀
            (galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ≤
        ‖iteratedCovGrad (I := I) g₀ 0 2 j
          (finiteEigenCombo (I := I) (M := M) g₀ F c)‖ := by
    intro j
    rw [hrep, iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hθ0]
    have hsymm := iteratedCovGrad_ccTensor02Symm_norm_le (I := I) (M := M) g₀
      (finiteEigenCombo (I := I) (M := M) g₀ F c) j
    nlinarith [norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j
      (ccTensor02Symm (I := I) (M := M) g₀
        (finiteEigenCombo (I := I) (M := M) g₀ F c))), hsymm, hθ0, hθ1]
  refine le_trans (Finset.sum_le_sum (fun j _ => hstep j)) ?_
  refine le_trans (hjet (finiteEigenCombo (I := I) (M := M) g₀ F c)) ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hC
  rw [← finiteEigenComboHs_eq]
  have hsq := finiteEigenCombo_spectral_normSq (I := I) (M := M) g₀ F c (n : ℝ)
  have hmass : (∑ i ∈ F,
      tensorSobolevWeight (I := I) (M := M) i (n : ℝ) * (c i) ^ 2) =
      ‖finiteEigenComboHs (I := I) (M := M) g₀ F c (n : ℝ)‖ ^ 2 := by
    rw [hsq]; rfl
  rw [hmass, Real.sqrt_sq (norm_nonneg _)]

theorem galerkinRepresentation_lowOrder_iteratedCovGrad_sum_le (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R : ℝ}, 0 ≤ R →
        ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
          (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
          ∑ j ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g₀ 0 2 j
                (ccTensor02Symm (I := I) (M := M) g₀
                  (galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ≤ C * R := by
  obtain ⟨C, hC, hjet⟩ :=
    exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g₀ 2
  refine ⟨C, hC, ?_⟩
  intro R hR F c
  have hball := symm_h2_of_state (I := I) (M := M) g₀
    (galerkinCoreRep (I := I) (M := M) g₀ R F c)
    (galerkinCoreRep_ball (I := I) (M := M) g₀ hR F c)
  have hcast : ((2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
  have hbase := hjet (ccTensor02Symm (I := I) (M := M) g₀
    (galerkinCoreRep (I := I) (M := M) g₀ R F c))
  rw [hcast] at hbase
  refine le_trans (by simpa using hbase) ?_
  exact mul_le_mul_of_nonneg_left hball hC


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] in
theorem iteratedCovGrad_l2_window_le_l1_window (g : SmoothRiemannianMetric I M) (m : ℕ)
    (T : SmoothCcTensor g 0 2) :
    Real.sqrt (∑ j ∈ Finset.range m,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤
      ∑ j ∈ Finset.range m, ‖iteratedCovGrad (I := I) g 0 2 j T‖ := by
  refine le_trans (sqrtFinSum (Finset.range m)
    (fun j => ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)
    (fun _ => sq_nonneg _)) (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun _ _ => Real.sqrt_sq (norm_nonneg _))


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] in
theorem iteratedCovGrad_l2_window_mono (g : SmoothRiemannianMetric I M) {m n : ℕ} (hmn : m ≤ n)
    (T : SmoothCcTensor g 0 2) :
    Real.sqrt (∑ j ∈ Finset.range m,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤
      Real.sqrt (∑ j ∈ Finset.range n,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hmn) (fun _ _ _ => sq_nonneg _))


theorem lowerScaleActions_covariantJetNorm_two_tame_bound (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ Ctop Kr2 Kr1 Kmid : ℝ, 0 ≤ Ctop ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kmid ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
        {Cδ : ℝ} (hCδ : 0 ≤ Cδ)
        (hfib : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (2 + 2) 2 x
            ((lowerScaleActionCoefficients (I := I) (M := M) g g T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient.toSection x) ≤
            Cδ ^ 2)
        {X Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
        (h5 : Real.sqrt (∑ j ∈ Finset.range 5,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ X)
        (h4 : Real.sqrt (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ Y)
        (h3 : Real.sqrt (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ Z),
        ∑ q ∈ Finset.range 3,
            (‖iteratedCovGrad (I := I) g 0 2 q
                ((lowerScaleActionCoefficients (I := I) (M := M) g g T
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                    (I := I) (M := M) T)‖ +
              ‖iteratedCovGrad (I := I) g 0 2 q
                ((lowerScaleActionCoefficients (I := I) (M := M) g g T
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
                    (I := I) (M := M) T)‖) ≤
          (Ctop * Cδ + Kr2 * Z + Kr1 * Z) * X +
            Kmid * (1 + Cδ) * ((1 + Y) ^ 2 * (1 + Z) ^ 2) := by
  classical
  obtain ⟨Cqa, Ka, hCqa, hKa, ha2⟩ :=
    secondOrderAction_perIndex_linear_bound (I := I) (M := M) hDim g g
  obtain ⟨Cqb, Kb0, Kb1, hCqb, hKb0, hKb1, ha1⟩ :=
    firstOrderAction_perIndex_linear_bound (I := I) (M := M) hDim g
  have hRest : (0 : ℝ) ≤ Cqa 1 * Ka 1 + Cqa 2 * Ka 1 + Cqa 2 * Ka 2 +
      Cqb 0 * (2 * Kb0 0 + Kb1 0) +
      Cqb 1 * (Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1) +
      Cqb 2 * (Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2) := by
    have t1 := mul_nonneg (hCqa 1) (hKa 1)
    have t2 := mul_nonneg (hCqa 2) (hKa 1)
    have t3 := mul_nonneg (hCqa 2) (hKa 2)
    have t4 := mul_nonneg (hCqb 0)
      (by linarith [hKb0 0, hKb1 0] : (0 : ℝ) ≤ 2 * Kb0 0 + Kb1 0)
    have t5 := mul_nonneg (hCqb 1)
      (by linarith [hKb0 0, hKb0 1, hKb1 0, hKb1 1] :
        (0 : ℝ) ≤ Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1)
    have t6 := mul_nonneg (hCqb 2)
      (by linarith [hKb0 0, hKb0 1, hKb0 2, hKb1 0, hKb1 1, hKb1 2] :
        (0 : ℝ) ≤ Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2)
    linarith
  refine ⟨Cqa 2, Cqa 2 * Ka 2, Cqb 2 * Kb1 1,
    Cqa 0 + Cqa 1 + (Cqa 1 * Ka 1 + Cqa 2 * Ka 1 + Cqa 2 * Ka 2 +
      Cqb 0 * (2 * Kb0 0 + Kb1 0) +
      Cqb 1 * (Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1) +
      Cqb 2 * (Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2)),
    hCqa 2, mul_nonneg (hCqa 2) (hKa 2), mul_nonneg (hCqb 2) (hKb1 1),
    by linarith [hCqa 0, hCqa 1], ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ Cδ hCδ hfib X Y Z hY hZ h5 h4 h3
  have H20 := ha2 T hT hδ0 hδ_le hδg hδZ hCδ hfib 0
  have H21 := ha2 T hT hδ0 hδ_le hδg hδZ hCδ hfib 1
  have H22 := ha2 T hT hδ0 hδ_le hδg hδZ hCδ hfib 2
  have H10 := ha1 T hT hδ0 hδ_le hδg hδZ 0
  have H11 := ha1 T hT hδ0 hδ_le hδg hδZ 1
  have H12 := ha1 T hT hδ0 hδ_le hδg hδZ 2
  simp only [show (Finset.Icc 1 0 : Finset ℕ) = ∅ from rfl, Finset.sum_empty,
    add_zero] at H20
  simp only [show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl,
    Finset.sum_singleton] at H21
  simp only [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from rfl,
    Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)] at H22
  simp only [show (Finset.range 0 : Finset ℕ) = ∅ from rfl, Finset.sum_empty,
    zero_add] at H10 H11
  simp only [show (Finset.range 1 : Finset ℕ) = {0} from rfl,
    Finset.sum_singleton] at H11 H12
  simp only [show (Finset.range 2 : Finset ℕ) = {0, 1} from rfl,
    Finset.sum_pair (show (0 : ℕ) ≠ 1 by norm_num)] at H12
  simp only [show (0 : ℕ) + 2 = 2 from rfl, show (0 : ℕ) + 3 = 3 from rfl,
    show (0 : ℕ) + 4 = 4 from rfl, show (1 : ℕ) + 4 = 5 from rfl,
    show (0 : ℕ) - 1 = 0 from rfl, show (1 : ℕ) - 0 = 1 from rfl,
    show (2 : ℕ) - 0 = 2 from rfl] at H20 H21 H22 H10 H11 H12
  set J2 : ℝ := Real.sqrt (∑ j ∈ Finset.range 2,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) with hJ2def
  set J3 : ℝ := Real.sqrt (∑ j ∈ Finset.range 3,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) with hJ3def
  set J4 : ℝ := Real.sqrt (∑ j ∈ Finset.range 4,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) with hJ4def
  set J5 : ℝ := Real.sqrt (∑ j ∈ Finset.range 5,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) with hJ5def
  have hJ2nn : (0 : ℝ) ≤ J2 := by rw [hJ2def]; positivity
  have hJ3nn : (0 : ℝ) ≤ J3 := by rw [hJ3def]; positivity
  have hJ4nn : (0 : ℝ) ≤ J4 := by rw [hJ4def]; positivity
  have hJ5nn : (0 : ℝ) ≤ J5 := by rw [hJ5def]; positivity
  have hJ23 : J2 ≤ J3 := by
    rw [hJ2def, hJ3def]; exact iteratedCovGrad_l2_window_mono (I := I) (M := M) g (by norm_num) T
  have hJ34 : J3 ≤ J4 := by
    rw [hJ3def, hJ4def]; exact iteratedCovGrad_l2_window_mono (I := I) (M := M) g (by norm_num) T
  have hJ2Z : J2 ≤ Z := le_trans hJ23 h3
  have hJ3Y : J3 ≤ Y := le_trans hJ34 h4
  have hXnn : (0 : ℝ) ≤ X := le_trans hJ5nn h5
  set P : ℝ := (1 + Y) ^ 2 * (1 + Z) ^ 2 with hPdef
  have hPnn : (0 : ℝ) ≤ P := by rw [hPdef]; positivity
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ :=
    DifferentialGeometry.Analysis.quadratic_product_bounds Y Z P hY hZ hPdef
  clear_value J2 J3 J4 J5 P
  clear hJ2def hJ3def hJ4def hJ5def hPdef
  have eZ : J3 ≤ P := le_trans h3 p1
  have eY : J4 ≤ P := le_trans h4 p2
  have e1 : (1 + J4) * J3 ≤ P :=
    le_trans (mul_le_mul (by linarith) h3 hJ3nn (by linarith)) p3
  have e2 : (1 + J4) * J4 ≤ P :=
    le_trans (mul_le_mul (by linarith) h4 hJ4nn (by linarith)) p4
  have e3 : (1 + J2) * J4 ≤ P :=
    le_trans (mul_le_mul (by linarith) h4 hJ4nn (by linarith)) p5
  have e4 : (1 + J3) * J4 ≤ P :=
    le_trans (mul_le_mul (by linarith) h4 hJ4nn (by linarith)) p5
  have e5 : (1 + J4) * (1 + J2) * J4 ≤ P :=
    le_trans (mul_three_le_mul_three (by linarith) hJ4nn (by linarith) (by linarith)
      (by linarith) (by linarith) h4) p7
  have e6 : (1 + J4) * (1 + J2) * J3 ≤ P :=
    le_trans (mul_three_le_mul_three (by linarith) hJ3nn (by linarith) (by linarith)
      (by linarith) (by linarith) h3) p8
  have e7 : (1 + J4) * (1 + J3) * J3 ≤ P :=
    le_trans (mul_three_le_mul_three (by linarith) hJ3nn (by linarith) (by linarith)
      (by linarith) (by linarith) h3) p8
  have e8 : (1 + J4) * (1 + J3) * J4 ≤ P :=
    le_trans (mul_three_le_mul_three (by linarith) hJ4nn (by linarith) (by linarith)
      (by linarith) (by linarith) h4) p7
  have e9 : (1 + J4) * (1 + J4) * J3 ≤ P :=
    le_trans (mul_three_le_mul_three (by linarith) hJ3nn (by linarith) (by linarith)
      (by linarith) (by linarith) h3) p6
  have e10 : (1 + J5) * J3 ≤ Z * X + P := by
    have hstep : (1 + J5) * J3 ≤ (1 + X) * Z :=
      mul_le_mul (by linarith) h3 hJ3nn (by linarith)
    linarith [hstep, p1]
  have b20 : ‖iteratedCovGrad (I := I) g 0 2 0
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction (I := I) (M := M) T)‖ ≤
      Cqa 0 * Cδ * P := by
    refine le_trans H20 ?_
    calc Cqa 0 * (Cδ * J3) ≤ Cqa 0 * (Cδ * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eZ hCδ) (hCqa 0)
      _ = Cqa 0 * Cδ * P := by ring
  have b21 : ‖iteratedCovGrad (I := I) g 0 2 1
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction (I := I) (M := M) T)‖ ≤
      (Cqa 1 * Cδ + Cqa 1 * Ka 1) * P := by
    refine le_trans H21 ?_
    have hin : Cδ * J4 + Ka 1 * (1 + J4) * J3 ≤ Cδ * P + Ka 1 * P := by
      have t1 : Cδ * J4 ≤ Cδ * P := mul_le_mul_of_nonneg_left eY hCδ
      have t2 : Ka 1 * ((1 + J4) * J3) ≤ Ka 1 * P :=
        mul_le_mul_of_nonneg_left e1 (hKa 1)
      linarith [t1, t2]
    calc Cqa 1 * (Cδ * J4 + Ka 1 * (1 + J4) * J3)
        ≤ Cqa 1 * (Cδ * P + Ka 1 * P) := mul_le_mul_of_nonneg_left hin (hCqa 1)
      _ = (Cqa 1 * Cδ + Cqa 1 * Ka 1) * P := by ring
  have b22 : ‖iteratedCovGrad (I := I) g 0 2 2
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction (I := I) (M := M) T)‖ ≤
      Cqa 2 * Cδ * X + Cqa 2 * Ka 2 * Z * X +
        (Cqa 2 * Ka 1 + Cqa 2 * Ka 2) * P := by
    refine le_trans H22 ?_
    have hin : Cδ * J5 + (Ka 1 * (1 + J4) * J4 + Ka 2 * (1 + J5) * J3) ≤
        Cδ * X + (Ka 1 * P + Ka 2 * (Z * X + P)) := by
      have t1 : Cδ * J5 ≤ Cδ * X := mul_le_mul_of_nonneg_left h5 hCδ
      have t2 : Ka 1 * ((1 + J4) * J4) ≤ Ka 1 * P :=
        mul_le_mul_of_nonneg_left e2 (hKa 1)
      have t3 : Ka 2 * ((1 + J5) * J3) ≤ Ka 2 * (Z * X + P) :=
        mul_le_mul_of_nonneg_left e10 (hKa 2)
      linarith [t1, t2, t3]
    calc Cqa 2 * (Cδ * J5 + (Ka 1 * (1 + J4) * J4 + Ka 2 * (1 + J5) * J3))
        ≤ Cqa 2 * (Cδ * X + (Ka 1 * P + Ka 2 * (Z * X + P))) :=
          mul_le_mul_of_nonneg_left hin (hCqa 2)
      _ = Cqa 2 * Cδ * X + Cqa 2 * Ka 2 * Z * X +
            (Cqa 2 * Ka 1 + Cqa 2 * Ka 2) * P := by ring
  have b10 : ‖iteratedCovGrad (I := I) g 0 2 0
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction (I := I) (M := M) T)‖ ≤
      Cqb 0 * (2 * Kb0 0 + Kb1 0) * P := by
    refine le_trans H10 ?_
    have hin : Kb0 0 * (1 + J4) * (1 + J2) * J4 +
        Kb0 0 * (1 + J4) * (1 + J2) * J3 + Kb1 0 * (1 + J2) * J4 ≤
        Kb0 0 * P + Kb0 0 * P + Kb1 0 * P := by
      have t1 : Kb0 0 * ((1 + J4) * (1 + J2) * J4) ≤ Kb0 0 * P :=
        mul_le_mul_of_nonneg_left e5 (hKb0 0)
      have t2 : Kb0 0 * ((1 + J4) * (1 + J2) * J3) ≤ Kb0 0 * P :=
        mul_le_mul_of_nonneg_left e6 (hKb0 0)
      have t3 : Kb1 0 * ((1 + J2) * J4) ≤ Kb1 0 * P :=
        mul_le_mul_of_nonneg_left e3 (hKb1 0)
      linarith [t1, t2, t3]
    calc Cqb 0 * (Kb0 0 * (1 + J4) * (1 + J2) * J4 +
            Kb0 0 * (1 + J4) * (1 + J2) * J3 + Kb1 0 * (1 + J2) * J4)
        ≤ Cqb 0 * (Kb0 0 * P + Kb0 0 * P + Kb1 0 * P) :=
          mul_le_mul_of_nonneg_left hin (hCqb 0)
      _ = Cqb 0 * (2 * Kb0 0 + Kb1 0) * P := by ring
  have b11 : ‖iteratedCovGrad (I := I) g 0 2 1
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction (I := I) (M := M) T)‖ ≤
      Cqb 1 * (Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1) * P := by
    refine le_trans H11 ?_
    have hin : Kb0 0 * (1 + J4) * (1 + J2) * J4 +
        Kb0 1 * (1 + J4) * (1 + J3) * J3 +
        (Kb1 0 * (1 + J4) * J3 + Kb1 1 * (1 + J3) * J4) ≤
        Kb0 0 * P + Kb0 1 * P + (Kb1 0 * P + Kb1 1 * P) := by
      have t1 : Kb0 0 * ((1 + J4) * (1 + J2) * J4) ≤ Kb0 0 * P :=
        mul_le_mul_of_nonneg_left e5 (hKb0 0)
      have t2 : Kb0 1 * ((1 + J4) * (1 + J3) * J3) ≤ Kb0 1 * P :=
        mul_le_mul_of_nonneg_left e7 (hKb0 1)
      have t3 : Kb1 0 * ((1 + J4) * J3) ≤ Kb1 0 * P :=
        mul_le_mul_of_nonneg_left e1 (hKb1 0)
      have t4 : Kb1 1 * ((1 + J3) * J4) ≤ Kb1 1 * P :=
        mul_le_mul_of_nonneg_left e4 (hKb1 1)
      linarith [t1, t2, t3, t4]
    calc Cqb 1 * (Kb0 0 * (1 + J4) * (1 + J2) * J4 +
            Kb0 1 * (1 + J4) * (1 + J3) * J3 +
            (Kb1 0 * (1 + J4) * J3 + Kb1 1 * (1 + J3) * J4))
        ≤ Cqb 1 * (Kb0 0 * P + Kb0 1 * P + (Kb1 0 * P + Kb1 1 * P)) :=
          mul_le_mul_of_nonneg_left hin (hCqb 1)
      _ = Cqb 1 * (Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1) * P := by ring
  have b12 : ‖iteratedCovGrad (I := I) g 0 2 2
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction (I := I) (M := M) T)‖ ≤
      Cqb 2 * Kb1 1 * Z * X +
        Cqb 2 * (Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2) * P := by
    refine le_trans H12 ?_
    have hin : Kb0 0 * (1 + J4) * (1 + J4) * J3 +
        Kb0 1 * (1 + J4) * (1 + J3) * J4 +
        Kb0 2 * (1 + J4) * (1 + J4) * J3 +
        (Kb1 0 * (1 + J4) * J4 + Kb1 1 * (1 + J5) * J3 +
          Kb1 2 * (1 + J4) * J4) ≤
        Kb0 0 * P + Kb0 1 * P + Kb0 2 * P +
          (Kb1 0 * P + Kb1 1 * (Z * X + P) + Kb1 2 * P) := by
      have t1 : Kb0 0 * ((1 + J4) * (1 + J4) * J3) ≤ Kb0 0 * P :=
        mul_le_mul_of_nonneg_left e9 (hKb0 0)
      have t2 : Kb0 1 * ((1 + J4) * (1 + J3) * J4) ≤ Kb0 1 * P :=
        mul_le_mul_of_nonneg_left e8 (hKb0 1)
      have t3 : Kb0 2 * ((1 + J4) * (1 + J4) * J3) ≤ Kb0 2 * P :=
        mul_le_mul_of_nonneg_left e9 (hKb0 2)
      have t4 : Kb1 0 * ((1 + J4) * J4) ≤ Kb1 0 * P :=
        mul_le_mul_of_nonneg_left e2 (hKb1 0)
      have t5 : Kb1 1 * ((1 + J5) * J3) ≤ Kb1 1 * (Z * X + P) :=
        mul_le_mul_of_nonneg_left e10 (hKb1 1)
      have t6 : Kb1 2 * ((1 + J4) * J4) ≤ Kb1 2 * P :=
        mul_le_mul_of_nonneg_left e2 (hKb1 2)
      linarith [t1, t2, t3, t4, t5, t6]
    calc Cqb 2 * (Kb0 0 * (1 + J4) * (1 + J4) * J3 +
            Kb0 1 * (1 + J4) * (1 + J3) * J4 +
            Kb0 2 * (1 + J4) * (1 + J4) * J3 +
            (Kb1 0 * (1 + J4) * J4 + Kb1 1 * (1 + J5) * J3 +
              Kb1 2 * (1 + J4) * J4))
        ≤ Cqb 2 * (Kb0 0 * P + Kb0 1 * P + Kb0 2 * P +
            (Kb1 0 * P + Kb1 1 * (Z * X + P) + Kb1 2 * P)) :=
          mul_le_mul_of_nonneg_left hin (hCqb 2)
      _ = Cqb 2 * Kb1 1 * Z * X +
            Cqb 2 * (Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2) * P := by
          ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [b20, b21, b22, b10, b11, b12,
    mul_nonneg (add_nonneg (hCqa 0) (hCqa 1)) hPnn,
    mul_nonneg hRest hPnn, mul_nonneg (mul_nonneg hRest hCδ) hPnn]

def galerkinActionVector (g₀ : SmoothRiemannianMetric I M) {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
    (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ) :=
  smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
    ((lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
          (ccTensor02Symm (I := I) (M := M) g₀
            (galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal)).secondOrderAction
        (I := I) (M := M)
        (ccTensor02Symm (I := I) (M := M) g₀ (galerkinCoreRep (I := I) (M := M) g₀ R F c)) +
      (lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
          (ccTensor02Symm (I := I) (M := M) g₀
            (galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal)).firstOrderAction
        (I := I) (M := M)
        (ccTensor02Symm (I := I) (M := M) g₀ (galerkinCoreRep (I := I) (M := M) g₀ R F c)))

theorem exists_galerkin_action_h2_tame_bound_constants (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ Ctop Kr2 Kr1 Kcap : ℝ,
      0 ≤ Ctop ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kcap ∧
      ∀ {R δ : ℝ} (hR : 0 ≤ R)
        (hδ : δ < 1) (_hδ0 : 0 ≤ δ) (_hδ3 : δ ≤ 1 / 3)
        (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
          ‖smoothCcToTensorHs (I := I) (M := M) g₀
            (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
            gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ T) δ),
        ∃ Kmid : ℝ, 0 ≤ Kmid ∧
          ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
            (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
            Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i (2 : ℝ) *
                  ((galerkinActionVector (I := I) (M := M) g₀ hR hδ hreal F c).coeff i) ^ 2) ≤
              (Ctop * (Kcap * (δ / (1 - δ) ^ 2)) + Kr2 * R + Kr1 * R) *
                  Real.sqrt (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
                Kmid * (1 + Real.sqrt (∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2)) ^ 2 := by
  classical
  obtain ⟨Ctop, Kr2, Kr1, Kmid, hCtop, hKr2, hKr1, hKmid, hlad⟩ :=
    lowerScaleActions_covariantJetNorm_two_tame_bound (I := I) (M := M) hDim g₀
  obtain ⟨Kcap, hKcap, hsplit⟩ := lowData_split (I := I) (M := M) g₀ g₀
  obtain ⟨Chs, hChs, hhs⟩ := hs_le_jet (I := I) (M := M) g₀ 2 2
  obtain ⟨C4, hC4, hjet4⟩ := galerkinRepresentation_iteratedCovGrad_sum_le (I := I) (M := M) g₀ 4
  obtain ⟨C3, hC3, hjet3⟩ := galerkinRepresentation_iteratedCovGrad_sum_le (I := I) (M := M) g₀ 3
  obtain ⟨CR, hCR, hjetR⟩ := galerkinRepresentation_lowOrder_iteratedCovGrad_sum_le (I := I) (M := M) g₀
  simp only [Nat.cast_ofNat] at hjet4 hjet3 hhs
  refine ⟨Chs * C4 * Ctop, Chs * C4 * Kr2 * CR, Chs * C4 * Kr1 * CR,
    Kcap,
    mul_nonneg (mul_nonneg hChs hC4) hCtop,
    mul_nonneg (mul_nonneg (mul_nonneg hChs hC4) hKr2) hCR,
    mul_nonneg (mul_nonneg (mul_nonneg hChs hC4) hKr1) hCR,
    hKcap, ?_⟩
  intro R δ hR hδ hδ0 hδ3 hreal
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  have hCδ : 0 ≤ Cδ := mul_nonneg hKcap (div_nonneg hδ0 (sq_nonneg _))
  have hcap : ∀ (S : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
      (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x
          ((lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
            (ccTensor02Symm (I := I) (M := M) g₀
              (galerkinCoreRep (I := I) (M := M) g₀ R S c)) hδ
            (galerkinRepFib (I := I) (M := M) g₀ hR hreal S c)
            (zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal)).secondOrderCoefficient.toSection x) ≤
        Cδ ^ 2 := by
    intro S c x
    exact (hsplit _
      (smoothCcTensorBilinForm_ccTensor02Symm_symm (I := I) (M := M)
        g₀ (galerkinCoreRep (I := I) (M := M) g₀ R S c))
      hδ3 hδ0 (galerkinRepFib (I := I) (M := M) g₀ hR hreal S c)
      (zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal)).2 x
  refine ⟨Chs * Kmid * (1 + Cδ) * (1 + C3) ^ 2 * (1 + CR * R) ^ 2,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hChs hKmid) (by linarith))
      (sq_nonneg _)) (sq_nonneg _), ?_⟩
  intro F c
  rw [show Kcap * (δ / (1 - δ) ^ 2) = Cδ by rfl]
  set s4 : ℝ := Real.sqrt (∑ i ∈ F,
    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) with hs4def
  set s3 : ℝ := Real.sqrt (∑ i ∈ F,
    tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2) with hs3def
  have hs4nn : (0 : ℝ) ≤ s4 := by rw [hs4def]; positivity
  have hs3nn : (0 : ℝ) ≤ s3 := by rw [hs3def]; positivity
  have hsym := smoothCcTensorBilinForm_ccTensor02Symm_symm
    (I := I) (M := M) g₀ (galerkinCoreRep (I := I) (M := M) g₀ R F c)
  have h5 : Real.sqrt (∑ j ∈ Finset.range 5,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j
        (ccTensor02Symm (I := I) (M := M) g₀
          (galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ^ 2) ≤ C4 * s4 :=
    le_trans (iteratedCovGrad_l2_window_le_l1_window (I := I) (M := M) g₀ 5 _) (hjet4 hR F c)
  have h4 : Real.sqrt (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j
        (ccTensor02Symm (I := I) (M := M) g₀
          (galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ^ 2) ≤ C3 * s3 :=
    le_trans (iteratedCovGrad_l2_window_le_l1_window (I := I) (M := M) g₀ 4 _) (hjet3 hR F c)
  have h3 : Real.sqrt (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j
        (ccTensor02Symm (I := I) (M := M) g₀
          (galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ^ 2) ≤ CR * R :=
    le_trans (iteratedCovGrad_l2_window_le_l1_window (I := I) (M := M) g₀ 3 _) (hjetR hR F c)
  have hladb := hlad (ccTensor02Symm (I := I) (M := M) g₀
      (galerkinCoreRep (I := I) (M := M) g₀ R F c)) hsym hδ0 hδ3
    (galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
    (zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal) hCδ (hcap F c)
    (mul_nonneg hC3 hs3nn) (mul_nonneg hCR hR) h5 h4 h3
  have hmass := cc_partial_le_norm (I := I) (M := M) g₀ 2 (2 : ℝ)
    ((lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
          (ccTensor02Symm (I := I) (M := M) g₀
            (galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal)).secondOrderAction
        (I := I) (M := M)
        (ccTensor02Symm (I := I) (M := M) g₀ (galerkinCoreRep (I := I) (M := M) g₀ R F c)) +
      (lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
          (ccTensor02Symm (I := I) (M := M) g₀
            (galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal)).firstOrderAction
        (I := I) (M := M)
        (ccTensor02Symm (I := I) (M := M) g₀ (galerkinCoreRep (I := I) (M := M) g₀ R F c))) F
  refine le_trans (le_trans (Real.sqrt_le_sqrt hmass)
    (le_of_eq (Real.sqrt_sq (norm_nonneg _)))) ?_
  refine le_trans (hhs _) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_trans (Finset.sum_le_sum (fun j _ => by
      rw [iteratedCovGrad_add]; exact norm_add_le _ _)) hladb) hChs) ?_
  have h1 : (1 : ℝ) + C3 * s3 ≤ (1 + C3) * (1 + s3) := by
    nlinarith [hC3, hs3nn]
  have hsq : (1 + C3 * s3) ^ 2 ≤ (1 + C3) ^ 2 * (1 + s3) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 1 + C3 * s3 := by nlinarith [mul_nonneg hC3 hs3nn]
    have := pow_le_pow_left₀ h0 h1 2
    calc (1 + C3 * s3) ^ 2 ≤ ((1 + C3) * (1 + s3)) ^ 2 := this
      _ = (1 + C3) ^ 2 * (1 + s3) ^ 2 := by ring
  have hcoef : (0 : ℝ) ≤ Chs * Kmid * (1 + Cδ) * (1 + CR * R) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hChs hKmid) (by linarith)) (sq_nonneg _)
  have hB : Chs * (Kmid * (1 + Cδ) *
        ((1 + C3 * s3) ^ 2 * (1 + CR * R) ^ 2)) ≤
      Chs * Kmid * (1 + Cδ) * (1 + C3) ^ 2 * (1 + CR * R) ^ 2 * (1 + s3) ^ 2 := by
    calc Chs * (Kmid * (1 + Cδ) * ((1 + C3 * s3) ^ 2 * (1 + CR * R) ^ 2))
        = Chs * Kmid * (1 + Cδ) * (1 + CR * R) ^ 2 * (1 + C3 * s3) ^ 2 := by ring
      _ ≤ Chs * Kmid * (1 + Cδ) * (1 + CR * R) ^ 2 *
            ((1 + C3) ^ 2 * (1 + s3) ^ 2) := mul_le_mul_of_nonneg_left hsq hcoef
      _ = Chs * Kmid * (1 + Cδ) * (1 + C3) ^ 2 * (1 + CR * R) ^ 2 *
            (1 + s3) ^ 2 := by ring
  nlinarith [hB]

theorem exists_galerkin_action_h2_tame_bound (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ) :
    ∃ Ctop Kr2 Kr1 Kmid Cδ : ℝ,
      0 ≤ Ctop ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kmid ∧ 0 ≤ Cδ ∧
      ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (2 : ℝ) *
            ((galerkinActionVector (I := I) (M := M) g₀ hR hδ hreal F c).coeff i) ^ 2) ≤
          (Ctop * Cδ + Kr2 * R + Kr1 * R) *
              Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
            Kmid * (1 + Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2)) ^ 2 := by
  obtain ⟨Ctop, Kr2, Kr1, Kcap, hCtop, hKr2, hKr1, hKcap, hord⟩ :=
    exists_galerkin_action_h2_tame_bound_constants (I := I) (M := M) hDim g₀
  obtain ⟨Kmid, hKmid, hmass⟩ := hord hR hδ hδ0 hδ3 hreal
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  refine ⟨Ctop, Kr2, Kr1, Kmid, Cδ, hCtop, hKr2, hKr1, hKmid,
    mul_nonneg hKcap (div_nonneg hδ0 (sq_nonneg _)), ?_⟩
  simpa only [Cδ] using hmass

private theorem exists_galerkin_energy_three_bound_parameters_explicit (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ Ctop₂ Kr2 Kr1 Kcap : ℝ,
      0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kcap ∧
      ∀ {δ Ctop B1 ρ P T B : ℝ}
    (hδ : δ < 1) (_hδ0 : 0 ≤ δ) (_hδ3 : δ ≤ 1 / 3)
    (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (_hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
      (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)))
    {U : ℕ → ℝ → TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ}
    (_hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T))
    (_hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      HasDerivWithinAt (fun u => U N u i)
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
          galerkinTameForce (I := I) (M := M) g₀ 1
            (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
        (Set.Ici t) t)
    (_hUinit : ∀ N i, U N 0 i = 0)
    {Pr : ℕ → ℝ → ℝ}
    (_hPr0 : ∀ N, Pr N 0 = 0)
    (_hPrnn : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Pr N t)
    (_hPrcont : ∀ N, ContinuousOn (Pr N) (Set.Icc (0 : ℝ) T))
    (_hPrderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (Pr N)
        (galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) (Set.Ici t) t)
    (_hPrbd : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, Pr N t ≤ B)
    {ε : ℝ}, 0 < ε →
        Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
            Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
            Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
        ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t ≤ Φ := by
  classical
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, hord⟩ :=
    exists_galerkin_action_h2_tame_bound_constants (I := I) (M := M) hDim g₀
  refine ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, ?_⟩
  intro δ Ctop B1 ρ P T B hδ hδ0 hδ3 hCtop hB1 hρ hP hreal hcore U
    hUcont hUderiv hUinit Pr hPr0 hPrnn hPrcont hPrderiv hPrbd ε hε hH
  have hRpos : 0 < lowRegularityStateRadius Ctop B1 ρ P :=
    lowRegularityStateRadius_pos hCtop hB1 hρ hP
  obtain ⟨Kmid, hKmid, hmass⟩ := hord hRpos.le hδ hδ0 hδ3
      (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  obtain ⟨Cseed, hCseed, hseed⟩ := exists_zero_state_deTurck_remainder_spectral_bound (I := I) (M := M) g₀ g₀
    hRpos hδ (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
      (ρ := ρ) hP.le hreal) hcore
  change Ctop₂ * Cδ + Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
      Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 at hH
  have hclosure : ∀ N : ℕ, ∀ t ∈ Set.Ico (0 : ℝ) T,
      2 * ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i 3 *
            (U N t i * galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
              (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i) ≤
        (2 * (Ctop₂ * Cδ + Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
              Kr1 * lowRegularityStateRadius Ctop B1 ρ P) + 2 * ε) *
            galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) (3 + 1) t +
          (0 + 6 * Kmid ^ 2 / ε * (1 + galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t)) *
            galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t +
          2 * Cseed 3 * Real.sqrt (galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) +
          Kmid ^ 2 / ε := by
    intro N t _
    have hsplit : ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i =
          (galerkinActionVector (I := I) (M := M) g₀ hRpos.le hδ
            (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
              (ρ := ρ) hP.le hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t)).coeff i +
          (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal
            ⟨0, DifferentialGeometry.Analysis.Parabolic.zero_mem_lowerState
              (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i := by
      intro i hi
      rw [galerkinForceTerm (I := I) (M := M) g₀ hδ hδ0 hδ3 hCtop hB1 hρ hP hreal
        hcore (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i, ite_eq_left hi]
      simp only [galerkinActionVector]
      module
    have hstat : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        tensorSobolevWeight (I := I) (M := M) i 3 *
          ((boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal
            ⟨0, DifferentialGeometry.Analysis.Parabolic.zero_mem_lowerState
              (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i) ^ 2
          ≤ Cseed 3 ^ 2 := by
      have h := hseed 3 (eigenIdxFinset (I := I) (M := M) g₀ N)
      simpa only [boundedDeTurckRemainderOnLowerState, Nat.cast_ofNat] using h
    have hladder :
        Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
            tensorSobolevWeight (I := I) (M := M) i (3 - 1) *
              ((galerkinActionVector (I := I) (M := M) g₀ hRpos.le hδ
                (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                  (ρ := ρ) hP.le hreal)
                (eigenIdxFinset (I := I) (M := M) g₀ N)
                (U N t)).coeff i) ^ 2) ≤
          (Ctop₂ * Cδ + Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
              Kr1 * lowRegularityStateRadius Ctop B1 ρ P) *
              Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                tensorSobolevWeight (I := I) (M := M) i (3 + 1) *
                  (U N t i) ^ 2) +
            (Kmid * (2 + Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                tensorSobolevWeight (I := I) (M := M) i 3 * (U N t i) ^ 2))) *
              Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                tensorSobolevWeight (I := I) (M := M) i 3 * (U N t i) ^ 2) +
            Kmid := by
      rw [show (3 - 1 : ℝ) = 2 by norm_num, show (3 + 1 : ℝ) = 4 by norm_num]
      have hm := hmass (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t)
      nlinarith [hm]
    have hres := two_sum_ladder_add_le (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (3 : ℝ) (U N t)
      (fun i => (galerkinActionVector (I := I) (M := M) g₀ hRpos.le hδ
        (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
          hP.le hreal) (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t)).coeff i)
      (fun i => (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal
        ⟨0, DifferentialGeometry.Analysis.Parabolic.zero_mem_lowerState
          (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i)
      (galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
        (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
        (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t))
      (hCseed 3) hε hsplit hladder hstat
    unfold galerkinEnergy
    refine le_trans hres ?_
    set Eng : ℝ := ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      tensorSobolevWeight (I := I) (M := M) i 3 * (U N t i) ^ 2 with hEngDef
    have hEngnn : (0 : ℝ) ≤ Eng := by
      rw [hEngDef]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg
        (tensorSobolevWeight_nonneg (I := I) (M := M) i 3) (sq_nonneg _))
    have hssq : Real.sqrt Eng ^ 2 = Eng := Real.sq_sqrt hEngnn
    have hsnn : (0 : ℝ) ≤ Real.sqrt Eng := Real.sqrt_nonneg _
    clear_value Eng
    clear hEngDef
    have hbsq : (Kmid * (2 + Real.sqrt Eng)) ^ 2 ≤ 6 * Kmid ^ 2 * (1 + Eng) := by
      nlinarith [hssq, hsnn, sq_nonneg (Kmid * (Real.sqrt Eng - 1)),
        sq_nonneg (Kmid * Real.sqrt Eng)]
    have hmid : (Kmid * (2 + Real.sqrt Eng)) ^ 2 / ε * Eng ≤
        6 * Kmid ^ 2 / ε * (1 + Eng) * Eng := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have h2 := mul_le_mul_of_nonneg_right hbsq hEngnn
      have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hε.le)
      linarith [h3]
    linarith [hmid]
  refine galerkinRiderBound (I := I) (M := M) (g := g₀) (r := 0) (s₀ := 2)
    (U := U) (T := T) (σ := 3)
    (Fseq := fun N t => galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
      (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t))
    (sseq := fun N => eigenIdxFinset (I := I) (M := M) g₀ N)
    (Cδ := 2 * (Ctop₂ * Cδ + Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
      Kr1 * lowRegularityStateRadius Ctop B1 ρ P) + 2 * ε)
    (Cmid := 0) (seed := 2 * Cseed 3) (B0 := 0)
    (c₀ := Kmid ^ 2 / ε) (Crid := 6 * Kmid ^ 2 / ε) (B := B) (P := Pr)
    (by linarith) le_rfl (by linarith [hCseed 3])
    (div_nonneg (sq_nonneg _) hε.le)
    (div_nonneg (by positivity) hε.le)
    hPr0 hPrnn hPrcont hPrderiv hPrbd hUcont hUderiv hclosure ?_
  intro N
  have hz : galerkinEnergy (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 0 = 0 := by
    unfold galerkinEnergy
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hUinit N i]; ring
  rw [hz]

def HasGalerkinEnergyThreeBound (g₀ : SmoothRiemannianMetric I M)
    (Ctop₂ Kr2 Kr1 Kcap : ℝ) : Prop :=
  0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kcap ∧
    ∀ {δ Ctop B1 ρ P T B : ℝ}
      (hδ : δ < 1) (_hδ0 : 0 ≤ δ) (_hδ3 : δ ≤ 1 / 3)
      (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
      (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
          gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ S) δ)
      (_hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
        (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
          hP.le hreal)))
      {U : ℕ → ℝ → TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ}
      (_hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T))
      (_hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
        ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        HasDerivWithinAt (fun u => U N u i)
          (-(TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
            galerkinTameForce (I := I) (M := M) g₀ 1
              (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
              (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
          (Set.Ici t) t)
      (_hUinit : ∀ N i, U N 0 i = 0)
      {Pr : ℕ → ℝ → ℝ}
      (_hPr0 : ∀ N, Pr N 0 = 0)
      (_hPrnn : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Pr N t)
      (_hPrcont : ∀ N, ContinuousOn (Pr N) (Set.Icc (0 : ℝ) T))
      (_hPrderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
        HasDerivWithinAt (Pr N)
          (galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) (Set.Ici t) t)
      (_hPrbd : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, Pr N t ≤ B)
      {ε : ℝ}, 0 < ε →
        Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
            Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
            Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
        ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t ≤ Φ

theorem exists_galerkin_energy_three_bound_parameters (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ Ctop₂ Kr2 Kr1 Kcap : ℝ, HasGalerkinEnergyThreeBound (I := I) (M := M) g₀ Ctop₂ Kr2 Kr1 Kcap := by
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, hord⟩ :=
    exists_galerkin_energy_three_bound_parameters_explicit (I := I) (M := M) hDim g₀
  exact ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, hord⟩

theorem exists_uniform_galerkin_energy_three_bound (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ Ctop B1 ρ P T B : ℝ}
    (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
      (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)))
    {U : ℕ → ℝ → TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ}
    (hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T))
    (hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      HasDerivWithinAt (fun u => U N u i)
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
          galerkinTameForce (I := I) (M := M) g₀ 1
            (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
        (Set.Ici t) t)
    (hUinit : ∀ N i, U N 0 i = 0)
    {Pr : ℕ → ℝ → ℝ}
    (hPr0 : ∀ N, Pr N 0 = 0)
    (hPrnn : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Pr N t)
    (hPrcont : ∀ N, ContinuousOn (Pr N) (Set.Icc (0 : ℝ) T))
    (hPrderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (Pr N)
        (galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) (Set.Ici t) t)
    (hPrbd : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, Pr N t ≤ B) :
    ∃ Ctop₂ Kr2 Kr1 Cδ : ℝ, 0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Cδ ∧
      ∀ {ε : ℝ}, 0 < ε →
        Ctop₂ * Cδ + Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
            Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
        ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t ≤ Φ := by
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, hord⟩ :=
    exists_galerkin_energy_three_bound_parameters_explicit (I := I) (M := M) hDim g₀
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  refine ⟨Ctop₂, Kr2, Kr1, Cδ, hCtop₂, hKr2, hKr1,
    mul_nonneg hKcap (div_nonneg hδ0 (sq_nonneg _)), ?_⟩
  intro ε hε hH
  exact hord hδ hδ0 hδ3 hCtop hB1 hρ hP hreal hcore hUcont hUderiv hUinit
    hPr0 hPrnn hPrcont hPrderiv hPrbd hε (by simpa only [Cδ] using hH)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/H3.lean ======
