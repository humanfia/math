-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Matrix/PositiveRankOne.lean, DifferentialGeometry/Analysis/Matrix/PositiveRankOneField.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/JointMetricExtensionRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/PositiveRankOneCoefficients.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.MetricExtension
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
import Submission.DG.Geometry.Metric.Convergence.Compactness.Precompactness
import Submission.DG.Geometry.Curvature.Naturality.OpenSubtype
import Submission.DG.Analysis.Calculus.Inverse.MatrixSmoothness
import Submission.DG.Geometry.Operator.Laplacian.VossWeylFormula

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Matrix/PositiveRankOne.lean ======
section



noncomputable section

open Filter
open scoped BigOperators ContDiff Topology MatrixOrder Matrix.Norms.Elementwise

namespace DifferentialGeometry.Analysis

private def coordinateVector {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ :=
  Pi.single i 1

private theorem sum_rank_one_pairs
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B.IsSymm) (ε : ℝ) (p q : ι) :
    (∑ i, ∑ j,
      ((ε + B i j / 4) * ((coordinateVector i : ι → ℝ) p + coordinateVector j p) *
          (coordinateVector i q + coordinateVector j q) +
        (ε - B i j / 4) * (coordinateVector i p - coordinateVector j p) *
          (coordinateVector i q - coordinateVector j q))) =
      4 * (Fintype.card ι : ℝ) * ε * (if p = q then 1 else 0) + B p q := by
  have hpair (i j : ι) :
      ((ε + B i j / 4) * ((coordinateVector i : ι → ℝ) p + coordinateVector j p) *
          (coordinateVector i q + coordinateVector j q) +
        (ε - B i j / 4) * (coordinateVector i p - coordinateVector j p) *
          (coordinateVector i q - coordinateVector j q)) =
      2 * ε * (coordinateVector i p * coordinateVector i q) +
        2 * ε * (coordinateVector j p * coordinateVector j q) +
        B i j / 2 * (coordinateVector i p * coordinateVector j q) +
        B i j / 2 * (coordinateVector j p * coordinateVector i q) := by
    ring
  simp_rw [hpair]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i : ι, (coordinateVector i : ι → ℝ) p * coordinateVector i q) =
      if p = q then 1 else 0 := by
    simp [coordinateVector, Pi.single_apply, mul_ite]
  have hfirst : (∑ i : ι, ∑ j : ι,
      2 * ε * ((coordinateVector i : ι → ℝ) p * coordinateVector i q)) =
      (Fintype.card ι : ℝ) * (2 * ε) * (if p = q then 1 else 0) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hdiag]
    ring
  have hsecond : (∑ i : ι, ∑ j : ι,
      2 * ε * ((coordinateVector j : ι → ℝ) p * coordinateVector j q)) =
      (Fintype.card ι : ℝ) * (2 * ε) * (if p = q then 1 else 0) := by
    simp only [← Finset.mul_sum, hdiag, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hthird : (∑ i : ι, ∑ j : ι,
      B i j / 2 * ((coordinateVector i : ι → ℝ) p * coordinateVector j q)) = B p q / 2 := by
    simp [coordinateVector, Pi.single_apply, mul_ite]
  have hfourth : (∑ i : ι, ∑ j : ι,
      B i j / 2 * ((coordinateVector j : ι → ℝ) p * coordinateVector i q)) = B q p / 2 := by
    simp [coordinateVector, Pi.single_apply, mul_ite]
  rw [hfirst, hsecond, hthird, hfourth, hB.apply p q]
  ring

private theorem exists_positive_rank_one_near_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ (v : ι ⊕ ((ι × ι) ⊕ (ι × ι)) → ι → ℝ)
      (a : ι ⊕ ((ι × ι) ⊕ (ι × ι)) → Matrix ι ι ℝ → ℝ),
      (∀ k, ContDiff ℝ ∞ (a k)) ∧
      (∀ᶠ A in 𝓝 (1 : Matrix ι ι ℝ), ∀ k, 0 < a k A) ∧
      ∀ A : Matrix ι ι ℝ, A.IsSymm →
        ∀ i j, A i j = ∑ k, a k A * v k i * v k j := by
  let ε : ℝ := (8 * ((Fintype.card ι : ℝ) + 1))⁻¹
  let d : ℝ := 1 - 4 * (Fintype.card ι : ℝ) * ε
  let v : ι ⊕ ((ι × ι) ⊕ (ι × ι)) → ι → ℝ :=
    Sum.elim (fun i ↦ coordinateVector i)
      (Sum.elim (fun ij ↦ coordinateVector ij.1 + coordinateVector ij.2)
        (fun ij ↦ coordinateVector ij.1 - coordinateVector ij.2))
  let a : ι ⊕ ((ι × ι) ⊕ (ι × ι)) → Matrix ι ι ℝ → ℝ :=
    Sum.elim (fun _ _ ↦ d)
      (Sum.elim (fun ij A ↦ ε + (A - 1) ij.1 ij.2 / 4)
        (fun ij A ↦ ε - (A - 1) ij.1 ij.2 / 4))
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hd : 0 < d := by
    have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    have hden : 0 < 8 * ((Fintype.card ι : ℝ) + 1) := by positivity
    dsimp [d, ε]
    apply (mul_pos_iff_of_pos_right hden).mp
    field_simp
    ring_nf
    positivity
  have ha (k) : ContDiff ℝ ∞ (a k) := by
    rcases k with i | ij
    · exact contDiff_const
    · rcases ij with ij | ij
      · exact contDiff_const.add
          (((contDiff_apply_apply ℝ ℝ ij.1 ij.2).sub contDiff_const).div_const 4)
      · exact contDiff_const.sub
          (((contDiff_apply_apply ℝ ℝ ij.1 ij.2).sub contDiff_const).div_const 4)
  have ha1 (k) : 0 < a k 1 := by
    rcases k with i | ij
    · exact hd
    · rcases ij with ij | ij <;> simpa [a] using hε
  refine ⟨v, a, ha, ?_, ?_⟩
  · rw [eventually_all]
    intro k
    exact (ha k).continuous.continuousAt.tendsto.eventually_const_lt (ha1 k)
  · intro A hA p q
    have hB : (A - 1).IsSymm := hA.sub Matrix.isSymm_one
    have hsum := sum_rank_one_pairs (A - 1) hB ε p q
    have hdiag : (∑ i : ι, d * (coordinateVector i : ι → ℝ) p * coordinateVector i q) =
        d * (if p = q then 1 else 0) := by
      simp [coordinateVector, Pi.single_apply, mul_ite]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, a, v, Sum.elim_inl,
      Sum.elim_inr, Pi.add_apply, Pi.sub_apply]
    simp only [Finset.sum_add_distrib] at hsum
    rw [hsum, hdiag]
    simp only [Matrix.sub_apply, Matrix.one_apply, d]
    ring

private theorem exists_invertible_mul_transpose_of_posDef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ C : Matrix ι ι ℝ, IsUnit C.det ∧ A = C * C.transpose := by
  obtain ⟨C, hC⟩ :=
    CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hA.posSemidef.nonneg
  have hfactor : A = C * C.transpose := by
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hC
  refine ⟨C, ?_, hfactor⟩
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [hfactor, Matrix.det_mul, Matrix.det_transpose] at hd
  exact isUnit_of_mul_isUnit_left hd

private theorem contDiff_matrix_congruence
    {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (fun A : Matrix ι ι ℝ ↦ C * A * C.transpose) := by
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  simp only [Matrix.mul_apply]
  refine ContDiff.sum fun k _ ↦ ?_
  refine ContDiff.mul ?_ contDiff_const
  exact ContDiff.sum fun l _ ↦
    contDiff_const.mul (contDiff_apply_apply ℝ ℝ l k)

theorem exists_contDiff_positive_rank_one_decomposition
    {ι : Type*} [Fintype ι] {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) :
    ∃ (N : ℕ) (v : Fin N → ι → ℝ) (a : Fin N → Matrix ι ι ℝ → ℝ),
      (∀ k, ContDiff ℝ ∞ (a k)) ∧
      (∀ᶠ A in 𝓝 A₀, ∀ k, 0 < a k A) ∧
      ∀ A : Matrix ι ι ℝ, A.IsSymm →
        ∀ i j, A i j = ∑ k, a k A * v k i * v k j := by
  classical
  obtain ⟨C, hC, hfactor⟩ := exists_invertible_mul_transpose_of_posDef hA₀
  let F : Matrix ι ι ℝ → Matrix ι ι ℝ := fun A ↦ C⁻¹ * A * C⁻¹.transpose
  have hF : ContDiff ℝ ∞ F := contDiff_matrix_congruence C⁻¹
  have hF₀ : F A₀ = 1 := by
    calc
      F A₀ = (C⁻¹ * C) * (C⁻¹ * C).transpose := by
        simp only [F, hfactor, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul C hC]; simp
  have hsymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) : (F A).IsSymm := by
    change (C⁻¹ * A * C⁻¹.transpose).transpose = _
    simp only [F, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  have hrec (A : Matrix ι ι ℝ) : C * F A * C.transpose = A := by
    calc
      C * F A * C.transpose = (C * C⁻¹) * A * (C * C⁻¹).transpose := by
        simp only [F, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A := by rw [Matrix.mul_nonsing_inv C hC]; simp
  obtain ⟨w, b, hb, hpos, hrep⟩ := exists_positive_rank_one_near_one (ι := ι)
  let κ := ι ⊕ ((ι × ι) ⊕ (ι × ι))
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let v : Fin (Fintype.card κ) → ι → ℝ := fun k ↦ C.mulVec (w (e k))
  let a : Fin (Fintype.card κ) → Matrix ι ι ℝ → ℝ := fun k A ↦ b (e k) (F A)
  refine ⟨Fintype.card κ, v, a, ?_, ?_, ?_⟩
  · intro k
    exact (hb (e k)).comp hF
  · have hnear : ∀ᶠ A in 𝓝 A₀, ∀ k, 0 < b k (F A) := by
      have ht : Tendsto F (𝓝 A₀) (𝓝 (1 : Matrix ι ι ℝ)) := by
        rw [← hF₀]
        exact hF.continuous.continuousAt.tendsto
      exact ht.eventually hpos
    filter_upwards [hnear] with A hA k
    exact hA (e k)
  · intro A hA i j
    have hdec : F A = ∑ k, b k (F A) • Matrix.vecMulVec (w k) (w k) := by
      ext p q
      simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, mul_assoc] using hrep (F A) (hsymm hA) p q
    have hentry : A i j =
        ∑ k : κ, b k (F A) * C.mulVec (w k) i * C.mulVec (w k) j := by
      calc
        A i j = (C * F A * C.transpose) i j := by rw [hrec]
        _ = _ := by
          nth_rw 1 [hdec]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
            Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
            smul_eq_mul, mul_assoc]
          rfl
    rw [hentry]
    exact (Equiv.sum_comp e (fun k : κ ↦
      b k (F A) * C.mulVec (w k) i * C.mulVec (w k) j)).symm

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Matrix/PositiveRankOne.lean ======

-- ====== begin DifferentialGeometry/Analysis/Matrix/PositiveRankOneField.lean ======
section



noncomputable section

open Filter
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

namespace DifferentialGeometry.Analysis

theorem exists_contDiffOn_positive_rank_one_decomposition
    {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {A : P → Matrix ι ι ℝ} {x : P} {n : ℕ}
    (hA : ContDiffAt ℝ n A x)
    (hsymm : ∀ᶠ y in 𝓝 x, (A y).IsSymm) (hpos : (A x).PosDef) :
    ∃ (N : ℕ) (v : Fin N → ι → ℝ) (a : Fin N → P → ℝ) (U : Set P),
      IsOpen U ∧ x ∈ U ∧
      (∀ k, ContDiffOn ℝ n (a k) U) ∧
      (∀ y ∈ U, ∀ k, 0 < a k y) ∧
      ∀ y ∈ U, ∀ i j, A y i j = ∑ k, a k y * v k i * v k j := by
  obtain ⟨N, v, b, hb, hpositive, hrep⟩ :=
    exists_contDiff_positive_rank_one_decomposition hpos
  obtain ⟨W, hW, hAW⟩ := hA.contDiffOn le_rfl (by simp)
  have hnear : ∀ᶠ y in 𝓝 x, ∀ k, 0 < b k (A y) :=
    hA.continuousAt.tendsto.eventually hpositive
  have hgood : ∀ᶠ y in 𝓝 x, y ∈ W ∧ (∀ k, 0 < b k (A y)) ∧ (A y).IsSymm := by
    filter_upwards [hW, hnear, hsymm] with y hy hp hs
    exact ⟨hy, hp, hs⟩
  obtain ⟨U, hU, hopen, hx⟩ := mem_nhds_iff.mp hgood
  refine ⟨N, v, fun k y ↦ b k (A y), U, hopen, hx, ?_, ?_, ?_⟩
  · intro k
    exact (contDiff_infty.mp (hb k) n).comp_contDiffOn
      (hAW.mono fun y hy ↦ (hU hy).1)
  · intro y hy k
    exact (hU hy).2.1 k
  · intro y hy i j
    exact hrep (A y) (hU hy).2.2 i j

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Matrix/PositiveRankOneField.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/JointMetricExtensionRegularity.lean ======
section



noncomputable section

open Bundle Filter Manifold
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
  {X : PointedFlowSeq (I := I)} {P : PointedRiemannianManifold (I := I)}
  {subseq : Nat → Nat} (Φ : PointedCGHMaps (I := I) X P subseq)

theorem contDiffAt_gSeqExt_chartGramOnE_of_solution
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (k : Nat)
    {D : RealTimeInterval}
    (S : letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
          sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
          sourceDomCharted (I := I) Φ k
      letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
          sourceDomSmooth (I := I) Φ k
      SolutionOn (I := I) (M := SourceDomain (I := I) Φ k) D)
    (hS : letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
          sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
          sourceDomCharted (I := I) Φ k
      letI : T2Space (SourceDomain (I := I) Φ k) :=
          sourceDomT2 (I := I) Φ k
      letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
          sourceDomSmooth (I := I) Φ k
      letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
          sourceDomSigmaOf (I := I) Φ k (hsrc k)
      DifferentialGeometry.PDE.RicciFlow.IsSolutionOn (I := I) S)
    (hmetric : letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
          sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
          sourceDomCharted (I := I) Φ k
      letI : T2Space (SourceDomain (I := I) Φ k) :=
          sourceDomT2 (I := I) Φ k
      letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
          sourceDomSmooth (I := I) Φ k
      letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
          sourceDomSigmaOf (I := I) Φ k (hsrc k)
      ∀ (t : Real) (x : SourceDomain (I := I) Φ k)
        (v w : TangentSpace I x),
        (sourceMetric (I := I) Φ hsrc htgt k t).inner x v w =
          (S.family.metric t).inner x v w)
    (x₀ : P.M) (i j : Fin (Module.finrank Real E)) (q : Real × E)
    (hqt : q.1 ∈ D.regular)
    (hqtarget : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      q.2 ∈ (extChartAt I x₀).target)
    (hqgrow : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      (extChartAt I x₀).symm q.2 ∈ bf.grow k) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    ContDiffAt Real ∞
      (fun p : Real × E =>
        chartGramOnE (I := I)
          (gSeqExt (I := I) Φ R bf hsrc htgt k p.1) x₀ i j p.2) q := by
  let : CompleteSpace E := FiniteDimensional.complete Real E
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) P.M := by
    change IsManifold I ∞ P.M
    infer_instance
  classical
  set y : E := q.2 with hy
  have hytarget : y ∈ (extChartAt I x₀).target := hqtarget
  set x : P.M := (extChartAt I x₀).symm y with hx
  have hxchart : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hytarget
  have hxy : extChartAt I x₀ x = y := by
    simpa only [x] using (extChartAt I x₀).right_inv hytarget
  have hxgrow : x ∈ bf.grow k := hqgrow
  have hxsource : x ∈ Φ.source k := bf.grow_subset k hxgrow
  obtain ⟨σi, hσi⟩ := exists_section_eqOn_compact (I := I) x₀
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) isCompact_singleton
    (Set.singleton_subset_iff.mpr (by simpa only [extChartAt_source] using hxchart))
  obtain ⟨σj, hσj⟩ := exists_section_eqOn_compact (I := I) x₀
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) isCompact_singleton
    (Set.singleton_subset_iff.mpr (by simpa only [extChartAt_source] using hxchart))
  let : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  let : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  let : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
    sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let sourceSigma : SigmaCompactSpace ↥(sourceOpen (I := I) Φ k) :=
    sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let sourceT2 : T2Space ↥(sourceOpen (I := I) Φ k) :=
    sourceDomT2 (I := I) Φ k
  let Vi := @DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection E inferInstance
    inferInstance inferInstance H inferInstance I P.M P.topology P.charted P.smooth
    (sourceOpen (I := I) Φ k) σi
  let Vj := @DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection E inferInstance
    inferInstance inferInstance H inferInstance I P.M P.topology P.charted P.smooth
    (sourceOpen (I := I) Φ k) σj
  let : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k)
      (n := (∞ : WithTop ℕ∞)) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k)
      (n := (∞ : WithTop ℕ∞)) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (SourceDomain (I := I) Φ k)
    infer_instance
  let V : Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : SourceDomain (I := I) Φ k → Type _) := ![Vi, Vj]
  let xU : SourceDomain (I := I) Φ k := ⟨x, hxsource⟩
  let core : E → SourceDomain (I := I) Φ k := fun z =>
    if hz : (extChartAt I x₀).symm z ∈ Φ.source k then
      ⟨(extChartAt I x₀).symm z, hz⟩
    else xU
  have htend : Filter.Tendsto (extChartAt I x₀).symm (𝓝 y) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm'' (I := I) (x := x₀) hytarget).tendsto
    rwa [show (extChartAt I x₀).symm y = x by rfl] at h
  have hevSource : ∀ᶠ z in 𝓝 y, (extChartAt I x₀).symm z ∈ Φ.source k :=
    htend.eventually ((Φ.source_open k).mem_nhds hxsource)
  have hcoreEq : (fun z : E => ((core z : SourceDomain (I := I) Φ k) : P.M)) =ᶠ[𝓝 y]
      (extChartAt I x₀).symm := by
    filter_upwards [hevSource] with z hz
    simp only [core, dite_eq_left hz]
  have hsymm : ContMDiffAt 𝓘(Real, E) I (∞ : WithTop ℕ∞)
      (extChartAt I x₀).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := (∞ : WithTop ℕ∞)) x₀).contMDiffAt
      ((isOpen_extChartAt_target (I := I) x₀).mem_nhds hytarget)
  have hcoreVal : ContMDiffAt 𝓘(Real, E) I (∞ : WithTop ℕ∞)
      (fun z : E => ((core z : SourceDomain (I := I) Φ k) : P.M)) y :=
    hsymm.congr_of_eventuallyEq hcoreEq
  have hcore : ContMDiffAt 𝓘(Real, E) I (∞ : WithTop ℕ∞) core y := by
    rw [contMDiffAt_iff] at hcoreVal ⊢
    obtain ⟨hcont, hdiff⟩ := hcoreVal
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (by simpa [Function.comp_def] using hcont), ?_⟩
    convert hdiff using 2
    funext z
    rfl
  have hmap : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, E))
      (𝓘(Real, Real).prod I) (∞ : WithTop ℕ∞)
      (fun p : Real × E => (p.1, core p.2)) q := by
    exact contMDiffAt_fst.prodMk (hcore.comp q contMDiffAt_snd)
  have hsrcSmooth := solutionMetricJointAt (I := I) (x := core y) S
    hS (D.regular_isOpen.mem_nhds hqt) V
  have hlocalMD := hsrcSmooth.comp q hmap
  let G : Real × E → Real := fun p =>
    (S.family.metric p.1).inner (core p.2)
      (V 0 (core p.2)) (V 1 (core p.2))
  have hlocalMD' : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, E))
      𝓘(Real, Real) (∞ : WithTop ℕ∞) G q := by
    apply hlocalMD.congr_of_eventuallyEq
    filter_upwards [] with p
    simp only [G, solutionMetricField, Tensor0SBundle.metricTensorField_apply,
      Function.comp_apply]
  have hlocal : ContDiffAt Real (∞ : WithTop ℕ∞) G q := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hlocalMD'
  obtain ⟨W, hWopen, hgrowW, hWone⟩ := bf.chi_one k
  have hσi0 : ∀ᶠ z in 𝓝 x,
      σi z = TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I)
        x₀ ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) z :=
    hσi.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  have hσj0 : ∀ᶠ z in 𝓝 x,
      σj z = TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I)
        x₀ ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) z :=
    hσj.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  have hevY : ∀ᶠ z in 𝓝 y,
      z ∈ (extChartAt I x₀).target ∧
      (extChartAt I x₀).symm z ∈ Φ.source k ∧
      (extChartAt I x₀).symm z ∈ W ∧
      σi ((extChartAt I x₀).symm z) =
        TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I)
          x₀ ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          ((extChartAt I x₀).symm z) ∧
      σj ((extChartAt I x₀).symm z) =
        TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I)
          x₀ ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
          ((extChartAt I x₀).symm z) := by
    filter_upwards [
      (isOpen_extChartAt_target (I := I) x₀).mem_nhds hytarget,
      hevSource, htend.eventually (hWopen.mem_nhds (hgrowW hxgrow)),
      htend.eventually hσi0, htend.eventually hσj0] with z hzt hzs hzW hzi hzj
    exact ⟨hzt, hzs, hzW, hzi, hzj⟩
  let F : Real × E → Real := fun p =>
    chartGramOnE (I := I) (gSeqExt (I := I) Φ R bf hsrc htgt k p.1) x₀ i j p.2
  have hFG : F =ᶠ[𝓝 q] G := by
    filter_upwards [(continuous_snd.tendsto q).eventually hevY] with p hp
    rcases hp with ⟨hpt, hps, hpW, hpi, hpj⟩
    set z : P.M := (extChartAt I x₀).symm p.2 with hz
    have hcorez : core p.2 = (⟨z, hps⟩ : SourceDomain (I := I) Φ k) := by
      simp only [core, dite_eq_left hps, z]
    have hViz : Vi (⟨z, hps⟩ : SourceDomain (I := I) Φ k) = σi z := by
      exact @DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection_apply E
        inferInstance
        inferInstance inferInstance H inferInstance I P.M P.topology P.charted P.smooth
        (sourceOpen (I := I) Φ k) σi ⟨z, hps⟩
    have hVjz : Vj (⟨z, hps⟩ : SourceDomain (I := I) Φ k) = σj z := by
      exact @DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection_apply E
        inferInstance
        inferInstance inferInstance H inferInstance I P.M P.topology P.charted P.smooth
        (sourceOpen (I := I) Φ k) σj ⟨z, hps⟩
    have hV0 : V 0 (⟨z, hps⟩ : SourceDomain (I := I) Φ k) = σi z := by
      simpa only [V, Matrix.cons_val_zero] using hViz
    have hV1 : V 1 (⟨z, hps⟩ : SourceDomain (I := I) Φ k) = σj z := by
      simpa only [V, Matrix.cons_val_one, Matrix.cons_val_zero] using hVjz
    simp only [F, G, chartGramOnE_def, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
    rw [hcorez]
    rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc htgt k p.1 z hps
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i z) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j z),
      hWone z hpW, hV0, hV1]
    simp only [one_smul, sub_self, zero_smul, add_zero]
    rw [hpi, hpj]
    exact hmetric p.1 ⟨z, hps⟩ _ _
  have hF : ContDiffAt Real (∞ : WithTop ℕ∞) F q :=
    hlocal.congr_of_eventuallyEq hFG
  exact hF

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/JointMetricExtensionRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/PositiveRankOneCoefficients.lean ======
section



noncomputable section

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq (I := I)} {P : PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem contDiffAt_gSeqExt_chartDensity_mul_chartInvGram
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (k : ℕ) (a : P.M) (q : ℝ × E) (hqt : q.1 ∈ X.D.regular)
    (hqtarget : q.2 ∈ (extChartAt I a).target)
    (hqgrow : (extChartAt I a).symm q.2 ∈ bf.grow k) :
    ContDiffAt ℝ ∞
      (fun z : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
        chartDensityOnE (gSeqExt Φ R bf hsrc htgt k z.1) a z.2 *
          chartInvGramOnE (gSeqExt Φ R bf hsrc htgt k z.1) a i j z.2) q := by
  let G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun z i j => chartGramOnE (gSeqExt Φ R bf hsrc htgt k z.1) a i j z.2
  have hG : ContDiffAt ℝ ∞ G q := by
    apply contDiffAt_pi' fun i => contDiffAt_pi' fun j => ?_
    exact contDiffAt_gSeqExt_chartGramOnE_of_solution Φ k
      (sourceFlow Φ k (hsrc k) (htgt k))
      (isSolutionOn_sourceFlow Φ k (hsrc k) (htgt k))
      (fun _ _ _ _ => rfl) a i j q hqt hqtarget hqgrow
  have hdet : (G q).det ≠ 0 :=
    (chartGramMatrix_det_pos (gSeqExt Φ R bf hsrc htgt k q.1) a
      (extChartAt_symm_mem_trivializationAt_baseSet a hqtarget)).ne'
  apply contDiffAt_pi' fun i => contDiffAt_pi' fun j => ?_
  have hQ : ContDiffAt ℝ ∞
      (fun A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ =>
        Real.sqrt A.det * A⁻¹ i j) (G q) :=
    ((Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).contDiffAt.sqrt hdet).mul
      (DifferentialGeometry.Analysis.contDiffAt_inv_of_entries id
        (fun k l => contDiff_pi.mp (contDiff_pi.mp contDiff_id k) l) hdet i j)
  exact hQ.comp q hG

theorem exists_contDiffOn_gSeqExt_positive_rank_one_decomposition_one_sub
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (k : ℕ) (a : P.M) (q : ℝ × E) (hqt : 1 - q.1 ∈ X.D.regular)
    (hqtarget : q.2 ∈ (extChartAt I a).target)
    (hqgrow : (extChartAt I a).symm q.2 ∈ bf.grow k) (r : ℕ) :
    ∃ (N : ℕ) (v : Fin N → E) (w : Fin N → ℝ × E → ℝ) (U : Set (ℝ × E)),
      IsOpen U ∧ q ∈ U ∧
      U ⊆ {z | 1 - z.1 ∈ X.D.regular ∧ z.2 ∈ (extChartAt I a).target} ∧
      (∀ l, ContDiffOn ℝ r (w l) U) ∧
      (∀ z ∈ U, ∀ l, 0 < w l z) ∧
      ∀ z ∈ U, ∀ i j : Fin (Module.finrank ℝ E),
        chartDensityOnE (gSeqExt Φ R bf hsrc htgt k (1 - z.1)) a z.2 *
          chartInvGramOnE (gSeqExt Φ R bf hsrc htgt k (1 - z.1)) a i j z.2 =
          ∑ l, w l z * (chartModelBasis E).repr (v l) i *
            (chartModelBasis E).repr (v l) j := by
  classical
  let C : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun z i j => chartDensityOnE (gSeqExt Φ R bf hsrc htgt k (1 - z.1)) a z.2 *
      chartInvGramOnE (gSeqExt Φ R bf hsrc htgt k (1 - z.1)) a i j z.2
  have hC : ContDiffAt ℝ ∞ C q :=
    (contDiffAt_gSeqExt_chartDensity_mul_chartInvGram Φ R bf hsrc htgt k a
      (1 - q.1, q.2) hqt hqtarget hqgrow).comp q
      ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)
  have hpos (z : ℝ × E) (hz : z.2 ∈ (extChartAt I a).target) : (C z).PosDef := by
    exact (chartInvGramOnE_posDef (gSeqExt Φ R bf hsrc htgt k (1 - z.1)) a hz).smul
      (chartDensity_pos (gSeqExt Φ R bf hsrc htgt k (1 - z.1)) a
        (extChartAt_symm_mem_trivializationAt_baseSet a hz))
  have hsymm : ∀ᶠ z in 𝓝 q, (C z).IsSymm := by
    filter_upwards [(continuous_snd.tendsto q).eventually
      ((isOpen_extChartAt_target a).mem_nhds hqtarget)] with z hz
    exact Matrix.isHermitian_iff_isSymm.mp (hpos z hz).isHermitian
  obtain ⟨N, v, w, U, hU, hqU, hw, hwp, hrep⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_positive_rank_one_decomposition (n := r)
      (hC.of_le (by exact_mod_cast le_top)) hsymm (hpos q hqtarget)
  let V : Set (ℝ × E) :=
    {z | 1 - z.1 ∈ X.D.regular ∧ z.2 ∈ (extChartAt I a).target}
  have hV : IsOpen V :=
    (X.D.regular_isOpen.preimage (continuous_const.sub continuous_fst)).inter
      ((isOpen_extChartAt_target a).preimage continuous_snd)
  refine ⟨N, fun l => (chartModelBasis E).equivFun.symm (v l), w, U ∩ V,
    hU.inter hV, ⟨hqU, hqt, hqtarget⟩, inter_subset_right, ?_, ?_, ?_⟩
  · intro l
    exact (hw l).mono inter_subset_left
  · intro z hz l
    exact hwp z hz.1 l
  · intro z hz i j
    simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hrep z hz.1 i j

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/PositiveRankOneCoefficients.lean ======
