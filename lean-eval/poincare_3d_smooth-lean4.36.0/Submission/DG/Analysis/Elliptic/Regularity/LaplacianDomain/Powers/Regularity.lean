-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Powers/Basic.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpFour.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/InteriorH2.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/VariationalIdentity/SuccessorSource.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/VariationalIdentity/InductiveSuccessor.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/EffectiveSourceRegularity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/EffectiveSourceSuccessorRegularity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/Bootstrap/ChartHmJump.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Powers/Regularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.Defs
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.BaseFChart.MemWkpTwoTwo
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.DifferentiatedData
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.Bootstrap.ChartHm
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.DerivedData
import Submission.DG.Analysis.Elliptic.Regularity.ChartBilinear.UniformDiffQuotBoundFromDomain.WeakPartialDerivativeBound
import Submission.DG.Analysis.Elliptic.Regularity.ChartHk.H2NonSmooth
import Submission.DG.Analysis.Sobolev.Approximation.Density.Smooth
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.Differentiated.CrossTermIBP
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.SmoothCoefWeakPartialIBP
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.BaseFChart.PolymorphicRegularity
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.MixedPartials
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import Submission.DG.Analysis.Elliptic.Regularity.ChartPushed.MemWkpThreeSmooth
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.Bootstrap.H2RegularitySuccessor

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Powers/Basic.lean ======
section


noncomputable section

open Manifold MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem laplacianDomainPow_le_of_le
    (g : SmoothRiemannianMetric I M) {k j : ℕ} (hjk : j ≤ k)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g k) :
    u_h ∈ laplacianDomainPow (I := I) (M := M) g j := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j + d := Nat.exists_eq_add_of_le hjk
  subst hd
  clear hjk
  induction d with
  | zero =>
      simpa using hu_h
  | succ d ih =>
      have h_succ_eq : j + (d + 1) = (j + d) + 1 := by ring
      rw [h_succ_eq] at hu_h
      have hu_h_jd : u_h ∈ laplacianDomainPow (I := I) (M := M) g (j + d) := by
        rw [DifferentialGeometry.Analysis.Laplacian.laplacianDomainPow_succ_mem_iff] at hu_h
        obtain ⟨f, hf⟩ := hu_h
        by_cases h_jd_zero : j + d = 0
        · rw [h_jd_zero]
          rw [DifferentialGeometry.Analysis.Laplacian.laplacianDomainPow_zero]
          exact Submodule.mem_top
        · obtain ⟨n, hn⟩ : ∃ n : ℕ, j + d = n + 1 :=
            Nat.exists_eq_succ_of_ne_zero h_jd_zero
          rw [hn] at hf ⊢
          rw [DifferentialGeometry.Analysis.Laplacian.iteratedResolventL2_succ_apply] at hf
          rw [DifferentialGeometry.Analysis.Laplacian.laplacianDomainPow_succ_mem_iff]
          refine ⟨DifferentialGeometry.Analysis.Laplacian.resolventL2
            (I := I) (M := M) g f, ?_⟩
          rw [hf]
          congr 1
          have h1 : DifferentialGeometry.Analysis.Laplacian.iteratedResolventL2
              (I := I) (M := M) g n
              (DifferentialGeometry.Analysis.Laplacian.resolventL2
                (I := I) (M := M) g f) =
            DifferentialGeometry.Analysis.Laplacian.iteratedResolventL2
              (I := I) (M := M) g (n + 1) f := by
            rw [DifferentialGeometry.Analysis.Laplacian.iteratedResolventL2_add]
            rfl
          have h2 : DifferentialGeometry.Analysis.Laplacian.resolventL2
              (I := I) (M := M) g
              (DifferentialGeometry.Analysis.Laplacian.iteratedResolventL2
                (I := I) (M := M) g n f) =
            DifferentialGeometry.Analysis.Laplacian.iteratedResolventL2
              (I := I) (M := M) g (n + 1) f := by
            rw [DifferentialGeometry.Analysis.Laplacian.iteratedResolventL2_succ_apply]
          rw [h1, h2]
      exact ih hu_h_jd

theorem laplacianDomainPow_succ_exists_resolvent_preimage
    (g : SmoothRiemannianMetric I M) {k : ℕ} (hk_pos : 1 ≤ k)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g (k + 1)) :
    ∃ v_h : H1Compl (I := I) (M := M) g,
      v_h ∈ laplacianDomainPow (I := I) (M := M) g k ∧
      H1ComplToLp (I := I) (M := M) g v_h =
        laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g k hu_h⟩ := by
  classical
  rw [laplacianDomainPow_succ_mem_iff] at hu_h
  obtain ⟨f, hf⟩ := hu_h
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h_apply :
      iteratedResolventL2 (I := I) (M := M) g (k' + 1) f =
        resolventL2 (I := I) (M := M) g
          (iteratedResolventL2 (I := I) (M := M) g k' f) :=
    iteratedResolventL2_succ_apply (I := I) (M := M) g k' f
  have h_resolventL2_apply : resolventL2 (I := I) (M := M) g
        (iteratedResolventL2 (I := I) (M := M) g k' f) =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g
          (iteratedResolventL2 (I := I) (M := M) g k' f)) := by
    rfl
  refine ⟨resolvent (I := I) (M := M) g
    (iteratedResolventL2 (I := I) (M := M) g k' f), ?_, ?_⟩
  · rw [laplacianDomainPow_succ_mem_iff]
    refine ⟨f, rfl⟩
  · apply resolvent_injective (I := I) (M := M) g
    rw [resolvent_laplacianDomain_preimage_eq]
    rw [← h_resolventL2_apply]
    rw [← h_apply]
    exact hf.symm

end DifferentialGeometry.Analysis.Laplacian

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Powers/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpFour.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartPushedMemWkpFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChosenThirdMixedPartialChartPushed
open DifferentialGeometry.Analysis.Laplacian.DiffChartSecondOrderEffectiveSource
open DifferentialGeometry.Analysis.Laplacian.BaseFChartMemW22
open DifferentialGeometry.Analysis.Laplacian.ChosenFChartDerivMemW1p
open DifferentialGeometry.Analysis.Laplacian.TwiceDifferentiatedVariationalIdentity
open DifferentialGeometry.Analysis.Laplacian.ChartPushedMemWkpFourSmooth

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private lemma twice_diff_identities_at
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ∀ l₁ l₂ : Fin (Module.finrank ℝ E),
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α →
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenThirdMixedPartialChartPushedU
                  (I := I) (M := M) g α u_h i l₁ l₂ y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN))
        + (∫ y in chartTargetEuclid (I := I) (M := M) α,
            densityOnEuclid (I := I) g α y *
              chosenSecondPartialChartPushedU
                (I := I) (M := M) g α u_h l₁ l₂ y * ψ y
            ∂(volume : Measure EuclN)) =
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            effectiveSourceChartSecondOrder (I := I) (M := M) g α l₁ l₂ hu_h y * ψ y
          ∂(volume : Measure EuclN) := by
  intro l₁ l₂ ψ hψ_smooth hψ_cs hψ_support
  have h_base_f_chart_memWkp22 :=
    base_f_chart_memWkp_two_two
      (I := I) (M := M) g α hu_h
  have h_chosenFChartDeriv_memW1p :=
    chosenFChartDeriv_memW1p
      (I := I) (M := M) g α hu_h l₁ h_base_f_chart_memWkp22
  exact twice_differentiated_variational_identity_holds
    (I := I) (M := M) g α hu_h l₁ l₂ h_chosenFChartDeriv_memW1p
    hψ_smooth hψ_cs hψ_support

theorem chartPushed_memWkp_four_two_of_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 4 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
  chartPushed_memWkp_four_two_of_laplacianDomainPow_two_of_twice_diff_identities
    (I := I) (M := M) g α hu_h
    (twice_diff_identities_at (I := I) (M := M) g α hu_h)

theorem laplacianDomainPow_memWkpChart_four_two_of_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 4 2
      ((H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart
      (I := I) (M := M) 4 2
      ((H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) < ⊤ :=
  laplacianDomainPow_memWkpChart_four_two_of_twice_diff_identities
    (I := I) (M := M) g hu_h
    (fun α => twice_diff_identities_at (I := I) (M := M) g α hu_h)

end ChartPushedMemWkpFour
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpFour.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/InteriorH2.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedNirenbergInterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartH2NonSmooth
open DifferentialGeometry.Analysis.Laplacian.IteratedMixedPartials
open DifferentialGeometry.Analysis.Laplacian.IteratedDifferentiatedData
open DifferentialGeometry.Analysis.Laplacian.TwiceDerivedChartBilinearH1ComplData
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private lemma fin_initial_cons {α : Type*} {m : ℕ}
    (x : α) (p : Fin (m + 1) → α) :
    Fin.init (Fin.cons x p : Fin (m + 2) → α) =
      Fin.cons x (Fin.init p) := by
  funext j
  induction j using Fin.cases with
  | zero =>
      have h1 : (Fin.init (Fin.cons x p : Fin (m + 2) → α)) 0 = x := by
        simp [Fin.init]
      have h2 : (Fin.cons x (Fin.init p) : Fin (m + 1) → α) 0 = x := by
        simp
      rw [h1, h2]
  | succ k =>
      have h1 : (Fin.init (Fin.cons x p : Fin (m + 2) → α)) (Fin.succ k) =
          p k.castSucc := by
        simp [Fin.init, Fin.cons_succ]
      have h2 : (Fin.cons x (Fin.init p) : Fin (m + 1) → α) (Fin.succ k) =
          p k.castSucc := by
        simp [Fin.init, Fin.cons_succ]
      rw [h1, h2]

private lemma fin_cons_last_succ {α : Type*} {m : ℕ}
    (x : α) (p : Fin (m + 1) → α) :
    (Fin.cons x p : Fin (m + 2) → α) (Fin.last (m + 1)) = p (Fin.last m) := by
  simp

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_cons_eq_chosenWeakPartial_chosenMthMixed_ae
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    ∀ (m : ℕ) (dirs : Fin m → Fin (Module.finrank ℝ E))
      (i : Fin (Module.finrank ℝ E)),
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α) →
      chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
          (Fin.cons i dirs) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro m
  induction m with
  | zero =>
      intro dirs i _h_parent
      have h_lhs_eq :
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 1
              (Fin.cons i dirs) =
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
              (chosenMthMixedPartialChartPushedU (I := I) (M := M)
                g α u_h 0 dirs)
              (chartTargetEuclid (I := I) (M := M) α) := by
        rw [chosenMthMixedPartialChartPushedU_succ]
        have h_last : (Fin.cons i dirs : Fin 1 → _) (Fin.last 0) = i := rfl
        have h_initial : Fin.init (Fin.cons i dirs : Fin 1 → _) = dirs := by
          funext k
          exact (k.elim0)
        rw [h_last, h_initial]
      exact Filter.EventuallyEq.of_eq h_lhs_eq
  | succ m ih =>
      intro dirs i h_parent
      classical
      set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
      have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_last :
          (Fin.cons i dirs : Fin (m + 2) → Fin (Module.finrank ℝ E))
            (Fin.last (m + 1)) = dirs (Fin.last m) :=
        fin_cons_last_succ i dirs
      have h_initial :
          Fin.init (Fin.cons i dirs :
            Fin (m + 2) → Fin (Module.finrank ℝ E)) =
            Fin.cons i (Fin.init dirs) :=
        fin_initial_cons i dirs
      have h_lhs_unfold :
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i dirs) =
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2
              (dirs (Fin.last m))
              (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i (Fin.init dirs))) Ω := by
        rw [chosenMthMixedPartialChartPushedU_succ]
        rw [h_last, h_initial]
      have h_dirs_unfold :
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) dirs =
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2
              (dirs (Fin.last m))
              (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                m (Fin.init dirs)) Ω := by
        rw [chosenMthMixedPartialChartPushedU_succ]
      have h_parent_for_ih :
          MemWkp (d := Module.finrank ℝ E) (m + 1) 2
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
            (chartTargetEuclid (I := I) (M := M) α) :=
        MemWkp.le_of_le (by omega) h_parent
      have h_ih := ih (Fin.init dirs) i h_parent_for_ih
      have h_propagate :
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2
              (dirs (Fin.last m))
              (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i (Fin.init dirs))) Ω =ᵐ[
          (volume : Measure EuclN).restrict Ω]
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2
            (dirs (Fin.last m))
            (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
              (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                m (Fin.init dirs)) Ω) Ω :=
        chosenWeakPartialOrZero_ae_congr (d := Module.finrank ℝ E)
          (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ih (dirs (Fin.last m))
      have h_inner_memWkp_2_2 :
          MemWkp (d := Module.finrank ℝ E) 2 2
            (chosenMthMixedPartialChartPushedU (I := I) (M := M)
              g α u_h m (Fin.init dirs)) Ω := by
        have h_2_m : (2 : ℕ) + m = m + 2 := by ring
        have h_parent_2_m :
            MemWkp (d := Module.finrank ℝ E) (2 + m) 2
              (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
                ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
              Ω := by
          rw [h_2_m]
          exact h_parent
        exact chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
          (I := I) (M := M) g α u_h m 2 h_parent_2_m (Fin.init dirs)
      have h_swap :=
        chosenWeakPartialOrZero_swap_ae_of_memWkp_two
          hΩ_open h_inner_memWkp_2_2 i (dirs (Fin.last m))
      have h_final :
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
              (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2
                (dirs (Fin.last m))
                (chosenMthMixedPartialChartPushedU (I := I) (M := M)
                  g α u_h m (Fin.init dirs)) Ω) Ω =
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
              (chosenMthMixedPartialChartPushedU (I := I) (M := M)
                g α u_h (m + 1) dirs) Ω := by
        rw [← h_dirs_unfold]
      calc chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i dirs)
          = chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2
              (dirs (Fin.last m))
              (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i (Fin.init dirs))) Ω := h_lhs_unfold
        _ =ᵐ[(volume : Measure EuclN).restrict Ω]
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2
              (dirs (Fin.last m))
              (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
                (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                  m (Fin.init dirs)) Ω) Ω := h_propagate
        _ =ᵐ[(volume : Measure EuclN).restrict Ω]
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
              (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2
                (dirs (Fin.last m))
                (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                  m (Fin.init dirs)) Ω) Ω := h_swap
        _ = chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
              (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) dirs) Ω := h_final

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartTarget_diff_chartImagePOUTsupport_isOpen_aux (α : M) :
    IsOpen ((chartTargetEuclid (I := I) (M := M) α) \
      chartImagePOUTsupport (I := I) (M := M) α) :=
  (chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartTarget_diff_chartImagePOUTsupport_subset_aux (α : M) :
    (chartTargetEuclid (I := I) (M := M) α) \
        chartImagePOUTsupport (I := I) (M := M) α ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  Set.sdiff_subset

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_ae_zero_off_chartImagePOUTsupport_aux
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      ((chartTargetEuclid (I := I) (M := M) α) \
        chartImagePOUTsupport (I := I) (M := M) α)),
      chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) y = 0 := by
  classical
  have h_diff_meas : MeasurableSet
      ((chartTargetEuclid (I := I) (M := M) α) \
        chartImagePOUTsupport (I := I) (M := M) α) :=
    (chartTarget_diff_chartImagePOUTsupport_isOpen_aux (I := I) (M := M) α).measurableSet
  refine (ae_restrict_iff' h_diff_meas).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  exact chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M) α _
    hy.1 hy.2

omit [NeZero (Module.finrank ℝ E)] in
private lemma locallyIntegrableOn_of_memLp_two_chartTarget
    (α : M) {f : EuclN → ℝ}
    (hf : MemLp f 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α))) :
    LocallyIntegrableOn f
      ((chartTargetEuclid (I := I) (M := M) α) \
        chartImagePOUTsupport (I := I) (M := M) α)
      (volume : Measure EuclN) := by
  classical
  have hU_open := chartTarget_diff_chartImagePOUTsupport_isOpen_aux (I := I) (M := M) α
  intro x hx
  obtain ⟨r, hr_pos, hr_subset⟩ := Metric.isOpen_iff.mp hU_open x hx
  set B : Set EuclN := Metric.closedBall x (r / 2) with hB_def
  have hB_compact : IsCompact B := isCompact_closedBall _ _
  have hB_subset_U : B ⊆ (chartTargetEuclid (I := I) (M := M) α) \
      chartImagePOUTsupport (I := I) (M := M) α := by
    intro y hy
    apply hr_subset
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy
    linarith [hy, hr_pos]
  have hB_subset_Ω : B ⊆ chartTargetEuclid (I := I) (M := M) α :=
    hB_subset_U.trans
      (chartTarget_diff_chartImagePOUTsupport_subset_aux (I := I) (M := M) α)
  have hB_meas : MeasurableSet B := hB_compact.isClosed.measurableSet
  have h_restrict : MemLp f 2
      (((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)).restrict B) := hf.restrict B
  have h_eq : ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)).restrict B =
        (volume : Measure EuclN).restrict B := by
    rw [Measure.restrict_restrict hB_meas]
    congr 1
    exact Set.inter_eq_self_of_subset_left hB_subset_Ω
  rw [h_eq] at h_restrict
  have hB_finite : (volume : Measure EuclN) B < ⊤ := hB_compact.measure_lt_top
  have hB_isFin : IsFiniteMeasure ((volume : Measure EuclN).restrict B) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hB_finite
  have h_int : IntegrableOn f B (volume : Measure EuclN) :=
    h_restrict.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨B, ?_, h_int⟩
  refine Filter.mem_inf_of_left ?_
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith : 0 < r / 2))
  exact Metric.ball_subset_closedBall

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma weakPartial_ae_zero_off_inline_aux
    {Ω U : Set EuclN} (hΩ_open : IsOpen Ω) (hU_open : IsOpen U)
    (hU_sub : U ⊆ Ω)
    {f w : EuclN → ℝ}
    (i : Fin (Module.finrank ℝ E))
    (hw_isWeak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i w f Ω)
    (hw_li : LocallyIntegrableOn w U (volume : Measure EuclN))
    (hf_ae_zero : ∀ᵐ y ∂((volume : Measure EuclN).restrict U), f y = 0) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict U), w y = 0 := by
  classical
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hf_ae_zero_vol : ∀ᵐ y ∂(volume : Measure EuclN), y ∈ U → f y = 0 := by
    rw [← ae_restrict_iff' hU_meas]; exact hf_ae_zero
  have h_target : ∀ᵐ y ∂(volume : Measure EuclN), y ∈ U → w y = 0 := by
    apply hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_li
    intro ψ hψ_smooth hψ_cs hψ_support
    have hψ_support_Ω : tsupport ψ ⊆ Ω := hψ_support.trans hU_sub
    have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
    have h_weak := hw_isWeak ψ hψ_smooth hψ_cs hψ_support_Ω
    have h_f_support_ae : ∀ᵐ y ∂((volume : Measure EuclN).restrict Ω),
        f y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1) = 0 := by
      refine (ae_restrict_iff' hΩ_meas).mpr ?_
      filter_upwards [hf_ae_zero_vol] with y hy _hyΩ
      by_cases hy_U : y ∈ U
      · rw [hy hy_U]; ring
      · have h_compl_open : IsOpen ((tsupport ψ)ᶜ) :=
          (isClosed_tsupport _).isOpen_compl
        have h_y_not_support : y ∉ tsupport ψ := fun h => hy_U (hψ_support h)
        have h_zero_neighborhood : ∀ᶠ z in 𝓝 y, ψ z = 0 := by
          filter_upwards [h_compl_open.mem_nhds h_y_not_support] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        have h_fderiv_zero : fderiv ℝ ψ y = 0 := by
          have h_ev_const : ψ =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) := h_zero_neighborhood
          rw [Filter.EventuallyEq.fderiv_eq h_ev_const]; simp
        rw [h_fderiv_zero]; simp
    have h_zero_lhs :
        ∫ y in Ω, f y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1)
          ∂(volume : Measure EuclN) = 0 := by
      rw [MeasureTheory.integral_congr_ae h_f_support_ae]; simp
    rw [h_zero_lhs] at h_weak
    have h_rhs_zero :
        ∫ y in Ω, w y * ψ y ∂(volume : Measure EuclN) = 0 := by linarith
    have h_vanish_off_Ω : ∀ x ∉ Ω, ψ x • w x = 0 := fun x hx => by
      have hx_support : x ∉ tsupport ψ := fun h => hx (hψ_support_Ω h)
      have hψ_x : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx_support
      rw [hψ_x]; simp
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      h_vanish_off_Ω]
    refine (MeasureTheory.setIntegral_congr_fun hΩ_meas ?_).trans h_rhs_zero
    intro x _hxΩ; simp [smul_eq_mul, mul_comm]
  refine (ae_restrict_iff' hU_meas).mpr ?_
  filter_upwards [h_target] with y hy hy_U
  exact hy hy_U

omit [NeZero (Module.finrank ℝ E)] in
lemma chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    ∀ (m : ℕ),
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α) →
      ∀ (dirs : Fin m → Fin (Module.finrank ℝ E)),
        ∀ᵐ y ∂((volume : Measure EuclN).restrict
          ((chartTargetEuclid (I := I) (M := M) α) \
            chartImagePOUTsupport (I := I) (M := M) α)),
          chosenMthMixedPartialChartPushedU (I := I) (M := M)
            g α u_h m dirs y = 0 := by
  intro m
  induction m with
  | zero =>
      intro _h_parent dirs
      simp only [chosenMthMixedPartialChartPushedU_zero]
      exact chartPushed_ae_zero_off_chartImagePOUTsupport_aux
        (I := I) (M := M) g α u_h
  | succ m ih =>
      intro h_parent dirs
      classical
      set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
      have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
      set U : Set EuclN := Ω \ chartImagePOUTsupport (I := I) (M := M) α
      have hU_open : IsOpen U :=
        chartTarget_diff_chartImagePOUTsupport_isOpen_aux (I := I) (M := M) α
      have hU_sub : U ⊆ Ω :=
        chartTarget_diff_chartImagePOUTsupport_subset_aux (I := I) (M := M) α
      have h_parent_for_ih :
          MemWkp (d := Module.finrank ℝ E) (m + 1) 2
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
            (chartTargetEuclid (I := I) (M := M) α) :=
        MemWkp.le_of_le (by omega) h_parent
      have h_ih_zero := ih h_parent_for_ih (Fin.init dirs)
      have h_inner_memW1p :
          DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
            (chosenMthMixedPartialChartPushedU (I := I) (M := M)
              g α u_h m (Fin.init dirs)) Ω := by
        have h_parent_1_m :
            MemWkp (d := Module.finrank ℝ E) (1 + m) 2
              (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
                ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
              Ω := by
          have h_1m : 1 + m = m + 1 := Nat.add_comm 1 m
          rw [h_1m]
          exact h_parent_for_ih
        have h_step :=
          chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
            (I := I) (M := M) g α u_h m 1 h_parent_1_m (Fin.init dirs)
        rw [MemWkp.one_iff_memW1p] at h_step
        exact h_step
      have h_isWeak :=
        chosenWeakPartialOrZero_isWeakPartial_of_mem h_inner_memW1p
          (dirs (Fin.last m))
      have h_chosen_memLp :=
        chosenWeakPartialOrZero_memLp_of_mem h_inner_memW1p (dirs (Fin.last m))
      have hw_li := locallyIntegrableOn_of_memLp_two_chartTarget
        (I := I) (M := M) (α := α) (f := _) h_chosen_memLp
      rw [chosenMthMixedPartialChartPushedU_succ]
      exact weakPartial_ae_zero_off_inline_aux hΩ_open hU_open hU_sub
        (i := dirs (Fin.last m)) h_isWeak hw_li h_ih_zero

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartPulledWeighted_le_volume_on_compact_aux
    {g : SmoothRiemannianMetric I M} (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ c : ℝ, 0 < c ∧
      (chartPulledWeightedMeasure (I := I) g α).restrict K ≤
        ENNReal.ofReal c • ((volume : Measure EuclN).restrict K) := by
  classical
  obtain ⟨_c_min, c_max, hc_min_pos, hc_le, h_bd⟩ :=
    densityOnEuclid_bounded_on_compact (I := I) (M := M) g α hK_compact hK_in
  refine ⟨c_max, lt_of_lt_of_le hc_min_pos hc_le, ?_⟩
  refine Measure.le_iff.2 ?_
  intro A hA
  rw [Measure.restrict_apply hA, Measure.smul_apply,
    Measure.restrict_apply hA]
  unfold chartPulledWeightedMeasure
  rw [withDensity_apply _ (hA.inter hK_meas)]
  have h_pointwise_bd :
      ∫⁻ y in A ∩ K,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y)
            ∂(volume : Measure EuclN) ≤
      ∫⁻ _y in A ∩ K, ENNReal.ofReal c_max ∂(volume : Measure EuclN) := by
    apply MeasureTheory.setLIntegral_mono_ae'
    · exact hA.inter hK_meas
    · refine Filter.Eventually.of_forall fun y hy => ?_
      apply ENNReal.ofReal_le_ofReal
      exact (h_bd y hy.2).2
  have h_const_eval :
      ∫⁻ _y in A ∩ K, ENNReal.ofReal c_max ∂(volume : Measure EuclN) =
      ENNReal.ofReal c_max * (volume : Measure EuclN) (A ∩ K) := by
    rw [MeasureTheory.setLIntegral_const]
  rw [smul_eq_mul]
  exact h_pointwise_bd.trans (le_of_eq h_const_eval)

omit [NeZero (Module.finrank ℝ E)] in
lemma chosenMthMixedPartialChartPushedU_memLp_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (m : ℕ)
    (h_parent_m : MemWkp (d := Module.finrank ℝ E) m 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α))
    (h_parent_m_plus_1 : MemWkp (d := Module.finrank ℝ E) (m + 1) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α))
    (dirs : Fin m → Fin (Module.finrank ℝ E)) :
    MemLp (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs)
      2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_global : MemLp
      (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    chosenMthMixedPartialChartPushedU_memLp_two (I := I) (M := M)
      g α u_h m h_parent_m dirs
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  set K : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_ae_zero_off_K_raw :=
    chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
      (I := I) (M := M) g α u_h m h_parent_m_plus_1 dirs
  have h_ae_zero_off_K :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
        y ∉ K → chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h m dirs y = 0 := by
    have hΩ_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
      h_open.measurableSet
    have hU_meas : MeasurableSet
        ((chartTargetEuclid (I := I) (M := M) α) \ K) :=
      (chartTarget_diff_chartImagePOUTsupport_isOpen_aux (I := I) (M := M) α).measurableSet
    rw [ae_restrict_iff' hΩ_meas]
    have h_raw_vol := (ae_restrict_iff' hU_meas).mp h_ae_zero_off_K_raw
    filter_upwards [h_raw_vol] with y hy hyΩ hy_notK
    have hy_in_diff : y ∈ (chartTargetEuclid (I := I) (M := M) α) \ K :=
      ⟨hyΩ, hy_notK⟩
    exact hy hy_in_diff
  set uChart : EuclN → ℝ :=
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs
  have h_u_eq_ind :
      uChart =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)] K.indicator uChart := by
    filter_upwards [h_ae_zero_off_K] with y hy
    by_cases hy_K : y ∈ K
    · simp [Set.indicator_of_mem hy_K]
    · rw [Set.indicator_of_notMem hy_K, hy hy_K]
  have h_global_K : MemLp uChart 2
      ((volume : Measure EuclN).restrict K) := by
    have h_restrict := h_global.restrict K
    have h_eq : ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)).restrict K =
        (volume : Measure EuclN).restrict K := by
      rw [Measure.restrict_restrict hK_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK_in
    rw [h_eq] at h_restrict
    exact h_restrict
  obtain ⟨c, _hc_pos, h_le⟩ :=
    chartPulledWeighted_le_volume_on_compact_aux
      (I := I) (M := M) (g := g) α hK_compact hK_meas hK_in
  have h_u_weighted_K : MemLp uChart 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict K) :=
    h_global_K.of_measure_le_smul (c := ENNReal.ofReal c)
      ENNReal.ofReal_ne_top h_le
  have h_indicator_memLp_weighted :
      MemLp (K.indicator uChart) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]
    have h_double_restrict :
        ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)).restrict K =
        (chartPulledWeightedMeasure (I := I) g α).restrict K := by
      rw [Measure.restrict_restrict hK_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK_in
    rw [h_double_restrict]
    exact h_u_weighted_K
  have h_absCont :
      (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α) ≪
      (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α) := by
    refine Measure.AbsolutelyContinuous.restrict ?_ _
    unfold chartPulledWeightedMeasure
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have h_u_eq_ind_weighted :
      uChart =ᵐ[(chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)] K.indicator uChart :=
    h_absCont.ae_eq h_u_eq_ind
  exact (memLp_congr_ae h_u_eq_ind_weighted).mpr h_indicator_memLp_weighted

private noncomputable def iterated_u_chart
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs

private noncomputable def iterated_weak_partial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (i : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
    (iterated_u_chart (I := I) (M := M) g α u_h m dirs)
    (chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
private lemma iterated_weak_partial_isWeakPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (h_parent_m_plus_1 : MemWkp (d := Module.finrank ℝ E) (m + 1) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α))
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (iterated_weak_partial (I := I) (M := M) g α u_h m dirs i)
      (iterated_u_chart (I := I) (M := M) g α u_h m dirs)
      (chartTargetEuclid (I := I) (M := M) α) := by
  unfold iterated_weak_partial iterated_u_chart
  have h_memW1p :=
    chosenMthMixedPartialChartPushedU_memW1p_two
      (I := I) (M := M) g α u_h m h_parent_m_plus_1 dirs
  exact chosenWeakPartialOrZero_isWeakPartial_of_mem h_memW1p i

omit [NeZero (Module.finrank ℝ E)] in
private lemma iterated_weak_partial_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (h_parent_m_plus_1 : MemWkp (d := Module.finrank ℝ E) (m + 1) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α))
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (i : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (iterated_weak_partial (I := I) (M := M) g α u_h m dirs i) 2
      ((volume : Measure EuclN).restrict K) := by
  classical
  unfold iterated_weak_partial iterated_u_chart
  have h_u_memW1p :=
    chosenMthMixedPartialChartPushedU_memW1p_two
      (I := I) (M := M) g α u_h m h_parent_m_plus_1 dirs
  have h_global :
      MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h m dirs)
        (chartTargetEuclid (I := I) (M := M) α)) 2
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
    chosenWeakPartialOrZero_memLp_of_mem h_u_memW1p i
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have h_eq : ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)).restrict K =
        (volume : Measure EuclN).restrict K := by
    rw [Measure.restrict_restrict hK_meas]
    congr 1
    exact Set.inter_eq_self_of_subset_left hK_in
  rw [← h_eq]
  exact h_global.restrict K

noncomputable def iteratedChartBilinearH1ComplData
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} {m : ℕ}
    (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m)
    (h_chart_H_m_plus_1 : MemWkp (d := Module.finrank ℝ E) (m + 1) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α)) :
    ChartBilinearH1ComplData (I := I) (M := M) g α where
  uChart := iterated_u_chart (I := I) (M := M) g α u_h m D_m.directions
  fChart := D_m.diffChartForcing
  weakPartial :=
    iterated_weak_partial (I := I) (M := M) g α u_h m D_m.directions
  u_chart_memLp_weighted := by
    have h_parent_m :
        MemWkp (d := Module.finrank ℝ E) m 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (chartTargetEuclid (I := I) (M := M) α) :=
      MemWkp.le_of_le (by omega) h_chart_H_m_plus_1
    unfold iterated_u_chart
    exact chosenMthMixedPartialChartPushedU_memLp_weighted
      (I := I) (M := M) g α u_h m h_parent_m h_chart_H_m_plus_1 D_m.directions
  f_chart_memLp_weighted := D_m.fChartEffective_memLp_weighted
  weak_partial_locally_memLp := fun i _K hK_compact hK_in =>
    iterated_weak_partial_locally_memLp
      (I := I) (M := M) g α u_h m h_chart_H_m_plus_1 D_m.directions i
      hK_compact hK_in
  weak_partial_isWeakPartial := fun i =>
    iterated_weak_partial_isWeakPartial
      (I := I) (M := M) g α u_h m h_chart_H_m_plus_1 D_m.directions i
  variational_identity := by
    classical
    intro ψ hψ hψ_cs hψ_support
    have h_in := D_m.m_diff_variational_identity ψ hψ hψ_cs hψ_support
    set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
    have h_schwarz_ae : ∀ i : Fin (Module.finrank ℝ E),
        chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
          (Fin.cons i D_m.directions) =ᵐ[
          (volume : Measure EuclN).restrict Ω]
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
          (chosenMthMixedPartialChartPushedU (I := I) (M := M)
            g α u_h m D_m.directions) Ω := fun i =>
      chosenMthMixedPartialChartPushedU_cons_eq_chosenWeakPartial_chosenMthMixed_ae
        (I := I) (M := M) g α u_h m D_m.directions i h_chart_H_m_plus_1
    have h_principal_eq :
        (∫ y in Ω,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M)
                  g α u_h (m + 1) (Fin.cons i D_m.directions) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) =
        ∫ y in Ω,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                iterated_weak_partial
                  (I := I) (M := M) g α u_h m D_m.directions i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) := by
      refine MeasureTheory.integral_congr_ae ?_
      have h_combined : ∀ᵐ y ∂((volume : Measure EuclN).restrict Ω),
          ∀ i : Fin (Module.finrank ℝ E),
            chosenMthMixedPartialChartPushedU (I := I) (M := M)
              g α u_h (m + 1) (Fin.cons i D_m.directions) y =
            iterated_weak_partial
              (I := I) (M := M) g α u_h m D_m.directions i y := by
        rw [ae_all_iff]
        intro i
        filter_upwards [h_schwarz_ae i] with y hy
        unfold iterated_weak_partial iterated_u_chart
        exact hy
      filter_upwards [h_combined] with y hy
      refine Finset.sum_congr rfl ?_
      intro i _hi
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rw [hy i]
    rw [h_principal_eq] at h_in
    exact h_in

private lemma thickening_mono_of_lt
    {β : Type*} [PseudoEMetricSpace β]
    {r r' : ℝ} (hr_lt : r < r') (K : Set β) :
    Metric.thickening r K ⊆ Metric.thickening r' K := by
  intro y hy
  refine Metric.mem_thickening_iff_infEDist_lt.mpr ?_
  have h := Metric.mem_thickening_iff_infEDist_lt.mp hy
  exact lt_of_lt_of_le h
    (ENNReal.ofReal_le_ofReal hr_lt.le)

private lemma self_subset_thickening_of_pos
    {β : Type*} [PseudoEMetricSpace β]
    {r : ℝ} (hr_pos : 0 < r) (K : Set β) :
    K ⊆ Metric.thickening r K :=
  Metric.self_subset_thickening hr_pos K


theorem iteratedDerivedChartBilinear_memWkp_two_two_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m)
    (h_chart_H_m_plus_1 : MemWkp (d := Module.finrank ℝ E) (m + 1) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ Ω'' : Set EuclN,
      IsOpen Ω'' ∧
      chartImagePOUTsupport (I := I) (M := M) α ⊆ Ω'' ∧
      IsCompact (closure Ω'') ∧
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h m D_m.directions) Ω'' := by
  classical
  set D : ChartBilinearH1ComplData (I := I) (M := M) g α :=
    iteratedChartBilinearH1ComplData (I := I) (M := M) g α D_m
      h_chart_H_m_plus_1
    with hD_def
  set K_α : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hK_α_def
  have hK_α_compact : IsCompact K_α :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_α_in_chart : K_α ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨R_α, hR_α_pos, hR_α_subset⟩ :=
    hK_α_compact.exists_cthickening_subset_open h_chart_open hK_α_in_chart
  set ε : ℝ := R_α / 16 with hε_def
  have hε_pos : 0 < ε := by positivity
  set R₀ : ℝ := ε with hR₀_def
  have hR₀_pos : 0 < R₀ := hε_pos
  set Ω'' : Set EuclN := Metric.thickening (2 * ε) K_α with hΩ''_def
  have hΩ''_open : IsOpen Ω'' := Metric.isOpen_thickening
  have h_two_ε_pos : 0 < 2 * ε := by positivity
  have hK_α_in_Ω'' : K_α ⊆ Ω'' :=
    self_subset_thickening_of_pos h_two_ε_pos K_α
  have h_closureΩ''_sub : closure Ω'' ⊆ Metric.cthickening (2 * ε) K_α := by
    refine closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_two_ε_in_chart : Metric.cthickening (2 * ε) K_α ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (2 * ε) ≤ R_α := by change 2 * (R_α / 16) ≤ R_α; linarith
    have h := Metric.cthickening_mono hle K_α
    exact h.trans hR_α_subset
  have h_closureΩ''_in_chart :
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ''_sub.trans h_cthick_two_ε_in_chart
  have hΩ''_compact_closure : IsCompact (closure Ω'') :=
    hK_α_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ''_sub
  have h_room : Metric.cthickening R₀ (closure Ω'') ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have h1 : Metric.cthickening R₀ (closure Ω'') ⊆
        Metric.cthickening R₀ (Metric.cthickening (2 * ε) K_α) :=
      Metric.cthickening_subset_of_subset _ h_closureΩ''_sub
    have h2 : Metric.cthickening R₀ (Metric.cthickening (2 * ε) K_α) ⊆
        Metric.cthickening (R₀ + 2 * ε) K_α := by
      apply Metric.cthickening_cthickening_subset
      · positivity
      · positivity
    have h3 : Metric.cthickening (R₀ + 2 * ε) K_α ⊆
        Metric.cthickening R_α K_α := by
      have hle : R₀ + 2 * ε ≤ R_α := by
        change R_α / 16 + 2 * (R_α / 16) ≤ R_α; linarith
      exact Metric.cthickening_mono hle K_α
    exact ((h1.trans h2).trans h3).trans hR_α_subset
  set Ω' : Set EuclN := Metric.thickening (8 * ε) K_α with hΩ'_def
  have hΩ'_open : IsOpen Ω' := Metric.isOpen_thickening
  have h_eight_ε_pos : 0 < 8 * ε := by positivity
  have h_closureΩ'_sub : closure Ω' ⊆ Metric.cthickening (8 * ε) K_α := by
    refine closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_eight_ε_in_chart : Metric.cthickening (8 * ε) K_α ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (8 * ε) ≤ R_α := by change 8 * (R_α / 16) ≤ R_α; linarith
    have h := Metric.cthickening_mono hle K_α
    exact h.trans hR_α_subset
  have h_closureΩ'_in_chart :
      closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ'_sub.trans h_cthick_eight_ε_in_chart
  have hΩ'_compact_closure : IsCompact (closure Ω') :=
    hK_α_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ'_sub
  set K_η : Set EuclN := Metric.cthickening (3 * ε) K_α with hK_η_def
  have hK_η_compact : IsCompact K_η := hK_α_compact.cthickening
  set Ω_η : Set EuclN := Metric.thickening (5 * ε) K_α with hΩ_η_def
  have hΩ_η_open : IsOpen Ω_η := Metric.isOpen_thickening
  have hK_η_in_Ω_η : K_η ⊆ Ω_η := by
    refine Metric.cthickening_subset_thickening' (by positivity) (by linarith) K_α
  obtain ⟨δ_η, η, hδ_η_pos, hδ_η_sub_Ωη, hη_smooth, hη_support, hη_range,
      hη_one_on_cthick_K_η, hη_tsupp_in_Ω_η⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hK_η_compact hΩ_η_open hK_η_in_Ω_η
  obtain ⟨N, hN_pos, h_fderiv_eta⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.exists_grad_bound_of_compactSupport_smooth
      hη_smooth hη_support
  have hN_nn : 0 ≤ N := hN_pos.le
  have hη_one_on_K_η : ∀ x ∈ K_η, η x = 1 := by
    intro x hx
    apply hη_one_on_cthick_K_η
    exact Metric.self_subset_cthickening _ hx
  have hΩ''_sub_K_η : Ω'' ⊆ K_η := by
    intro y hy
    have h1 : y ∈ Metric.cthickening (2 * ε) K_α :=
      Metric.thickening_subset_cthickening _ _ hy
    refine Metric.cthickening_mono (by linarith : (2 * ε) ≤ 3 * ε) K_α h1
  have hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1 :=
    fun x hx => hη_one_on_K_η x (hΩ''_sub_K_η hx)
  have hη_in_Ω' : tsupport η ⊆ Ω' := by
    refine hη_tsupp_in_Ω_η.trans ?_
    rw [hΩ_η_def, hΩ'_def]
    exact thickening_mono_of_lt (by linarith) K_α
  have hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω' := by
    intro h hh
    have h_tsupp_in_cthick_5ε : tsupport η ⊆ Metric.cthickening (5 * ε) K_α := by
      refine hη_tsupp_in_Ω_η.trans ?_
      rw [hΩ_η_def]
      exact Metric.thickening_subset_cthickening _ _
    by_cases h_abs : |h| ≤ 0
    · have hh_zero : |h| = 0 := le_antisymm h_abs (abs_nonneg _)
      have hcth_zero : Metric.cthickening |h| (tsupport η) = tsupport η := by
        rw [hh_zero, Metric.cthickening_zero]
        exact (isClosed_tsupport η).closure_eq
      rw [hcth_zero]
      exact hη_in_Ω'
    · have h_abs_pos : 0 < |h| := not_le.mp h_abs
      have h1 : Metric.cthickening |h| (tsupport η) ⊆
          Metric.cthickening |h| (Metric.cthickening (5 * ε) K_α) :=
        Metric.cthickening_subset_of_subset _ h_tsupp_in_cthick_5ε
      have h2 : Metric.cthickening |h| (Metric.cthickening (5 * ε) K_α) ⊆
          Metric.cthickening (|h| + 5 * ε) K_α := by
        apply Metric.cthickening_cthickening_subset
        · exact h_abs_pos.le
        · positivity
      have h_le : |h| + 5 * ε < 8 * ε := by
        calc |h| + 5 * ε ≤ R₀ + 5 * ε := by linarith
          _ = ε + 5 * ε := by rw [hR₀_def]
          _ = 6 * ε := by ring
          _ < 8 * ε := by linarith
      have h3 : Metric.cthickening (|h| + 5 * ε) K_α ⊆ Ω' := by
        rw [hΩ'_def]
        exact Metric.cthickening_subset_thickening' (by linarith) h_le K_α
      exact (h1.trans h2).trans h3
  obtain ⟨MBound, hM_nn, h_uniform_bd⟩ :=
    uniform_diffQuot_weakPartial_bound
      (I := I) (M := M) (g := g) (α := α) D
      hη_smooth hη_support hη_range hN_nn h_fderiv_eta
      hΩ'_open h_closureΩ'_in_chart hΩ'_compact_closure
      hη_in_Ω' hR₀_pos hh_support_in_Ω' hη_one_on_Ω'' hΩ''_open.measurableSet
  have h_h2 :=
    exists_weak_second_partial_of_uniform_diffQuot_bound
      (I := I) (M := M) (g := g) (α := α) D
      hΩ''_open hΩ''_compact_closure hR₀_pos h_room
      hM_nn h_uniform_bd
  have h_uChart_memLp_vol_closureΩ'' :
      MemLp D.uChart 2 (volume.restrict (closure Ω'')) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted hΩ''_compact_closure
      hΩ''_compact_closure.isClosed.measurableSet h_closureΩ''_in_chart
  have h_uChart_memLp_vol_Ω'' :
      MemLp D.uChart 2 (volume.restrict Ω'') :=
    h_uChart_memLp_vol_closureΩ''.mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have h_dwp_memLp_Ω'' :
      ∀ i, MemLp (D.weakPartial i) 2 (volume.restrict Ω'') := by
    intro i
    have h := D.weak_partial_locally_memLp i (closure Ω'') hΩ''_compact_closure
      h_closureΩ''_in_chart
    exact h.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have h_dwp_weak_uChart_Ω'' :
      ∀ i, DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (D.weakPartial i) D.uChart Ω'' := by
    intro i
    have h_full : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (D.weakPartial i) D.uChart
        (chartTargetEuclid (I := I) (M := M) α) :=
      D.weak_partial_isWeakPartial i
    have hΩ''_in_chart : Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
      fun y hy => h_closureΩ''_in_chart (subset_closure hy)
    exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ''_open hΩ''_in_chart h_full
  have h_uChart_memW1p_Ω'' :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D.uChart Ω'' := by
    refine ⟨h_uChart_memLp_vol_Ω'', ?_⟩
    intro i
    exact ⟨D.weakPartial i, h_dwp_memLp_Ω'' i, h_dwp_weak_uChart_Ω'' i⟩
  have h_wp_i_memW1p_Ω'' : ∀ i,
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 (D.weakPartial i) Ω'' := by
    intro i
    refine ⟨h_dwp_memLp_Ω'' i, ?_⟩
    intro k
    obtain ⟨g_ik, hg_ik_memLp, hg_ik_partial, _hg_ik_norm⟩ := h_h2 i k
    exact ⟨g_ik, hg_ik_memLp, hg_ik_partial⟩
  have h_uChart_memWkp_two_Ω'' :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 D.uChart Ω'' := by
    refine ⟨h_uChart_memW1p_Ω'', ?_⟩
    intro i
    have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i D.uChart Ω'') D.uChart Ω'' :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
        h_uChart_memW1p_Ω'' i
    have h_chosen_local : MeasureTheory.LocallyIntegrable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i D.uChart Ω'') (volume.restrict Ω'') :=
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_uChart_memW1p_Ω'' i).locallyIntegrable
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_dwp_local : MeasureTheory.LocallyIntegrable (D.weakPartial i)
        (volume.restrict Ω'') :=
      (h_dwp_memLp_Ω'' i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_ae :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i D.uChart Ω'' =ᵐ[volume.restrict Ω''] D.weakPartial i :=
      DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial
        (h_dwp_weak_uChart_Ω'' i) h_chosen_local h_dwp_local
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
      hΩ''_open h_ae.symm).mp (h_wp_i_memW1p_Ω'' i)
  refine ⟨Ω'', hΩ''_open, hK_α_in_Ω'', hΩ''_compact_closure,
    h_closureΩ''_in_chart, ?_⟩
  exact h_uChart_memWkp_two_Ω''

theorem iteratedDerivedChartBilinear_memWkp_two_two_interior_of_memWkp_succ_succ
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m)
    (h_chart_H_m_plus_2 : MemWkp (d := Module.finrank ℝ E) (m + 2) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ Ω'' : Set EuclN,
      IsOpen Ω'' ∧
      chartImagePOUTsupport (I := I) (M := M) α ⊆ Ω'' ∧
      IsCompact (closure Ω'') ∧
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h m D_m.directions) Ω'' := by
  exact iteratedDerivedChartBilinear_memWkp_two_two_interior
    (I := I) (M := M) g α m D_m (MemWkp.le_of_le (by omega) h_chart_H_m_plus_2)

end IteratedNirenbergInterior
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/InteriorH2.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/VariationalIdentity/SuccessorSource.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedVariationalIdentitySuccessorSource

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.IteratedMixedPartials
open DifferentialGeometry.Analysis.Laplacian.IteratedDifferentiatedData
open DifferentialGeometry.Analysis.Laplacian.DifferentiatedCrossTermIBP
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private abbrev Kα (α : M) : Set EuclN :=
  chartImagePOUTsupport (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma Kα_compact (α : M) :
    IsCompact (Kα (I := I) (M := M) α) :=
  chartImagePOUTsupport_isCompact (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma Kα_meas (α : M) :
    MeasurableSet (Kα (I := I) (M := M) α) :=
  (Kα_compact (I := I) (M := M) α).isClosed.measurableSet

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma Kα_subset_target (α : M) :
    Kα (I := I) (M := M) α ⊆ chartTargetEuclid (I := I) (M := M) α :=
  chartImagePOUTsupport_subset_target (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] in
theorem per_pair_ibp_chosenMthMixed
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_regularity :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    {φ : EuclN → ℝ}
    (hφ_chart : ContDiffOn ℝ (⊤ : ℕ∞) φ
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α)
    (l : Fin (Module.finrank ℝ E)) :
    (∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α,
        φ y *
        chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs y *
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          (fderiv ℝ φ y) (EuclideanSpace.single l 1) *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs y *
          ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          φ y *
          chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h (m + 1) (Fin.snoc dirs l) y *
          ψ y
          ∂(volume : Measure EuclN))) := by
  classical
  set Ω : Set EuclN :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  set v : EuclN → ℝ :=
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs with hv_def
  set w : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun j =>
    chosenMthMixedPartialChartPushedU
      (I := I) (M := M) g α u_h (m + 1) (Fin.snoc dirs j) with hw_def
  have h_v_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 v Ω :=
    chosenMthMixedPartialChartPushedU_memW1p_two
      (I := I) (M := M) g α u_h m h_chart_regularity dirs
  have h_w_eq : ∀ j : Fin (Module.finrank ℝ E),
      w j = DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 j v Ω := by
    intro j
    change chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 1) (Fin.snoc dirs j) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 j v Ω
    rw [chosenMthMixedPartialChartPushedU_succ]
    have h_last : Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E)) dirs j
        (Fin.last m) = j := by simp
    have h_initial : Fin.init (Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E))
        dirs j) = dirs := by simp
    rw [h_last, h_initial]
  have hw_isWeakPartial : ∀ j : Fin (Module.finrank ℝ E),
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j (w j) v Ω := by
    intro j
    rw [h_w_eq j]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      h_v_memW1p j
  have hv_global_memLp : MemLp v 2 ((volume : Measure EuclN).restrict Ω) :=
    h_v_memW1p.1
  have hv_localMemLp : ∀ K' : Set EuclN, IsCompact K' → K' ⊆ Ω →
      MemLp v 2 ((volume : Measure EuclN).restrict K') := by
    intro K' hK'_compact hK'_in
    have hK'_meas : MeasurableSet K' := hK'_compact.isClosed.measurableSet
    have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K' =
        (volume : Measure EuclN).restrict K' := by
      rw [Measure.restrict_restrict hK'_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK'_in
    rw [← h_eq]
    exact hv_global_memLp.restrict K'
  have hw_global_memLp : ∀ j : Fin (Module.finrank ℝ E),
      MemLp (w j) 2 ((volume : Measure EuclN).restrict Ω) := by
    intro j
    rw [h_w_eq j]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      h_v_memW1p j
  have hw_localMemLp : ∀ (j : Fin (Module.finrank ℝ E)) (K' : Set EuclN),
      IsCompact K' → K' ⊆ Ω →
      MemLp (w j) 2 ((volume : Measure EuclN).restrict K') := by
    intro j K' hK'_compact hK'_in
    have hK'_meas : MeasurableSet K' := hK'_compact.isClosed.measurableSet
    have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K' =
        (volume : Measure EuclN).restrict K' := by
      rw [Measure.restrict_restrict hK'_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK'_in
    rw [← h_eq]
    exact (hw_global_memLp j).restrict K'
  set K : Set EuclN := tsupport ψ with hK_def
  have hK_compact : IsCompact K := hψ_cs
  have hK_in : K ⊆ Ω := hψ_support
  obtain ⟨δ, φExt, hδ_pos, hδ_subset, hφExt_smooth, hφExt_eq⟩ :=
    exists_smooth_global_extension
      (I := I) (M := M) (φ := φ) α hφ_chart hK_compact hK_in
  have h_ibp_ext :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_smul_weak_partial_eq
      (d := Module.finrank ℝ E) (Ω := Ω) hΩ_open
      (φ := φExt) hφExt_smooth (v := v) (w := w)
      hv_localMemLp hw_localMemLp hw_isWeakPartial l
      (ψ := ψ) hψ_smooth hψ_cs hψ_support
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hcthick_subset : Metric.cthickening δ K ⊆ Ω := hδ_subset
  have hK_in_thickening : K ⊆ Metric.cthickening δ K :=
    Metric.self_subset_cthickening _
  have h_fderiv_zero_outside_K : ∀ x ∉ K, fderiv ℝ ψ x = 0 := by
    intro x hx
    have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
    have hx_in_compl : x ∈ Kᶜ := hx
    have hψ_zero_neighborhood : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
      filter_upwards [h_compl_open.mem_nhds hx_in_compl] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hψ_const_zero : fderiv ℝ ψ x = fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hψ_zero_neighborhood] with y hy
      rw [hy]
    rw [hψ_const_zero]; simp
  have hLHS_eq :
      ∫ y in Ω, φExt y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN) =
      ∫ y in Ω, φ y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [hφExt_eq y (hK_in_thickening hy_K)]
    · rw [h_fderiv_zero_outside_K y hy_K]
      simp
  have h_fderiv_φExt_eq_φ_on_K : ∀ y ∈ K, ∀ j' : Fin (Module.finrank ℝ E),
      (fderiv ℝ φExt y) (EuclideanSpace.single j' 1) =
      (fderiv ℝ φ y) (EuclideanSpace.single j' 1) := by
    intro y hy_K j'
    have hy_thick : y ∈ Metric.cthickening δ K := hK_in_thickening hy_K
    have hy_thick_open : y ∈ Metric.thickening δ K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨y, hy_K, ?_⟩
      simp [hδ_pos]
    have h_thick_open : IsOpen (Metric.thickening δ K) := Metric.isOpen_thickening
    have h_neighborhood : Metric.thickening δ K ∈ 𝓝 y := h_thick_open.mem_nhds hy_thick_open
    have h_thick_sub : Metric.thickening δ K ⊆ Metric.cthickening δ K :=
      Metric.thickening_subset_cthickening _ _
    have h_eq_neighborhood : φExt =ᶠ[𝓝 y] φ := by
      filter_upwards [h_neighborhood] with z hz
      exact hφExt_eq z (h_thick_sub hz)
    have h_fderiv_eq : fderiv ℝ φExt y = fderiv ℝ φ y :=
      Filter.EventuallyEq.fderiv_eq h_eq_neighborhood
    rw [h_fderiv_eq]
  have hLeibniz1_eq :
      ∫ y in Ω, (fderiv ℝ φExt y) (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y in Ω, (fderiv ℝ φ y) (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [h_fderiv_φExt_eq_φ_on_K y hy_K l]
    · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_K
      rw [hψy]; ring
  have hLeibniz2_eq :
      ∫ y in Ω, φExt y * w l y * ψ y ∂(volume : Measure EuclN) =
      ∫ y in Ω, φ y * w l y * ψ y ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [hφExt_eq y (hK_in_thickening hy_K)]
    · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_K
      rw [hψy]; ring
  rw [← hLHS_eq, ← hLeibniz1_eq, ← hLeibniz2_eq]
  exact h_ibp_ext

noncomputable def fChartEffectiveStepNumerator
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (y : EuclN) : ℝ :=
  (∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
          (EuclideanSpace.single j 1) *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y)
  + (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h (m + 2)
            (Fin.cons i (Fin.snoc dirs j)) y)
  - densityDerivOnEuclid (I := I) g α l y *
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m dirs y
  + densityDerivOnEuclid (I := I) g α l y * fChartEffectivePrev y
  + densityOnEuclid (I := I) g α y *
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 l fChartEffectivePrev
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) y

noncomputable def fChartEffectiveStep
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  Set.indicator (chartImagePOUTsupport (I := I) (M := M) α)
    (fun y => fChartEffectiveStepNumerator
        (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l y /
      densityOnEuclid (I := I) g α y)

omit [NeZero (Module.finrank ℝ E)] in
theorem fChartEffectiveStep_apply
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (y : EuclN) :
    fChartEffectiveStep (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l y =
      Set.indicator (chartImagePOUTsupport (I := I) (M := M) α)
        (fun z => fChartEffectiveStepNumerator
          (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l z /
          densityOnEuclid (I := I) g α z) y := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem density_mul_fChartEffectiveStep_eq_indicator_numerator
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (y : EuclN)
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    densityOnEuclid (I := I) g α y *
        fChartEffectiveStep (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l y =
      Set.indicator (chartImagePOUTsupport (I := I) (M := M) α)
        (fun z => fChartEffectiveStepNumerator
          (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l z) y := by
  classical
  rw [fChartEffectiveStep_apply]
  by_cases hy_K : y ∈ chartImagePOUTsupport (I := I) (M := M) α
  · rw [Set.indicator_of_mem hy_K, Set.indicator_of_mem hy_K]
    have h_pos : 0 < densityOnEuclid (I := I) g α y :=
      densityOnEuclid_pos (I := I) g α hy
    field_simp
  · rw [Set.indicator_of_notMem hy_K, Set.indicator_of_notMem hy_K, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem fChartEffectiveStep_supported_in_chartImagePOUTsupport
    {g : SmoothRiemannianMetric I M} {α : M}
    {u_h : H1Compl (I := I) (M := M) g} {m : ℕ}
    {dirs : Fin m → Fin (Module.finrank ℝ E)}
    {fChartEffectivePrev : EuclN → ℝ}
    {l : Fin (Module.finrank ℝ E)} :
    Function.support
        (fChartEffectiveStep (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l) ⊆
      chartImagePOUTsupport (I := I) (M := M) α := by
  unfold fChartEffectiveStep
  exact Set.support_indicator_subset

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma exists_bound_continuousOn_compact
    {f : EuclN → ℝ} {α : M}
    (hf_contOn :
      ContinuousOn f
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    ∃ C : ℝ, ∀ y ∈ K, |f y| ≤ C := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨0, ?_⟩
    intro y hy
    rw [hK_empty] at hy
    exact absurd hy (Set.notMem_empty y)
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  have hf_K : ContinuousOn f K := hf_contOn.mono hK_in
  have h_abs_K : ContinuousOn (fun y => |f y|) K :=
    continuous_abs.comp_continuousOn hf_K
  obtain ⟨y_max, _hy_max_K, h_max⟩ :=
    hK_compact.exists_isMaxOn hK_ne h_abs_K
  exact ⟨|f y_max|, fun y hy => h_max hy⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma memLp_two_of_bounded_mul
    {f h : EuclN → ℝ} {K : Set EuclN}
    (hh_meas : AEStronglyMeasurable h ((volume : Measure EuclN).restrict K))
    {C : ℝ}
    (hh_bd : ∀ᵐ y ∂((volume : Measure EuclN).restrict K), |h y| ≤ C)
    (hf : MemLp f 2 ((volume : Measure EuclN).restrict K)) :
    MemLp (fun y => h y * f y) 2 ((volume : Measure EuclN).restrict K) := by
  classical
  have hh_memLp_top : MemLp h ∞ ((volume : Measure EuclN).restrict K) :=
    memLp_top_of_bound hh_meas C (by simpa only [Real.norm_eq_abs] using hh_bd)
  exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hh_memLp_top hf

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma memLp_two_continuousOn_mul_on_Kα
    {α : M} {h f : EuclN → ℝ}
    (hh_contOn : ContinuousOn h
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α))
    (hf : MemLp f 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α))) :
    MemLp (fun y => h y * f y) 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  classical
  obtain ⟨C, hC_bd⟩ :=
    exists_bound_continuousOn_compact (I := I) (M := M) (α := α)
      hh_contOn (Kα_compact (I := I) (M := M) α)
      (Kα_subset_target (I := I) (M := M) α)
  have h_meas :
      AEStronglyMeasurable h
        ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
    have h_K : ContinuousOn h (Kα (I := I) (M := M) α) :=
      hh_contOn.mono (Kα_subset_target (I := I) (M := M) α)
    exact h_K.aestronglyMeasurable (Kα_meas (I := I) (M := M) α)
  have h_ae_bd : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (Kα (I := I) (M := M) α)),
      |h y| ≤ C := by
    refine (ae_restrict_iff' (Kα_meas (I := I) (M := M) α)).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    exact hC_bd y hy
  exact memLp_two_of_bounded_mul (h := h) h_meas h_ae_bd hf

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartPulledWeightedMeasure_restrict_compact_le_volume
    {g : SmoothRiemannianMetric I M} (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    ∃ c : ℝ, 0 < c ∧
      (chartPulledWeightedMeasure (I := I) g α).restrict K ≤
        ENNReal.ofReal c • ((volume : Measure EuclN).restrict K) := by
  classical
  obtain ⟨_c_min, c_max, hc_min_pos, hc_le, h_bd⟩ :=
    densityOnEuclid_bounded_on_compact (I := I) (M := M) g α hK_compact hK_in
  refine ⟨c_max, lt_of_lt_of_le hc_min_pos hc_le, ?_⟩
  refine Measure.le_iff.2 ?_
  intro A hA
  rw [Measure.restrict_apply hA, Measure.smul_apply,
    Measure.restrict_apply hA]
  unfold chartPulledWeightedMeasure
  rw [withDensity_apply _ (hA.inter hK_meas)]
  have h_pointwise_bd :
      ∫⁻ y in A ∩ K,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y)
            ∂(volume : Measure EuclN) ≤
      ∫⁻ _y in A ∩ K, ENNReal.ofReal c_max ∂(volume : Measure EuclN) := by
    apply MeasureTheory.setLIntegral_mono_ae'
    · exact hA.inter hK_meas
    · refine Filter.Eventually.of_forall fun y hy => ?_
      apply ENNReal.ofReal_le_ofReal
      exact (h_bd y hy.2).2
  have h_const_eval :
      ∫⁻ _y in A ∩ K, ENNReal.ofReal c_max ∂(volume : Measure EuclN) =
      ENNReal.ofReal c_max * (volume : Measure EuclN) (A ∩ K) := by
    rw [MeasureTheory.setLIntegral_const]
  rw [smul_eq_mul]
  exact h_pointwise_bd.trans (le_of_eq h_const_eval)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma memLp_chartPulledWeighted_restrict_of_volume_restrict
    {g : SmoothRiemannianMetric I M} {α : M} {w : EuclN → ℝ}
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α)
    (hw : MemLp w 2 ((volume : Measure EuclN).restrict K)) :
    MemLp w 2 ((chartPulledWeightedMeasure (I := I) g α).restrict K) := by
  obtain ⟨c, _hc_pos, h_le⟩ :=
    chartPulledWeightedMeasure_restrict_compact_le_volume (I := I) (M := M)
      α hK_compact hK_meas hK_in
  exact hw.of_measure_le_smul (c := ENNReal.ofReal c)
    ENNReal.ofReal_ne_top h_le

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma weightedInvGramDerivOnEuclid_partial_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j l : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
        (EuclideanSpace.single j 1))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  have h_open : IsOpen (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have h_diffOn :
      ContDiffOn ℝ (⊤ : ℕ∞) (weightedInvGramDerivOnEuclid (I := I) g α i j l)
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) :=
    weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l
  have h_fderiv_diff :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen h_open).1 h_diffOn).2
  have h_eval : ContDiff ℝ (⊤ : ℕ∞)
      (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single j 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff
  have h := h_eval.contDiffOn.comp h_fderiv_diff (mapsTo_univ _ _)
  exact h.continuousOn

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma memLp_restrict_Kα_of_memLp_chartTarget
    (α : M) {f : EuclN → ℝ}
    (hf : MemLp f 2 ((volume : Measure EuclN).restrict
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α))) :
    MemLp f 2 ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  have hK_meas : MeasurableSet (Kα (I := I) (M := M) α) :=
    Kα_meas (I := I) (M := M) α
  have h_eq : ((volume : Measure EuclN).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)).restrict
        (Kα (I := I) (M := M) α) =
      (volume : Measure EuclN).restrict (Kα (I := I) (M := M) α) := by
    rw [Measure.restrict_restrict hK_meas]
    congr 1
    exact Set.inter_eq_self_of_subset_left
      (Kα_subset_target (I := I) (M := M) α)
  rw [← h_eq]
  exact hf.restrict _

omit [NeZero (Module.finrank ℝ E)] in
private lemma termA_pair_memLp_vol_K
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_regularity_1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    (i j : Fin (Module.finrank ℝ E)) :
    MemLp (fun y =>
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y) 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  classical
  have h_factor :
      MemLp (chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs)) 2
        ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) :=
    chosenMthMixedPartialChartPushedU_locally_memLp
      (I := I) (M := M) g α u_h (m + 1) h_chart_regularity_1
      (Fin.cons i dirs)
      (Kα_compact (I := I) (M := M) α)
      (Kα_subset_target (I := I) (M := M) α)
  exact memLp_two_continuousOn_mul_on_Kα (α := α)
    (weightedInvGramDerivOnEuclid_partial_continuousOn
      (I := I) (M := M) g α i j l) h_factor

omit [NeZero (Module.finrank ℝ E)] in
private lemma termB_pair_memLp_vol_K
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_regularity_2 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 2) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    (i j : Fin (Module.finrank ℝ E)) :
    MemLp (fun y =>
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 2)
          (Fin.cons i (Fin.snoc dirs j)) y) 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  classical
  have h_factor :
      MemLp (chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 2)
        (Fin.cons i (Fin.snoc dirs j))) 2
        ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) :=
    chosenMthMixedPartialChartPushedU_locally_memLp
      (I := I) (M := M) g α u_h (m + 2) h_chart_regularity_2
      (Fin.cons i (Fin.snoc dirs j))
      (Kα_compact (I := I) (M := M) α)
      (Kα_subset_target (I := I) (M := M) α)
  exact memLp_two_continuousOn_mul_on_Kα (α := α)
    (weightedInvGramDerivOnEuclid_continuousOn (I := I) g α i j l) h_factor

omit [NeZero (Module.finrank ℝ E)] in
private lemma termC_memLp_vol_K
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_regularity_1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E)) :
    MemLp (fun y =>
        densityDerivOnEuclid (I := I) g α l y *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h m dirs y) 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  classical
  have h_parent_m :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) := by
    exact h_chart_regularity_1.le_succ
  have h_factor :
      MemLp (chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m dirs) 2
        ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) :=
    chosenMthMixedPartialChartPushedU_locally_memLp
      (I := I) (M := M) g α u_h m h_parent_m dirs
      (Kα_compact (I := I) (M := M) α)
      (Kα_subset_target (I := I) (M := M) α)
  exact memLp_two_continuousOn_mul_on_Kα (α := α)
    (densityDerivOnEuclid_continuousOn (I := I) g α l) h_factor

omit [NeZero (Module.finrank ℝ E)] in
private lemma termD_memLp_vol_K
    {g : SmoothRiemannianMetric I M} {α : M}
    (fChartEffectivePrev : EuclN → ℝ)
    (h_prev_memLp_weighted :
      MemLp fChartEffectivePrev 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)))
    (l : Fin (Module.finrank ℝ E)) :
    MemLp (fun y =>
        densityDerivOnEuclid (I := I) g α l y * fChartEffectivePrev y) 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  classical
  have h_prev_vol_K :
      MemLp fChartEffectivePrev 2
        ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure
      (I := I) (M := M) (g := g) (α := α) h_prev_memLp_weighted
      (Kα_compact (I := I) (M := M) α)
      (Kα_meas (I := I) (M := M) α)
      (Kα_subset_target (I := I) (M := M) α)
  exact memLp_two_continuousOn_mul_on_Kα (α := α)
    (densityDerivOnEuclid_continuousOn (I := I) g α l) h_prev_vol_K

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma termE_memLp_vol_K
    (g : SmoothRiemannianMetric I M) (α : M)
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    MemLp (fun y =>
        densityOnEuclid (I := I) g α y *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 l fChartEffectivePrev
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) y) 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  classical
  by_cases h_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 fChartEffectivePrev
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)
  · have h_global :
        MemLp (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 l fChartEffectivePrev
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) 2
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)) :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_memW1p l
    have h_K :
        MemLp (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 l fChartEffectivePrev
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) 2
          ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) :=
      memLp_restrict_Kα_of_memLp_chartTarget (I := I) (M := M) α h_global
    exact memLp_two_continuousOn_mul_on_Kα (α := α)
      (densityOnEuclid_continuousOn (I := I) g α) h_K
  · have h_zero :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 l fChartEffectivePrev
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) = 0 :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_of_not_mem
        h_memW1p l
    have : (fun y => densityOnEuclid (I := I) g α y *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 l fChartEffectivePrev
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) y) = (fun _ => 0) := by
      funext y
      rw [h_zero]; simp
    rw [this]
    exact MemLp.zero

omit [NeZero (Module.finrank ℝ E)] in
private lemma fChartEffectiveStepNumerator_memLp_vol_K
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_regularity_1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (h_chart_regularity_2 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 2) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (fChartEffectivePrev : EuclN → ℝ)
    (h_prev_memLp_weighted :
      MemLp fChartEffectivePrev 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)))
    (l : Fin (Module.finrank ℝ E)) :
    MemLp (fChartEffectiveStepNumerator (I := I) (M := M)
        g α u_h m dirs fChartEffectivePrev l) 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  classical
  have hA : MemLp (fun y => (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y)) 2
        ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact termA_pair_memLp_vol_K (I := I) (M := M) g α m dirs
      h_chart_regularity_1 l i j
  have hB : MemLp (fun y => (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (m + 2)
              (Fin.cons i (Fin.snoc dirs j)) y)) 2
        ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact termB_pair_memLp_vol_K (I := I) (M := M) g α m dirs
      h_chart_regularity_2 l i j
  have hC := termC_memLp_vol_K (I := I) (M := M) g α m dirs
    h_chart_regularity_1 l
  have hD := termD_memLp_vol_K (I := I) (M := M) (g := g) (α := α)
    fChartEffectivePrev h_prev_memLp_weighted l
  have hE := termE_memLp_vol_K (I := I) (M := M) g α
    fChartEffectivePrev l
  have h_step1 := hA.add hB
  have h_step2 := h_step1.sub hC
  have h_step3 := h_step2.add hD
  have h_step4 := h_step3.add hE
  unfold fChartEffectiveStepNumerator
  convert h_step4 using 2 with y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma one_div_densityOnEuclid_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContinuousOn (fun y => 1 / densityOnEuclid (I := I) g α y)
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  have h_cont := densityOnEuclid_continuousOn (I := I) g α
  have h_inv := h_cont.inv₀ (fun y hy =>
    (densityOnEuclid_pos (I := I) g α hy).ne')
  have h_eq : (fun y => 1 / densityOnEuclid (I := I) g α y) =
      (fun y => (densityOnEuclid (I := I) g α y)⁻¹) := by
    funext y; rw [one_div]
  rw [h_eq]
  exact h_inv

omit [NeZero (Module.finrank ℝ E)] in
private lemma fChartEffectiveStepNumerator_div_density_memLp_vol_K
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_regularity_1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (h_chart_regularity_2 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 2) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (fChartEffectivePrev : EuclN → ℝ)
    (h_prev_memLp_weighted :
      MemLp fChartEffectivePrev 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)))
    (l : Fin (Module.finrank ℝ E)) :
    MemLp (fun y => fChartEffectiveStepNumerator
        (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l y /
        densityOnEuclid (I := I) g α y) 2
      ((volume : Measure EuclN).restrict (Kα (I := I) (M := M) α)) := by
  classical
  have h_num := fChartEffectiveStepNumerator_memLp_vol_K
    (I := I) (M := M) g α u_h m dirs
    h_chart_regularity_1 h_chart_regularity_2 fChartEffectivePrev
    h_prev_memLp_weighted l
  have h_eq : (fun y => fChartEffectiveStepNumerator
      (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l y /
      densityOnEuclid (I := I) g α y) =
      fun y => (1 / densityOnEuclid (I := I) g α y) *
        fChartEffectiveStepNumerator
          (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l y := by
    funext y
    rw [one_div, mul_comm, ← div_eq_mul_inv]
  rw [h_eq]
  exact memLp_two_continuousOn_mul_on_Kα (α := α)
    (one_div_densityOnEuclid_continuousOn (I := I) (M := M) g α) h_num

omit [NeZero (Module.finrank ℝ E)] in
theorem fChartEffectiveStep_memLp_two_weighted
    {g : SmoothRiemannianMetric I M} {α : M}
    {u_h : H1Compl (I := I) (M := M) g} {m : ℕ}
    {dirs : Fin m → Fin (Module.finrank ℝ E)}
    (h_chart_regularity_1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (h_chart_regularity_2 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 2) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    {fChartEffectivePrev : EuclN → ℝ}
    (h_prev_memLp_weighted :
      MemLp fChartEffectivePrev 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)))
    {l : Fin (Module.finrank ℝ E)} :
    MemLp (fChartEffectiveStep (I := I) (M := M) g α
        u_h m dirs fChartEffectivePrev l) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) := by
  classical
  set K : Set EuclN := Kα (I := I) (M := M) α with hK_def
  set f : EuclN → ℝ := fun y =>
    fChartEffectiveStepNumerator
      (I := I) (M := M) g α u_h m dirs fChartEffectivePrev l y /
      densityOnEuclid (I := I) g α y with hf_def
  have h_indicator_eq :
      fChartEffectiveStep (I := I) (M := M) g α
          u_h m dirs fChartEffectivePrev l =
        Set.indicator K f := by
    rfl
  rw [h_indicator_eq]
  have h_chartTarget_meas : MeasurableSet
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet
  have hK_meas : MeasurableSet K := Kα_meas (I := I) (M := M) α
  have hK_compact : IsCompact K := Kα_compact (I := I) (M := M) α
  have hK_in : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α :=
    Kα_subset_target (I := I) (M := M) α
  rw [memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]
  have h_double_restrict :
      ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)).restrict K =
      (chartPulledWeightedMeasure (I := I) g α).restrict K := by
    rw [Measure.restrict_restrict hK_meas]
    congr 1
    exact Set.inter_eq_self_of_subset_left hK_in
  rw [h_double_restrict]
  refine memLp_chartPulledWeighted_restrict_of_volume_restrict
    (g := g) (α := α) hK_compact hK_meas hK_in ?_
  exact fChartEffectiveStepNumerator_div_density_memLp_vol_K
    (I := I) (M := M) g α u_h m dirs
    h_chart_regularity_1 h_chart_regularity_2 fChartEffectivePrev
    h_prev_memLp_weighted l

end IteratedVariationalIdentitySuccessorSource
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/VariationalIdentity/SuccessorSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/VariationalIdentity/InductiveSuccessor.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedVariationalIdentityStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DifferentiatedCrossTermIBP
open DifferentialGeometry.Analysis.Laplacian.IteratedMixedPartials
open DifferentialGeometry.Analysis.Laplacian.IteratedDifferentiatedData
open DifferentialGeometry.Analysis.Laplacian.IteratedVariationalIdentitySuccessorSource
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiff_fderiv_apply_single
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) := by
  have h_fderiv : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN => fderiv ℝ ψ y) :=
    (contDiff_infty_iff_fderiv.1 hψ).2
  have h_eval : ContDiff ℝ (⊤ : ℕ∞)
      (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single l 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).contDiff
  exact h_eval.comp h_fderiv

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma hasCompactSupport_fderiv_apply_single
    {ψ : EuclN → ℝ} (hψ_cs : HasCompactSupport ψ)
    (l : Fin (Module.finrank ℝ E)) :
    HasCompactSupport (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) :=
  hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma tsupport_fderiv_apply_single_subset
    (ψ : EuclN → ℝ) (l : Fin (Module.finrank ℝ E)) :
    tsupport (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) ⊆
      tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fderiv_apply_single_swap
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (y : EuclN)
    (j l : Fin (Module.finrank ℝ E)) :
    (fderiv ℝ
      (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
        (EuclideanSpace.single j 1) =
    (fderiv ℝ
      (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single j 1)) y)
        (EuclideanSpace.single l 1) := by
  classical
  have h_diff_fderiv : Differentiable ℝ (fderiv ℝ ψ) :=
    ((contDiff_infty_iff_fderiv.1 hψ).2).differentiable (by simp)
  have h_flip_eq : ∀ k : Fin (Module.finrank ℝ E),
      fderiv ℝ
        (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single k 1)) y =
        (fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single k 1) := by
    intro k
    have h_const_diff :
        DifferentiableAt ℝ
          (fun _ : EuclN => (EuclideanSpace.single k (1 : ℝ))) y :=
      differentiableAt_const _
    have h_step :=
      fderiv_clm_apply (𝕜 := ℝ)
        (c := fderiv ℝ ψ) (u := fun _ : EuclN => EuclideanSpace.single k (1 : ℝ))
        (x := y) (h_diff_fderiv y) h_const_diff
    have h_const_fderiv :
        fderiv ℝ (fun _ : EuclN => EuclideanSpace.single k (1 : ℝ)) y = 0 :=
      fderiv_const_apply (EuclideanSpace.single k (1 : ℝ))
    rw [h_step, h_const_fderiv]; simp
  rw [h_flip_eq l, h_flip_eq j]
  have h_symm : IsSymmSndFDerivAt ℝ ψ y := by
    have h_ge : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]; decide
    exact hψ.contDiffAt.isSymmSndFDerivAt (𝕜 := ℝ) h_ge
  change ((fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single l 1))
        (EuclideanSpace.single j 1) =
      ((fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single j 1))
        (EuclideanSpace.single l 1)
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact h_symm (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma chosenWeakPartialOrZero_ae_zero_on_open_subset_of_ae_zero
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω V : Set EuclN}
    (_hΩ : IsOpen Ω) (hV : IsOpen V) (hV_sub : V ⊆ Ω)
    {u : EuclN → ℝ}
    (hu : DeGiorgi.MemW1p (d := Module.finrank ℝ E) p u Ω)
    (hu_ae_zero_V : u =ᵐ[(volume : Measure EuclN).restrict V] (fun _ => (0 : ℝ)))
    (i : Fin (Module.finrank ℝ E)) :
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω
      =ᵐ[(volume : Measure EuclN).restrict V] (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have hu_V : DeGiorgi.MemW1p (d := Module.finrank ℝ E) p u V := by
    refine ⟨?_, ?_⟩
    · exact hu.1.mono_measure
        (MeasureTheory.Measure.restrict_mono_set _ hV_sub)
    · intro j
      obtain ⟨g, hg_memLp, hg_weak⟩ := hu.2 j
      refine ⟨g, ?_, ?_⟩
      · exact hg_memLp.mono_measure
          (MeasureTheory.Measure.restrict_mono_set _ hV_sub)
      · exact DeGiorgi.HasWeakPartialDeriv.restrict hV hV_sub hg_weak
  have h_partial_V : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V) u V :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem hu_V i
  have h_partial_Ω : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω) u Ω :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem hu i
  have h_partial_Ω_V : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω) u V :=
    DeGiorgi.HasWeakPartialDeriv.restrict hV hV_sub h_partial_Ω
  have h_chosen_V_zero :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V
        =ᵐ[(volume : Measure EuclN).restrict V] (fun _ : EuclN => (0 : ℝ)) :=
    chosenWeakPartialOrZero_ae_zero_of_ae_zero (d := Module.finrank ℝ E)
      hp hV hu_ae_zero_V i
  have hg_lp_Ω : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω) p
      ((volume : Measure EuclN).restrict Ω) :=
    chosenWeakPartialOrZero_memLp_of_mem hu i
  have hg_lp_Ω_V : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω) p
      ((volume : Measure EuclN).restrict V) :=
    hg_lp_Ω.mono_measure (MeasureTheory.Measure.restrict_mono_set _ hV_sub)
  have hg_local_Ω_V : LocallyIntegrable
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω)
      ((volume : Measure EuclN).restrict V) :=
    hg_lp_Ω_V.locallyIntegrable hp
  have hgV_lp : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V) p
      ((volume : Measure EuclN).restrict V) :=
    chosenWeakPartialOrZero_memLp_of_mem hu_V i
  have hgV_local : LocallyIntegrable
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V)
      ((volume : Measure EuclN).restrict V) :=
    hgV_lp.locallyIntegrable hp
  have h_unique :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω
        =ᵐ[(volume : Measure EuclN).restrict V]
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hV h_partial_Ω_V h_partial_V
      hg_local_Ω_V hgV_local
  exact h_unique.trans h_chosen_V_zero

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_u_h_ae_zero_off_chartImagePOUTsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  have h_diff_open : IsOpen
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
      (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  refine (ae_restrict_iff' h_diff_open.measurableSet).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  exact chartPushed_eq_zero_off_chartImagePOUTsupport
    (I := I) (M := M) α _ hy.1 hy.2

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ) :
    ∀ (_h_parent : MemWkp (d := Module.finrank ℝ E) m 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α))
    (idx : Fin m → Fin (Module.finrank ℝ E)),
      chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m idx
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)) := by
  induction m with
  | zero =>
      intro _h_parent _idx
      simpa [chosenMthMixedPartialChartPushedU_zero] using
        chartPushed_u_h_ae_zero_off_chartImagePOUTsupport
          (I := I) (M := M) g α u_h
  | succ m ih =>
      intro h_parent idx
      have h_parent_m : MemWkp (d := Module.finrank ℝ E) m 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (chartTargetEuclid (I := I) (M := M) α) := h_parent.le_succ
      have h_inner_ae := ih h_parent_m (Fin.init idx)
      have h_inner_memWkp : MemWkp (d := Module.finrank ℝ E) 1 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            (Fin.init idx))
          (chartTargetEuclid (I := I) (M := M) α) := by
        have h_parent_m_plus_1 : MemWkp (d := Module.finrank ℝ E) (1 + m) 2
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
            (chartTargetEuclid (I := I) (M := M) α) := by
          rw [Nat.add_comm]
          exact h_parent
        exact chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
          (I := I) (M := M) g α u_h m 1 h_parent_m_plus_1 (Fin.init idx)
      have h_inner_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            (Fin.init idx))
          (chartTargetEuclid (I := I) (M := M) α) := by
        rw [MemWkp.one_iff_memW1p] at h_inner_memWkp
        exact h_inner_memWkp
      have h_diff_open : IsOpen
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α) :=
        (chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
          (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
      have h_diff_subset : chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α ⊆
            chartTargetEuclid (I := I) (M := M) α := fun _ hy => hy.1
      have h_step :=
        chosenWeakPartialOrZero_ae_zero_on_open_subset_of_ae_zero
          (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (chartTargetEuclid_isOpen (I := I) (M := M) α)
          h_diff_open h_diff_subset
          h_inner_memW1p h_inner_ae (idx (Fin.last m))
      rw [chosenMthMixedPartialChartPushedU_succ]
      exact h_step

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private theorem ibp_density_fChartEffectivePrev
    (g : SmoothRiemannianMetric I M) (α : M)
    {fChartEffectivePrev : EuclN → ℝ}
    (h_fChartEffectivePrev_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 fChartEffectivePrev
        (chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y * fChartEffectivePrev y *
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
      ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ (densityOnEuclid (I := I) g α) y)
              (EuclideanSpace.single l 1) *
            fChartEffectivePrev y * ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l fChartEffectivePrev
              (chartTargetEuclid (I := I) (M := M) α) y *
            ψ y
          ∂(volume : Measure EuclN))) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  set v : EuclN → ℝ := fChartEffectivePrev with hv_def
  set w : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun j =>
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j v Ω with hw_def
  have h_v_memLp : MemLp v 2 ((volume : Measure EuclN).restrict Ω) :=
    h_fChartEffectivePrev_memW1p.1
  have hv_localMemLp : ∀ K' : Set EuclN, IsCompact K' → K' ⊆ Ω →
      MemLp v 2 ((volume : Measure EuclN).restrict K') := by
    intro K' hK'_compact hK'_in
    have hK'_meas : MeasurableSet K' := hK'_compact.isClosed.measurableSet
    have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K' =
        (volume : Measure EuclN).restrict K' := by
      rw [Measure.restrict_restrict hK'_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK'_in
    rw [← h_eq]
    exact h_v_memLp.restrict K'
  have hw_global : ∀ j : Fin (Module.finrank ℝ E),
      MemLp (w j) 2 ((volume : Measure EuclN).restrict Ω) := fun j =>
    chosenWeakPartialOrZero_memLp_of_mem h_fChartEffectivePrev_memW1p j
  have hw_localMemLp : ∀ (j : Fin (Module.finrank ℝ E)) (K' : Set EuclN),
      IsCompact K' → K' ⊆ Ω →
      MemLp (w j) 2 ((volume : Measure EuclN).restrict K') := by
    intro j K' hK'_compact hK'_in
    have hK'_meas : MeasurableSet K' := hK'_compact.isClosed.measurableSet
    have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K' =
        (volume : Measure EuclN).restrict K' := by
      rw [Measure.restrict_restrict hK'_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK'_in
    rw [← h_eq]
    exact (hw_global j).restrict K'
  have hw_isWeakPartial : ∀ j : Fin (Module.finrank ℝ E),
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j (w j) v Ω :=
    fun j => chosenWeakPartialOrZero_isWeakPartial_of_mem h_fChartEffectivePrev_memW1p j
  have h_dens_chart : ContDiffOn ℝ (⊤ : ℕ∞)
      (densityOnEuclid (I := I) g α) Ω :=
    densityOnEuclid_contDiffOn (I := I) g α
  set K : Set EuclN := tsupport ψ with hK_def
  have hK_compact : IsCompact K := hψ_cs
  have hK_in : K ⊆ Ω := hψ_support
  obtain ⟨δ, dExt, hδ_pos, hδ_subset, hdExt_smooth, hdExt_eq⟩ :=
    exists_smooth_global_extension (I := I) (M := M)
      (φ := densityOnEuclid (I := I) g α) α h_dens_chart hK_compact hK_in
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have h_thick : Metric.cthickening δ K ⊆ Ω := hδ_subset
  have hK_in_thick : K ⊆ Metric.cthickening δ K := Metric.self_subset_cthickening _
  have h_fderiv_ψ_zero : ∀ x ∉ K, fderiv ℝ ψ x = 0 := by
    intro x hx
    have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
    have hx_in_compl : x ∈ Kᶜ := hx
    have hψ_zero_neighborhood : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
      filter_upwards [h_compl_open.mem_nhds hx_in_compl] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hψ_const_zero : fderiv ℝ ψ x = fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hψ_zero_neighborhood] with y hy
      rw [hy]
    rw [hψ_const_zero]; simp
  have h_ibp_ext :=
    integral_smul_weak_partial_eq (d := Module.finrank ℝ E) (Ω := Ω) hΩ_open
      (φ := dExt) hdExt_smooth (v := v) (w := w)
      hv_localMemLp hw_localMemLp hw_isWeakPartial l
      (ψ := ψ) hψ_smooth hψ_cs hψ_support
  have hLHS_eq :
      ∫ y in Ω, dExt y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN) =
      ∫ y in Ω, densityOnEuclid (I := I) g α y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [hdExt_eq y (hK_in_thick hy_K)]
    · rw [h_fderiv_ψ_zero y hy_K]
      simp
  have h_fderiv_dExt_eq_dens : ∀ y ∈ K, ∀ j' : Fin (Module.finrank ℝ E),
      (fderiv ℝ dExt y) (EuclideanSpace.single j' 1) =
      (fderiv ℝ (densityOnEuclid (I := I) g α) y) (EuclideanSpace.single j' 1) := by
    intro y hy_K j'
    have hy_thick_open : y ∈ Metric.thickening δ K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨y, hy_K, ?_⟩
      simp [hδ_pos]
    have h_thick_open : IsOpen (Metric.thickening δ K) := Metric.isOpen_thickening
    have h_neighborhood : Metric.thickening δ K ∈ 𝓝 y := h_thick_open.mem_nhds hy_thick_open
    have h_thick_sub : Metric.thickening δ K ⊆ Metric.cthickening δ K :=
      Metric.thickening_subset_cthickening _ _
    have h_eq_neighborhood : dExt =ᶠ[𝓝 y] densityOnEuclid (I := I) g α := by
      filter_upwards [h_neighborhood] with z hz
      exact hdExt_eq z (h_thick_sub hz)
    have h_fderiv_eq : fderiv ℝ dExt y = fderiv ℝ (densityOnEuclid (I := I) g α) y :=
      Filter.EventuallyEq.fderiv_eq h_eq_neighborhood
    rw [h_fderiv_eq]
  have hLeib1_eq :
      ∫ y in Ω, (fderiv ℝ dExt y) (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y in Ω, (fderiv ℝ (densityOnEuclid (I := I) g α) y)
          (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [h_fderiv_dExt_eq_dens y hy_K l]
    · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_K
      rw [hψy]; ring
  have hLeib2_eq :
      ∫ y in Ω, dExt y * w l y * ψ y ∂(volume : Measure EuclN) =
      ∫ y in Ω, densityOnEuclid (I := I) g α y * w l y * ψ y
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [hdExt_eq y (hK_in_thick hy_K)]
    · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_K
      rw [hψy]; ring
  rw [← hLHS_eq, ← hLeib1_eq, ← hLeib2_eq]
  exact h_ibp_ext

private lemma snoc_cons_eq_cons_snoc {β : Type*} {m : ℕ}
    (i : β) (dirs : Fin m → β) (l : β) :
    @Fin.snoc m.succ (fun _ => β) (Fin.cons i dirs) l =
      Fin.cons i (Fin.snoc dirs l) :=
  (Fin.cons_snoc_eq_snoc_cons (β := β) i dirs l).symm

omit [NeZero (Module.finrank ℝ E)] in
private theorem ibp_principal_pair
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    (i j : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
        weightedInvGramOnEuclid (I := I) g α i j y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
            (m + 1) (Fin.cons i dirs) y *
          (fderiv ℝ (fun z : EuclN =>
            (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
              (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ (weightedInvGramOnEuclid (I := I) g α i j) y)
              (EuclideanSpace.single l 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i dirs) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc dirs l)) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN))) := by
  classical
  set ψ_j : EuclN → ℝ := fun y => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
    with hψ_j_def
  have hψ_j_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_j :=
    contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth j
  have hψ_j_cs : HasCompactSupport ψ_j :=
    hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs j
  have hψ_j_support : tsupport ψ_j ⊆ chartTargetEuclid (I := I) (M := M) α :=
    (tsupport_fderiv_apply_single_subset ψ j).trans hψ_support
  have h_schwarz : ∀ y : EuclN,
      (fderiv ℝ (fun z : EuclN =>
        (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
          (EuclideanSpace.single j 1) =
      (fderiv ℝ ψ_j y) (EuclideanSpace.single l 1) := by
    intro y
    change (fderiv ℝ
        (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
          (EuclideanSpace.single j 1) =
      (fderiv ℝ
        (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single j 1)) y)
          (EuclideanSpace.single l 1)
    exact fderiv_apply_single_swap (ψ := ψ) hψ_smooth y j l
  have h_lhs_schwarz :
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i dirs) y *
            (fderiv ℝ (fun z : EuclN =>
              (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
                (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN)) =
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i dirs) y *
            (fderiv ℝ ψ_j y) (EuclideanSpace.single l 1)
          ∂(volume : Measure EuclN)) := by
    refine setIntegral_congr_fun
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
      (fun y _ => ?_)
    rw [h_schwarz y]
  rw [h_lhs_schwarz]
  have h_ibp := per_pair_ibp_chosenMthMixed
    (I := I) (M := M) g α (m + 1) (Fin.cons i dirs)
    h_chart_H_m_plus_2
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j)
    hψ_j_smooth hψ_j_cs hψ_j_support l
  have h_snoc_cons :
      Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E)) (Fin.cons i dirs) l =
        Fin.cons i (Fin.snoc dirs l) :=
    snoc_cons_eq_cons_snoc (β := Fin (Module.finrank ℝ E)) i dirs l
  rw [h_snoc_cons] at h_ibp
  exact h_ibp

omit [NeZero (Module.finrank ℝ E)] in
private theorem ibp_mass
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_1 :
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ (densityOnEuclid (I := I) g α) y)
              (EuclideanSpace.single l 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs y *
            ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.snoc dirs l) y *
            ψ y
          ∂(volume : Measure EuclN))) :=
  per_pair_ibp_chosenMthMixed (I := I) (M := M) g α m dirs
    h_chart_H_m_plus_1
    (densityOnEuclid_contDiffOn (I := I) g α)
    hψ_smooth hψ_cs hψ_support l

omit [NeZero (Module.finrank ℝ E)] in
private theorem ibp_inner_j
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    (i j : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
            (m + 1) (Fin.cons i dirs) y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i dirs) y *
            ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc dirs j)) y *
            ψ y
          ∂(volume : Measure EuclN))) := by
  classical
  have h_ibp := per_pair_ibp_chosenMthMixed
    (I := I) (M := M) g α (m + 1) (Fin.cons i dirs)
    h_chart_H_m_plus_2
    (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l)
    hψ_smooth hψ_cs hψ_support j
  have h_snoc_cons :
      Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E)) (Fin.cons i dirs) j =
        Fin.cons i (Fin.snoc dirs j) :=
    snoc_cons_eq_cons_snoc (β := Fin (Module.finrank ℝ E)) i dirs j
  rw [h_snoc_cons] at h_ibp
  exact h_ibp

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma integrable_triple_helper
    {α : M} {K : Set EuclN}
    (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {a : EuclN → ℝ}
    (ha : ContinuousOn a (chartTargetEuclid (I := I) (M := M) α))
    {u : EuclN → ℝ} (hu : IntegrableOn u K (volume : Measure EuclN))
    {h : EuclN → ℝ} (hh_cont : Continuous h) (hh_support : tsupport h ⊆ K) :
    Integrable (fun y => a y * u y * h y)
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hK_closed : IsClosed K := hK_compact.isClosed
  set h_prod : EuclN → ℝ := fun y => a y * h y
  have hh_prod_support : tsupport h_prod ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hK_closed
    by_contra hy_notin
    have hh_y : h y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h_in => hy_notin (hh_support h_in))
    have h_eq_zero : a y * h y = 0 := by rw [hh_y, mul_zero]
    exact hy h_eq_zero
  have hh_prod_cont : Continuous h_prod := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ K
    · exact (ha.continuousAt (hΩ_open.mem_nhds (hK_in hy))).mul hh_cont.continuousAt
    · have h_compl_open : IsOpen (Kᶜ) := hK_closed.isOpen_compl
      have h_eq_zero : ∀ᶠ z in 𝓝 y, h_prod z = 0 := by
        filter_upwards [h_compl_open.mem_nhds hy] with z hz
        have hh_z : h z = 0 := image_eq_zero_of_notMem_tsupport
          (fun h_in => hz (hh_support h_in))
        change a z * h z = 0; rw [hh_z, mul_zero]
      rw [continuousAt_congr h_eq_zero]; exact continuousAt_const
  have hh_prod_contOn_K : ContinuousOn h_prod K := hh_prod_cont.continuousOn
  have hu_h_int_K : IntegrableOn (fun y => u y * h_prod y) K
      (volume : Measure EuclN) :=
    hu.mul_continuousOn hh_prod_contOn_K hK_compact
  have h_vanish : ∀ y, y ∉ K → u y * h_prod y = 0 := by
    intro y hy
    have hp : h_prod y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy_support => hy (hh_prod_support hy_support))
    simp [hp]
  have h_eq_ind :
      (fun y => u y * h_prod y) = K.indicator (fun y => u y * h_prod y) := by
    funext y
    by_cases hy : y ∈ K
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, h_vanish y hy]
  have ind_int : Integrable (K.indicator (fun y => u y * h_prod y))
      (volume : Measure EuclN) :=
    (integrable_indicator_iff hK_meas).mpr hu_h_int_K
  have full_int : Integrable (fun y => u y * h_prod y) (volume : Measure EuclN) := by
    rw [h_eq_ind]; exact ind_int
  have h_reassoc : (fun y => u y * h_prod y) = (fun y => a y * u y * h y) := by
    funext y; change u y * (a y * h y) = _; ring
  rw [h_reassoc] at full_int
  exact full_int.restrict


noncomputable def iteratedDiffChartBilinearDataStep
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m)
    (l : Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_1 :
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (h_fChartEffective_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D_m.diffChartForcing
        (chartTargetEuclid (I := I) (M := M) α))
    (h_fChartEffective_ae_zero_off_K :
      D_m.diffChartForcing =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ))) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h (m + 1) :=
  IteratedDiffChartBilinearData.mkFromHypotheses
    (Fin.snoc D_m.directions l)
    (fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions D_m.diffChartForcing l)
    (fChartEffectiveStep_memLp_two_weighted (I := I) (M := M)
      (g := g) (α := α) (u_h := u_h) (m := m) (dirs := D_m.directions)
      h_chart_H_m_plus_1 h_chart_H_m_plus_2
      (fChartEffectivePrev := D_m.diffChartForcing)
      D_m.fChartEffective_memLp_weighted (l := l))
    (by
      classical
      intro ψ hψ_smooth hψ_cs hψ_support
      set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
      have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
      have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
      set Kα : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hKα_def
      have hKα_compact : IsCompact Kα :=
        chartImagePOUTsupport_isCompact (I := I) (M := M) α
      have hKα_meas : MeasurableSet Kα := hKα_compact.isClosed.measurableSet
      have hKα_in : Kα ⊆ Ω := chartImagePOUTsupport_subset_target (I := I) (M := M) α
      have hΩ_diff_Kα_open : IsOpen (Ω \ Kα) := hΩ_open.sdiff hKα_compact.isClosed
      have hΩ_diff_Kα_meas : MeasurableSet (Ω \ Kα) := hΩ_diff_Kα_open.measurableSet
      set ψ_l : EuclN → ℝ := fun y =>
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1) with hψ_l_def
      have hψ_l_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_l :=
        contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth l
      have hψ_l_cs : HasCompactSupport ψ_l :=
        hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs l
      have hψ_l_support : tsupport ψ_l ⊆ Ω :=
        (tsupport_fderiv_apply_single_subset ψ l).trans hψ_support
      have h_level_m :=
        D_m.m_diff_variational_identity ψ_l hψ_l_smooth hψ_l_cs hψ_l_support
      set A_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun i j =>
          ∫ y in Ω,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
                (EuclideanSpace.single j 1) *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i D_m.directions) y *
              ψ y
            ∂(volume : Measure EuclN) with hA_pair_def
      set B_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun i j =>
          ∫ y in Ω,
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 2) (Fin.cons i (Fin.snoc D_m.directions j)) y *
              ψ y
            ∂(volume : Measure EuclN) with hB_pair_def
      set PR_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun i j =>
          ∫ y in Ω,
            weightedInvGramOnEuclid (I := I) g α i j y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 2) (Fin.cons i (Fin.snoc D_m.directions l)) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
            ∂(volume : Measure EuclN) with hPR_pair_def
      set INT_LHS_m_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun i j =>
          ∫ y in Ω,
            weightedInvGramOnEuclid (I := I) g α i j y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i D_m.directions) y *
              (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)
            ∂(volume : Measure EuclN) with hINT_LHS_m_pair_def
      have h_principal_pair : ∀ i j : Fin (Module.finrank ℝ E),
          INT_LHS_m_pair i j = A_pair i j + B_pair i j - PR_pair i j := by
        intro i j
        have h_pp := ibp_principal_pair (I := I) (M := M) g α m D_m.directions
          h_chart_H_m_plus_2 l i j hψ_smooth hψ_cs hψ_support
        have h_inner := ibp_inner_j (I := I) (M := M) g α m D_m.directions
          h_chart_H_m_plus_2 l i j hψ_smooth hψ_cs hψ_support
        have h_pp' : INT_LHS_m_pair i j =
            -((∫ y in Ω,
                weightedInvGramDerivOnEuclid (I := I) g α i j l y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                    (m + 1) (Fin.cons i D_m.directions) y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
                ∂(volume : Measure EuclN))
              + PR_pair i j) := h_pp
        rw [h_pp', h_inner]
        ring
      set K : Set EuclN := tsupport ψ with hK_def
      have hK_compact : IsCompact K := hψ_cs
      have hK_meas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
      have hK_in : K ⊆ Ω := hψ_support
      have h_aij_cont : ∀ i j : Fin (Module.finrank ℝ E),
          ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j) Ω :=
        fun i j => (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
      have h_daij_cont : ∀ i j : Fin (Module.finrank ℝ E),
          ContinuousOn (weightedInvGramDerivOnEuclid (I := I) g α i j l) Ω :=
        fun i j =>
          (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l).continuousOn
      have h_dens_cont : ContinuousOn (densityOnEuclid (I := I) g α) Ω :=
        densityOnEuclid_continuousOn (I := I) g α
      have h_dens_deriv_cont : ContinuousOn
          (densityDerivOnEuclid (I := I) g α l) Ω :=
        (densityDerivOnEuclid_contDiffOn (I := I) g α l).continuousOn
      have h_aij_fderiv_cont : ∀ i j : Fin (Module.finrank ℝ E),
          ContinuousOn (fun y : EuclN =>
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1)) Ω := by
        intro i j
        have h_diffOn :
            ContDiffOn ℝ (⊤ : ℕ∞) (weightedInvGramDerivOnEuclid (I := I) g α i j l) Ω :=
          weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l
        have h_fderiv_diff :
            ContDiffOn ℝ (⊤ : ℕ∞)
              (fun y => fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y) Ω :=
          ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ_open).1 h_diffOn).2
        have h_eval : ContDiff ℝ (⊤ : ℕ∞)
            (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single j 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff
        exact (h_eval.contDiffOn.comp h_fderiv_diff (mapsTo_univ _ _)).continuousOn
      have h_dens_fderiv_cont : ContinuousOn (fun y : EuclN =>
            (fderiv ℝ (densityOnEuclid (I := I) g α) y)
              (EuclideanSpace.single l 1)) Ω := by
        change ContinuousOn (densityDerivOnEuclid (I := I) g α l) Ω
        exact h_dens_deriv_cont
      have hψ_cont : Continuous ψ := hψ_smooth.continuous
      have hψ_support_K : tsupport ψ ⊆ K := le_refl _
      have hψ_partial_cont : ∀ j : Fin (Module.finrank ℝ E),
          Continuous (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
        fun j => (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψ_partial_support : ∀ j : Fin (Module.finrank ℝ E),
          tsupport (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) ⊆ K :=
        fun j => tsupport_fderiv_apply_single_subset ψ j
      have hψ_l_partial_cont : ∀ j : Fin (Module.finrank ℝ E),
          Continuous (fun y : EuclN => (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)) :=
        fun j => (hψ_l_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψ_l_partial_support : ∀ j : Fin (Module.finrank ℝ E),
          tsupport (fun y : EuclN => (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)) ⊆ K :=
        fun j =>
          (tsupport_fderiv_apply_single_subset ψ_l j).trans
            (tsupport_fderiv_apply_single_subset ψ l)
      have hvolK_finite : (volume : Measure EuclN) K < (⊤ : ℝ≥0∞) :=
        hK_compact.measure_lt_top
      have hvolK_finite' : (volume.restrict K : Measure EuclN) Set.univ < (⊤ : ℝ≥0∞) := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact hvolK_finite
      have : IsFiniteMeasure ((volume : Measure EuclN).restrict K) := ⟨hvolK_finite'⟩
      have h_M_m_int : IntegrableOn
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            D_m.directions) K (volume : Measure EuclN) := by
        have h_parent_m : MemWkp (d := Module.finrank ℝ E) m 2
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
            (chartTargetEuclid (I := I) (M := M) α) :=
          h_chart_H_m_plus_1.le_succ
        exact (chosenMthMixedPartialChartPushedU_locally_memLp
          (I := I) (M := M) g α u_h m h_parent_m D_m.directions
          hK_compact hK_in).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_M_m1_int : ∀ idx : Fin (m + 1) → Fin (Module.finrank ℝ E),
          IntegrableOn
            (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1) idx)
            K (volume : Measure EuclN) :=
        fun idx =>
          (chosenMthMixedPartialChartPushedU_locally_memLp (I := I) (M := M) g α u_h
            (m + 1) h_chart_H_m_plus_1 idx
            hK_compact hK_in).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_M_m2_int : ∀ idx : Fin (m + 2) → Fin (Module.finrank ℝ E),
          IntegrableOn
            (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2) idx)
            K (volume : Measure EuclN) :=
        fun idx =>
          (chosenMthMixedPartialChartPushedU_locally_memLp (I := I) (M := M) g α u_h
            (m + 2) h_chart_H_m_plus_2 idx
            hK_compact hK_in).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_fChartEffective_int : IntegrableOn D_m.diffChartForcing K (volume : Measure EuclN) := by
        have h_global : MemLp D_m.diffChartForcing 2
            ((volume : Measure EuclN).restrict Ω) := h_fChartEffective_memW1p.1
        have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K =
            (volume : Measure EuclN).restrict K := by
          rw [Measure.restrict_restrict hK_meas]; congr 1
          exact Set.inter_eq_self_of_subset_left hK_in
        have h_K : MemLp D_m.diffChartForcing 2 ((volume : Measure EuclN).restrict K) := by
          rw [← h_eq]; exact h_global.restrict K
        exact h_K.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_fChartEffective_wp_int : IntegrableOn
          (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω)
          K (volume : Measure EuclN) := by
        have h_global := chosenWeakPartialOrZero_memLp_of_mem h_fChartEffective_memW1p l
        have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K =
            (volume : Measure EuclN).restrict K := by
          rw [Measure.restrict_restrict hK_meas]; congr 1
          exact Set.inter_eq_self_of_subset_left hK_in
        have h_K : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l
            D_m.diffChartForcing Ω) 2
            ((volume : Measure EuclN).restrict K) := by
          rw [← h_eq]; exact h_global.restrict K
        exact h_K.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_int_LHS_m_pair : ∀ i j : Fin (Module.finrank ℝ E),
          Integrable (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i D_m.directions) y *
              (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1))
            ((volume : Measure EuclN).restrict Ω) := fun i j =>
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          (h_aij_cont i j) (h_M_m1_int (Fin.cons i D_m.directions))
          (hψ_l_partial_cont j) (hψ_l_partial_support j)
      have h_int_A_pair : ∀ i j,
          Integrable (fun y =>
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i D_m.directions) y * ψ y)
            ((volume : Measure EuclN).restrict Ω) := fun i j =>
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          (h_aij_fderiv_cont i j)
          (h_M_m1_int (Fin.cons i D_m.directions)) hψ_cont hψ_support_K
      have h_int_B_pair : ∀ i j,
          Integrable (fun y =>
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc D_m.directions j)) y * ψ y)
            ((volume : Measure EuclN).restrict Ω) := fun i j =>
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          (h_daij_cont i j)
          (h_M_m2_int (Fin.cons i (Fin.snoc D_m.directions j))) hψ_cont hψ_support_K
      have h_int_PR_pair : ∀ i j,
          Integrable (fun y =>
            weightedInvGramOnEuclid (I := I) g α i j y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc D_m.directions l)) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ((volume : Measure EuclN).restrict Ω) := fun i j =>
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          (h_aij_cont i j)
          (h_M_m2_int (Fin.cons i (Fin.snoc D_m.directions l)))
          (hψ_partial_cont j) (hψ_partial_support j)
      set INT_LHS_principal_m_l : ℝ :=
        ∫ y in Ω,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                  (m + 1) (Fin.cons i D_m.directions) y *
                (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) with hINT_LHS_principal_m_l_def
      set INT_LHS_mass_m_l : ℝ :=
        ∫ y in Ω,
          densityOnEuclid (I := I) g α y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
              D_m.directions y * ψ_l y
          ∂(volume : Measure EuclN) with hINT_LHS_mass_m_l_def
      set INT_RHS_m_l : ℝ :=
        ∫ y in Ω,
          densityOnEuclid (I := I) g α y * D_m.diffChartForcing y * ψ_l y
          ∂(volume : Measure EuclN) with hINT_RHS_m_l_def
      have h_level_m' :
          INT_LHS_principal_m_l + INT_LHS_mass_m_l = INT_RHS_m_l := h_level_m
      have h_swap_LHS_principal :
          INT_LHS_principal_m_l = ∑ i, ∑ j, INT_LHS_m_pair i j := by
        change (∫ y in Ω,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                    (m + 1) (Fin.cons i D_m.directions) y *
                  (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN)) = _
        rw [integral_finsetSum _ (fun i _ =>
          (integrable_finsetSum _ (fun j _ => h_int_LHS_m_pair i j)))]
        refine Finset.sum_congr rfl ?_; intro i _
        rw [integral_finsetSum _ (fun j _ => h_int_LHS_m_pair i j)]
      have h_sum_principal :
          ∑ i, ∑ j, INT_LHS_m_pair i j =
          (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) - (∑ i, ∑ j, PR_pair i j) := by
        calc ∑ i, ∑ j, INT_LHS_m_pair i j
            = ∑ i, ∑ j, (A_pair i j + B_pair i j - PR_pair i j) := by
              refine Finset.sum_congr rfl ?_; intro i _
              refine Finset.sum_congr rfl ?_; intro j _
              exact h_principal_pair i j
          _ = ∑ i, ∑ j, (A_pair i j + (B_pair i j + (-(PR_pair i j)))) := by
              refine Finset.sum_congr rfl ?_; intro i _
              refine Finset.sum_congr rfl ?_; intro j _
              ring
          _ = ∑ i, (∑ j, A_pair i j) + ∑ i, (∑ j, (B_pair i j + (-(PR_pair i j)))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl ?_; intro i _
              exact Finset.sum_add_distrib
          _ = (∑ i, ∑ j, A_pair i j) +
              ((∑ i, ∑ j, B_pair i j) + ∑ i, ∑ j, -(PR_pair i j)) := by
              congr 1
              rw [show (fun i => ∑ j, (B_pair i j + (-(PR_pair i j)))) =
                  (fun i => (∑ j, B_pair i j) + (∑ j, -(PR_pair i j))) by
                funext i; exact Finset.sum_add_distrib]
              exact Finset.sum_add_distrib
          _ = (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) -
              (∑ i, ∑ j, PR_pair i j) := by
              simp_rw [Finset.sum_neg_distrib (s :=
                (Finset.univ : Finset (Fin (Module.finrank ℝ E))))]
              ring
      have h_dens_fderiv_eq : ∀ y : EuclN,
          (fderiv ℝ (densityOnEuclid (I := I) g α) y) (EuclideanSpace.single l 1) =
            densityDerivOnEuclid (I := I) g α l y := fun _ => rfl
      set N_C : ℝ :=
        ∫ y in Ω, densityDerivOnEuclid (I := I) g α l y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            D_m.directions y * ψ y
          ∂(volume : Measure EuclN) with hN_C_def
      set N_mass_new : ℝ :=
        ∫ y in Ω,
          densityOnEuclid (I := I) g α y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
            (m + 1) (Fin.snoc D_m.directions l) y * ψ y
          ∂(volume : Measure EuclN) with hN_mass_new_def
      have h_mass_ibp : INT_LHS_mass_m_l = -(N_C + N_mass_new) := by
        have hb := ibp_mass (I := I) (M := M) g α m D_m.directions
          h_chart_H_m_plus_1 l hψ_smooth hψ_cs hψ_support
        change (∫ y in Ω,
            densityOnEuclid (I := I) g α y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
                D_m.directions y * ψ_l y
            ∂(volume : Measure EuclN)) = _
        rw [hb]
        rfl
      set N_D : ℝ :=
        ∫ y in Ω, densityDerivOnEuclid (I := I) g α l y *
          D_m.diffChartForcing y * ψ y
          ∂(volume : Measure EuclN) with hN_D_def
      set N_E : ℝ :=
        ∫ y in Ω, densityOnEuclid (I := I) g α y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω y * ψ y
          ∂(volume : Measure EuclN) with hN_E_def
      have h_rhs_ibp : INT_RHS_m_l = -(N_D + N_E) := by
        have hb := ibp_density_fChartEffectivePrev (I := I) (M := M) g α
          h_fChartEffective_memW1p l hψ_smooth hψ_cs hψ_support
        change (∫ y in Ω,
            densityOnEuclid (I := I) g α y * D_m.diffChartForcing y * ψ_l y
            ∂(volume : Measure EuclN)) = _
        rw [hb]
        rfl
      have h_combine : (∑ i, ∑ j, PR_pair i j) + N_mass_new =
          (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) +
            (-N_C) + N_D + N_E := by
        have h := h_level_m'
        rw [h_swap_LHS_principal, h_sum_principal, h_mass_ibp, h_rhs_ibp] at h
        linarith
      set I_step_RHS : ℝ :=
        ∫ y in Ω,
          densityOnEuclid (I := I) g α y *
            fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y
          ∂(volume : Measure EuclN) with hI_step_RHS_def
      set LHS_principal_new : ℝ :=
        ∫ y in Ω,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                  (m + 2) (Fin.cons i (Fin.snoc D_m.directions l)) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) with hLHS_principal_new_def
      have h_LHS_principal_new_eq : LHS_principal_new = ∑ i, ∑ j, PR_pair i j := by
        change (∫ y in Ω,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                    (m + 2) (Fin.cons i (Fin.snoc D_m.directions l)) y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN)) = _
        rw [integral_finsetSum _ (fun i _ =>
          (integrable_finsetSum _ (fun j _ => h_int_PR_pair i j)))]
        refine Finset.sum_congr rfl ?_; intro i _
        rw [integral_finsetSum _ (fun j _ => h_int_PR_pair i j)]
      have h_M_m_ae :
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m D_m.directions
            =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
            (fun _ : EuclN => (0 : ℝ)) :=
        chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
          (I := I) (M := M) g α u_h m h_chart_H_m_plus_1.le_succ D_m.directions
      have h_M_m1_ae : ∀ idx : Fin (m + 1) → Fin (Module.finrank ℝ E),
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1) idx
            =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
            (fun _ : EuclN => (0 : ℝ)) := fun idx =>
        chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
          (I := I) (M := M) g α u_h (m + 1) h_chart_H_m_plus_1 idx
      have h_M_m2_ae : ∀ idx : Fin (m + 2) → Fin (Module.finrank ℝ E),
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2) idx
            =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
            (fun _ : EuclN => (0 : ℝ)) := fun idx =>
        chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
          (I := I) (M := M) g α u_h (m + 2) h_chart_H_m_plus_2 idx
      have h_fChartEffective_wp_ae :
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω
            =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
            (fun _ : EuclN => (0 : ℝ)) := by
        exact
          chosenWeakPartialOrZero_ae_zero_on_open_subset_of_ae_zero
            (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            hΩ_open hΩ_diff_Kα_open (fun _ hy => hy.1)
            h_fChartEffective_memW1p h_fChartEffective_ae_zero_off_K l
      have h_numer_ae_zero :
          ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y = 0 := by
        have h_M_m1_each : ∀ i : Fin (Module.finrank ℝ E),
            ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
                (Fin.cons i D_m.directions) y = 0 :=
          fun i => h_M_m1_ae (Fin.cons i D_m.directions)
        have h_M_m2_j_each : ∀ i j : Fin (Module.finrank ℝ E),
            ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2)
                (Fin.cons i (Fin.snoc D_m.directions j)) y = 0 :=
          fun i j => h_M_m2_ae (Fin.cons i (Fin.snoc D_m.directions j))
        have h_M_m1_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
            ∀ i : Fin (Module.finrank ℝ E),
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
                (Fin.cons i D_m.directions) y = 0 := by
          rw [ae_all_iff]; exact h_M_m1_each
        have h_M_m2_j_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
            ∀ i j : Fin (Module.finrank ℝ E),
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2)
                (Fin.cons i (Fin.snoc D_m.directions j)) y = 0 := by
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h_M_m2_j_each i
        filter_upwards [h_M_m_ae, h_M_m1_all, h_M_m2_j_all,
          h_fChartEffective_ae_zero_off_K, h_fChartEffective_wp_ae] with y h_M_m_y h_M_m1_y
          h_M_m2_j_y h_fE_y h_fE_wp_y
        unfold fChartEffectiveStepNumerator
        have h_A_zero :
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
                    (EuclideanSpace.single j 1) *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
                    (Fin.cons i D_m.directions) y) = 0 := by
          refine Finset.sum_eq_zero ?_; intro i _
          refine Finset.sum_eq_zero ?_; intro _ _
          rw [h_M_m1_y i]; ring
        have h_B_zero :
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramDerivOnEuclid (I := I) g α i j l y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2)
                    (Fin.cons i (Fin.snoc D_m.directions j)) y) = 0 := by
          refine Finset.sum_eq_zero ?_; intro i _
          refine Finset.sum_eq_zero ?_; intro j _
          rw [h_M_m2_j_y i j]; ring
        rw [h_A_zero, h_B_zero, h_M_m_y, h_fE_y, h_fE_wp_y]
        ring
      have h_step_RHS_eq_indicator :
          I_step_RHS =
          ∫ y in Ω,
            Set.indicator Kα
              (fun z => fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m
                D_m.directions D_m.diffChartForcing l z) y * ψ y
            ∂(volume : Measure EuclN) := by
        change (∫ y in Ω,
            densityOnEuclid (I := I) g α y *
              fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
                D_m.diffChartForcing l y * ψ y
            ∂(volume : Measure EuclN)) = _
        refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
        have h_pt := density_mul_fChartEffectiveStep_eq_indicator_numerator
          (I := I) (M := M) g α u_h m D_m.directions D_m.diffChartForcing l y hy
        rw [show densityOnEuclid (I := I) g α y *
            fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y =
            (densityOnEuclid (I := I) g α y *
              fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
                D_m.diffChartForcing l y) * ψ y from rfl]
        rw [h_pt]
      have h_indicator_eq_numerator :
          ∫ y in Ω,
            Set.indicator Kα
              (fun z => fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m
                D_m.directions D_m.diffChartForcing l z) y * ψ y
            ∂(volume : Measure EuclN) =
          ∫ y in Ω,
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y
            ∂(volume : Measure EuclN) := by
        refine MeasureTheory.integral_congr_ae ?_
        refine (ae_restrict_iff' hΩ_meas).mpr ?_
        have h_off : ∀ᵐ y ∂(volume : Measure EuclN),
            y ∈ Ω \ Kα →
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y = 0 := by
          rw [← ae_restrict_iff' hΩ_diff_Kα_meas]
          exact h_numer_ae_zero
        filter_upwards [h_off] with y hy hy_Ω
        by_cases hy_Kα : y ∈ Kα
        · rw [Set.indicator_of_mem hy_Kα]
        · rw [Set.indicator_of_notMem hy_Kα]
          have hy_diff : y ∈ Ω \ Kα := ⟨hy_Ω, hy_Kα⟩
          rw [hy hy_diff]
      have h_step_RHS_eq_num : I_step_RHS =
          ∫ y in Ω,
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y
            ∂(volume : Measure EuclN) := by
        rw [h_step_RHS_eq_indicator]; exact h_indicator_eq_numerator
      have h_int_C : Integrable (fun y =>
          densityDerivOnEuclid (I := I) g α l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
              D_m.directions y * ψ y)
          ((volume : Measure EuclN).restrict Ω) :=
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          h_dens_deriv_cont h_M_m_int hψ_cont hψ_support_K
      have h_int_D : Integrable (fun y =>
          densityDerivOnEuclid (I := I) g α l y * D_m.diffChartForcing y * ψ y)
          ((volume : Measure EuclN).restrict Ω) :=
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          h_dens_deriv_cont h_fChartEffective_int hψ_cont hψ_support_K
      have h_int_E : Integrable (fun y =>
          densityOnEuclid (I := I) g α y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω y * ψ y)
          ((volume : Measure EuclN).restrict Ω) :=
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          h_dens_cont h_fChartEffective_wp_int hψ_cont hψ_support_K
      have h_numer_decomp :
          (∫ y in Ω,
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y
            ∂(volume : Measure EuclN)) =
          (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) - N_C + N_D + N_E := by
        set f_A : EuclN → ℝ := fun y => ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i D_m.directions) y * ψ y with hf_A_def
        set f_B : EuclN → ℝ := fun y => ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc D_m.directions j)) y * ψ y with hf_B_def
        set f_C : EuclN → ℝ := fun y =>
          - (densityDerivOnEuclid (I := I) g α l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
              D_m.directions y * ψ y) with hf_C_def
        set f_D : EuclN → ℝ := fun y =>
          densityDerivOnEuclid (I := I) g α l y *
            D_m.diffChartForcing y * ψ y with hf_D_def
        set f_E : EuclN → ℝ := fun y =>
          densityOnEuclid (I := I) g α y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω y *
            ψ y with hf_E_def
        have h_integrand_eq : ∀ y : EuclN,
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y =
            f_A y + f_B y + f_C y + f_D y + f_E y := by
          intro y
          unfold fChartEffectiveStepNumerator
          simp only [add_mul, sub_mul, Finset.sum_mul]
          ring
        rw [setIntegral_congr_fun hΩ_meas (fun y _ => h_integrand_eq y)]
        have hint_A : Integrable f_A ((volume : Measure EuclN).restrict Ω) :=
          integrable_finsetSum _ (fun i _ =>
            integrable_finsetSum _ (fun j _ => h_int_A_pair i j))
        have hint_B : Integrable f_B ((volume : Measure EuclN).restrict Ω) :=
          integrable_finsetSum _ (fun i _ =>
            integrable_finsetSum _ (fun j _ => h_int_B_pair i j))
        have hint_C : Integrable f_C ((volume : Measure EuclN).restrict Ω) :=
          h_int_C.neg
        have hint_D : Integrable f_D ((volume : Measure EuclN).restrict Ω) :=
          h_int_D
        have hint_E : Integrable f_E ((volume : Measure EuclN).restrict Ω) :=
          h_int_E
        have h_sum_AB : Integrable (fun y => f_A y + f_B y)
            ((volume : Measure EuclN).restrict Ω) := hint_A.add hint_B
        have h_sum_ABC : Integrable (fun y => f_A y + f_B y + f_C y)
            ((volume : Measure EuclN).restrict Ω) := h_sum_AB.add hint_C
        have h_sum_ABCD : Integrable (fun y => f_A y + f_B y + f_C y + f_D y)
            ((volume : Measure EuclN).restrict Ω) := h_sum_ABC.add hint_D
        rw [MeasureTheory.integral_add h_sum_ABCD hint_E]
        rw [MeasureTheory.integral_add h_sum_ABC hint_D]
        rw [MeasureTheory.integral_add h_sum_AB hint_C]
        rw [MeasureTheory.integral_add hint_A hint_B]
        have h_int_f_A : (∫ y in Ω, f_A y ∂(volume : Measure EuclN)) =
            ∑ i, ∑ j, A_pair i j := by
          change (∫ y in Ω,
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ j : Fin (Module.finrank ℝ E),
                  (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
                    (EuclideanSpace.single j 1) *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                    (m + 1) (Fin.cons i D_m.directions) y * ψ y
              ∂(volume : Measure EuclN)) = _
          rw [integral_finsetSum _ (fun i _ =>
            (integrable_finsetSum _ (fun j _ => h_int_A_pair i j)))]
          refine Finset.sum_congr rfl ?_; intro i _
          rw [integral_finsetSum _ (fun j _ => h_int_A_pair i j)]
        have h_int_f_B : (∫ y in Ω, f_B y ∂(volume : Measure EuclN)) =
            ∑ i, ∑ j, B_pair i j := by
          change (∫ y in Ω,
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ j : Fin (Module.finrank ℝ E),
                  weightedInvGramDerivOnEuclid (I := I) g α i j l y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                    (m + 2) (Fin.cons i (Fin.snoc D_m.directions j)) y * ψ y
              ∂(volume : Measure EuclN)) = _
          rw [integral_finsetSum _ (fun i _ =>
            (integrable_finsetSum _ (fun j _ => h_int_B_pair i j)))]
          refine Finset.sum_congr rfl ?_; intro i _
          rw [integral_finsetSum _ (fun j _ => h_int_B_pair i j)]
        have h_int_f_C : (∫ y in Ω, f_C y ∂(volume : Measure EuclN)) = -N_C := by
          change (∫ y in Ω,
              - (densityDerivOnEuclid (I := I) g α l y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
                  D_m.directions y * ψ y)
              ∂(volume : Measure EuclN)) = _
          rw [MeasureTheory.integral_neg]
        have h_int_f_D : (∫ y in Ω, f_D y ∂(volume : Measure EuclN)) = N_D := rfl
        have h_int_f_E : (∫ y in Ω, f_E y ∂(volume : Measure EuclN)) = N_E := rfl
        rw [h_int_f_A, h_int_f_B, h_int_f_C, h_int_f_D, h_int_f_E]
        ring
      change LHS_principal_new + N_mass_new = I_step_RHS
      rw [h_LHS_principal_new_eq, h_step_RHS_eq_num, h_numer_decomp]
      linarith)

end IteratedVariationalIdentityStep
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/VariationalIdentity/InductiveSuccessor.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/EffectiveSourceRegularity.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedEffectiveSourceRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.IteratedMixedPartials
open DifferentialGeometry.Analysis.Laplacian.IteratedDifferentiatedData
open DifferentialGeometry.Analysis.Laplacian.IteratedVariationalIdentitySuccessorSource
open DifferentialGeometry.Analysis.Laplacian.IteratedVariationalIdentityStep
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private def dirsOf (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (m : ℕ) :
    Fin m → Fin (Module.finrank ℝ E) :=
  fun i => dirs_seq i.val

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma dirsOf_zero (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) :
    dirsOf dirs_seq 0 = Fin.elim0 := by
  funext i; exact i.elim0

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma dirsOf_succ (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (m : ℕ) :
    dirsOf dirs_seq (m + 1) = Fin.snoc (dirsOf dirs_seq m) (dirs_seq m) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, hj⟩ | hlast
  · subst hj
    rw [Fin.snoc_castSucc]
    rfl
  · subst hlast
    rw [Fin.snoc_last]
    rfl

private structure CanonicalIteratedDataBundle
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (m : ℕ) where
  data : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m
  directions_eq : data.directions = dirsOf dirs_seq m
  fChartEffective_memW1p :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 data.diffChartForcing
      (chartTargetEuclid (I := I) (M := M) α)
  fChartEffective_ae_zero_off_K :
    data.diffChartForcing =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ))

namespace CanonicalIteratedDataBundle

def ofBase
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ))) :
    CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq 0 where
  data := IteratedDiffChartBilinearData.ofBase
    (I := I) (M := M) g α hu_h
  directions_eq := by
    funext i; exact i.elim0
  fChartEffective_memW1p := h_base_f_chart_memW1p
  fChartEffective_ae_zero_off_K := h_base_f_chart_ae_zero

def step
    {g : SmoothRiemannianMetric I M} {α : M}
    {u_h : H1Compl (I := I) (M := M) g}
    {dirs_seq : ℕ → Fin (Module.finrank ℝ E)} {m : ℕ}
    (B_m : CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq m)
    (h_chart_H_m_plus_1 :
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (h_next_fChartEffective_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (fChartEffectiveStep (I := I) (M := M) g α u_h m B_m.data.directions
          B_m.data.diffChartForcing (dirs_seq m))
        (chartTargetEuclid (I := I) (M := M) α)) :
    CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq (m + 1) where
  data := iteratedDiffChartBilinearDataStep (I := I) (M := M) g α
    (u_h := u_h) m B_m.data (dirs_seq m)
    h_chart_H_m_plus_1 h_chart_H_m_plus_2
    B_m.fChartEffective_memW1p B_m.fChartEffective_ae_zero_off_K
  directions_eq := by
    change Fin.snoc B_m.data.directions (dirs_seq m) = dirsOf dirs_seq (m + 1)
    rw [B_m.directions_eq, dirsOf_succ]
  fChartEffective_memW1p := h_next_fChartEffective_memW1p
  fChartEffective_ae_zero_off_K := by
    change fChartEffectiveStep (I := I) (M := M) g α u_h m B_m.data.directions
        B_m.data.diffChartForcing (dirs_seq m) =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ))
    have h_diff_open : IsOpen
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α) :=
      (chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
        (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
    refine (ae_restrict_iff' h_diff_open.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    unfold fChartEffectiveStep
    exact Set.indicator_of_notMem hy.2 _

end CanonicalIteratedDataBundle

def ChartHRegularityHypothesis
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (M_max : ℕ) : Prop :=
  ∀ k ≤ M_max,
    MemWkp (d := Module.finrank ℝ E) k 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α)

def FChartEffectiveStepW1pHypothesis
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (M_max : ℕ) : Prop :=
  ∀ m < M_max,
    ∀ (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m),
    D_m.directions = dirsOf dirs_seq m →
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D_m.diffChartForcing
      (chartTargetEuclid (I := I) (M := M) α) →
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
        D_m.diffChartForcing (dirs_seq m))
      (chartTargetEuclid (I := I) (M := M) α)

def canonicalBundle
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (m : ℕ)
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      FChartEffectiveStepW1pHypothesis (I := I) (M := M) g α u_h dirs_seq m) :
    CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq m := by
  induction m with
  | zero =>
      exact CanonicalIteratedDataBundle.ofBase (I := I) (M := M) g α
        dirs_seq hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero
  | succ m ih =>
      have h_chart_H_seq_m : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2) := by
        intro k hk
        exact h_chart_H_seq k (hk.trans (by omega))
      have h_step_propagator_m : FChartEffectiveStepW1pHypothesis
          (I := I) (M := M) g α u_h dirs_seq m := by
        intro k hk D_k h_dirs h_W1p
        exact h_step_propagator k (hk.trans (Nat.lt_succ_self _)) D_k h_dirs h_W1p
      let B_m := ih h_chart_H_seq_m h_step_propagator_m
      have h_chart_H_m_plus_1 := h_chart_H_seq (m + 1) (by omega)
      have h_chart_H_m_plus_2 := h_chart_H_seq (m + 2) (by omega)
      have h_next_W1p := h_step_propagator m (Nat.lt_succ_self _) B_m.data
        B_m.directions_eq B_m.fChartEffective_memW1p
      exact CanonicalIteratedDataBundle.step (I := I) (M := M)
        (g := g) (α := α) (u_h := u_h) (dirs_seq := dirs_seq) (m := m)
        B_m h_chart_H_m_plus_1 h_chart_H_m_plus_2 h_next_W1p

def iteratedDiffChartBilinearDataCanonical
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (m : ℕ)
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      FChartEffectiveStepW1pHypothesis (I := I) (M := M) g α u_h dirs_seq m) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m :=
  (canonicalBundle (I := I) (M := M) g α dirs_seq hu_h h_base_f_chart_memW1p
    h_base_f_chart_ae_zero m h_chart_H_seq h_step_propagator).data

theorem fChartEffective_at_level_ae_zero_off_K_alpha
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (m : ℕ)
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      FChartEffectiveStepW1pHypothesis (I := I) (M := M) g α u_h dirs_seq m) :
    (iteratedDiffChartBilinearDataCanonical (I := I) (M := M) g α
        dirs_seq hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero m
        h_chart_H_seq h_step_propagator).diffChartForcing =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) :=
  (canonicalBundle (I := I) (M := M) g α dirs_seq hu_h h_base_f_chart_memW1p
    h_base_f_chart_ae_zero m h_chart_H_seq h_step_propagator).fChartEffective_ae_zero_off_K

def FChartEffectiveStepMemWkpHypothesis
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (M_max K : ℕ) : Prop :=
  ∀ (m : ℕ), m < M_max →
    ∀ (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m),
    D_m.directions = dirsOf dirs_seq m →
    MemWkp (d := Module.finrank ℝ E) ((K + (M_max - 1 - m)) + 1) 2
      D_m.diffChartForcing (chartTargetEuclid (I := I) (M := M) α) →
    MemWkp (d := Module.finrank ℝ E) (K + (M_max - 1 - m)) 2
      (fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
        D_m.diffChartForcing (dirs_seq m))
      (chartTargetEuclid (I := I) (M := M) α)

private structure CanonicalBundleWithMemWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (M_max K m : ℕ) extends
    CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq m where
  fChartEffective_memWkp :
    MemWkp (d := Module.finrank ℝ E) (K + (M_max - m)) 2 data.diffChartForcing
      (chartTargetEuclid (I := I) (M := M) α)

namespace CanonicalBundleWithMemWkp

private def ofBase
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (M_max K : ℕ)
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (h_base_f_chart_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + M_max) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α)) :
    CanonicalBundleWithMemWkp (I := I) (M := M) g α u_h dirs_seq M_max K 0 :=
  { toCanonicalIteratedDataBundle :=
      CanonicalIteratedDataBundle.ofBase (I := I) (M := M) g α dirs_seq hu_h
        h_base_f_chart_memW1p h_base_f_chart_ae_zero
    fChartEffective_memWkp := by
      change MemWkp (d := Module.finrank ℝ E) (K + (M_max - 0)) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α)
      have h_eq : M_max - 0 = M_max := Nat.sub_zero _
      rw [h_eq]
      exact h_base_f_chart_memWkp }

private def step
    {g : SmoothRiemannianMetric I M} {α : M}
    {u_h : H1Compl (I := I) (M := M) g}
    {dirs_seq : ℕ → Fin (Module.finrank ℝ E)}
    {M_max K m : ℕ}
    (_hm : m + 1 ≤ M_max)
    (B_m : CanonicalBundleWithMemWkp (I := I) (M := M) g α u_h dirs_seq
      M_max K m)
    (h_chart_H_m_plus_1 :
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
    (h_step_W1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (fChartEffectiveStep (I := I) (M := M) g α u_h m B_m.data.directions
          B_m.data.diffChartForcing (dirs_seq m))
        (chartTargetEuclid (I := I) (M := M) α))
    (h_step_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + (M_max - (m + 1))) 2
        (fChartEffectiveStep (I := I) (M := M) g α u_h m B_m.data.directions
          B_m.data.diffChartForcing (dirs_seq m))
        (chartTargetEuclid (I := I) (M := M) α)) :
    CanonicalBundleWithMemWkp (I := I) (M := M) g α u_h dirs_seq
      M_max K (m + 1) :=
  { toCanonicalIteratedDataBundle :=
      CanonicalIteratedDataBundle.step (I := I) (M := M)
        (g := g) (α := α) (u_h := u_h) (dirs_seq := dirs_seq) (m := m)
        B_m.toCanonicalIteratedDataBundle h_chart_H_m_plus_1 h_chart_H_m_plus_2
        h_step_W1p
    fChartEffective_memWkp := h_step_memWkp }

end CanonicalBundleWithMemWkp

private def canonicalBundleWithMemWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (M_max K : ℕ)
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (h_base_f_chart_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + M_max) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (M_max + 2))
    (h_step_W1p : FChartEffectiveStepW1pHypothesis (I := I) (M := M) g α u_h dirs_seq M_max)
    (h_step_memWkp :
      FChartEffectiveStepMemWkpHypothesis (I := I) (M := M) g α u_h dirs_seq M_max K)
    (m : ℕ) (hm : m ≤ M_max) :
    CanonicalBundleWithMemWkp (I := I) (M := M) g α u_h dirs_seq
      M_max K m := by
  induction m with
  | zero =>
      exact CanonicalBundleWithMemWkp.ofBase (I := I) (M := M) g α dirs_seq
        M_max K hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero
        h_base_f_chart_memWkp
  | succ m ih =>
      have hm_le : m ≤ M_max := (Nat.le_succ _).trans hm
      let B_m := ih hm_le
      have h_chart_H_m_plus_1 := h_chart_H_seq (m + 1) (by omega)
      have h_chart_H_m_plus_2 := h_chart_H_seq (m + 2) (by omega)
      have h_step_w1p_m :=
        h_step_W1p m hm B_m.data B_m.directions_eq B_m.fChartEffective_memW1p
      have h_idx_eq : M_max - 1 - m = M_max - (m + 1) := by omega
      have h_idx_eq_2 : K + (M_max - m) = (K + (M_max - 1 - m)) + 1 := by
        omega
      have h_Bm_memWkp := B_m.fChartEffective_memWkp
      have h_Bm_memWkp' :
          MemWkp (d := Module.finrank ℝ E) ((K + (M_max - 1 - m)) + 1) 2
            B_m.data.diffChartForcing
            (chartTargetEuclid (I := I) (M := M) α) := by
        rw [← h_idx_eq_2]; exact h_Bm_memWkp
      have h_step_memWkp_m :=
        h_step_memWkp m hm B_m.data B_m.directions_eq h_Bm_memWkp'
      rw [h_idx_eq] at h_step_memWkp_m
      exact CanonicalBundleWithMemWkp.step (I := I) (M := M)
        (g := g) (α := α) (u_h := u_h) (dirs_seq := dirs_seq)
        (M_max := M_max) (K := K) (m := m) hm B_m
        h_chart_H_m_plus_1 h_chart_H_m_plus_2 h_step_w1p_m h_step_memWkp_m

def iteratedDiffChartBilinearDataCanonicalMemWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (m K : ℕ)
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (h_base_f_chart_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + m) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      FChartEffectiveStepW1pHypothesis (I := I) (M := M) g α u_h dirs_seq m)
    (h_step_memWkp :
      FChartEffectiveStepMemWkpHypothesis (I := I) (M := M) g α u_h dirs_seq m K) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m :=
  (canonicalBundleWithMemWkp (I := I) (M := M) g α dirs_seq m K
    hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero h_base_f_chart_memWkp
    h_chart_H_seq h_step_propagator h_step_memWkp m (le_refl _)).data

theorem fChartEffective_at_level_memWkp_K
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (m K : ℕ)
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (h_base_f_chart_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + m) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      FChartEffectiveStepW1pHypothesis (I := I) (M := M) g α u_h dirs_seq m)
    (h_step_memWkp :
      FChartEffectiveStepMemWkpHypothesis (I := I) (M := M) g α u_h dirs_seq m K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (iteratedDiffChartBilinearDataCanonicalMemWkp (I := I) (M := M) g α
        dirs_seq m K hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero
        h_base_f_chart_memWkp h_chart_H_seq h_step_propagator
        h_step_memWkp).diffChartForcing
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_mem := (canonicalBundleWithMemWkp (I := I) (M := M) g α dirs_seq
    m K hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero h_base_f_chart_memWkp
    h_chart_H_seq h_step_propagator h_step_memWkp m (le_refl _)).fChartEffective_memWkp
  have h_idx_eq : K + (m - m) = K := by
    rw [Nat.sub_self, Nat.add_zero]
  rw [h_idx_eq] at h_mem
  exact h_mem

end IteratedEffectiveSourceRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/EffectiveSourceRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/EffectiveSourceSuccessorRegularity.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedEffectiveSourceSuccessorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.IteratedMixedPartials
open DifferentialGeometry.Analysis.Laplacian.IteratedVariationalIdentitySuccessorSource
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DifferentiatedCrossTermIBP
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private abbrev Kα (α : M) : Set EuclN :=
  chartImagePOUTsupport (I := I) (M := M) α

private abbrev Ωα (α : M) : Set EuclN :=
  chartTargetEuclid (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma Kα_compact (α : M) :
    IsCompact (Kα (I := I) (M := M) α) :=
  chartImagePOUTsupport_isCompact (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma Kα_meas (α : M) :
    MeasurableSet (Kα (I := I) (M := M) α) :=
  (Kα_compact (I := I) (M := M) α).isClosed.measurableSet

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma Kα_subset_Ωα (α : M) :
    Kα (I := I) (M := M) α ⊆ Ωα (I := I) (M := M) α :=
  chartImagePOUTsupport_subset_target (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma Ωα_isOpen (α : M) : IsOpen (Ωα (I := I) (M := M) α) :=
  chartTargetEuclid_isOpen (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_u_h_ae_zero_off_Kα
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)
      =ᵐ[(volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  have h_diff_open : IsOpen (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α) :=
    (Ωα_isOpen (I := I) (M := M) α).sdiff
      (Kα_compact (I := I) (M := M) α).isClosed
  refine (ae_restrict_iff' h_diff_open.measurableSet).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  exact chartPushed_eq_zero_off_chartImagePOUTsupport
    (I := I) (M := M) α _ hy.1 hy.2

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma chosenWeakPartialOrZero_ae_zero_on_open_sub_of_ae_zero
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω V : Set EuclN}
    (_hΩ : IsOpen Ω) (hV : IsOpen V) (hV_sub : V ⊆ Ω)
    {u : EuclN → ℝ}
    (hu : DeGiorgi.MemW1p (d := Module.finrank ℝ E) p u Ω)
    (hu_ae_zero_V : u =ᵐ[(volume : Measure EuclN).restrict V] (fun _ => (0 : ℝ)))
    (i : Fin (Module.finrank ℝ E)) :
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω
      =ᵐ[(volume : Measure EuclN).restrict V] (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have hu_V : DeGiorgi.MemW1p (d := Module.finrank ℝ E) p u V := by
    refine ⟨?_, ?_⟩
    · exact hu.1.mono_measure
        (MeasureTheory.Measure.restrict_mono_set _ hV_sub)
    · intro j
      obtain ⟨g, hg_memLp, hg_weak⟩ := hu.2 j
      refine ⟨g, ?_, ?_⟩
      · exact hg_memLp.mono_measure
          (MeasureTheory.Measure.restrict_mono_set _ hV_sub)
      · exact DeGiorgi.HasWeakPartialDeriv.restrict hV hV_sub hg_weak
  have h_partial_V : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V) u V :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem hu_V i
  have h_partial_Ω : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω) u Ω :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem hu i
  have h_partial_Ω_V : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω) u V :=
    DeGiorgi.HasWeakPartialDeriv.restrict hV hV_sub h_partial_Ω
  have h_chosen_V_zero :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V
        =ᵐ[(volume : Measure EuclN).restrict V] (fun _ : EuclN => (0 : ℝ)) :=
    chosenWeakPartialOrZero_ae_zero_of_ae_zero (d := Module.finrank ℝ E)
      hp hV hu_ae_zero_V i
  have hg_lp_Ω : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω) p
      ((volume : Measure EuclN).restrict Ω) :=
    chosenWeakPartialOrZero_memLp_of_mem hu i
  have hg_lp_Ω_V : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω) p
      ((volume : Measure EuclN).restrict V) :=
    hg_lp_Ω.mono_measure (MeasureTheory.Measure.restrict_mono_set _ hV_sub)
  have hg_local_Ω_V : LocallyIntegrable
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω)
      ((volume : Measure EuclN).restrict V) :=
    hg_lp_Ω_V.locallyIntegrable hp
  have hgV_lp : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V) p
      ((volume : Measure EuclN).restrict V) :=
    chosenWeakPartialOrZero_memLp_of_mem hu_V i
  have hgV_local : LocallyIntegrable
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V)
      ((volume : Measure EuclN).restrict V) :=
    hgV_lp.locallyIntegrable hp
  have h_unique :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u Ω
        =ᵐ[(volume : Measure EuclN).restrict V]
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) p i u V :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hV h_partial_Ω_V h_partial_V
      hg_local_Ω_V hgV_local
  exact h_unique.trans h_chosen_V_zero

omit [NeZero (Module.finrank ℝ E)] in
lemma chosenMthMixed_ae_zero_off_Kα
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ) :
    ∀ (_h_parent : MemWkp (d := Module.finrank ℝ E) m 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Ωα (I := I) (M := M) α))
    (idx : Fin m → Fin (Module.finrank ℝ E)),
      chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m idx
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)) := by
  induction m with
  | zero =>
      intro _h_parent _idx
      simpa [chosenMthMixedPartialChartPushedU_zero] using
        chartPushed_u_h_ae_zero_off_Kα (I := I) (M := M) g α u_h
  | succ m ih =>
      intro h_parent idx
      have h_parent_m : MemWkp (d := Module.finrank ℝ E) m 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (Ωα (I := I) (M := M) α) := h_parent.le_succ
      have h_inner_ae := ih h_parent_m (Fin.init idx)
      have h_inner_memWkp_1 : MemWkp (d := Module.finrank ℝ E) 1 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            (Fin.init idx))
          (Ωα (I := I) (M := M) α) := by
        have h_parent_1_m : MemWkp (d := Module.finrank ℝ E) (1 + m) 2
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
            (Ωα (I := I) (M := M) α) := by
          rw [Nat.add_comm]
          exact h_parent
        exact chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
          (I := I) (M := M) g α u_h m 1 h_parent_1_m (Fin.init idx)
      have h_inner_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            (Fin.init idx))
          (Ωα (I := I) (M := M) α) := by
        rw [MemWkp.one_iff_memW1p] at h_inner_memWkp_1
        exact h_inner_memWkp_1
      have h_diff_open : IsOpen
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α) :=
        (Ωα_isOpen (I := I) (M := M) α).sdiff
          (Kα_compact (I := I) (M := M) α).isClosed
      have h_diff_subset : Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α ⊆
          Ωα (I := I) (M := M) α := fun _ hy => hy.1
      have h_step :=
        chosenWeakPartialOrZero_ae_zero_on_open_sub_of_ae_zero
          (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (Ωα_isOpen (I := I) (M := M) α)
          h_diff_open h_diff_subset
          h_inner_memW1p h_inner_ae (idx (Fin.last m))
      rw [chosenMthMixedPartialChartPushedU_succ]
      exact h_step

private structure SmoothExt (α : M) (f : EuclN → ℝ) where
  δ : ℝ
  ext : EuclN → ℝ
  δ_pos : 0 < δ
  cthick_in_target : Metric.cthickening δ (Kα (I := I) (M := M) α) ⊆
    Ωα (I := I) (M := M) α
  ext_smooth : ContDiff ℝ (⊤ : ℕ∞) ext
  ext_eq_on_cthick : ∀ y ∈ Metric.cthickening δ (Kα (I := I) (M := M) α),
    ext y = f y

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothExt_of_contDiffOn (α : M) {f : EuclN → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ωα (I := I) (M := M) α)) :
    Nonempty (SmoothExt (I := I) (M := M) α f) := by
  obtain ⟨δ, fExt, hδ_pos, hδ_in, hExt_smooth, hExt_eq⟩ :=
    exists_smooth_global_extension (I := I) (M := M) (φ := f) α hf
      (Kα_compact (I := I) (M := M) α)
      (Kα_subset_Ωα (I := I) (M := M) α)
  exact ⟨⟨δ, fExt, hδ_pos, hδ_in, hExt_smooth, hExt_eq⟩⟩

private structure ChartCutoff (α : M) where
  δ : ℝ
  η : EuclN → ℝ
  δ_pos : 0 < δ
  cthick_in_target : Metric.cthickening δ (Kα (I := I) (M := M) α) ⊆
    Ωα (I := I) (M := M) α
  η_smooth : ContDiff ℝ (⊤ : ℕ∞) η
  η_compactSupport : HasCompactSupport η
  η_one_on_cthick : ∀ y ∈ Metric.cthickening δ (Kα (I := I) (M := M) α), η y = 1
  η_tsupp_in_target : tsupport η ⊆ Ωα (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_chartCutoff_nonempty (α : M) :
    Nonempty (ChartCutoff (I := I) (M := M) α) := by
  obtain ⟨δ, η, hδ_pos, hδ_in, hη_smooth, hη_cs, _hη_range, hη_one, hη_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := Module.finrank ℝ E)
      (Kα_compact (I := I) (M := M) α)
      (Ωα_isOpen (I := I) (M := M) α)
      (Kα_subset_Ωα (I := I) (M := M) α)
  exact ⟨⟨δ, η, hδ_pos, hδ_in, hη_smooth, hη_cs, hη_one, hη_tsupp⟩⟩

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma memWkp_finset_sum_univ
    {α : M} {K : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclN → ℝ}
    (hf : ∀ i ∈ s, MemWkp (d := Module.finrank ℝ E) K 2 (f i)
      (Ωα (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ i ∈ s, f i y) (Ωα (I := I) (M := M) α) := by
  classical
  have h_open : IsOpen (Ωα (I := I) (M := M) α) := Ωα_isOpen (I := I) (M := M) α
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemWkp_zero_fun (d := Module.finrank ℝ E)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open
  | insert i s his ih =>
      have hi : MemWkp (d := Module.finrank ℝ E) K 2 (f i)
          (Ωα (I := I) (M := M) α) := hf i (Finset.mem_insert_self _ _)
      have his_rest : ∀ j ∈ s, MemWkp (d := Module.finrank ℝ E) K 2 (f j)
          (Ωα (I := I) (M := M) α) :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hsum := ih his_rest
      have h_eq : (fun y => ∑ j ∈ insert i s, f j y) =
          (fun y => f i y + ∑ j ∈ s, f j y) := by
        funext y; rw [Finset.sum_insert his]
      rw [h_eq]
      exact MemWkp.add (d := Module.finrank ℝ E)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open hi hsum

omit [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_coef_mul_factor
    (α : M) (K : ℕ)
    {coef factor : EuclN → ℝ}
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef (Ωα (I := I) (M := M) α))
    (hfactor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 factor
      (Ωα (I := I) (M := M) α))
    (hfactor_ae_zero : factor =ᵐ[(volume : Measure EuclN).restrict
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ))) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => coef y * factor y) (Ωα (I := I) (M := M) α) := by
  classical
  obtain ⟨δ, coef_ext, hδ_pos, hδ_in, hExt_smooth, hExt_eq⟩ :=
    exists_smooth_global_extension (I := I) (M := M) (φ := coef) α hcoef_chart
      (Kα_compact (I := I) (M := M) α)
      (Kα_subset_Ωα (I := I) (M := M) α)
  obtain ⟨ε, χ, hε_pos, hε_in, hχ_smooth, hχ_cs, _hχ_range, hχ_one, hχ_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := Module.finrank ℝ E)
      (Kα_compact (I := I) (M := M) α)
      (Ωα_isOpen (I := I) (M := M) α)
      (Kα_subset_Ωα (I := I) (M := M) α)
  have hχ_coef_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * coef_ext y) :=
    hχ_smooth.mul hExt_smooth
  have hχ_coef_cs : HasCompactSupport (fun y => χ y * coef_ext y) :=
    HasCompactSupport.mul_right hχ_cs
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := Module.finrank ℝ E) hχ_coef_smooth hχ_coef_cs K
  have h_prod_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => (χ y * coef_ext y) * factor y) (Ωα (I := I) (M := M) α) :=
    MemWkp.smul_smooth_bounded (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Ωα_isOpen (I := I) (M := M) α) hχ_coef_smooth
      (fun j _hj y _hy => hC_bd y j _hj) hfactor_memWkp
  set ρ : ℝ := min δ ε with hρ_def
  have hρ_pos : 0 < ρ := lt_min hδ_pos hε_pos
  have hρ_le_δ : ρ ≤ δ := min_le_left _ _
  have hρ_le_ε : ρ ≤ ε := min_le_right _ _
  set Cρ : Set EuclN := Metric.cthickening ρ (Kα (I := I) (M := M) α) with hCρ_def
  have hCρ_sub_Cδ : Cρ ⊆ Metric.cthickening δ (Kα (I := I) (M := M) α) :=
    Metric.cthickening_mono hρ_le_δ _
  have hCρ_sub_Cε : Cρ ⊆ Metric.cthickening ε (Kα (I := I) (M := M) α) :=
    Metric.cthickening_mono hρ_le_ε _
  have hCρ_in_target : Cρ ⊆ Ωα (I := I) (M := M) α := hCρ_sub_Cδ.trans hδ_in
  have h_ae_eq : (fun y => (χ y * coef_ext y) * factor y) =ᵐ[
      (volume : Measure EuclN).restrict (Ωα (I := I) (M := M) α)]
      (fun y => coef y * factor y) := by
    set Ω : Set EuclN := Ωα (I := I) (M := M) α
    have hΩ_meas : MeasurableSet Ω :=
      (Ωα_isOpen (I := I) (M := M) α).measurableSet
    have hCρ_closed : IsClosed Cρ := Metric.isClosed_cthickening
    have hCρ_meas : MeasurableSet Cρ := hCρ_closed.measurableSet
    have h_eq_on_Cρ : (fun y => (χ y * coef_ext y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict Cρ]
        (fun y => coef y * factor y) := by
      refine (ae_restrict_iff' hCρ_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hy_Cδ : y ∈ Metric.cthickening δ (Kα (I := I) (M := M) α) :=
        hCρ_sub_Cδ hy
      have hy_Cε : y ∈ Metric.cthickening ε (Kα (I := I) (M := M) α) :=
        hCρ_sub_Cε hy
      have hχy : χ y = 1 := hχ_one y hy_Cε
      have h_coef : coef_ext y = coef y := hExt_eq y hy_Cδ
      change (χ y * coef_ext y) * factor y = coef y * factor y
      rw [hχy, h_coef]; ring
    have hKα_in_Cρ : Kα (I := I) (M := M) α ⊆ Cρ :=
      Metric.self_subset_cthickening _
    have h_diff_sub : Ω \ Cρ ⊆ Ω \ Kα (I := I) (M := M) α := by
      intro y hy
      exact ⟨hy.1, fun hyK => hy.2 (hKα_in_Cρ hyK)⟩
    have h_factor_ae_zero_diff : factor =ᵐ[(volume : Measure EuclN).restrict
        (Ω \ Cρ)] (fun _ => (0 : ℝ)) := by
      have h_abs : (volume : Measure EuclN).restrict (Ω \ Cρ) ≪
          (volume : Measure EuclN).restrict (Ω \ Kα (I := I) (M := M) α) :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono h_diff_sub le_rfl)
      exact h_abs.ae_le hfactor_ae_zero
    have h_eq_on_diff :
        (fun y => (χ y * coef_ext y) * factor y) =ᵐ[
          (volume : Measure EuclN).restrict (Ω \ Cρ)]
        (fun y => coef y * factor y) := by
      filter_upwards [h_factor_ae_zero_diff] with y hy
      show (χ y * coef_ext y) * factor y = coef y * factor y
      rw [hy]; ring
    have h_eq_on_inter : (fun y => (χ y * coef_ext y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict (Ω ∩ Cρ)]
        (fun y => coef y * factor y) := by
      have h_abs : (volume : Measure EuclN).restrict (Ω ∩ Cρ) ≪
          (volume : Measure EuclN).restrict Cρ :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono Set.inter_subset_right le_rfl)
      exact h_abs.ae_le h_eq_on_Cρ
    have h_diff_meas : MeasurableSet (Ω \ Cρ) := hΩ_meas.diff hCρ_meas
    have h_cover : Ω = (Ω ∩ Cρ) ∪ (Ω \ Cρ) := by
      ext y; constructor
      · intro hy
        by_cases h : y ∈ Cρ
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have h_disj : Disjoint (Ω ∩ Cρ) (Ω \ Cρ) := by
      refine Set.disjoint_left.mpr ?_
      intro y hy hy'; exact hy'.2 hy.2
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict Ω =
        (volume : Measure EuclN).restrict ((Ω ∩ Cρ) ∪ (Ω \ Cρ)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, MeasureTheory.Measure.restrict_union h_disj h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Ωα_isOpen (I := I) (M := M) α) h_ae_eq).mp
    h_prod_memWkp

omit [NeZero (Module.finrank ℝ E)] in
private lemma layer_A_pair_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (l i j : Fin (Module.finrank ℝ E))
    (h_chart_H_succ_K :
      MemWkp (d := Module.finrank ℝ E) ((m + 1) + K) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y)
      (Ωα (I := I) (M := M) α) := by
  classical
  have h_coef_smooth :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y =>
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1))
        (Ωα (I := I) (M := M) α) := by
    have h_diffOn := weightedInvGramDerivOnEuclid_contDiffOn
      (I := I) (M := M) g α i j l
    have h_open : IsOpen (Ωα (I := I) (M := M) α) :=
      Ωα_isOpen (I := I) (M := M) α
    have h_fderiv :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
          (Ωα (I := I) (M := M) α) :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen h_open).1 h_diffOn).2
    have h_eval : ContDiff ℝ (⊤ : ℕ∞)
        (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).contDiff
    exact h_eval.contDiffOn.comp h_fderiv (mapsTo_univ _ _)
  have h_factor_memWkp :
      MemWkp (d := Module.finrank ℝ E) K 2
        (chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs))
        (Ωα (I := I) (M := M) α) := by
    have h_parent_K_plus :
        MemWkp (d := Module.finrank ℝ E) (K + (m + 1)) 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (Ωα (I := I) (M := M) α) := by
      have h_eq : K + (m + 1) = (m + 1) + K := by ring
      rw [h_eq]; exact h_chart_H_succ_K
    exact chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
      (I := I) (M := M) g α u_h (m + 1) K h_parent_K_plus (Fin.cons i dirs)
  have h_factor_ae_zero :
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs)
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ => (0 : ℝ)) := by
    have h_parent_m_plus_1 :
        MemWkp (d := Module.finrank ℝ E) (m + 1) 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (Ωα (I := I) (M := M) α) :=
      h_chart_H_succ_K.le_of_le (by omega)
    exact chosenMthMixed_ae_zero_off_Kα (I := I) (M := M) g α u_h (m + 1)
      h_parent_m_plus_1 (Fin.cons i dirs)
  exact memWkp_coef_mul_factor (I := I) (M := M) α K h_coef_smooth
    h_factor_memWkp h_factor_ae_zero

omit [NeZero (Module.finrank ℝ E)] in
private lemma layer_A_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (l : Fin (Module.finrank ℝ E))
    (h_chart_H_succ_K :
      MemWkp (d := Module.finrank ℝ E) ((m + 1) + K) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y)
      (Ωα (I := I) (M := M) α) := by
  classical
  have h_inner_sum : ∀ i : Fin (Module.finrank ℝ E),
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ∑ j : Fin (Module.finrank ℝ E),
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y)
        (Ωα (I := I) (M := M) α) := by
    intro i
    exact memWkp_finset_sum_univ (I := I) (M := M)
      (α := α) (K := K) (s := Finset.univ)
      (f := fun j y =>
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) *
          chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y)
      (fun j _hj =>
        layer_A_pair_memWkp (I := I) (M := M) g α u_h m K dirs l i j
          h_chart_H_succ_K)
  exact memWkp_finset_sum_univ (I := I) (M := M)
    (α := α) (K := K) (s := Finset.univ)
    (f := fun i y => ∑ j : Fin (Module.finrank ℝ E),
      (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
          (EuclideanSpace.single j 1) *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y)
    (fun i _hi => h_inner_sum i)

omit [NeZero (Module.finrank ℝ E)] in
private lemma layer_B_pair_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (l i j : Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_2_K :
      MemWkp (d := Module.finrank ℝ E) ((m + 2) + K) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 2)
          (Fin.cons i (Fin.snoc dirs j)) y)
      (Ωα (I := I) (M := M) α) := by
  classical
  have h_coef_smooth :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (weightedInvGramDerivOnEuclid (I := I) g α i j l)
        (Ωα (I := I) (M := M) α) :=
    weightedInvGramDerivOnEuclid_contDiffOn (I := I) (M := M) g α i j l
  have h_factor_memWkp :
      MemWkp (d := Module.finrank ℝ E) K 2
        (chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 2)
          (Fin.cons i (Fin.snoc dirs j)))
        (Ωα (I := I) (M := M) α) := by
    have h_parent_K_plus :
        MemWkp (d := Module.finrank ℝ E) (K + (m + 2)) 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (Ωα (I := I) (M := M) α) := by
      have h_eq : K + (m + 2) = (m + 2) + K := by ring
      rw [h_eq]; exact h_chart_H_m_plus_2_K
    exact chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
      (I := I) (M := M) g α u_h (m + 2) K h_parent_K_plus
      (Fin.cons i (Fin.snoc dirs j))
  have h_factor_ae_zero :
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 2) (Fin.cons i (Fin.snoc dirs j))
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ => (0 : ℝ)) := by
    have h_parent_m_plus_2 :
        MemWkp (d := Module.finrank ℝ E) (m + 2) 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (Ωα (I := I) (M := M) α) :=
      h_chart_H_m_plus_2_K.le_of_le (by omega)
    exact chosenMthMixed_ae_zero_off_Kα (I := I) (M := M) g α u_h (m + 2)
      h_parent_m_plus_2 (Fin.cons i (Fin.snoc dirs j))
  exact memWkp_coef_mul_factor (I := I) (M := M) α K h_coef_smooth
    h_factor_memWkp h_factor_ae_zero

omit [NeZero (Module.finrank ℝ E)] in
private lemma layer_B_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (l : Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_2_K :
      MemWkp (d := Module.finrank ℝ E) ((m + 2) + K) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (m + 2)
              (Fin.cons i (Fin.snoc dirs j)) y)
      (Ωα (I := I) (M := M) α) := by
  classical
  have h_inner_sum : ∀ i : Fin (Module.finrank ℝ E),
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (m + 2)
              (Fin.cons i (Fin.snoc dirs j)) y)
        (Ωα (I := I) (M := M) α) := by
    intro i
    exact memWkp_finset_sum_univ (I := I) (M := M)
      (α := α) (K := K) (s := Finset.univ)
      (f := fun j y =>
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h (m + 2)
            (Fin.cons i (Fin.snoc dirs j)) y)
      (fun j _hj =>
        layer_B_pair_memWkp (I := I) (M := M) g α u_h m K dirs l i j
          h_chart_H_m_plus_2_K)
  exact memWkp_finset_sum_univ (I := I) (M := M)
    (α := α) (K := K) (s := Finset.univ)
    (f := fun i y => ∑ j : Fin (Module.finrank ℝ E),
      weightedInvGramDerivOnEuclid (I := I) g α i j l y *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h (m + 2)
          (Fin.cons i (Fin.snoc dirs j)) y)
    (fun i _hi => h_inner_sum i)

omit [NeZero (Module.finrank ℝ E)] in
private lemma layer_C_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (l : Fin (Module.finrank ℝ E))
    (h_chart_H_m_K :
      MemWkp (d := Module.finrank ℝ E) (m + K) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α))
    (h_parent_m :
      MemWkp (d := Module.finrank ℝ E) m 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        densityDerivOnEuclid (I := I) g α l y *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h m dirs y)
      (Ωα (I := I) (M := M) α) := by
  classical
  have h_coef_smooth :
      ContDiffOn ℝ (⊤ : ℕ∞) (densityDerivOnEuclid (I := I) g α l)
        (Ωα (I := I) (M := M) α) :=
    densityDerivOnEuclid_contDiffOn (I := I) (M := M) g α l
  have h_factor_memWkp :
      MemWkp (d := Module.finrank ℝ E) K 2
        (chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h m dirs)
        (Ωα (I := I) (M := M) α) := by
    have h_parent_K_plus :
        MemWkp (d := Module.finrank ℝ E) (K + m) 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (Ωα (I := I) (M := M) α) := by
      have h_eq : K + m = m + K := by ring
      rw [h_eq]; exact h_chart_H_m_K
    exact chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
      (I := I) (M := M) g α u_h m K h_parent_K_plus dirs
  have h_factor_ae_zero :
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m dirs
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ => (0 : ℝ)) :=
    chosenMthMixed_ae_zero_off_Kα (I := I) (M := M) g α u_h m h_parent_m dirs
  exact memWkp_coef_mul_factor (I := I) (M := M) α K h_coef_smooth
    h_factor_memWkp h_factor_ae_zero

omit [NeZero (Module.finrank ℝ E)] in
private lemma layer_D_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (K : ℕ)
    (l : Fin (Module.finrank ℝ E))
    (prev_fChartEffective : EuclN → ℝ)
    (h_prev_memWkp_K :
      MemWkp (d := Module.finrank ℝ E) K 2 prev_fChartEffective
        (Ωα (I := I) (M := M) α))
    (h_prev_ae_zero : prev_fChartEffective =ᵐ[(volume : Measure EuclN).restrict
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ))) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => densityDerivOnEuclid (I := I) g α l y * prev_fChartEffective y)
      (Ωα (I := I) (M := M) α) := by
  have h_coef_smooth :
      ContDiffOn ℝ (⊤ : ℕ∞) (densityDerivOnEuclid (I := I) g α l)
        (Ωα (I := I) (M := M) α) :=
    densityDerivOnEuclid_contDiffOn (I := I) (M := M) g α l
  exact memWkp_coef_mul_factor (I := I) (M := M) α K h_coef_smooth
    h_prev_memWkp_K h_prev_ae_zero

omit [NeZero (Module.finrank ℝ E)] in
private lemma layer_E_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (K : ℕ)
    (l : Fin (Module.finrank ℝ E))
    (prev_fChartEffective : EuclN → ℝ)
    (h_prev_memWkp_succ :
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 prev_fChartEffective
        (Ωα (I := I) (M := M) α))
    (h_prev_ae_zero : prev_fChartEffective =ᵐ[(volume : Measure EuclN).restrict
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ))) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        densityOnEuclid (I := I) g α y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l prev_fChartEffective
          (Ωα (I := I) (M := M) α) y)
      (Ωα (I := I) (M := M) α) := by
  have h_coef_smooth :
      ContDiffOn ℝ (⊤ : ℕ∞) (densityOnEuclid (I := I) g α)
        (Ωα (I := I) (M := M) α) :=
    densityOnEuclid_contDiffOn (I := I) g α
  have h_factor_memWkp :
      MemWkp (d := Module.finrank ℝ E) K 2
        (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l prev_fChartEffective
          (Ωα (I := I) (M := M) α))
        (Ωα (I := I) (M := M) α) :=
    h_prev_memWkp_succ.chosenWeakPartial_mem l
  have h_prev_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      prev_fChartEffective (Ωα (I := I) (M := M) α) := by
    have h_prev_memWkp_1 : MemWkp (d := Module.finrank ℝ E) 1 2 prev_fChartEffective
        (Ωα (I := I) (M := M) α) := h_prev_memWkp_succ.le_of_le (by omega)
    rw [MemWkp.one_iff_memW1p] at h_prev_memWkp_1
    exact h_prev_memWkp_1
  have h_diff_open : IsOpen
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α) :=
    (Ωα_isOpen (I := I) (M := M) α).sdiff
      (Kα_compact (I := I) (M := M) α).isClosed
  have h_diff_subset :
      Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α ⊆
        Ωα (I := I) (M := M) α := fun _ hy => hy.1
  have h_factor_ae_zero :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l prev_fChartEffective
        (Ωα (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)) :=
    chosenWeakPartialOrZero_ae_zero_on_open_sub_of_ae_zero
      (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Ωα_isOpen (I := I) (M := M) α) h_diff_open h_diff_subset
      h_prev_memW1p h_prev_ae_zero l
  exact memWkp_coef_mul_factor (I := I) (M := M) α K h_coef_smooth
    h_factor_memWkp h_factor_ae_zero

omit [NeZero (Module.finrank ℝ E)] in
private lemma fChartEffectiveStepNumerator_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (prev_fChartEffective : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (h_prev_memWkp_succ :
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 prev_fChartEffective
        (Ωα (I := I) (M := M) α))
    (h_prev_ae_zero : prev_fChartEffective =ᵐ[(volume : Measure EuclN).restrict
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)))
    (h_chart_H_u : MemWkp (d := Module.finrank ℝ E) (m + 2 + K) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Ωα (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fChartEffectiveStepNumerator (I := I) (M := M)
        g α u_h m dirs prev_fChartEffective l)
      (Ωα (I := I) (M := M) α) := by
  classical
  have h_open : IsOpen (Ωα (I := I) (M := M) α) := Ωα_isOpen (I := I) (M := M) α
  have h_chart_H_m_plus_1_K : MemWkp (d := Module.finrank ℝ E) ((m + 1) + K) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Ωα (I := I) (M := M) α) :=
    h_chart_H_u.le_of_le (by omega)
  have h_chart_H_m_K : MemWkp (d := Module.finrank ℝ E) (m + K) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Ωα (I := I) (M := M) α) :=
    h_chart_H_u.le_of_le (by omega)
  have h_parent_m : MemWkp (d := Module.finrank ℝ E) m 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Ωα (I := I) (M := M) α) :=
    h_chart_H_u.le_of_le (by omega)
  have hA := layer_A_memWkp (I := I) (M := M) g α u_h m K dirs l
    h_chart_H_m_plus_1_K
  have hB := layer_B_memWkp (I := I) (M := M) g α u_h m K dirs l
    h_chart_H_u
  have hC := layer_C_memWkp (I := I) (M := M) g α u_h m K dirs l
    h_chart_H_m_K h_parent_m
  have h_prev_memWkp_K : MemWkp (d := Module.finrank ℝ E) K 2 prev_fChartEffective
      (Ωα (I := I) (M := M) α) := h_prev_memWkp_succ.le_of_le (by omega)
  have hD := layer_D_memWkp (I := I) (M := M) g α K l prev_fChartEffective
    h_prev_memWkp_K h_prev_ae_zero
  have hE := layer_E_memWkp (I := I) (M := M) g α K l prev_fChartEffective
    h_prev_memWkp_succ h_prev_ae_zero
  have h_step1 := MemWkp.add (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open hA hB
  have h_step2 := MemWkp.sub (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open h_step1 hC
  have h_step3 := MemWkp.add (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open h_step2 hD
  have h_step4 := MemWkp.add (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open h_step3 hE
  unfold fChartEffectiveStepNumerator
  convert h_step4 using 2 with y

omit [NeZero (Module.finrank ℝ E)] in
private lemma fChartEffectiveStepNumerator_ae_zero_off_Kα
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (prev_fChartEffective : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (h_prev_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      prev_fChartEffective (Ωα (I := I) (M := M) α))
    (h_prev_ae_zero : prev_fChartEffective =ᵐ[(volume : Measure EuclN).restrict
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α)) :
    fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m dirs prev_fChartEffective l
      =ᵐ[(volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have h_parent_m_plus_1 : MemWkp (d := Module.finrank ℝ E) (m + 1) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Ωα (I := I) (M := M) α) :=
    h_chart_H_m_plus_2.le_of_le (by omega)
  have h_parent_m : MemWkp (d := Module.finrank ℝ E) m 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Ωα (I := I) (M := M) α) :=
    h_chart_H_m_plus_2.le_of_le (by omega)
  have hA_ae : ∀ i j : Fin (Module.finrank ℝ E),
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs)
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ => (0 : ℝ)) := fun i j =>
    chosenMthMixed_ae_zero_off_Kα (I := I) (M := M) g α u_h (m + 1)
      h_parent_m_plus_1 (Fin.cons i dirs)
  have hB_ae : ∀ i j : Fin (Module.finrank ℝ E),
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 2) (Fin.cons i (Fin.snoc dirs j))
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ => (0 : ℝ)) := fun i j =>
    chosenMthMixed_ae_zero_off_Kα (I := I) (M := M) g α u_h (m + 2)
      h_chart_H_m_plus_2 (Fin.cons i (Fin.snoc dirs j))
  have hC_ae :
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m dirs
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ => (0 : ℝ)) :=
    chosenMthMixed_ae_zero_off_Kα (I := I) (M := M) g α u_h m h_parent_m dirs
  have h_diff_open : IsOpen
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α) :=
    (Ωα_isOpen (I := I) (M := M) α).sdiff
      (Kα_compact (I := I) (M := M) α).isClosed
  have h_diff_subset :
      Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α ⊆
        Ωα (I := I) (M := M) α := fun _ hy => hy.1
  have hE_ae :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l prev_fChartEffective
        (Ωα (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN).restrict
          (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)) :=
    chosenWeakPartialOrZero_ae_zero_on_open_sub_of_ae_zero
      (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Ωα_isOpen (I := I) (M := M) α) h_diff_open h_diff_subset
      h_prev_memW1p h_prev_ae_zero l
  unfold fChartEffectiveStepNumerator
  have hA_sum_ae : (fun y => ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) *
          chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y)
      =ᵐ[(volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    have h_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)),
        ∀ i : Fin (Module.finrank ℝ E), ∀ j : Fin (Module.finrank ℝ E),
          chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y = 0 := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      exact hA_ae i j
    filter_upwards [h_all] with y hy
    refine Finset.sum_eq_zero ?_
    intro i _
    refine Finset.sum_eq_zero ?_
    intro j _
    change (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
        (EuclideanSpace.single j 1) *
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y = 0
    rw [hy i j]; ring
  have hB_sum_ae : (fun y => ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h (m + 2)
            (Fin.cons i (Fin.snoc dirs j)) y)
      =ᵐ[(volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    have h_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)),
        ∀ i : Fin (Module.finrank ℝ E), ∀ j : Fin (Module.finrank ℝ E),
          chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h (m + 2)
            (Fin.cons i (Fin.snoc dirs j)) y = 0 := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      exact hB_ae i j
    filter_upwards [h_all] with y hy
    refine Finset.sum_eq_zero ?_
    intro i _
    refine Finset.sum_eq_zero ?_
    intro j _
    change weightedInvGramDerivOnEuclid (I := I) g α i j l y *
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h (m + 2)
        (Fin.cons i (Fin.snoc dirs j)) y = 0
    rw [hy i j]; ring
  have hC_term_ae : (fun y => densityDerivOnEuclid (I := I) g α l y *
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m dirs y)
      =ᵐ[(volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hC_ae] with y hy
    show densityDerivOnEuclid (I := I) g α l y *
      chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m dirs y = 0
    rw [hy]; ring
  have hD_term_ae : (fun y => densityDerivOnEuclid (I := I) g α l y *
      prev_fChartEffective y)
      =ᵐ[(volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [h_prev_ae_zero] with y hy
    show densityDerivOnEuclid (I := I) g α l y * prev_fChartEffective y = 0
    rw [hy]; ring
  have hE_term_ae : (fun y => densityOnEuclid (I := I) g α y *
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l prev_fChartEffective
        (Ωα (I := I) (M := M) α) y)
      =ᵐ[(volume : Measure EuclN).restrict
        (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hE_ae] with y hy
    show densityOnEuclid (I := I) g α y *
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l prev_fChartEffective
        (Ωα (I := I) (M := M) α) y = 0
    rw [hy]; ring
  filter_upwards [hA_sum_ae, hB_sum_ae, hC_term_ae, hD_term_ae, hE_term_ae]
    with y hA hB hC hD hE
  change ((∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (m + 1) (Fin.cons i dirs) y) +
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (m + 2)
              (Fin.cons i (Fin.snoc dirs j)) y) -
      densityDerivOnEuclid (I := I) g α l y *
        chosenMthMixedPartialChartPushedU
          (I := I) (M := M) g α u_h m dirs y +
      densityDerivOnEuclid (I := I) g α l y * prev_fChartEffective y +
      densityOnEuclid (I := I) g α y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l prev_fChartEffective
          (Ωα (I := I) (M := M) α) y) = 0
  rw [hA, hB, hC, hD, hE]; ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma fChartEffectiveStepNumerator_div_density_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (prev_fChartEffective : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (h_prev_memWkp_succ :
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 prev_fChartEffective
        (Ωα (I := I) (M := M) α))
    (h_prev_ae_zero : prev_fChartEffective =ᵐ[(volume : Measure EuclN).restrict
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)))
    (h_chart_H_u : MemWkp (d := Module.finrank ℝ E) (m + 2 + K) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Ωα (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m dirs
          prev_fChartEffective l y /
        densityOnEuclid (I := I) g α y)
      (Ωα (I := I) (M := M) α) := by
  classical
  have h_eq : (fun y =>
      fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m dirs
        prev_fChartEffective l y /
      densityOnEuclid (I := I) g α y) =
      (fun y => (1 / densityOnEuclid (I := I) g α y) *
        fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m dirs
          prev_fChartEffective l y) := by
    funext y
    rw [one_div, mul_comm, ← div_eq_mul_inv]
  rw [h_eq]
  have h_num_memWkp :=
    fChartEffectiveStepNumerator_memWkp (I := I) (M := M) g α u_h m K dirs
      prev_fChartEffective l h_prev_memWkp_succ h_prev_ae_zero h_chart_H_u
  have h_prev_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      prev_fChartEffective (Ωα (I := I) (M := M) α) := by
    have h_prev_memWkp_1 : MemWkp (d := Module.finrank ℝ E) 1 2 prev_fChartEffective
        (Ωα (I := I) (M := M) α) := h_prev_memWkp_succ.le_of_le (by omega)
    rw [MemWkp.one_iff_memW1p] at h_prev_memWkp_1
    exact h_prev_memWkp_1
  have h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α) :=
    h_chart_H_u.le_of_le (by omega)
  have h_num_ae_zero :=
    fChartEffectiveStepNumerator_ae_zero_off_Kα (I := I) (M := M) g α u_h m dirs
      prev_fChartEffective l h_prev_memW1p h_prev_ae_zero h_chart_H_m_plus_2
  exact memWkp_coef_mul_factor (I := I) (M := M) α K
    (one_div_densityOnEuclid_contDiffOn (I := I) (M := M) g α)
    h_num_memWkp h_num_ae_zero

omit [NeZero (Module.finrank ℝ E)] in
theorem fChartEffectiveStep_memWkp_K_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (prev_fChartEffective : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (h_prev_memWkp_succ :
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 prev_fChartEffective
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_ae_zero : prev_fChartEffective =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)))
    (h_chart_H_u : MemWkp (d := Module.finrank ℝ E) (m + 2 + K) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fChartEffectiveStep (I := I) (M := M) g α u_h m dirs prev_fChartEffective l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set Q : EuclN → ℝ := fun y =>
    fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m dirs
      prev_fChartEffective l y /
    densityOnEuclid (I := I) g α y with hQ_def
  have hQ_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 Q
      (Ωα (I := I) (M := M) α) :=
    fChartEffectiveStepNumerator_div_density_memWkp (I := I) (M := M) g α u_h m K dirs
      prev_fChartEffective l h_prev_memWkp_succ h_prev_ae_zero h_chart_H_u
  have h_prev_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      prev_fChartEffective (Ωα (I := I) (M := M) α) := by
    have h_prev_memWkp_1 : MemWkp (d := Module.finrank ℝ E) 1 2 prev_fChartEffective
        (Ωα (I := I) (M := M) α) := h_prev_memWkp_succ.le_of_le (by omega)
    rw [MemWkp.one_iff_memW1p] at h_prev_memWkp_1
    exact h_prev_memWkp_1
  have h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Ωα (I := I) (M := M) α) :=
    h_chart_H_u.le_of_le (by omega)
  have h_num_ae_zero :=
    fChartEffectiveStepNumerator_ae_zero_off_Kα (I := I) (M := M) g α u_h m dirs
      prev_fChartEffective l h_prev_memW1p h_prev_ae_zero h_chart_H_m_plus_2
  have hQ_ae_zero : Q =ᵐ[(volume : Measure EuclN).restrict
      (Ωα (I := I) (M := M) α \ Kα (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [h_num_ae_zero] with y hy
    change fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m dirs
        prev_fChartEffective l y / densityOnEuclid (I := I) g α y = 0
    rw [hy]; simp
  have h_fStep_ae_eq_Q :
      fChartEffectiveStep (I := I) (M := M) g α u_h m dirs prev_fChartEffective l =ᵐ[
        (volume : Measure EuclN).restrict (Ωα (I := I) (M := M) α)] Q := by
    set Ω : Set EuclN := Ωα (I := I) (M := M) α with hΩ_def
    have hΩ_meas : MeasurableSet Ω :=
      (Ωα_isOpen (I := I) (M := M) α).measurableSet
    have hKα_meas : MeasurableSet (Kα (I := I) (M := M) α) :=
      Kα_meas (I := I) (M := M) α
    have hKα_sub_Ω : Kα (I := I) (M := M) α ⊆ Ω :=
      Kα_subset_Ωα (I := I) (M := M) α
    have h_eq_on_Kα : fChartEffectiveStep (I := I) (M := M) g α u_h m dirs
        prev_fChartEffective l =ᵐ[(volume : Measure EuclN).restrict
          (Kα (I := I) (M := M) α)] Q := by
      refine (ae_restrict_iff' hKα_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      unfold fChartEffectiveStep
      rw [Set.indicator_of_mem hy]
    have h_diff_meas : MeasurableSet (Ω \ Kα (I := I) (M := M) α) :=
      hΩ_meas.diff hKα_meas
    have h_fStep_ae_zero : fChartEffectiveStep (I := I) (M := M) g α u_h m dirs
        prev_fChartEffective l =ᵐ[(volume : Measure EuclN).restrict
          (Ω \ Kα (I := I) (M := M) α)] (fun _ => (0 : ℝ)) := by
      refine (ae_restrict_iff' h_diff_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      unfold fChartEffectiveStep
      exact Set.indicator_of_notMem hy.2 _
    have h_eq_on_diff : fChartEffectiveStep (I := I) (M := M) g α u_h m dirs
        prev_fChartEffective l =ᵐ[(volume : Measure EuclN).restrict
          (Ω \ Kα (I := I) (M := M) α)] Q := by
      filter_upwards [h_fStep_ae_zero, hQ_ae_zero] with y h0 hQ
      rw [h0, hQ]
    have hKα_inter_Ω : Kα (I := I) (M := M) α = Ω ∩ Kα (I := I) (M := M) α := by
      rw [Set.inter_eq_self_of_subset_right hKα_sub_Ω]
    have h_eq_on_inter : fChartEffectiveStep (I := I) (M := M) g α u_h m dirs
        prev_fChartEffective l =ᵐ[(volume : Measure EuclN).restrict
          (Ω ∩ Kα (I := I) (M := M) α)] Q := by
      rw [← hKα_inter_Ω]
      exact h_eq_on_Kα
    have h_cover : Ω = (Ω ∩ Kα (I := I) (M := M) α) ∪
        (Ω \ Kα (I := I) (M := M) α) := by
      ext y; constructor
      · intro hy
        by_cases h : y ∈ Kα (I := I) (M := M) α
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have h_disj : Disjoint (Ω ∩ Kα (I := I) (M := M) α)
        (Ω \ Kα (I := I) (M := M) α) := by
      refine Set.disjoint_left.mpr ?_
      intro y hy hy'; exact hy'.2 hy.2
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict Ω =
        (volume : Measure EuclN).restrict ((Ω ∩ Kα (I := I) (M := M) α) ∪
          (Ω \ Kα (I := I) (M := M) α)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, MeasureTheory.Measure.restrict_union h_disj h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Ωα_isOpen (I := I) (M := M) α)
    h_fStep_ae_eq_Q).mpr hQ_memWkp

omit [NeZero (Module.finrank ℝ E)] in
theorem fChartEffectiveStep_memW1p_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (prev_fChartEffective : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (h_prev_memWkp_two :
      MemWkp (d := Module.finrank ℝ E) 2 2 prev_fChartEffective
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_ae_zero : prev_fChartEffective =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)))
    (h_chart_H_u : MemWkp (d := Module.finrank ℝ E) (m + 3) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α)) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fChartEffectiveStep (I := I) (M := M) g α u_h m dirs prev_fChartEffective l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_prev_memWkp_succ : MemWkp (d := Module.finrank ℝ E) (1 + 1) 2
      prev_fChartEffective (chartTargetEuclid (I := I) (M := M) α) := by
    have h_eq : (1 + 1 : ℕ) = 2 := by norm_num
    rw [h_eq]; exact h_prev_memWkp_two
  have h_chart_H_u' : MemWkp (d := Module.finrank ℝ E) (m + 2 + 1) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_eq : m + 2 + 1 = m + 3 := by ring
    rw [h_eq]; exact h_chart_H_u
  have h_mem := fChartEffectiveStep_memWkp_K_two (I := I) (M := M) g α u_h m 1 dirs
    prev_fChartEffective l h_prev_memWkp_succ h_prev_ae_zero h_chart_H_u'
  rw [MemWkp.one_iff_memW1p] at h_mem
  exact h_mem

end IteratedEffectiveSourceSuccessorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/NirenbergInterior/EffectiveSourceSuccessorRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/Bootstrap/ChartHmJump.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedChartHmJump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.IteratedMixedPartials
open DifferentialGeometry.Analysis.Laplacian.IteratedDifferentiatedData
open DifferentialGeometry.Analysis.Laplacian.IteratedVariationalIdentityStep
open DifferentialGeometry.Analysis.Laplacian.IteratedBaseFChartRegularityB
open DifferentialGeometry.Analysis.Laplacian.IteratedEffectiveSourceSuccessorRegularity
open DifferentialGeometry.Analysis.Laplacian.IteratedChartHmBootstrap
open DifferentialGeometry.Analysis.Laplacian.IteratedVariationalIdentitySuccessorSource
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.CanonicalDerivedChartBilinearH1ComplData
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private noncomputable def padDirs {n : ℕ}
    (dirs : Fin n → Fin (Module.finrank ℝ E)) :
    ℕ → Fin (Module.finrank ℝ E) :=
  fun j => if h : j < n then dirs ⟨j, h⟩ else
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩

omit [FiniteDimensional ℝ E] in
@[simp] private lemma padDirs_at_lt {n : ℕ}
    (dirs : Fin n → Fin (Module.finrank ℝ E))
    {j : ℕ} (hj : j < n) :
    padDirs dirs j = dirs ⟨j, hj⟩ := by
  unfold padDirs; rw [dite_eq_left hj]

private noncomputable def dirsOf {n : ℕ}
    (dirs : Fin n → Fin (Module.finrank ℝ E)) (k : ℕ) :
    Fin k → Fin (Module.finrank ℝ E) :=
  fun i => padDirs dirs i.val

omit [FiniteDimensional ℝ E] in
@[simp] private lemma dirsOf_zero {n : ℕ}
    (dirs : Fin n → Fin (Module.finrank ℝ E)) :
    dirsOf dirs 0 = Fin.elim0 := by
  funext i; exact i.elim0

omit [FiniteDimensional ℝ E] in
private lemma dirsOf_succ {n : ℕ}
    (dirs : Fin n → Fin (Module.finrank ℝ E)) (k : ℕ) :
    dirsOf dirs (k + 1) =
      Fin.snoc (dirsOf dirs k) (padDirs dirs k) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, hj⟩ | hlast
  · subst hj
    rw [Fin.snoc_castSucc]
    rfl
  · subst hlast
    rw [Fin.snoc_last]
    rfl

omit [FiniteDimensional ℝ E] in
private lemma dirsOf_self {n : ℕ}
    (dirs : Fin n → Fin (Module.finrank ℝ E)) :
    dirsOf dirs n = dirs := by
  funext i
  unfold dirsOf
  rw [padDirs_at_lt dirs i.isLt]

private structure LevelBundle
    (g : SmoothRiemannianMetric I M) (α : M)
    {n : ℕ} (dirs : Fin n → Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (_hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (m j : ℕ) where
  data : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h j
  directions_eq : data.directions = dirsOf dirs j
  fChartEffective_memWkp :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m - j) 2 data.diffChartForcing
      (chartTargetEuclid (I := I) (M := M) α)
  fChartEffective_ae_zero_off_K :
    data.diffChartForcing =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ))

private def buildLevelZero
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (m : ℕ)
    {n : ℕ} (dirs : Fin n → Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_1_u :
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) (m + 1) 2
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
    (h_chart_H_m_RHS :
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) m 2
        ((laplacianDomain.preimage (I := I) (M := M) g
            ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ)) :
    LevelBundle (I := I) (M := M) g α dirs hu_h m 0 :=
  { data := IteratedDiffChartBilinearData.ofBase (I := I) (M := M) g α hu_h
    directions_eq := by
      change (Fin.elim0 : Fin 0 → Fin (Module.finrank ℝ E)) = dirsOf dirs 0
      rw [dirsOf_zero]
    fChartEffective_memWkp := by
      change DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m - 0) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (chartTargetEuclid (I := I) (M := M) α)
      rw [Nat.sub_zero]
      exact base_f_chart_memWkp_m
        (I := I) (M := M) g α m
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)
        h_chart_H_m_plus_1_u h_chart_H_m_RHS
    fChartEffective_ae_zero_off_K := by
      change (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
        g α (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ))
      have h_ae := base_f_chart_ae_zero_off_chart_image_pou_tsupport (I := I) (M := M) g α
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)
      filter_upwards [h_ae] with y hy using hy }

private def buildLevelStep
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    {hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2}
    {m j : ℕ} (hj_succ_le : j + 1 ≤ m)
    {n : ℕ} (dirs : Fin n → Fin (Module.finrank ℝ E))
    (B_j : LevelBundle (I := I) (M := M) g α dirs hu_h m j)
    (h_chart_H_m_plus_1_u :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α)) :
    LevelBundle (I := I) (M := M) g α dirs hu_h m (j + 1) := by
  classical
  have h_chart_H_j_plus_1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (j + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_chart_H_m_plus_1_u.le_of_le (by omega : j + 1 ≤ m + 1)
  have h_chart_H_j_plus_2 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (j + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_chart_H_m_plus_1_u.le_of_le (by omega : j + 2 ≤ m + 1)
  have h_D_j_W1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 B_j.data.diffChartForcing
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_le_1 : (1 : ℕ) ≤ m - j := by omega
    have h_w1p_eq : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 2 B_j.data.diffChartForcing
        (chartTargetEuclid (I := I) (M := M) α) :=
      B_j.fChartEffective_memWkp.le_of_le h_le_1
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
      at h_w1p_eq
    exact h_w1p_eq
  let D_next : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h (j + 1) :=
    iteratedDiffChartBilinearDataStep (I := I) (M := M) g α
      (u_h := u_h) j B_j.data (padDirs dirs j)
      h_chart_H_j_plus_1 h_chart_H_j_plus_2
      h_D_j_W1p B_j.fChartEffective_ae_zero_off_K
  have h_directions_eq : D_next.directions = dirsOf dirs (j + 1) := by
    change Fin.snoc B_j.data.directions (padDirs dirs j) = dirsOf dirs (j + 1)
    rw [dirsOf_succ, B_j.directions_eq]
  set K_next : ℕ := m - j - 1 with hK_next_def
  have hK_succ_eq : K_next + 1 = m - j := by omega
  have hK_next_chart_eq : j + 2 + K_next = m + 1 := by omega
  have h_prev_memWkp_succ :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (K_next + 1) 2 B_j.data.diffChartForcing
        (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hK_succ_eq]; exact B_j.fChartEffective_memWkp
  have h_chart_H_propagator :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (j + 2 + K_next) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hK_next_chart_eq]; exact h_chart_H_m_plus_1_u
  have h_next_memWkp_K :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) K_next 2
        (fChartEffectiveStep (I := I) (M := M) g α u_h j B_j.data.directions
          B_j.data.diffChartForcing (padDirs dirs j))
        (chartTargetEuclid (I := I) (M := M) α) :=
    fChartEffectiveStep_memWkp_K_two (I := I) (M := M) g α u_h j K_next
      B_j.data.directions B_j.data.diffChartForcing (padDirs dirs j)
      h_prev_memWkp_succ B_j.fChartEffective_ae_zero_off_K h_chart_H_propagator
  have h_next_fChartEffective_eq : D_next.diffChartForcing =
      fChartEffectiveStep (I := I) (M := M) g α u_h j B_j.data.directions
        B_j.data.diffChartForcing (padDirs dirs j) := rfl
  have h_D_next_memWkp :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m - (j + 1)) 2 D_next.diffChartForcing
        (chartTargetEuclid (I := I) (M := M) α) := by
    rw [h_next_fChartEffective_eq]
    have h_eq : K_next = m - (j + 1) := by omega
    rw [← h_eq]
    exact h_next_memWkp_K
  have h_D_next_ae_zero :
      D_next.diffChartForcing =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)) := by
    rw [h_next_fChartEffective_eq]
    have h_diff_open : IsOpen
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α) :=
      (chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
        (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
    refine (ae_restrict_iff' h_diff_open.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    unfold fChartEffectiveStep
    exact Set.indicator_of_notMem hy.2 _
  exact
    { data := D_next
      directions_eq := h_directions_eq
      fChartEffective_memWkp := h_D_next_memWkp
      fChartEffective_ae_zero_off_K := h_D_next_ae_zero }

private def buildLevel
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (m : ℕ)
    {n : ℕ} (dirs : Fin n → Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_1_u :
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) (m + 1) 2
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
    (h_chart_H_m_RHS :
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) m 2
        ((laplacianDomain.preimage (I := I) (M := M) g
            ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
    (j : ℕ) (hj : j ≤ m) :
    LevelBundle (I := I) (M := M) g α dirs hu_h m j := by
  induction j with
  | zero =>
      exact buildLevelZero (I := I) (M := M) g α hu_h m dirs
        h_chart_H_m_plus_1_u h_chart_H_m_RHS
  | succ j ih =>
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      have hj_succ_le : j + 1 ≤ m := hj
      let B_j := ih hj_le
      exact buildLevelStep (I := I) (M := M) g α
        (hu_h := hu_h) (m := m) (j := j) hj_succ_le dirs B_j (h_chart_H_m_plus_1_u α)

private theorem chosenMthMixed_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (m : ℕ)
    (h_chart_H_m_plus_1_u :
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) (m + 1) 2
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
    (h_chart_H_m_RHS :
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) m 2
        ((laplacianDomain.preimage (I := I) (M := M) g
            ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
    (dirs : Fin m → Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  let B_m : LevelBundle (I := I) (M := M) g α dirs hu_h m m :=
    buildLevel (I := I) (M := M) g α hu_h m dirs
      h_chart_H_m_plus_1_u h_chart_H_m_RHS m (le_refl _)
  have h_directions : B_m.data.directions = dirs := by
    rw [B_m.directions_eq, dirsOf_self]
  have h_chart_H_m_plus_1_at_α :=
    h_chart_H_m_plus_1_u α
  obtain ⟨Ω'', hΩ''_open, hKα_in_Ω'', hΩ''_compact_closure,
      h_closureΩ''_in_chart, h_memWkp_22_Ω''⟩ :=
    DifferentialGeometry.Analysis.Laplacian.IteratedNirenbergInterior.iteratedDerivedChartBilinear_memWkp_two_two_interior
      (I := I) (M := M) g α m B_m.data h_chart_H_m_plus_1_at_α
  rw [h_directions] at h_memWkp_22_Ω''
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kα : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hKα_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hKα_compact : IsCompact Kα :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hKα_in_Ω : Kα ⊆ Ω :=
    chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have hΩ''_in_Ω : Ω'' ⊆ Ω := fun y hy => h_closureΩ''_in_chart (subset_closure hy)
  have h_parent_m :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        Ω :=
    h_chart_H_m_plus_1_at_α.le_of_le (by omega : m ≤ m + 1)
  have h_chosen_ae_zero :
      chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs
        =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
        (fun _ : EuclN => (0 : ℝ)) :=
    chosenMthMixed_ae_zero_off_Kα (I := I) (M := M) g α u_h m h_parent_m dirs
  exact MemWkp.extend_of_ae_zero_outside_compact (E := E) 2
    hΩ_open hΩ''_open hΩ''_in_Ω hKα_compact hKα_in_Ω''
    h_memWkp_22_Ω'' h_chosen_ae_zero

theorem chartPushed_memWkp_succ_jump
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_chart_H_m_plus_1_u :
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) (m + 1) 2
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
    (h_chart_H_m_RHS :
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) m 2
        ((laplacianDomain.preimage (I := I) (M := M) g
            ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 2) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  classical
  have h_top_memWkp_two : ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m idx)
        (chartTargetEuclid (I := I) (M := M) α) := fun idx =>
    chosenMthMixed_memWkp_two_two (I := I) (M := M) g α hu_h m
      h_chart_H_m_plus_1_u h_chart_H_m_RHS idx
  have h_chart_H_m_plus_1_at_α :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_chart_H_m_plus_1_u α
  exact chartPushed_memWkp_m_plus_two_step (I := I) (M := M) g α u_h m
    h_chart_H_m_plus_1_at_α h_top_memWkp_two

end IteratedChartHmJump
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Iterated/Bootstrap/ChartHmJump.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Powers/Regularity.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Function
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.IteratedChartHmJump
open DifferentialGeometry.Analysis.Laplacian.ChartPushedMemWkpFour

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem memWkpChart_two_k_of_laplacianDomainPow
    (g : SmoothRiemannianMetric I M) :
    ∀ (k : ℕ) {u_h : H1Compl (I := I) (M := M) g},
      u_h ∈ laplacianDomainPow (I := I) (M := M) g k →
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) (2 * k) 2
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  intro k
  induction k with
  | zero =>
      intro u_h _hu_h
      have h_eq : (2 : ℕ) * 0 = 0 := by norm_num
      rw [h_eq]
      exact iteratedH2Regularity_zero (I := I) (M := M) g u_h
  | succ k ih =>
      intro u_h hu_h
      match k, hu_h with
      | 0, hu_h =>
          have h_eq : (2 : ℕ) * 1 = 2 := by norm_num
          rw [h_eq]
          exact (iteratedH2Regularity_one (I := I) (M := M) g hu_h).1
      | 1, hu_h =>
          have h_eq : (2 : ℕ) * 2 = 4 := by norm_num
          rw [h_eq]
          intro α
          exact chartPushed_memWkp_four_two_of_laplacianDomainPow_two
            (I := I) (M := M) g α hu_h
      | k' + 2, hu_h =>
          set kk : ℕ := k' + 2 with hkk_def
          have hkk_ge_2 : 2 ≤ kk := by omega
          have hu_h_kk : u_h ∈ laplacianDomainPow (I := I) (M := M) g kk :=
            laplacianDomainPow_le_of_le (I := I) (M := M) g
              (Nat.le_succ kk) hu_h
          have hu_h_2 : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2 :=
            laplacianDomainPow_le_of_le (I := I) (M := M) g hkk_ge_2 hu_h_kk
          have h_u_kk : DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
              (I := I) (M := M) (2 * kk) 2
              ((H1ComplToLp (I := I) (M := M) g u_h :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
            ih hu_h_kk
          have hkk_pos : 1 ≤ kk := by omega
          obtain ⟨v_h, hv_h_kk, hv_h_eq⟩ :=
            laplacianDomainPow_succ_exists_resolvent_preimage (I := I) (M := M) g
              (k := kk) hkk_pos hu_h
          have h_v_kk : DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
              (I := I) (M := M) (2 * kk) 2
              ((H1ComplToLp (I := I) (M := M) g v_h :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
            ih hv_h_kk
          have h_preimage_2kk : DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
              (I := I) (M := M) (2 * kk) 2
              ((laplacianDomain.preimage (I := I) (M := M) g
                  ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g kk hu_h⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            rw [show (laplacianDomain.preimage (I := I) (M := M) g
                  ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g kk hu_h⟩) =
                H1ComplToLp (I := I) (M := M) g v_h from hv_h_eq.symm]
            exact h_v_kk
          have h_2kk_pos : 1 ≤ 2 * kk := by omega
          set m₁ : ℕ := 2 * kk - 1 with hm₁_def
          have hm₁_succ_eq : m₁ + 1 = 2 * kk := by omega
          have hm₁_succ_succ_eq : m₁ + 2 = 2 * kk + 1 := by omega
          have h_chart_H_m1_plus_1_u :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) (m₁ + 1) 2
                ((H1ComplToLp (I := I) (M := M) g u_h :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            rw [hm₁_succ_eq]; exact h_u_kk
          have h_chart_H_m1_RHS :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) m₁ 2
                ((laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g 1 hu_h_2⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            have h_eq_preimage :
                (laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g 1 hu_h_2⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =
                (laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g kk hu_h⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
              congr 1
            rw [h_eq_preimage]
            exact DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart.le_of_le
              (by omega : m₁ ≤ 2 * kk) h_preimage_2kk
          have h_succ_jump_1 :
              ∀ α : M, DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
                (d := Module.finrank ℝ E) (m₁ + 2) 2
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
                  (I := I) (M := M) (chartAtlasPOU I M) α
                  ((H1ComplToLp (I := I) (M := M) g u_h :
                    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                  (I := I) (M := M) α) := by
            intro α
            exact chartPushed_memWkp_succ_jump (I := I) (M := M) g α m₁ hu_h_2
              h_chart_H_m1_plus_1_u h_chart_H_m1_RHS
          have h_chart_H_2kk_plus_1_u :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) (2 * kk + 1) 2
                ((H1ComplToLp (I := I) (M := M) g u_h :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            intro α
            have := h_succ_jump_1 α
            rw [hm₁_succ_succ_eq] at this
            exact this
          set m₂ : ℕ := 2 * kk with hm₂_def
          have hm₂_succ_eq : m₂ + 1 = 2 * kk + 1 := rfl
          have hm₂_succ_succ_eq : m₂ + 2 = 2 * (kk + 1) := by ring
          have h_chart_H_m2_plus_1_u :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) (m₂ + 1) 2
                ((H1ComplToLp (I := I) (M := M) g u_h :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            rw [hm₂_succ_eq]; exact h_chart_H_2kk_plus_1_u
          have h_chart_H_m2_RHS :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) m₂ 2
                ((laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g 1 hu_h_2⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            have h_eq_preimage :
                (laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g 1 hu_h_2⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =
                (laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g kk hu_h⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
              congr 1
            rw [h_eq_preimage, hm₂_def]
            exact h_preimage_2kk
          have h_succ_jump_2 :
              ∀ α : M, DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
                (d := Module.finrank ℝ E) (m₂ + 2) 2
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
                  (I := I) (M := M) (chartAtlasPOU I M) α
                  ((H1ComplToLp (I := I) (M := M) g u_h :
                    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                  (I := I) (M := M) α) := by
            intro α
            exact chartPushed_memWkp_succ_jump (I := I) (M := M) g α m₂ hu_h_2
              h_chart_H_m2_plus_1_u h_chart_H_m2_RHS
          intro α
          have := h_succ_jump_2 α
          rw [hm₂_succ_succ_eq] at this
          change DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) (2 * (k' + 2 + 1)) 2 _ _
          have h_arith : 2 * (kk + 1) = 2 * (k' + 2 + 1) := by
            rw [hkk_def]
          rw [← h_arith]
          exact this

theorem chartPushed_memWkp_two_k_of_laplacianDomainPow
    (g : SmoothRiemannianMetric I M) (α : M) (k : ℕ)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g k) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (2 * k) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
  memWkpChart_two_k_of_laplacianDomainPow (I := I) (M := M) g k hu_h α

theorem laplacianDomainPow_memWkpChart_two_k
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g k) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) (2 * k) 2
      ((H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart
      (I := I) (M := M) (2 * k) 2
      ((H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) < ⊤ := by
  have h_mem := memWkpChart_two_k_of_laplacianDomainPow
    (I := I) (M := M) g k hu_h
  refine ⟨h_mem, ?_⟩
  exact DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart_lt_top_of_memWkpChart
    (I := I) (M := M) (k := 2 * k) (p := 2) (by norm_num) h_mem

theorem memWkpChart_preimage_of_laplacianDomainPow_succ
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g (k + 1)) :
    MemWkpChart (I := I) (M := M) (2 * k) 2
      ((laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g k hu_h⟩ :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  by_cases hk : k = 0
  · subst k
    simpa only [Nat.mul_zero] using memWkpChart_zero_of_lp (I := I) (M := M) g
      (laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 0 hu_h⟩)
  · obtain ⟨v_h, hv_mem, hv_eq⟩ :=
      laplacianDomainPow_succ_exists_resolvent_preimage
        (I := I) (M := M) g (Nat.one_le_iff_ne_zero.mpr hk) hu_h
    rw [← hv_eq]
    exact memWkpChart_two_k_of_laplacianDomainPow (I := I) (M := M) g k hv_mem

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Powers/Regularity.lean ======
