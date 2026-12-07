-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/HigherOrderAssembly.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/SecondOrderRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.VariationalData
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.DerivedData
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.Support

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/HigherOrderAssembly.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.TwiceDerivedChartBilinearH1ComplData
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fin_cons_last_succ
    {a : Fin (Module.finrank ℝ E)} {m : ℕ}
    (dirs : Fin (m + 1) → Fin (Module.finrank ℝ E)) :
    (Fin.cons a dirs : Fin (m + 2) → Fin (Module.finrank ℝ E))
        (Fin.last (m + 1)) = dirs (Fin.last m) := by
  have h : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := by
    ext; simp [Fin.last]
  rw [h, Fin.cons_succ]

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fin_initial_cons
    {a : Fin (Module.finrank ℝ E)} {m : ℕ}
    (dirs : Fin (m + 1) → Fin (Module.finrank ℝ E)) :
    Fin.init (Fin.cons a dirs : Fin (m + 2) → Fin (Module.finrank ℝ E)) =
      Fin.cons a (Fin.init dirs) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [Fin.init]
  · intro k
    simp [Fin.init, Fin.cons_succ]

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_cons_eq_chosenWeakPartial_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∀ (m : ℕ) (dirs : Fin m → Fin (Module.finrank ℝ E))
      (a : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) →
      eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a dirs)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m dirs)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro m
  induction m with
  | zero =>
      intro dirs a _h_parent
      have h_lhs_eq :
          eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ 1 (Fin.cons a dirs) =
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ 0 dirs)
              (chartTargetEuclid (I := I) (M := M) α) := by
        rw [eigenvectorChartIteratedPartial_succ]
        have h_last : (Fin.cons a dirs : Fin 1 → _) (Fin.last 0) = a := rfl
        have h_initial : Fin.init (Fin.cons a dirs : Fin 1 → _) = dirs := by
          funext k; exact (k.elim0)
        rw [h_last, h_initial]
      exact Filter.EventuallyEq.of_eq h_lhs_eq
  | succ m ih =>
      intro dirs a h_parent
      classical
      set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
      have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_last : (Fin.cons a dirs : Fin (m + 2) → Fin (Module.finrank ℝ E))
          (Fin.last (m + 1)) = dirs (Fin.last m) := fin_cons_last_succ dirs
      have h_initial : Fin.init (Fin.cons a dirs :
          Fin (m + 2) → Fin (Module.finrank ℝ E)) = Fin.cons a (Fin.init dirs) :=
        fin_initial_cons dirs
      have h_lhs_unfold :
          eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 2) (Fin.cons a dirs) =
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init dirs))) Ω := by
        rw [eigenvectorChartIteratedPartial_succ, h_last, h_initial]
      have h_dirs_unfold :
          eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) dirs =
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ m (Fin.init dirs)) Ω := by
        rw [eigenvectorChartIteratedPartial_succ]
      have h_parent_for_ih :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) (m + 1) 2
            (eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            Ω :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.le_of_le
          (by omega) h_parent
      have h_ih := ih (Fin.init dirs) a h_parent_for_ih
      have h_propagate :
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init dirs))) Ω
            =ᵐ[(volume : Measure EuclN).restrict Ω]
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
            (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ m (Fin.init dirs)) Ω) Ω :=
        chosenWeakPartialOrZero_ae_congr (d := Module.finrank ℝ E)
          (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ih (dirs (Fin.last m))
      have h_inner_memWkp_2_2 :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) 2 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m (Fin.init dirs)) Ω := by
        have h_parent_2_m :
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) (2 + m) 2
              (eigenvectorChartComponentFun (I := I) (M := M)
                g r s i α P₀) Ω := by
          have h_eq : (2 : ℕ) + m = m + 2 := by ring
          rw [h_eq]; exact h_parent
        exact eigenvectorChartIteratedPartial_memWkp_of_memWkp
          (I := I) (M := M) g r s i α P₀ m 2 h_parent_2_m (Fin.init dirs)
      have h_swap :=
        chosenWeakPartialOrZero_swap_ae_of_memWkp_two
          hΩ_open h_inner_memWkp_2_2 a (dirs (Fin.last m))
      have h_final :
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
              (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ m (Fin.init dirs)) Ω) Ω =
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) dirs) Ω := by
        rw [← h_dirs_unfold]
      calc eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 2) (Fin.cons a dirs)
          = chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init dirs))) Ω :=
            h_lhs_unfold
        _ =ᵐ[(volume : Measure EuclN).restrict Ω]
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
              (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ m (Fin.init dirs)) Ω) Ω := h_propagate
        _ =ᵐ[(volume : Measure EuclN).restrict Ω]
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
              (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ m (Fin.init dirs)) Ω) Ω := h_swap
        _ = chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) dirs) Ω := h_final

omit [CompleteSpace E] in
private theorem eigenvectorIteratedPartial_memWkp_of_chartH_at_all_indices
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∀ (m : ℕ) (j : ℕ) (dirs : Fin j → Fin (Module.finrank ℝ E)),
      (∀ idx_all : Fin j → Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j idx_all)
          (chartTargetEuclid (I := I) (M := M) α)) →
      (∀ idx_next : Fin (j + 1) → Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (m + 1) 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (j + 1) idx_next)
          (chartTargetEuclid (I := I) (M := M) α)) →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 2) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j dirs)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro m j dirs h_w1p_j h_memWkp_succ
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_succ]
  refine ⟨?_, fun a => ?_⟩
  · have h := h_w1p_j dirs
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p] at h
    exact h
  · have h_succ_eq :
        eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (j + 1) (Fin.snoc dirs a) =
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ j dirs)
            (chartTargetEuclid (I := I) (M := M) α) := by
      rw [eigenvectorChartIteratedPartial_succ]
      have h_last : (Fin.snoc dirs a :
          Fin (j + 1) → Fin (Module.finrank ℝ E)) (Fin.last j) = a :=
        Fin.snoc_last _ _
      have h_initial : Fin.init (Fin.snoc dirs a :
          Fin (j + 1) → Fin (Module.finrank ℝ E)) = dirs := Fin.init_snoc _ _
      rw [h_last, h_initial]
    have h_next := h_memWkp_succ (Fin.snoc dirs a)
    rw [h_succ_eq] at h_next
    exact h_next

omit [CompleteSpace E] in
theorem eigenvectorChartComponent_memWkp_m_plus_two_of_iterated
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ)
    (h_intermediate_w1p :
      ∀ (j : ℕ), j ≤ m → ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j idx)
          (chartTargetEuclid (I := I) (M := M) α))
    (h_top_memWkp_two :
      ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 2 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m idx)
          (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 2) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_general : ∀ (gap : ℕ) (j : ℕ), j + gap = m →
      ∀ (dirs : Fin j → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (gap + 2) 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j dirs)
          (chartTargetEuclid (I := I) (M := M) α) := by
    intro gap
    induction gap with
    | zero =>
        intro j hj dirs
        subst hj
        simpa using h_top_memWkp_two dirs
    | succ gap ih =>
        intro j hj dirs
        have h_engine :=
          eigenvectorIteratedPartial_memWkp_of_chartH_at_all_indices
            (I := I) (M := M) g r s i α P₀ (gap + 1) j dirs
        have hj_le : j ≤ m := by omega
        have h_w1p : ∀ idx_all : Fin j → Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) 1 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ j idx_all)
              (chartTargetEuclid (I := I) (M := M) α) :=
          fun idx_all => h_intermediate_w1p j hj_le idx_all
        have h_succ : ∀ idx_next : Fin (j + 1) → Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) ((gap + 1) + 1) 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (j + 1) idx_next)
              (chartTargetEuclid (I := I) (M := M) α) := by
          intro idx_next
          have h_ih := ih (j + 1) (by omega) idx_next
          have h_eq : (gap + 1) + 1 = gap + 2 := by ring
          rw [h_eq]
          exact h_ih
        exact h_engine h_w1p h_succ
  have h_final := h_general m 0 (by omega) Fin.elim0
  rw [eigenvectorChartIteratedPartial_zero] at h_final
  exact h_final

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/HigherOrderAssembly.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/SecondOrderRegularity.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def eigenvectorIteratedChartBilinearH1ComplData
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) {m : ℕ}
    (D_m : EigenvectorIteratedTensorChartBilinearData (I := I) (M := M)
      g r s i α P₀ m)
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α)) :
    ChartBilinearH1ComplData (I := I) (M := M) g α where
  uChart :=
    eigenvectorChartIteratedPartial (I := I) (M := M)
      g r s i α P₀ m D_m.directions
  fChart := D_m.diffChartForcing
  weakPartial := fun j =>
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m D_m.directions)
      (chartTargetEuclid (I := I) (M := M) α)
  u_chart_memLp_weighted := by
      set K : Set EuclN := chartPouKernel (I := I) (M := M) α with hK_def
      have hK_compact : IsCompact K :=
        chartPouKernel_isCompact (I := I) (M := M) α
      have hK_meas : MeasurableSet K :=
        chartPouKernel_measurableSet (I := I) (M := M) α
      have hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
        chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
      have h_plain : MemLp (eigenvectorChartIteratedPartial
          (I := I) (M := M)
          g r s i α P₀ m D_m.directions) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)) :=
        eigenvectorChartIteratedPartial_memLp_volume
          (I := I) (M := M) g r s i α P₀ m D_m.directions
      have h_off : ∀ᵐ y ∂((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)),
          y ∉ K → eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m D_m.directions y = 0 := by
        have h_ae := eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ m D_m.directions
        have hΩ_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
          (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
        have hV_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α \ K) :=
          (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet.diff hK_meas
        rw [ae_restrict_iff' hΩ_meas]
        rw [Filter.EventuallyEq, ae_restrict_iff' hV_meas] at h_ae
        filter_upwards [h_ae] with y hy
        intro hy_chart hy_off
        exact hy ⟨hy_chart, hy_off⟩
      exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
        (I := I) (M := M) g α hK_compact hK_meas hK_in h_off h_plain
  f_chart_memLp_weighted := D_m.fChartEffective_memLp_weighted
  weak_partial_locally_memLp := by
      intro j K hK_compact hK_in
      have h_parent' :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) (1 + m) 2
            (eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α) := by
        rw [Nat.add_comm 1 m]
        exact h_parent
      have h_memWkp_one :=
        eigenvectorChartIteratedPartial_memWkp_of_memWkp
          (I := I) (M := M) g r s i α P₀ m 1 h_parent' D_m.directions
      rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
        at h_memWkp_one
      have h_chosen_memLp :=
        chosenWeakPartialOrZero_memLp_of_mem h_memWkp_one j
      have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
      have h_eq : ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)).restrict K =
          (volume : Measure EuclN).restrict K := by
        rw [Measure.restrict_restrict hK_meas]
        congr 1
        exact Set.inter_eq_self_of_subset_left hK_in
      rw [← h_eq]
      exact h_chosen_memLp.restrict K
  weak_partial_isWeakPartial := by
      intro j
      have h_parent' :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) (1 + m) 2
            (eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α) := by
        rw [Nat.add_comm 1 m]
        exact h_parent
      have h_memWkp_one :=
        eigenvectorChartIteratedPartial_memWkp_of_memWkp
          (I := I) (M := M) g r s i α P₀ m 1 h_parent' D_m.directions
      rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
        at h_memWkp_one
      exact chosenWeakPartialOrZero_isWeakPartial_of_mem h_memWkp_one j
  variational_identity := by
      classical
      intro ψ hψ hψ_cs hψ_support
      have h_in := D_m.m_diff_variational_identity ψ hψ hψ_cs hψ_support
      set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
      have h_schwarz : ∀ a : Fin (Module.finrank ℝ E),
          eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a D_m.directions)
            =ᵐ[(volume : Measure EuclN).restrict Ω]
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m D_m.directions) Ω := fun a =>
        eigenvectorChartIteratedPartial_cons_eq_chosenWeakPartial_ae
          (I := I) (M := M) g r s i α P₀ m D_m.directions a h_parent
      have h_principal_eq :
          (∫ y in Ω,
            (∑ a : Fin (Module.finrank ℝ E),
              ∑ b : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α a b y *
                  eigenvectorChartIteratedPartial (I := I) (M := M)
                    g r s i α P₀ (m + 1)
                    (Fin.cons a D_m.directions) y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single b 1))
            ∂(volume : Measure EuclN)) =
          ∫ y in Ω,
            (∑ a : Fin (Module.finrank ℝ E),
              ∑ b : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α a b y *
                  chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
                    (eigenvectorChartIteratedPartial (I := I) (M := M)
                      g r s i α P₀ m D_m.directions) Ω y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single b 1))
            ∂(volume : Measure EuclN) := by
        refine MeasureTheory.integral_congr_ae ?_
        have h_combined : ∀ᵐ y ∂((volume : Measure EuclN).restrict Ω),
            ∀ a : Fin (Module.finrank ℝ E),
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1)
                (Fin.cons a D_m.directions) y =
              chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ m D_m.directions) Ω y := by
          rw [ae_all_iff]
          intro a
          filter_upwards [h_schwarz a] with y hy
          exact hy
        filter_upwards [h_combined] with y hy
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [hy a]
      rw [h_principal_eq] at h_in
      exact h_in

def EigenvectorIteratedTensorChartBilinearData.toTensorChartBilinearH1ComplData
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) {m : ℕ}
    (D_m : EigenvectorIteratedTensorChartBilinearData (I := I) (M := M)
      g r s i α P₀ m)
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α)) :
    TensorChartBilinearH1ComplData (I := I) (M := M) g r s α P₀ where
  toChartData :=
    eigenvectorIteratedChartBilinearH1ComplData
      (I := I) (M := M) g r s i α P₀ D_m h_parent

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) {m : ℕ}
    (directions : Fin m → Fin (Module.finrank ℝ E))
    (D_m : EigenvectorIteratedTensorChartBilinearData (I := I) (M := M)
      g r s i α P₀ m)
    (h_dir : D_m.directions = directions)
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m directions)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set D : TensorChartBilinearH1ComplData (I := I) (M := M) g r s α P₀ :=
    EigenvectorIteratedTensorChartBilinearData.toTensorChartBilinearH1ComplData
      (I := I) (M := M) g r s i α P₀ D_m h_parent
    with hD_def
  have hD_u_chart : D.uChart =
      eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m D_m.directions := rfl
  set K : Set EuclN := chartPouKernel (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K := chartPouKernel_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet K :=
    chartPouKernel_measurableSet (I := I) (M := M) α
  have hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨R_α, hR_α_pos, hR_α_subset⟩ :=
    hK_compact.exists_cthickening_subset_open h_chart_open hK_in
  set Ω'' : Set EuclN := Metric.thickening (R_α / 2) K with hΩ''_def
  have hΩ''_open : IsOpen Ω'' := Metric.isOpen_thickening
  have h_half_pos : 0 < R_α / 2 := by positivity
  have hK_in_Ω'' : K ⊆ Ω'' := Metric.self_subset_thickening h_half_pos K
  have h_closureΩ''_sub : closure Ω'' ⊆ Metric.cthickening (R_α / 2) K :=
    closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_half_in_chart : Metric.cthickening (R_α / 2) K ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (R_α / 2) ≤ R_α := by linarith
    exact (Metric.cthickening_mono hle K).trans hR_α_subset
  have h_closureΩ''_in_chart :
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ''_sub.trans h_cthick_half_in_chart
  have hΩ''_compact_closure : IsCompact (closure Ω'') :=
    hK_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ''_sub
  set R₀ : ℝ := R_α / 4 with hR₀_def
  have hR₀_pos : 0 < R₀ := by positivity
  have h_room : Metric.cthickening R₀ (closure Ω'') ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have h1 : Metric.cthickening R₀ (closure Ω'') ⊆
        Metric.cthickening R₀ (Metric.cthickening (R_α / 2) K) :=
      Metric.cthickening_subset_of_subset _ h_closureΩ''_sub
    have h2 : Metric.cthickening R₀ (Metric.cthickening (R_α / 2) K) ⊆
        Metric.cthickening (R₀ + R_α / 2) K := by
      apply Metric.cthickening_cthickening_subset
      · positivity
      · positivity
    have h3 : Metric.cthickening (R₀ + R_α / 2) K ⊆
        Metric.cthickening R_α K := by
      have hle : R₀ + R_α / 2 ≤ R_α := by rw [hR₀_def]; linarith
      exact Metric.cthickening_mono hle K
    exact ((h1.trans h2).trans h3).trans hR_α_subset
  obtain ⟨h_uChart_memW1p, h_wp_memW1p⟩ :=
    tensorChartBilinear_chartComponent_and_weakPartials_memW1p
      (g := g) (r := r) (s := s) (α := α) (P₀ := P₀) D
      hΩ''_open hΩ''_compact_closure hR₀_pos h_room
  have h_uChart_memWkp_two_Ω'' :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 D.uChart Ω'' := by
    refine ⟨h_uChart_memW1p, fun j => ?_⟩
    have hΩ''_in_chart : Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
      fun y hy => h_closureΩ''_in_chart (subset_closure hy)
    have h_dwp_weak_uChart_Ω'' : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) j (D.weakPartial j) D.uChart Ω'' :=
      DeGiorgi.HasWeakPartialDeriv.restrict hΩ''_open hΩ''_in_chart
        (D.weak_partial_isWeakPartial j)
    have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) j
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'') D.uChart Ω'' :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
        h_uChart_memW1p j
    have h_chosen_local : MeasureTheory.LocallyIntegrable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'') ((volume : Measure EuclN).restrict Ω'') :=
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_uChart_memW1p j).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_dwp_local : MeasureTheory.LocallyIntegrable (D.weakPartial j)
        ((volume : Measure EuclN).restrict Ω'') :=
      (h_wp_memW1p j).1.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_ae :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'' =ᵐ[(volume : Measure EuclN).restrict Ω'']
            D.weakPartial j :=
      DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial
        h_dwp_weak_uChart_Ω'' h_chosen_local h_dwp_local
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
      hΩ''_open h_ae.symm).mp (h_wp_memW1p j)
  rw [hD_u_chart] at h_uChart_memWkp_two_Ω''
  have h_ae_zero : eigenvectorChartIteratedPartial (I := I) (M := M)
      g r s i α P₀ m D_m.directions
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \ K)] 0 :=
    eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m D_m.directions
  have h_global :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m D_m.directions)
        (chartTargetEuclid (I := I) (M := M) α) :=
    MemWkp_of_memWkp_precompact_of_ae_zero_off_compact
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      h_chart_open hΩ''_open hK_compact hK_in_Ω'' h_closureΩ''_in_chart
      h_ae_zero h_uChart_memWkp_two_Ω''
  rw [h_dir] at h_global
  exact h_global

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/SecondOrderRegularity.lean ======
