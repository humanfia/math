-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/WithBoundary/Euclidean/Morrey.lean, DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/Subcritical.lean, DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/IteratedTower.lean, DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/EvenReflectionExtension.lean, DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/MorreyManifold.lean, DifferentialGeometry/Analysis/Sobolev/WithBoundary/Intrinsic/Algebra.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic
import Submission.DG.Analysis.Sobolev.WithBoundary.Chart.Defs
import Submission.DG.Analysis.Sobolev.Manifold.Embedding.Subcritical
import Submission.DG.Analysis.Integration.Measure.Family.Basic
import Submission.DG.Analysis.Sobolev.Manifold.Embedding.Iterated
import Submission.DG.Analysis.Sobolev.Manifold.Morrey.Basic
import Submission.DG.External.DeGiorgi.SobolevSpace.Witnesses
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuant

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Euclidean/Morrey.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace EuclideanMorrey

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem ball_inter_closedHalfSpace_subset_ball
    {x₀ : E} {r : ℝ} :
    Metric.ball x₀ r ∩
        DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace ⊆
      Metric.ball x₀ r :=
  inter_subset_left

theorem ball_inter_closedHalfSpace_subset_closedHalfSpace
    {x₀ : E} {r : ℝ} :
    Metric.ball x₀ r ∩
        DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace :=
  inter_subset_right

theorem smooth_morrey_pair_bound_halfSpace
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {x y : E},
        x ∈ Metric.ball x₀ (R / 2) ∩
            DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace →
        y ∈ Metric.ball x₀ (R / 2) ∩
            DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace →
          ‖u x - u y‖ ≤ C * (dist x y) ^ (1 - (d : ℝ) / p) *
            (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball x₀ R))).toReal := by
  obtain ⟨C, hC_nn, hbound⟩ := smooth_morrey_pair_bound (d := d) hp hR hu
  refine ⟨C, hC_nn, ?_⟩
  intro x y hx hy
  exact hbound (ball_inter_closedHalfSpace_subset_ball hx)
    (ball_inter_closedHalfSpace_subset_ball hy)

theorem smooth_morrey_sup_bound_halfSpace
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.ball x₀ (R / 2) ∩
            DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace,
        ‖u x‖ ≤ C * (
          (eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal +
          (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal) := by
  obtain ⟨C, hC_nn, hbound⟩ := smooth_morrey_sup_bound (d := d) hp hR hu
  refine ⟨C, hC_nn, ?_⟩
  intro x hx
  exact hbound x (ball_inter_closedHalfSpace_subset_ball hx)

theorem smooth_morrey_holder_modulus_halfSpace
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {x y : E},
        x ∈ Metric.ball x₀ (R / 2) ∩
            DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace →
        y ∈ Metric.ball x₀ (R / 2) ∩
            DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace →
          ‖u x - u y‖ ≤ C * (dist x y) ^ (1 - (d : ℝ) / p) := by
  obtain ⟨C, hC_nn, hbound⟩ := smooth_morrey_holder_modulus (d := d) hp hR hu
  refine ⟨C, hC_nn, ?_⟩
  intro x y hx hy
  exact hbound (ball_inter_closedHalfSpace_subset_ball hx)
    (ball_inter_closedHalfSpace_subset_ball hy)

theorem smooth_morrey_pair_bound_uniform_halfSpace
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u →
        ∀ {x y : E},
          x ∈ Metric.ball x₀ (R / 2) ∩
              DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace →
          y ∈ Metric.ball x₀ (R / 2) ∩
              DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace →
            ‖u x - u y‖ ≤ C * (dist x y) ^ (1 - (d : ℝ) / p) *
              (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
                (volume.restrict (Metric.ball x₀ R))).toReal := by
  obtain ⟨C, hC_nn, hbound⟩ := smooth_morrey_pair_bound_uniform (d := d) hp hR
  refine ⟨C, hC_nn, ?_⟩
  intro u hu x y hx hy
  exact hbound hu (ball_inter_closedHalfSpace_subset_ball hx)
    (ball_inter_closedHalfSpace_subset_ball hy)

theorem smooth_morrey_sup_bound_uniform_halfSpace
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u →
        ∀ x ∈ Metric.ball x₀ (R / 2) ∩
              DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace,
          ‖u x‖ ≤ C *
            ((eLpNorm u (ENNReal.ofReal p)
                (volume.restrict (Metric.ball x₀ R))).toReal +
             (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
                (volume.restrict (Metric.ball x₀ R))).toReal) := by
  obtain ⟨C, hC_nn, hbound⟩ := smooth_morrey_sup_bound_uniform (d := d) hp hR
  refine ⟨C, hC_nn, ?_⟩
  intro u hu x hx
  exact hbound hu x (ball_inter_closedHalfSpace_subset_ball hx)

theorem ball_subset_openHalfSpace_of_dist_pos
    {x₀ : E} {R : ℝ}
    (hx₀ : R ≤ x₀ 0) :
    Metric.ball x₀ R ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h_proj : |y 0 - x₀ 0| ≤ ‖y - x₀‖ := by
    have h_eq : |y 0 - x₀ 0| = |(y - x₀) 0| := by
      simp [PiLp.sub_apply]
    rw [h_eq]
    have h_eval :
        |(y - x₀) 0| = ‖(y - x₀) 0‖ := by
      rw [Real.norm_eq_abs]
    rw [h_eval]
    exact PiLp.norm_apply_le (y - x₀) 0
  change (0 : ℝ) < y 0
  have h_y0_ge : x₀ 0 - ‖y - x₀‖ ≤ y 0 := by
    have := abs_le.mp h_proj
    linarith [this.1]
  linarith

theorem ball_inter_closedHalfSpace_eq_ball_of_dist_pos
    {x₀ : E} {R : ℝ}
    (hx₀ : R ≤ x₀ 0) :
    Metric.ball x₀ R ∩
        DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace =
      Metric.ball x₀ R := by
  apply Set.Subset.antisymm inter_subset_left
  intro y hy
  refine ⟨hy, ?_⟩
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace_subset_closedHalfSpace
    (ball_subset_openHalfSpace_of_dist_pos hx₀ hy)

theorem ball_subset_interiorHalfSpace_of_dist_pos
    {x₀ : E} {R : ℝ}
    (hx₀ : R ≤ x₀ 0)
    {Ω : Set E}
    (h_ball_sub : Metric.ball x₀ R ⊆ Ω) :
    Metric.ball x₀ R ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω := by
  intro y hy
  refine ⟨h_ball_sub hy, ?_⟩
  exact ball_subset_openHalfSpace_of_dist_pos hx₀ hy

theorem morrey_holder_representative_halfSpace_interior
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hx₀ : R ≤ x₀ 0)
    {Ω : Set E}
    (hΩ : DifferentialGeometry.Analysis.Sobolev.Euclidean.IsHalfSpaceRelOpen Ω)
    (h_ball_sub : Metric.ball x₀ R ⊆ Ω)
    {u : E → ℝ}
    (hu : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
        (d := d) 1 (ENNReal.ofReal p) u Ω) :
    ∃ (ũ : E → ℝ) (C : ℝ) (G : ℝ),
      Continuous ũ ∧ 0 ≤ C ∧ 0 ≤ G ∧
      (∀ᵐ z ∂(volume.restrict (Metric.ball x₀ (R / 4))), ũ z = u z) ∧
      (∀ x ∈ Metric.ball x₀ (R / 4) ∩
            DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace,
       ∀ y ∈ Metric.ball x₀ (R / 4) ∩
            DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace,
        ‖ũ x - ũ y‖ ≤ C * (dist x y) ^ (1 - (d : ℝ) / p) * G) := by
  classical
  have _ := hΩ
  have h_ball_sub_int :
      Metric.ball x₀ R ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω :=
    ball_subset_interiorHalfSpace_of_dist_pos hx₀ h_ball_sub
  have h_memW1p :
      DeGiorgi.MemW1p (ENNReal.ofReal p) u
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) := by
    have h_unfold : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := d) 1 (ENNReal.ofReal p) u
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :=
      hu
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p).mp h_unfold
  let hw_int : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) u
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :=
    h_memW1p.someWitness
  have h_ball_open : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  let hw_ball : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) u (Metric.ball x₀ R) :=
    DeGiorgi.MemW1pWitness.restrict h_ball_open h_ball_sub_int hw_int
  obtain ⟨ũ, CHolder, hũ_cont, hC_nn, h_ae, h_holder⟩ :=
    morrey_holder_representative (d := d) hp hR hw_ball
  set G : ℝ := (eLpNorm (fun z => ‖hw_ball.weakGrad z‖) (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x₀ R))).toReal with hG_def
  have hG_nn : 0 ≤ G := ENNReal.toReal_nonneg
  refine ⟨ũ, CHolder, G, hũ_cont, hC_nn, hG_nn, h_ae, ?_⟩
  intro x hx y hy
  exact h_holder x hx.1 y hy.1

theorem morrey_sup_bound_halfSpace_interior
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hx₀ : R ≤ x₀ 0)
    {Ω : Set E}
    (hΩ : DifferentialGeometry.Analysis.Sobolev.Euclidean.IsHalfSpaceRelOpen Ω)
    (h_ball_sub : Metric.ball x₀ R ⊆ Ω)
    {u : E → ℝ}
    (hu : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
        (d := d) 1 (ENNReal.ofReal p) u Ω) :
    ∃ (ũ : E → ℝ) (C : ℝ) (Nu G : ℝ),
      Continuous ũ ∧ 0 ≤ C ∧ 0 ≤ Nu ∧ 0 ≤ G ∧
      (∀ᵐ z ∂(volume.restrict (Metric.ball x₀ (R / 4))), ũ z = u z) ∧
      (∀ x ∈ Metric.ball x₀ (R / 4) ∩
            DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace,
        ‖ũ x‖ ≤ C * (Nu + G)) := by
  classical
  have _ := hΩ
  have h_ball_sub_int :
      Metric.ball x₀ R ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω :=
    ball_subset_interiorHalfSpace_of_dist_pos hx₀ h_ball_sub
  have h_memW1p :
      DeGiorgi.MemW1p (ENNReal.ofReal p) u
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) := by
    have h_unfold : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := d) 1 (ENNReal.ofReal p) u
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :=
      hu
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p).mp h_unfold
  let hw_int : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) u
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :=
    h_memW1p.someWitness
  have h_ball_open : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  let hw_ball : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) u (Metric.ball x₀ R) :=
    DeGiorgi.MemW1pWitness.restrict h_ball_open h_ball_sub_int hw_int
  obtain ⟨ũ, CSup, hũ_cont, hC_nn, h_ae, h_sup⟩ :=
    morrey_sup_bound (d := d) hp hR hw_ball
  set Nu : ℝ := (eLpNorm u (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x₀ R))).toReal with hNu_def
  set G : ℝ := (eLpNorm (fun z => ‖hw_ball.weakGrad z‖) (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x₀ R))).toReal with hG_def
  have hNu_nn : 0 ≤ Nu := ENNReal.toReal_nonneg
  have hG_nn : 0 ≤ G := ENNReal.toReal_nonneg
  refine ⟨ũ, CSup, Nu, G, hũ_cont, hC_nn, hNu_nn, hG_nn, h_ae, ?_⟩
  intro x hx
  have h_u_finite : eLpNorm u (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) ≠ ⊤ := hw_ball.memLp.eLpNorm_ne_top
  have h_grad_finite : eLpNorm (fun z => ‖hw_ball.weakGrad z‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) ≠ ⊤ :=
    hw_ball.weakGrad_norm_memLp.eLpNorm_ne_top
  have h_sum_eq : (eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)) +
        eLpNorm (fun z => ‖hw_ball.weakGrad z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal = Nu + G :=
    ENNReal.toReal_add h_u_finite h_grad_finite
  have h_initial := h_sup x hx.1
  rw [h_sum_eq] at h_initial
  exact h_initial

end EuclideanMorrey
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Euclidean/Morrey.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/Subcritical.lean ======
section



noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]

local notation "EuN" => EuclideanSpace ℝ (Fin n)

theorem wkpNormHalfSpace_eq_wkpNorm_interiorHalfSpace
    (k : ℕ) (p : ℝ≥0∞) (u : EuN → ℝ) (Ω : Set EuN) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) k p u Ω =
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := n) k p u
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :=
  rfl

theorem memWkpHalfSpace_iff_memWkp_interiorHalfSpace
    (k : ℕ) (p : ℝ≥0∞) (u : EuN → ℝ) (Ω : Set EuN) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
        (d := n) k p u Ω ↔
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := n) k p u
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :=
  Iff.rfl

theorem eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) {Ω : Set EuN}
    (hΩ : DifferentialGeometry.Analysis.Sobolev.Euclidean.IsHalfSpaceRelOpen
      (d := n) Ω)
    {f : EuN → ℝ}
    (hf : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
      (d := n) 1 (ENNReal.ofReal p) f Ω)
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :
    eLpNorm f
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω)) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p) f Ω := by
  have hΩ_int_open :
      IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (d := n) Ω) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ
  have h_main :=
    Analysis.Sobolev.Chart.EuclideanSubcritical.eLpNorm_p_star_le_const_mul_wkpNorm_of_memWkp
      (d := n) hp_one hp_dim hΩ_int_open hf hf_compact hf_support
  exact h_main

theorem eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) {Ω : Set EuN}
    (hΩ : DifferentialGeometry.Analysis.Sobolev.Euclidean.IsHalfSpaceRelOpen
      (d := n) Ω)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :
    eLpNorm f
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω)) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p) f Ω := by
  have hΩ_int_open :
      IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (d := n) Ω) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ
  have hp_pos : 0 < p := by linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  have hf_mem :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
        (d := n) 1 (ENNReal.ofReal p) f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := n) hΩ_int_open hf_smooth hf_compact hf_support hp_enn_one 1
  exact eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    (n := n) hp_one hp_dim hΩ hf_mem hf_compact hf_support

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem interiorHalfSpace_chartTargetEuclid_eq (α : M) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α) =
      (extChartAt (modelWithCornersEuclideanHalfSpace n) α).target ∩
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := by
  unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
  unfold chartTargetEuclid
  rfl

omit [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] in
theorem interiorHalfSpace_chartTargetEuclid_isOpen (α : M) :
    IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α)) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
    (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)

omit [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] in
theorem chartTargetEuclid_eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) (α : M)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    eLpNorm f
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p) f
          (chartTargetEuclid (n := n) (M := M) α) :=
  eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    (n := n) hp_one hp_dim
    (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    hf_smooth hf_compact hf_support

omit [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] in
theorem chartTargetEuclid_eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) (α : M)
    {f : EuN → ℝ}
    (hf : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
      (d := n) 1 (ENNReal.ofReal p) f
      (chartTargetEuclid (n := n) (M := M) α))
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    eLpNorm f
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p) f
          (chartTargetEuclid (n := n) (M := M) α) :=
  eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    (n := n) hp_one hp_dim
    (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    hf hf_compact hf_support

theorem chartPushed_eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    [T2Space M] [SigmaCompactSpace M]
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) (α : M)
    {u : M → ℝ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u))
    (hf_compact : HasCompactSupport
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u))
    (hf_support : tsupport
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    eLpNorm
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) := by
  exact chartTargetEuclid_eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    (n := n) (M := M) hp_one hp_dim α hf_smooth hf_compact hf_support

theorem chartPushed_eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpChart
    [T2Space M] [SigmaCompactSpace M]
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) (α : M)
    {u : M → ℝ}
    (hu : MemWkpChart (n := n) (M := M) 1 (ENNReal.ofReal p) u)
    (hf_compact : HasCompactSupport
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u))
    (hf_support : tsupport
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    eLpNorm
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) :=
  chartTargetEuclid_eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    (n := n) (M := M) hp_one hp_dim α (hu α) hf_compact hf_support

theorem chartPushed_sum_eLpNorm_p_star_smooth_le_const_mul_wkpNormChart
    [T2Space M] [SigmaCompactSpace M]
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ))
    {u : M → ℝ}
    (h_smooth : ∀ α : M,
      ContDiff ℝ (⊤ : ℕ∞)
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u))
    (h_compact : ∀ α : M,
      HasCompactSupport
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u))
    (h_support : ∀ α : M,
      tsupport
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    ∑' α : M,
      eLpNorm
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u := by
  classical
  set C : ℝ≥0∞ := ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) with hC_def
  have h_per : ∀ α : M,
      eLpNorm
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) ≤
        C *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
            (d := n) 1 (ENNReal.ofReal p)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)
            (chartTargetEuclid (n := n) (M := M) α) := fun α =>
    chartPushed_eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
      (n := n) (M := M) hp_one hp_dim α (h_smooth α) (h_compact α) (h_support α)
  have h_sum := ENNReal.tsum_le_tsum h_per
  have h_factor : ∑' α : M, C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) =
      C * wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u := by
    rw [ENNReal.tsum_mul_left]
    rfl
  rw [h_factor] at h_sum
  exact h_sum

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/Subcritical.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/IteratedTower.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

namespace EuclideanTowerStep

variable {d : ℕ} [NeZero d]

local notation "EuN" => EuclideanSpace ℝ (Fin d)

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Chart

abbrev pOne (d : ℕ) (p : ℝ) : ℝ := TowerStep.pOne d p

abbrev subcriticalConstant (k d : ℕ) [NeZero d] (p : ℝ) : ℝ :=
  TowerStep.subcriticalConstant k d p

lemma subcriticalConstant_nonneg (k : ℕ) (p : ℝ) :
    0 ≤ subcriticalConstant k d p :=
  TowerStep.subcriticalConstant_nonneg k d p

theorem MemWkpHalfSpace_subcritical_iterated
    (k : ℕ) {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (d : ℝ))
    {Ω : Set EuN} (hΩ : IsHalfSpaceRelOpen (d := d) Ω)
    {f : EuN → ℝ}
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆ interiorHalfSpace Ω)
    (hf : MemWkpHalfSpace (d := d) (k + 1) (ENNReal.ofReal p) f Ω) :
    MemWkpHalfSpace (d := d) k (ENNReal.ofReal (pOne d p)) f Ω ∧
      wkpNormHalfSpace (d := d) k (ENNReal.ofReal (pOne d p)) f Ω ≤
        ENNReal.ofReal (subcriticalConstant k d p) *
          wkpNormHalfSpace (d := d) (k + 1) (ENNReal.ofReal p) f Ω := by
  have hΩ_int_open : IsOpen (interiorHalfSpace (d := d) Ω) :=
    interiorHalfSpace_isOpen hΩ
  have hf' : MemWkp (d := d) (k + 1) (ENNReal.ofReal p) f
      (interiorHalfSpace Ω) := hf
  exact TowerStep.MemWkp_subcritical_iterated (d := d) k hp_one hp_dim
    hΩ_int_open hf_compact hf_support hf'

theorem MemWkpHalfSpace_succ_subcritical_step
    {k : ℕ} {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (d : ℝ))
    {Ω : Set EuN} (hΩ : IsHalfSpaceRelOpen (d := d) Ω)
    {f : EuN → ℝ}
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆ interiorHalfSpace Ω)
    (hf : MemWkpHalfSpace (d := d) (k + 1) (ENNReal.ofReal p) f Ω) :
    MemWkpHalfSpace (d := d) k
        (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) f Ω ∧
      ∃ C : ℝ, 0 ≤ C ∧
        wkpNormHalfSpace (d := d) k
            (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) f Ω ≤
          ENNReal.ofReal C *
            wkpNormHalfSpace (d := d) (k + 1) (ENNReal.ofReal p) f Ω := by
  obtain ⟨h_mem, h_norm⟩ :=
    MemWkpHalfSpace_subcritical_iterated (d := d) k hp_one hp_dim hΩ
      hf_compact hf_support hf
  have hpOne_eq : pOne d p = (d : ℝ) * p / ((d : ℝ) - p) := rfl
  refine ⟨?_, ?_⟩
  · rw [show (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) =
      ENNReal.ofReal (pOne d p) from by rw [hpOne_eq]]
    exact h_mem
  · refine ⟨subcriticalConstant k d p, subcriticalConstant_nonneg k p, ?_⟩
    rw [show (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) =
      ENNReal.ofReal (pOne d p) from by rw [hpOne_eq]]
    exact h_norm

end EuclideanTowerStep

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

theorem wkpNormChart_succ_subcritical_step_withBoundary_perChart
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ},
        (∀ α : M,
          HasCompactSupport
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)) →
        (∀ α : M,
          tsupport
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
          DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α)) →
        MemWkpChart (n := n) (M := M) (k + 1) (ENNReal.ofReal p) u →
          MemWkpChart (n := n) (M := M) k
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) u ∧
            wkpNormChart (n := n) (M := M) k
                (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) u ≤
              ENNReal.ofReal C *
                wkpNormChart (n := n) (M := M) (k + 1) (ENNReal.ofReal p) u := by
  classical
  set C : ℝ := EuclideanTowerStep.subcriticalConstant k n p with hC_def
  have hC_nn : 0 ≤ C :=
    EuclideanTowerStep.subcriticalConstant_nonneg (d := n) k p
  refine ⟨C, hC_nn, ?_⟩
  intro u h_compact h_support hu
  have h_per_chart : ∀ α : M,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
          (d := n) k (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) k (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) ≤
        ENNReal.ofReal C *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
            (d := n) (k + 1) (ENNReal.ofReal p)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)
            (chartTargetEuclid (n := n) (M := M) α) := by
    intro α
    have h_iter :=
      EuclideanTowerStep.MemWkpHalfSpace_subcritical_iterated (d := n) k
        hp_one hp_dim
        (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
        (h_compact α) (h_support α) (hu α)
    obtain ⟨h_mem_p1, h_norm_p1⟩ := h_iter
    have h_pOne_eq : EuclideanTowerStep.pOne n p =
        (n : ℝ) * p / ((n : ℝ) - p) := rfl
    refine ⟨?_, ?_⟩
    · rw [show ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) =
        ENNReal.ofReal (EuclideanTowerStep.pOne n p) from by rw [h_pOne_eq]]
      exact h_mem_p1
    · rw [show ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) =
        ENNReal.ofReal (EuclideanTowerStep.pOne n p) from by rw [h_pOne_eq]]
      exact h_norm_p1
  refine ⟨fun α => (h_per_chart α).1, ?_⟩
  unfold wkpNormChart
  rw [show ENNReal.ofReal C * ∑' α : M,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) (k + 1) (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) =
      ∑' α : M, ENNReal.ofReal C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) (k + 1) (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) from
    (ENNReal.tsum_mul_left).symm]
  exact ENNReal.tsum_le_tsum (fun α => (h_per_chart α).2)

theorem wkpNormChart_succ_subcritical_step_withBoundary_perChart_smooth
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ},
        (∀ α : M,
          ContDiff ℝ (⊤ : ℕ∞)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)) →
        (∀ α : M,
          HasCompactSupport
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)) →
        (∀ α : M,
          tsupport
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
          DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α)) →
        MemWkpChart (n := n) (M := M) (k + 1) (ENNReal.ofReal p) u →
          MemWkpChart (n := n) (M := M) k
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) u ∧
            wkpNormChart (n := n) (M := M) k
                (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) u ≤
              ENNReal.ofReal C *
                wkpNormChart (n := n) (M := M) (k + 1) (ENNReal.ofReal p) u := by
  obtain ⟨C, hC_nn, h⟩ :=
    wkpNormChart_succ_subcritical_step_withBoundary_perChart (n := n) (M := M)
      (k := k) hp_one hp_dim
  refine ⟨C, hC_nn, ?_⟩
  intro u _hu_smooth h_compact h_support hu
  exact h h_compact h_support hu

theorem dim_lt_mul_sobolevConjugate_of_dim_lt_succ_mul
    (d : ℕ) (k : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_dim : p < (d : ℝ))
    (hkp : (d : ℝ) < (k + 1 : ℝ) * p) :
    (d : ℝ) < (k : ℝ) * ((d : ℝ) * p / ((d : ℝ) - p)) :=
  DifferentialGeometry.Analysis.Sobolev.Chart.IterationCalc.kp1_real_gt_d_of_kp1p_gt_d
    d k p hp_pos hp_dim hkp

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/IteratedTower.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/EvenReflectionExtension.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]

local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

def evenReflectFun (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun y =>
    (WithLp.toLp 2 (fun j : Fin n => if j = 0 then |y 0| else y j) :
      EuclideanSpace ℝ (Fin n))

lemma evenReflectFun_apply_zero {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    evenReflectFun n y 0 = |y 0| := by
  classical
  change ((WithLp.toLp 2 (fun k : Fin n => if k = 0 then |y 0| else y k) :
      EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) 0 = |y 0|
  rw [PiLp.toLp_apply]
  simp

lemma evenReflectFun_apply_ne {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) (hj : j ≠ 0) :
    evenReflectFun n y j = y j := by
  classical
  change ((WithLp.toLp 2 (fun k : Fin n => if k = 0 then |y 0| else y k) :
      EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) j = y j
  rw [PiLp.toLp_apply]
  simp [ite_eq_right hj]

lemma evenReflectFun_mem_closedHalfSpace {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    evenReflectFun n y ∈
      DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace := by
  change (0 : ℝ) ≤ evenReflectFun n y 0
  rw [evenReflectFun_apply_zero]
  exact abs_nonneg _

lemma evenReflectFun_eq_self_of_mem_closedHalfSpace {n : ℕ} [NeZero n]
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace) :
    evenReflectFun n y = y := by
  classical
  apply PiLp.ext
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [evenReflectFun_apply_zero]
    have : (0 : ℝ) ≤ y 0 := hy
    exact abs_of_nonneg this
  · exact evenReflectFun_apply_ne y j hj

lemma evenReflectFun_idempotent {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    evenReflectFun n (evenReflectFun n y) = evenReflectFun n y := by
  exact evenReflectFun_eq_self_of_mem_closedHalfSpace
    (evenReflectFun_mem_closedHalfSpace y)

lemma evenReflectFun_image_univ_subset_closedHalfSpace {n : ℕ} [NeZero n] :
    Set.range (evenReflectFun n) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace := by
  rintro y ⟨z, rfl⟩
  exact evenReflectFun_mem_closedHalfSpace z

lemma evenReflectFun_image_closedHalfSpace_eq {n : ℕ} [NeZero n] :
    evenReflectFun n ''
        DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨z, _, rfl⟩
    exact evenReflectFun_mem_closedHalfSpace z
  · intro hy
    refine ⟨y, hy, ?_⟩
    exact evenReflectFun_eq_self_of_mem_closedHalfSpace hy

lemma continuous_evenReflectFun {n : ℕ} [NeZero n] :
    Continuous (evenReflectFun n) := by
  classical
  have h_cont_components : ∀ j : Fin n, Continuous
      (fun y : EuclideanSpace ℝ (Fin n) =>
        if j = 0 then |y 0| else y j) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h_proj : Continuous
          (fun y : EuclideanSpace ℝ (Fin n) => y 0) :=
        PiLp.continuous_apply 2 _ 0
      exact (continuous_abs.comp h_proj).congr (fun y => by simp)
    · have h_proj : Continuous
          (fun y : EuclideanSpace ℝ (Fin n) => y j) :=
        PiLp.continuous_apply 2 _ j
      exact h_proj.congr (fun y => by simp [hj])
  have h_pi_cont : Continuous
      (fun y : EuclideanSpace ℝ (Fin n) =>
        fun j : Fin n => if j = 0 then |y 0| else y j) :=
    continuous_pi h_cont_components
  have hWithLp : Continuous
      (fun g : Fin n → ℝ => (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n))) := by
    have h_lin_eq : (fun g : Fin n → ℝ =>
          (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n))) =
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm :
          (Fin n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n))) := by
      funext g; rfl
    rw [h_lin_eq]
    exact LinearMap.continuous_of_finiteDimensional _
  exact hWithLp.comp h_pi_cont

lemma measurable_evenReflectFun {n : ℕ} [NeZero n] :
    Measurable (evenReflectFun n) :=
  (continuous_evenReflectFun (n := n)).measurable

def evenReflect (n : ℕ) [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y => f (evenReflectFun n y)

lemma evenReflect_eq_of_mem_closedHalfSpace {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace) :
    evenReflect n f y = f y := by
  unfold evenReflect
  rw [evenReflectFun_eq_self_of_mem_closedHalfSpace hy]

lemma continuous_evenReflect {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    Continuous (evenReflect n f) := by
  unfold evenReflect
  exact hf.comp (continuous_evenReflectFun (n := n))

lemma measurable_evenReflect {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) :
    Measurable (evenReflect n f) := by
  unfold evenReflect
  exact hf.comp (continuous_evenReflectFun (n := n)).measurable

lemma evenReflect_eq_on_inter_closedHalfSpace {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {S : Set (EuclideanSpace ℝ (Fin n))} :
    ∀ y ∈ S ∩ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace,
      evenReflect n f y = f y := by
  intro y hy
  exact evenReflect_eq_of_mem_closedHalfSpace f hy.2

lemma norm_evenReflect_eq {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖evenReflect n f y‖ = ‖f (evenReflectFun n y)‖ := rfl

lemma norm_evenReflect_eq_norm_self_of_mem_closedHalfSpace {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace) :
    ‖evenReflect n f y‖ = ‖f y‖ := by
  rw [evenReflect_eq_of_mem_closedHalfSpace f hy]

lemma norm_evenReflect_le_sup_norm_on_closedHalfSpace {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {C : ℝ}
    (hfC : ∀ z ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace,
      ‖f z‖ ≤ C) :
    ∀ y : EuclideanSpace ℝ (Fin n), ‖evenReflect n f y‖ ≤ C := by
  intro y
  rw [norm_evenReflect_eq]
  exact hfC _ (evenReflectFun_mem_closedHalfSpace y)

lemma support_evenReflect_subset {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Function.support (evenReflect n f) ⊆
      evenReflectFun n ⁻¹' Function.support f := by
  intro y hy
  exact hy

lemma tsupport_evenReflect_subset {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (evenReflect n f) ⊆
      evenReflectFun n ⁻¹' tsupport f := by
  classical
  have h_support : Function.support (evenReflect n f) ⊆
      evenReflectFun n ⁻¹' Function.support f := support_evenReflect_subset f
  have h_support_le_tsupp : evenReflectFun n ⁻¹' Function.support f ⊆
      evenReflectFun n ⁻¹' tsupport f :=
    fun y hy => Set.preimage_mono (subset_tsupport _) hy
  refine Set.Subset.trans (closure_mono (h_support.trans h_support_le_tsupp)) ?_
  exact (isClosed_tsupport _).preimage continuous_evenReflectFun |>.closure_subset

lemma evenReflectFun_comp_self {n : ℕ} [NeZero n] :
    evenReflectFun n ∘ evenReflectFun n = evenReflectFun n := by
  funext y
  exact evenReflectFun_idempotent y

def signFlipFun (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun y =>
    (WithLp.toLp 2 (fun j : Fin n => if j = 0 then -y 0 else y j) :
      EuclideanSpace ℝ (Fin n))

@[simp] lemma signFlipFun_apply_zero {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    signFlipFun n y 0 = -y 0 := by
  classical
  change ((WithLp.toLp 2 (fun k : Fin n => if k = 0 then -y 0 else y k) :
      EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) 0 = -y 0
  rw [PiLp.toLp_apply]
  simp

@[simp] lemma signFlipFun_apply_ne {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) (hj : j ≠ 0) :
    signFlipFun n y j = y j := by
  classical
  change ((WithLp.toLp 2 (fun k : Fin n => if k = 0 then -y 0 else y k) :
      EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) j = y j
  rw [PiLp.toLp_apply]
  simp [ite_eq_right hj]

@[simp] lemma signFlipFun_signFlipFun {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    signFlipFun n (signFlipFun n y) = y := by
  classical
  apply PiLp.ext
  intro j
  by_cases hj : j = 0
  · subst hj; simp
  · simp [signFlipFun_apply_ne _ _ hj]

def signFlipLinear (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := signFlipFun n
  map_add' x y := by
    classical
    apply PiLp.ext
    intro j
    by_cases hj : j = 0
    · subst hj
      simp [signFlipFun_apply_zero]
      ring
    · simp [signFlipFun_apply_ne _ _ hj]
  map_smul' c x := by
    classical
    apply PiLp.ext
    intro j
    by_cases hj : j = 0
    · subst hj
      simp [signFlipFun_apply_zero]
    · simp [signFlipFun_apply_ne _ _ hj]

@[simp] lemma signFlipLinear_apply {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    signFlipLinear n y = signFlipFun n y := rfl

lemma norm_signFlipFun {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖signFlipFun n y‖ = ‖y‖ := by
  classical
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst hj
    change ‖signFlipFun n y 0‖ ^ 2 = ‖y 0‖ ^ 2
    rw [signFlipFun_apply_zero]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_neg]
  · change ‖signFlipFun n y j‖ ^ 2 = ‖y j‖ ^ 2
    rw [signFlipFun_apply_ne _ _ hj]

def signFlipLIE (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toFun := signFlipFun n
      map_add' := (signFlipLinear n).map_add'
      map_smul' := (signFlipLinear n).map_smul'
      invFun := signFlipFun n
      left_inv := signFlipFun_signFlipFun
      right_inv := signFlipFun_signFlipFun }
  norm_map' := norm_signFlipFun

@[simp] lemma signFlipLIE_apply {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    signFlipLIE n y = signFlipFun n y := rfl

@[simp] lemma signFlipLIE_symm_apply {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin n)) :
    (signFlipLIE n).symm y = signFlipFun n y := rfl

lemma continuous_signFlipFun {n : ℕ} [NeZero n] :
    Continuous (signFlipFun n) :=
  (signFlipLIE n).toContinuousLinearEquiv.continuous

lemma measurable_signFlipFun {n : ℕ} [NeZero n] :
    Measurable (signFlipFun n) :=
  (continuous_signFlipFun (n := n)).measurable

lemma measurePreserving_signFlipFun {n : ℕ} [NeZero n] :
    MeasurePreserving (signFlipFun n)
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have h := (signFlipLIE n).measurePreserving
  exact h

lemma signFlipFun_image_openHalfSpace_eq {n : ℕ} [NeZero n] :
    signFlipFun n ''
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace =
      {y : EuclideanSpace ℝ (Fin n) | y 0 < 0} := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    change signFlipFun n z 0 < 0
    rw [signFlipFun_apply_zero]
    have : (0 : ℝ) < z 0 := hz
    linarith
  · intro hy
    refine ⟨signFlipFun n y, ?_, signFlipFun_signFlipFun y⟩
    change (0 : ℝ) < signFlipFun n y 0
    rw [signFlipFun_apply_zero]
    have : y 0 < 0 := hy
    linarith

lemma evenReflect_eq_comp_signFlip_of_lower {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y 0 < 0) :
    evenReflect n f y = f (signFlipFun n y) := by
  unfold evenReflect
  congr 1
  classical
  apply PiLp.ext
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [evenReflectFun_apply_zero, signFlipFun_apply_zero]
    exact abs_of_neg hy
  · rw [evenReflectFun_apply_ne _ _ hj, signFlipFun_apply_ne _ _ hj]

lemma evenReflect_eq_self_of_upper {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) :
    evenReflect n f y = f y :=
  evenReflect_eq_of_mem_closedHalfSpace f hy

lemma continuous_evenReflect_of_continuous {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    Continuous (evenReflect n f) :=
  continuous_evenReflect (n := n) hf

theorem memLp_evenReflect_of_contDiff_hasCompactSupport
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_support : HasCompactSupport f)
    (p : ℝ≥0∞) :
    MemLp (evenReflect n f) p
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  classical
  have h_cont : Continuous (evenReflect n f) :=
    continuous_evenReflect (n := n) hf.continuous
  have h_support_sub : tsupport (evenReflect n f) ⊆
      evenReflectFun n ⁻¹' tsupport f :=
    tsupport_evenReflect_subset (n := n) f
  have h_support_compact :
      HasCompactSupport (evenReflect n f) := by
    apply IsCompact.of_isClosed_subset
      (((hf_support.image continuous_signFlipFun).union hf_support))
      (isClosed_tsupport _)
    intro y hy
    have h1 : y ∈ evenReflectFun n ⁻¹' tsupport f := h_support_sub hy
    rcases le_or_gt 0 (y 0) with hupper | hlower
    · right
      have : evenReflectFun n y = y :=
        evenReflectFun_eq_self_of_mem_closedHalfSpace
          (show y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace from hupper)
      rw [Set.mem_preimage, this] at h1
      exact h1
    · left
      have h_eq_sf : evenReflectFun n y = signFlipFun n y := by
        classical
        apply PiLp.ext
        intro j
        by_cases hj : j = 0
        · subst hj
          rw [evenReflectFun_apply_zero, signFlipFun_apply_zero]
          exact abs_of_neg hlower
        · rw [evenReflectFun_apply_ne _ _ hj, signFlipFun_apply_ne _ _ hj]
      rw [Set.mem_preimage, h_eq_sf] at h1
      refine ⟨signFlipFun n y, h1, ?_⟩
      exact signFlipFun_signFlipFun y
  exact h_cont.memLp_of_hasCompactSupport h_support_compact

private noncomputable def fderivVec
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => (fderiv ℝ f y) (EuclideanSpace.single i 1))

@[simp] lemma fderivVec_apply
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderivVec f y i = (fderiv ℝ f y) (EuclideanSpace.single i 1) := by
  unfold fderivVec
  rw [PiLp.toLp_apply]

noncomputable def evenReflectGrad (n : ℕ) [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun y =>
    if 0 ≤ y 0 then
      fderivVec f y
    else
      WithLp.toLp 2 (fun i : Fin n =>
        if i = 0 then -(fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single 0 1)
        else (fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single i 1))

lemma evenReflectGrad_apply_upper
    {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) :
    evenReflectGrad n f y = fderivVec f y := by
  unfold evenReflectGrad
  rw [ite_eq_left hy]

lemma evenReflectGrad_apply_lower_component_zero
    {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y 0 < 0) :
    evenReflectGrad n f y 0 = -(fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single 0 1) := by
  classical
  unfold evenReflectGrad
  rw [ite_eq_right (not_le.mpr hy)]
  rw [PiLp.toLp_apply]
  simp

lemma evenReflectGrad_apply_lower_component_ne
    {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y 0 < 0)
    {i : Fin n} (hi : i ≠ 0) :
    evenReflectGrad n f y i = (fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single i 1) := by
  classical
  unfold evenReflectGrad
  rw [ite_eq_right (not_le.mpr hy)]
  rw [PiLp.toLp_apply]
  simp [ite_eq_right hi]

lemma evenReflectGrad_apply_component_upper
    {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) (i : Fin n) :
    evenReflectGrad n f y i = (fderiv ℝ f y) (EuclideanSpace.single i 1) := by
  rw [evenReflectGrad_apply_upper f hy, fderivVec_apply]

lemma evenReflectGrad_apply_component_eq_compReflect_of_ne_zero
    {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {i : Fin n} (hi : i ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    evenReflectGrad n f y i =
      (fderiv ℝ f (evenReflectFun n y)) (EuclideanSpace.single i 1) := by
  classical
  have h_evRefl_lower : ∀ {z : EuclideanSpace ℝ (Fin n)},
      z 0 < 0 → evenReflectFun n z = signFlipFun n z := fun {z} hz => by
    apply PiLp.ext
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [evenReflectFun_apply_zero, signFlipFun_apply_zero]
      exact abs_of_neg hz
    · rw [evenReflectFun_apply_ne _ _ hj, signFlipFun_apply_ne _ _ hj]
  rcases lt_or_ge (y 0) 0 with hlt | hge
  · rw [evenReflectGrad_apply_lower_component_ne f hlt hi]
    rw [h_evRefl_lower hlt]
  · rw [evenReflectGrad_apply_component_upper f hge i]
    rw [evenReflectFun_eq_self_of_mem_closedHalfSpace hge]

theorem continuous_evenReflectGrad_component_of_contDiff_ne_zero
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {i : Fin n} (hi : i ≠ 0) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) => evenReflectGrad n f y i) := by
  classical
  have hderiv_cont : Continuous
      (fun y : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ f y) (EuclideanSpace.single i 1)) :=
    (hf.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const
  have h_eq : (fun y : EuclideanSpace ℝ (Fin n) => evenReflectGrad n f y i) =
      fun y : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ f (evenReflectFun n y)) (EuclideanSpace.single i 1) := by
    funext y
    exact evenReflectGrad_apply_component_eq_compReflect_of_ne_zero f hi y
  rw [h_eq]
  exact hderiv_cont.comp continuous_evenReflectFun

lemma evenReflectGrad_apply_zero_off_boundary
    {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y 0 ≠ 0) :
    evenReflectGrad n f y 0 =
      (Real.sign (y 0)) *
        (fderiv ℝ f (evenReflectFun n y)) (EuclideanSpace.single 0 1) := by
  classical
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [evenReflectGrad_apply_lower_component_zero f hlt]
    rw [Real.sign_of_neg hlt]
    have h_evRefl : evenReflectFun n y = signFlipFun n y := by
      apply PiLp.ext
      intro j
      by_cases hj : j = 0
      · subst hj
        rw [evenReflectFun_apply_zero, signFlipFun_apply_zero]
        exact abs_of_neg hlt
      · rw [evenReflectFun_apply_ne _ _ hj, signFlipFun_apply_ne _ _ hj]
    rw [h_evRefl]
    ring
  · have h_le : (0 : ℝ) ≤ y 0 := le_of_lt hgt
    rw [evenReflectGrad_apply_component_upper f h_le 0]
    have h_evRefl : evenReflectFun n y = y := by
      apply evenReflectFun_eq_self_of_mem_closedHalfSpace h_le
    rw [h_evRefl]
    rw [Real.sign_of_pos hgt]
    ring

lemma norm_evenReflectGrad_apply_zero_le
    {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖evenReflectGrad n f y 0‖ ≤ ‖fderiv ℝ f (evenReflectFun n y)‖ := by
  classical
  rcases lt_or_ge (y 0) 0 with hlt | hge
  · rw [evenReflectGrad_apply_lower_component_zero f hlt]
    have h_evRefl : evenReflectFun n y = signFlipFun n y := by
      apply PiLp.ext
      intro j
      by_cases hj : j = 0
      · subst hj
        rw [evenReflectFun_apply_zero, signFlipFun_apply_zero]
        exact abs_of_neg hlt
      · rw [evenReflectFun_apply_ne _ _ hj, signFlipFun_apply_ne _ _ hj]
    rw [h_evRefl]
    rw [norm_neg]
    have h_op : ‖(fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single 0 1)‖ ≤
        ‖fderiv ℝ f (signFlipFun n y)‖ * ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h_unit : ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ))‖ = 1 := by
      simp
    rw [h_unit, mul_one] at h_op
    exact h_op
  · rw [evenReflectGrad_apply_component_upper f hge 0]
    have h_evRefl : evenReflectFun n y = y :=
      evenReflectFun_eq_self_of_mem_closedHalfSpace hge
    rw [h_evRefl]
    have h_op : ‖(fderiv ℝ f y) (EuclideanSpace.single 0 1)‖ ≤
        ‖fderiv ℝ f y‖ * ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h_unit : ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ))‖ = 1 := by simp
    rw [h_unit, mul_one] at h_op
    exact h_op

lemma norm_evenReflectGrad_apply_le
    {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ‖evenReflectGrad n f y i‖ ≤ ‖fderiv ℝ f (evenReflectFun n y)‖ := by
  classical
  by_cases hi : i = 0
  · subst hi
    exact norm_evenReflectGrad_apply_zero_le f y
  · rw [evenReflectGrad_apply_component_eq_compReflect_of_ne_zero f hi y]
    have h_op : ‖(fderiv ℝ f (evenReflectFun n y)) (EuclideanSpace.single i 1)‖ ≤
        ‖fderiv ℝ f (evenReflectFun n y)‖ * ‖(EuclideanSpace.single i (1 : ℝ))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h_unit : ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 := by simp
    rw [h_unit, mul_one] at h_op
    exact h_op

theorem aestronglyMeasurable_evenReflectGrad_component_of_contDiff
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n) :
    AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) => evenReflectGrad n f y i)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  classical
  have hderiv_cont : ∀ j : Fin n, Continuous
      (fun y : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ f y) (EuclideanSpace.single j 1)) := fun j =>
    (hf.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const
  by_cases hi : i = 0
  · subst hi
    have h_uppercont : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ f y) (EuclideanSpace.single 0 1)) := hderiv_cont 0
    have h_lowercont : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        -((fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single 0 1))) :=
      ((hderiv_cont 0).comp continuous_signFlipFun).neg
    have h_eq : (fun y : EuclideanSpace ℝ (Fin n) => evenReflectGrad n f y 0) =
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace
          (d := n)).piecewise
          (fun y => (fderiv ℝ f y) (EuclideanSpace.single 0 1))
          (fun y => -((fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single 0 1))) := by
      funext y
      classical
      by_cases hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace
        (d := n)
      · rw [Set.piecewise_eq_of_mem _ _ _ hy]
        rw [evenReflectGrad_apply_component_upper f hy 0]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hy]
        have hlt : y 0 < 0 := lt_of_not_ge (fun h => hy h)
        rw [evenReflectGrad_apply_lower_component_zero f hlt]
    rw [h_eq]
    refine AEStronglyMeasurable.piecewise (μ := volume)
      Euclidean.measurableSet_closedHalfSpace.nullMeasurableSet ?_ ?_
    · exact h_uppercont.aestronglyMeasurable.restrict
    · exact h_lowercont.aestronglyMeasurable.restrict
  · exact (continuous_evenReflectGrad_component_of_contDiff_ne_zero hf hi).aestronglyMeasurable

lemma continuous_norm_fderiv_compReflect
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ f (evenReflectFun n y)‖) := by
  have h_cont_fderiv : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  exact (h_cont_fderiv.comp continuous_evenReflectFun).norm

lemma hasCompactSupport_norm_fderiv_compReflect
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_support : HasCompactSupport f) :
    HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ f (evenReflectFun n y)‖) := by
  classical
  have h_fderiv_support : HasCompactSupport (fderiv ℝ f) :=
    hf_support.fderiv ℝ
  have h_compact_union :
      IsCompact (signFlipFun n '' tsupport f ∪ tsupport f) :=
    (hf_support.image continuous_signFlipFun).union hf_support
  apply IsCompact.of_isClosed_subset h_compact_union
    (isClosed_tsupport _)
  intro y hy
  have h_support_pre : Function.support
      (fun y : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ f (evenReflectFun n y)‖) ⊆
      evenReflectFun n ⁻¹' Function.support (fderiv ℝ f) := by
    intro z hz
    simp only [Function.mem_support, ne_eq, norm_eq_zero] at hz
    exact hz
  have h_pre_subset_t : evenReflectFun n ⁻¹' Function.support (fderiv ℝ f) ⊆
      evenReflectFun n ⁻¹' tsupport (fderiv ℝ f) :=
    Set.preimage_mono (subset_tsupport _)
  have h_pre_subset_t_f : evenReflectFun n ⁻¹' tsupport (fderiv ℝ f) ⊆
      evenReflectFun n ⁻¹' tsupport f :=
    Set.preimage_mono (tsupport_fderiv_subset (𝕜 := ℝ))
  have h_closed : IsClosed (evenReflectFun n ⁻¹' tsupport f) :=
    (isClosed_tsupport _).preimage continuous_evenReflectFun
  have h_y_in : y ∈ evenReflectFun n ⁻¹' tsupport f := by
    have h_subset : tsupport (fun y : EuclideanSpace ℝ (Fin n) =>
        ‖fderiv ℝ f (evenReflectFun n y)‖) ⊆ evenReflectFun n ⁻¹' tsupport f := by
      have h1 : Function.support
          (fun y : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ f (evenReflectFun n y)‖) ⊆
          evenReflectFun n ⁻¹' tsupport f :=
        h_support_pre.trans (h_pre_subset_t.trans h_pre_subset_t_f)
      exact h_closed.closure_subset_iff.mpr h1
    exact h_subset hy
  rcases le_or_gt 0 (y 0) with hupper | hlower
  · right
    have h_eq_self : evenReflectFun n y = y :=
      evenReflectFun_eq_self_of_mem_closedHalfSpace
        (show y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace from hupper)
    rw [Set.mem_preimage, h_eq_self] at h_y_in
    exact h_y_in
  · left
    have h_eq_sf : evenReflectFun n y = signFlipFun n y := by
      classical
      apply PiLp.ext
      intro j
      by_cases hj : j = 0
      · subst hj
        rw [evenReflectFun_apply_zero, signFlipFun_apply_zero]
        exact abs_of_neg hlower
      · rw [evenReflectFun_apply_ne _ _ hj, signFlipFun_apply_ne _ _ hj]
    rw [Set.mem_preimage, h_eq_sf] at h_y_in
    refine ⟨signFlipFun n y, h_y_in, ?_⟩
    exact signFlipFun_signFlipFun y

theorem memLp_evenReflectGrad_component_of_contDiff_hasCompactSupport
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_support : HasCompactSupport f)
    (p : ℝ≥0∞) (i : Fin n) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) => evenReflectGrad n f y i) p
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  classical
  have h_aesm : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) => evenReflectGrad n f y i)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    aestronglyMeasurable_evenReflectGrad_component_of_contDiff hf i
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => ‖fderiv ℝ f (evenReflectFun n y)‖ with hg_def
  have h_g_cont : Continuous g := continuous_norm_fderiv_compReflect hf
  have h_g_support : HasCompactSupport g :=
    hasCompactSupport_norm_fderiv_compReflect hf_support
  have h_g_memLp : MemLp g p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    h_g_cont.memLp_of_hasCompactSupport h_g_support
  refine MemLp.of_le_mul (g := g) (c := 1) h_g_memLp h_aesm ?_
  filter_upwards
  intro y
  rw [one_mul]
  have h1 : ‖evenReflectGrad n f y i‖ ≤ ‖fderiv ℝ f (evenReflectFun n y)‖ :=
    norm_evenReflectGrad_apply_le f y i
  have h2 : ‖fderiv ℝ f (evenReflectFun n y)‖ ≤ ‖g y‖ := by
    rw [hg_def]
    exact Real.le_norm_self _
  exact h1.trans h2

theorem memLp_evenReflectGrad_of_contDiff_hasCompactSupport
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_support : HasCompactSupport f)
    (p : ℝ≥0∞) :
    MemLp (evenReflectGrad n f) p
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  apply MemLp.of_eval_piLp
  intro i
  exact memLp_evenReflectGrad_component_of_contDiff_hasCompactSupport hf hf_support p i

lemma contDiff_signFlipFun {n : ℕ} [NeZero n] {k : WithTop ℕ∞} :
    ContDiff ℝ k (signFlipFun n) :=
  (signFlipLIE n).toContinuousLinearEquiv.contDiff

lemma contDiff_comp_signFlipFun {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {k : WithTop ℕ∞} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) => f (signFlipFun n y)) :=
  hf.comp contDiff_signFlipFun

lemma evenReflect_eq_add_comp_signFlip_of_tsupport_in_openHalfSpace
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_support : tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace) :
    evenReflect n f =
      fun y : EuclideanSpace ℝ (Fin n) => f y + f (signFlipFun n y) := by
  funext y
  classical
  rcases lt_trichotomy (y 0) 0 with hlt | heq | hgt
  · have h_y_not_support : y ∉ tsupport f := by
      intro hin
      have : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := hf_support hin
      have : (0 : ℝ) < y 0 := this
      linarith
    have h_y_zero : f y = 0 := image_eq_zero_of_notMem_tsupport h_y_not_support
    rw [evenReflect_eq_comp_signFlip_of_lower f hlt]
    rw [h_y_zero, zero_add]
  · have h_y_not_support : y ∉ tsupport f := by
      intro hin
      have : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := hf_support hin
      have : (0 : ℝ) < y 0 := this
      linarith
    have h_y_zero : f y = 0 := image_eq_zero_of_notMem_tsupport h_y_not_support
    have h_sfy_zero : f (signFlipFun n y) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hin
      have : signFlipFun n y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace :=
        hf_support hin
      have hopen : (0 : ℝ) < signFlipFun n y 0 := this
      rw [signFlipFun_apply_zero] at hopen
      have : (0 : ℝ) < -y 0 := hopen
      linarith
    have h_y_in_closed :
        y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace :=
      le_of_eq heq.symm
    rw [evenReflect_eq_self_of_upper f h_y_in_closed]
    rw [h_y_zero, h_sfy_zero, add_zero]
  · have h_y_in_closed :
        y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace :=
      le_of_lt hgt
    rw [evenReflect_eq_self_of_upper f h_y_in_closed]
    have h_sfy_not_support : signFlipFun n y ∉ tsupport f := by
      intro hin
      have : signFlipFun n y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace :=
        hf_support hin
      have hopen : (0 : ℝ) < signFlipFun n y 0 := this
      rw [signFlipFun_apply_zero] at hopen
      have : (0 : ℝ) < -y 0 := hopen
      linarith
    have h_sfy_zero : f (signFlipFun n y) = 0 :=
      image_eq_zero_of_notMem_tsupport h_sfy_not_support
    rw [h_sfy_zero, add_zero]

theorem contDiff_evenReflect_of_tsupport_in_openHalfSpace
    {n : ℕ} [NeZero n] {k : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ k f)
    (hf_support : tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace) :
    ContDiff ℝ k (evenReflect n f) := by
  rw [evenReflect_eq_add_comp_signFlip_of_tsupport_in_openHalfSpace hf_support]
  exact hf.add (contDiff_comp_signFlipFun hf)

theorem hasCompactSupport_evenReflect_of_tsupport_in_openHalfSpace
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_support_compact : HasCompactSupport f) :
    HasCompactSupport (evenReflect n f) := by
  classical
  have h_compact_union :
      IsCompact (signFlipFun n '' tsupport f ∪ tsupport f) :=
    (hf_support_compact.image continuous_signFlipFun).union hf_support_compact
  apply IsCompact.of_isClosed_subset h_compact_union
    (isClosed_tsupport _)
  have h_support_sub : tsupport (evenReflect n f) ⊆
      evenReflectFun n ⁻¹' tsupport f :=
    tsupport_evenReflect_subset (n := n) f
  intro y hy
  have h1 : y ∈ evenReflectFun n ⁻¹' tsupport f := h_support_sub hy
  rcases le_or_gt 0 (y 0) with hupper | hlower
  · right
    have h_eq_self : evenReflectFun n y = y :=
      evenReflectFun_eq_self_of_mem_closedHalfSpace
        (show y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace from hupper)
    rw [Set.mem_preimage, h_eq_self] at h1
    exact h1
  · left
    have h_eq_sf : evenReflectFun n y = signFlipFun n y := by
      classical
      apply PiLp.ext
      intro j
      by_cases hj : j = 0
      · subst hj
        rw [evenReflectFun_apply_zero, signFlipFun_apply_zero]
        exact abs_of_neg hlower
      · rw [evenReflectFun_apply_ne _ _ hj, signFlipFun_apply_ne _ _ hj]
    rw [Set.mem_preimage, h_eq_sf] at h1
    refine ⟨signFlipFun n y, h1, ?_⟩
    exact signFlipFun_signFlipFun y

theorem fderiv_evenReflect_apply_single_eq_evenReflectGrad
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_support : tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (evenReflect n f) y) (EuclideanSpace.single i 1) =
      evenReflectGrad n f y i := by
  classical
  have h_eq : evenReflect n f =
      fun z : EuclideanSpace ℝ (Fin n) => f z + f (signFlipFun n z) :=
    evenReflect_eq_add_comp_signFlip_of_tsupport_in_openHalfSpace hf_support
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin n) => f (signFlipFun n z)) :=
    contDiff_comp_signFlipFun hf
  have hg_diff : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin n) => f (signFlipFun n z)) :=
    hg.differentiable (by simp)
  rw [h_eq]
  rw [fderiv_fun_add hf_diff.differentiableAt hg_diff.differentiableAt]
  rw [add_apply]
  set iso : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (signFlipLIE n).toContinuousLinearEquiv with hiso_def
  have h_iso_apply : ∀ z, (iso : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z =
    signFlipFun n z := by
    intro z; rfl
  have h_fderiv_comp_eq : (fun z : EuclideanSpace ℝ (Fin n) => f (signFlipFun n z))
      = f ∘ iso := by
    funext z
    simp [h_iso_apply]
  have h_fderiv_comp : fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin n) => f (signFlipFun n z)) y =
      (fderiv ℝ f (signFlipFun n y)).comp
        (iso : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [h_fderiv_comp_eq]
    have h := iso.comp_right_fderiv (f := f) (x := y)
    rw [h_iso_apply] at h
    exact h
  rw [h_fderiv_comp]
  rw [ContinuousLinearMap.coe_comp, Function.comp_apply]
  have h_clm_eval :
      (iso : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single i 1) = signFlipFun n (EuclideanSpace.single i 1) :=
    h_iso_apply _
  rw [h_clm_eval]
  rcases le_or_gt 0 (y 0) with hupper | hlower
  · have h_sfy_not_support : signFlipFun n y ∉ tsupport f := by
      intro hin
      have : signFlipFun n y ∈
          DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := hf_support hin
      have hopen : (0 : ℝ) < signFlipFun n y 0 := this
      rw [signFlipFun_apply_zero] at hopen
      linarith
    have h_fderiv_sfy_zero : fderiv ℝ f (signFlipFun n y) = 0 := by
      have h_eventually : ∀ᶠ z in nhds (signFlipFun n y), f z = 0 := by
        rw [eventually_iff_exists_mem]
        exact ⟨(tsupport f)ᶜ,
          (isClosed_tsupport f).isOpen_compl.mem_nhds h_sfy_not_support,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
      have h_filt_eq : f =ᶠ[nhds (signFlipFun n y)] 0 := h_eventually
      rw [Filter.EventuallyEq.fderiv_eq h_filt_eq]
      simp
    rw [h_fderiv_sfy_zero, zero_apply, add_zero]
    rw [evenReflectGrad_apply_component_upper f hupper i]
  · have h_y_not_support : y ∉ tsupport f := by
      intro hin
      have : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := hf_support hin
      have : (0 : ℝ) < y 0 := this
      linarith
    have h_fderiv_y_zero : fderiv ℝ f y = 0 := by
      have h_eventually : ∀ᶠ z in nhds y, f z = 0 := by
        rw [eventually_iff_exists_mem]
        exact ⟨(tsupport f)ᶜ,
          (isClosed_tsupport f).isOpen_compl.mem_nhds h_y_not_support,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
      have h_filt_eq : f =ᶠ[nhds y] 0 := h_eventually
      rw [Filter.EventuallyEq.fderiv_eq h_filt_eq]
      simp
    rw [h_fderiv_y_zero, zero_apply, zero_add]
    by_cases hi : i = 0
    · subst hi
      rw [evenReflectGrad_apply_lower_component_zero f hlower]
      have h_sf_eval : signFlipFun n (EuclideanSpace.single 0 (1 : ℝ)) =
          -EuclideanSpace.single 0 (1 : ℝ) := by
        classical
        apply PiLp.ext
        intro j
        by_cases hj : j = 0
        · subst hj
          rw [signFlipFun_apply_zero]
          rw [PiLp.neg_apply]
        · rw [signFlipFun_apply_ne _ _ hj]
          have h_single_zero : (EuclideanSpace.single 0 (1 : ℝ)) j = 0 := by
            rw [show EuclideanSpace.single 0 (1 : ℝ) = PiLp.single 2 (0 : Fin n) (1 : ℝ) from rfl,
              PiLp.single_apply]
            simp [hj]
          rw [h_single_zero, PiLp.neg_apply, h_single_zero]
          simp
      rw [h_sf_eval]
      rw [map_neg]
    · rw [evenReflectGrad_apply_lower_component_ne f hlower hi]
      have h_sf_eval : signFlipFun n (EuclideanSpace.single i (1 : ℝ)) =
          EuclideanSpace.single i (1 : ℝ) := by
        classical
        apply PiLp.ext
        intro j
        by_cases hj : j = 0
        · subst hj
          rw [signFlipFun_apply_zero]
          have hi' : i ≠ 0 := hi
          rw [show (EuclideanSpace.single i (1 : ℝ)) 0 = 0 by
            rw [show EuclideanSpace.single i (1 : ℝ) = PiLp.single 2 i (1 : ℝ) from rfl,
              PiLp.single_apply]
            simp [hi'.symm]]
          simp
        · rw [signFlipFun_apply_ne _ _ hj]
      rw [h_sf_eval]

theorem hasWeakGrad_evenReflectGrad_evenReflect
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_support : tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    DeGiorgi.HasWeakGrad (evenReflectGrad n f) (evenReflect n f) Ω := by
  intro i
  have h_evRefl_smooth : ContDiff ℝ (⊤ : ℕ∞) (evenReflect n f) :=
    contDiff_evenReflect_of_tsupport_in_openHalfSpace hf hf_support
  have h_classical : DeGiorgi.HasWeakPartialDeriv i
      (fun y : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ (evenReflect n f) y) (EuclideanSpace.single i 1))
      (evenReflect n f) Ω :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (h_evRefl_smooth.of_le (by norm_cast))
  have h_eq : (fun y : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ (evenReflect n f) y) (EuclideanSpace.single i 1)) =
      fun y => evenReflectGrad n f y i := by
    funext y
    exact fderiv_evenReflect_apply_single_eq_evenReflectGrad hf hf_support y i
  rw [← h_eq]
  exact h_classical

noncomputable def evenReflectMemW1pOfSmoothStrictInterior
    {n : ℕ} [NeZero n]
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {R : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_support : tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace ∩
          Metric.ball x₀ R)
    {p : ℝ≥0∞} :
    DeGiorgi.MemW1pWitness p (evenReflect (n := n) f) (Metric.ball x₀ R)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  classical
  have hf_support_open :
      tsupport f ⊆ DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace :=
    hf_support.trans Set.inter_subset_left
  have hf_compact : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall x₀ R)
    intro x hx
    have h_x_not_in_ball : x ∉ Metric.ball x₀ R := by
      intro hx_in
      exact hx (Metric.ball_subset_closedBall hx_in)
    apply image_eq_zero_of_notMem_tsupport
    intro h_x_in_tsupp
    exact h_x_not_in_ball ((hf_support h_x_in_tsupp).2)
  refine
    { memLp := ?_
      weakGrad := evenReflectGrad n f
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · have h_full : MemLp (evenReflect n f) p
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      memLp_evenReflect_of_contDiff_hasCompactSupport hf_smooth hf_compact p
    exact h_full.restrict (Metric.ball x₀ R)
  · intro i
    have h_full : MemLp (fun y : EuclideanSpace ℝ (Fin n) => evenReflectGrad n f y i) p
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      memLp_evenReflectGrad_component_of_contDiff_hasCompactSupport hf_smooth hf_compact p i
    exact h_full.restrict (Metric.ball x₀ R)
  · exact hasWeakGrad_evenReflectGrad_evenReflect hf_smooth hf_support_open Metric.isOpen_ball

private noncomputable def basisE0 (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

@[simp] lemma basisE0_apply_zero {n : ℕ} [NeZero n] :
    (basisE0 n) 0 = 1 := by
  unfold basisE0
  rw [PiLp.single_apply]
  simp

@[simp] lemma basisE0_apply_ne {n : ℕ} [NeZero n] {j : Fin n} (hj : j ≠ 0) :
    (basisE0 n) j = 0 := by
  unfold basisE0
  rw [PiLp.single_apply]
  simp [hj]

lemma norm_basisE0 {n : ℕ} [NeZero n] : ‖basisE0 n‖ = 1 := by
  unfold basisE0
  simp

private noncomputable def shiftDownE0 {n : ℕ} [NeZero n] (δ : ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun y => y - δ • basisE0 n

@[simp] lemma shiftDownE0_apply_zero {n : ℕ} [NeZero n]
    (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (shiftDownE0 δ y) 0 = y 0 - δ := by
  unfold shiftDownE0
  rw [PiLp.sub_apply, PiLp.smul_apply, basisE0_apply_zero, smul_eq_mul, mul_one]

@[simp] lemma shiftDownE0_apply_ne {n : ℕ} [NeZero n]
    (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) {j : Fin n} (hj : j ≠ 0) :
    (shiftDownE0 δ y) j = y j := by
  unfold shiftDownE0
  rw [PiLp.sub_apply, PiLp.smul_apply, basisE0_apply_ne hj, smul_eq_mul, mul_zero,
    sub_zero]

lemma contDiff_shiftDownE0 {n : ℕ} [NeZero n] (δ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (shiftDownE0 (n := n) δ) := by
  unfold shiftDownE0
  exact contDiff_id.sub contDiff_const

lemma fderiv_shiftDownE0 {n : ℕ} [NeZero n] (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (shiftDownE0 (n := n) δ) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  unfold shiftDownE0
  rw [fderiv_sub_const, fderiv_fun_id]

private noncomputable def shiftDownFun {n : ℕ} [NeZero n] (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y => f (shiftDownE0 δ y)

lemma contDiff_shiftDownFun {n : ℕ} [NeZero n] (δ : ℝ) {k : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (shiftDownFun (n := n) δ f) :=
  hf.comp (contDiff_shiftDownE0 (n := n) δ)

lemma fderiv_shiftDownFun_apply
    {n : ℕ} [NeZero n] (δ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (shiftDownFun (n := n) δ f) y) (EuclideanSpace.single i 1) =
      (fderiv ℝ f (shiftDownE0 δ y)) (EuclideanSpace.single i 1) := by
  classical
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg_diff : Differentiable ℝ (shiftDownE0 (n := n) δ) :=
    (contDiff_shiftDownE0 (n := n) (k := (1 : WithTop ℕ∞)) δ).differentiable_one
  have h_fun_eq : shiftDownFun (n := n) δ f = f ∘ shiftDownE0 δ := rfl
  rw [h_fun_eq]
  rw [fderiv_comp y hf_diff.differentiableAt hg_diff.differentiableAt]
  rw [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [fderiv_shiftDownE0]
  simp

private noncomputable def shiftDownE0Homeo {n : ℕ} [NeZero n] (δ : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := shiftDownE0 (n := n) δ
  invFun := fun y => y + δ • basisE0 n
  left_inv := by intro y; unfold shiftDownE0; simp
  right_inv := by intro y; unfold shiftDownE0; simp
  continuous_toFun :=
    (contDiff_shiftDownE0 (n := n) (k := (0 : WithTop ℕ∞)) δ).continuous
  continuous_invFun := continuous_id.add continuous_const

private lemma shiftDownFun_eq_comp {n : ℕ} [NeZero n] (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftDownFun (n := n) δ f = f ∘ (shiftDownE0Homeo (n := n) δ) :=
  rfl

private lemma tsupport_shiftDownFun_eq_preimage {n : ℕ} [NeZero n] (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (shiftDownFun (n := n) δ f) =
      shiftDownE0 (n := n) δ ⁻¹' tsupport f := by
  classical
  have h_support_eq : Function.support (shiftDownFun (n := n) δ f) =
      shiftDownE0 (n := n) δ ⁻¹' Function.support f := by
    ext y
    simp [shiftDownFun, Function.support]
  unfold tsupport
  rw [h_support_eq]
  have h_eq := (shiftDownE0Homeo (n := n) δ).preimage_closure (Function.support f)
  exact h_eq.symm

lemma tsupport_shiftDownFun_subset_openHalfSpace
    {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_support :
      tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace) :
    tsupport (shiftDownFun (n := n) δ f) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := by
  classical
  rw [tsupport_shiftDownFun_eq_preimage]
  intro y hy
  have h_y_in_closed : shiftDownE0 δ y ∈
      DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace :=
    hf_support hy
  have h0 : (0 : ℝ) ≤ (shiftDownE0 δ y) 0 := h_y_in_closed
  rw [shiftDownE0_apply_zero] at h0
  change (0 : ℝ) < y 0
  linarith

lemma hasCompactSupport_shiftDownFun
    {n : ℕ} [NeZero n] (δ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_compact : HasCompactSupport f) :
    HasCompactSupport (shiftDownFun (n := n) δ f) := by
  classical
  change IsCompact (tsupport _)
  rw [tsupport_shiftDownFun_eq_preimage]
  set inv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => y + δ • basisE0 n with hinv_def
  have h_inv_cont : Continuous inv := continuous_id.add continuous_const
  have h_preimage_eq : shiftDownE0 (n := n) δ ⁻¹' tsupport f =
      inv '' tsupport f := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, hinv_def]
    constructor
    · intro hy
      refine ⟨shiftDownE0 (n := n) δ y, hy, ?_⟩
      unfold shiftDownE0
      abel
    · rintro ⟨z, hz, rfl⟩
      have h_simplify : shiftDownE0 (n := n) δ (z + δ • basisE0 n) = z := by
        unfold shiftDownE0
        abel
      rw [h_simplify]
      exact hz
  rw [h_preimage_eq]
  exact hf_compact.image h_inv_cont

lemma tsupport_shiftDownFun_subset_ball
    {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_support :
      tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace ∩
          Metric.ball x₀ R) :
    tsupport (shiftDownFun (n := n) δ f) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace ∩
        Metric.ball x₀ (R + δ) := by
  classical
  refine Set.subset_inter ?_ ?_
  · exact tsupport_shiftDownFun_subset_openHalfSpace hδ
      (hf_support.trans Set.inter_subset_left)
  · rw [tsupport_shiftDownFun_eq_preimage]
    intro y hy
    have h_in_ball : shiftDownE0 δ y ∈ Metric.ball x₀ R := (hf_support hy).2
    rw [Metric.mem_ball] at h_in_ball ⊢
    have h_eq : y - x₀ = (shiftDownE0 δ y - x₀) + δ • basisE0 n := by
      unfold shiftDownE0
      abel
    have hdist_eq : dist y x₀ = ‖y - x₀‖ := dist_eq_norm _ _
    have hdist_eq' : dist (shiftDownE0 δ y) x₀ = ‖shiftDownE0 δ y - x₀‖ :=
      dist_eq_norm _ _
    have h_norm_e0 : ‖δ • basisE0 (n := n)‖ = δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, norm_basisE0, mul_one]
    calc dist y x₀ = ‖y - x₀‖ := hdist_eq
      _ = ‖(shiftDownE0 δ y - x₀) + δ • basisE0 n‖ := by rw [h_eq]
      _ ≤ ‖shiftDownE0 δ y - x₀‖ + ‖δ • basisE0 n‖ := norm_add_le _ _
      _ = dist (shiftDownE0 δ y) x₀ + δ := by rw [hdist_eq', h_norm_e0]
      _ < R + δ := by linarith

private lemma tendsto_shiftDownE0 {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun δ : ℝ => shiftDownE0 δ z) (nhds 0) (nhds z) := by
  unfold shiftDownE0
  have h_smul_tendsto : Filter.Tendsto (fun δ : ℝ => δ • basisE0 (n := n))
      (nhds 0) (nhds 0) := by
    have h_smul_cont : Continuous (fun s : ℝ => s • basisE0 (n := n)) :=
      continuous_id.smul continuous_const
    have := h_smul_cont.tendsto 0
    simpa [zero_smul] using this
  have h_const_tendsto : Filter.Tendsto (fun _ : ℝ => z) (nhds 0) (nhds z) :=
    tendsto_const_nhds
  have := h_const_tendsto.sub h_smul_tendsto
  simpa using this

lemma tendsto_evenReflect_shiftDownFun
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (y : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun δ : ℝ => evenReflect n (shiftDownFun (n := n) δ f) y)
      (nhds 0) (nhds (evenReflect n f y)) := by
  classical
  have h_eq :
      ∀ δ : ℝ,
        evenReflect n (shiftDownFun (n := n) δ f) y =
          f (shiftDownE0 δ (evenReflectFun n y)) := by
    intro δ
    unfold evenReflect shiftDownFun
    rfl
  have h_eq_lim :
      evenReflect n f y = f (evenReflectFun n y) := by
    unfold evenReflect; rfl
  simp_rw [h_eq]
  rw [h_eq_lim]
  exact (hf.tendsto _).comp (tendsto_shiftDownE0 (evenReflectFun n y))

private lemma tendsto_fderiv_apply_shiftDownE0
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Filter.Tendsto (fun δ : ℝ =>
        (fderiv ℝ f (shiftDownE0 δ z)) (EuclideanSpace.single i 1))
      (nhds 0)
      (nhds ((fderiv ℝ f z) (EuclideanSpace.single i 1))) := by
  have h_fderiv_cont : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have h_eval_cont : Continuous
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
        L (EuclideanSpace.single i (1 : ℝ))) :=
    continuous_id.clm_apply continuous_const
  have h_fderiv_tendsto :
      Filter.Tendsto (fun δ : ℝ => fderiv ℝ f (shiftDownE0 δ z))
        (nhds 0) (nhds (fderiv ℝ f z)) :=
    (h_fderiv_cont.tendsto _).comp (tendsto_shiftDownE0 z)
  exact (h_eval_cont.tendsto _).comp h_fderiv_tendsto

lemma tendsto_evenReflectGrad_shiftDownFun_off_boundary
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y 0 ≠ 0) (i : Fin n) :
    Filter.Tendsto (fun δ : ℝ =>
        evenReflectGrad n (shiftDownFun (n := n) δ f) y i)
      (nhds 0) (nhds (evenReflectGrad n f y i)) := by
  classical
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · by_cases hi : i = 0
    · subst hi
      have h_eq_δ : ∀ δ : ℝ,
          evenReflectGrad n (shiftDownFun (n := n) δ f) y 0 =
            -((fderiv ℝ f
              (shiftDownE0 δ (signFlipFun n y))) (EuclideanSpace.single 0 1)) := by
        intro δ
        rw [evenReflectGrad_apply_lower_component_zero
          (shiftDownFun (n := n) δ f) hlt]
        rw [fderiv_shiftDownFun_apply δ hf (signFlipFun n y) 0]
      have h_eq_lim :
          evenReflectGrad n f y 0 =
            -((fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single 0 1)) := by
        rw [evenReflectGrad_apply_lower_component_zero f hlt]
      rw [h_eq_lim]
      simp_rw [h_eq_δ]
      exact (tendsto_fderiv_apply_shiftDownE0 hf (signFlipFun n y) 0).neg
    · have h_eq_δ : ∀ δ : ℝ,
          evenReflectGrad n (shiftDownFun (n := n) δ f) y i =
            (fderiv ℝ f
              (shiftDownE0 δ (signFlipFun n y))) (EuclideanSpace.single i 1) := by
        intro δ
        rw [evenReflectGrad_apply_lower_component_ne
          (shiftDownFun (n := n) δ f) hlt hi]
        rw [fderiv_shiftDownFun_apply δ hf (signFlipFun n y) i]
      have h_eq_lim :
          evenReflectGrad n f y i =
            (fderiv ℝ f (signFlipFun n y)) (EuclideanSpace.single i 1) := by
        rw [evenReflectGrad_apply_lower_component_ne f hlt hi]
      rw [h_eq_lim]
      simp_rw [h_eq_δ]
      exact tendsto_fderiv_apply_shiftDownE0 hf (signFlipFun n y) i
  · have h_y_in_closed : (0 : ℝ) ≤ y 0 := le_of_lt hgt
    have h_eq_δ : ∀ δ : ℝ,
        evenReflectGrad n (shiftDownFun (n := n) δ f) y i =
          (fderiv ℝ f (shiftDownE0 δ y)) (EuclideanSpace.single i 1) := by
      intro δ
      rw [evenReflectGrad_apply_component_upper
        (shiftDownFun (n := n) δ f) h_y_in_closed i]
      rw [fderiv_shiftDownFun_apply δ hf y i]
    have h_eq_lim :
        evenReflectGrad n f y i =
          (fderiv ℝ f y) (EuclideanSpace.single i 1) := by
      rw [evenReflectGrad_apply_component_upper f h_y_in_closed i]
    rw [h_eq_lim]
    simp_rw [h_eq_δ]
    exact tendsto_fderiv_apply_shiftDownE0 hf y i

lemma volume_boundaryHyperplane_eq_zero {n : ℕ} [NeZero n] :
    volume
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.boundaryHyperplane
        (d := n) :
        Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  classical
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun y => y 0
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker φ
  have h_set_eq : (DifferentialGeometry.Analysis.Sobolev.Euclidean.boundaryHyperplane
      (d := n) : Set (EuclideanSpace ℝ (Fin n))) = (H : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    simp only [DifferentialGeometry.Analysis.Sobolev.Euclidean.boundaryHyperplane_def,
      Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, H]
    rw [show φ y = y 0 by rfl]
  rw [h_set_eq]
  apply Measure.addHaar_submodule volume H
  intro h_top
  have h_basisE0_in : basisE0 (n := n) ∈ H := by
    rw [h_top]; exact Submodule.mem_top
  have h_basisE0_zero : (basisE0 (n := n) : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
    have := h_basisE0_in
    simp only [LinearMap.mem_ker, H, φ] at this
    exact this
  rw [basisE0_apply_zero] at h_basisE0_zero
  exact one_ne_zero h_basisE0_zero

lemma tendsto_evenReflectGrad_shiftDownFun_ae
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin n) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      Filter.Tendsto (fun δ : ℝ =>
          evenReflectGrad n (shiftDownFun (n := n) δ f) y i)
        (nhds 0) (nhds (evenReflectGrad n f y i)) := by
  classical
  have h_null : volume
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.boundaryHyperplane
        (d := n) :
        Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    volume_boundaryHyperplane_eq_zero
  have h_outside :
      ∀ y ∈ (DifferentialGeometry.Analysis.Sobolev.Euclidean.boundaryHyperplane
        (d := n) : Set (EuclideanSpace ℝ (Fin n)))ᶜ,
        Filter.Tendsto (fun δ : ℝ =>
            evenReflectGrad n (shiftDownFun (n := n) δ f) y i)
          (nhds 0) (nhds (evenReflectGrad n f y i)) := by
    intro y hy
    have hy_ne : y 0 ≠ 0 := hy
    exact tendsto_evenReflectGrad_shiftDownFun_off_boundary hf y hy_ne i
  rw [Filter.eventually_iff]
  rw [MeasureTheory.mem_ae_iff]
  refine measure_mono_null ?_ h_null
  intro y hy
  by_contra hy_outside
  exact hy (h_outside y hy_outside)

lemma norm_evenReflect_shiftDownFun_le_sup
    {n : ℕ} [NeZero n] (δ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hfC : ∀ z : EuclideanSpace ℝ (Fin n), ‖f z‖ ≤ C)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖evenReflect n (shiftDownFun (n := n) δ f) y‖ ≤ C := by
  unfold evenReflect shiftDownFun
  exact hfC _

lemma norm_evenReflectGrad_shiftDownFun_apply_le_sup
    {n : ℕ} [NeZero n] (δ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {C : ℝ}
    (hfC : ∀ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f z‖ ≤ C)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ‖evenReflectGrad n (shiftDownFun (n := n) δ f) y i‖ ≤ C := by
  classical
  have h_bound :=
    norm_evenReflectGrad_apply_le (shiftDownFun (n := n) δ f) y i
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg_diff : Differentiable ℝ (shiftDownE0 (n := n) δ) :=
    (contDiff_shiftDownE0 (n := n) (k := (1 : WithTop ℕ∞)) δ).differentiable_one
  have h_fderiv_eq :
      fderiv ℝ (shiftDownFun (n := n) δ f) (evenReflectFun n y) =
        fderiv ℝ f (shiftDownE0 δ (evenReflectFun n y)) := by
    have h_fun_eq : shiftDownFun (n := n) δ f = f ∘ shiftDownE0 δ := rfl
    rw [h_fun_eq]
    rw [fderiv_comp _ hf_diff.differentiableAt hg_diff.differentiableAt]
    rw [fderiv_shiftDownE0]
    ext v
    simp
  rw [h_fderiv_eq] at h_bound
  exact h_bound.trans (hfC _)

theorem hasWeakGrad_evenReflectGrad_evenReflect_closedHalfSpace
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_compact : HasCompactSupport f)
    (hf_support :
      tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    DeGiorgi.HasWeakGrad (evenReflectGrad n f) (evenReflect n f) Ω := by
  classical
  intro i φ hφ_smooth hφ_compact hφ_sub
  set δseq : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ) with hδseq_def
  have hδ_pos : ∀ k, 0 < δseq k := fun k => by
    rw [hδseq_def]; positivity
  have hδ_tendsto : Filter.Tendsto δseq Filter.atTop (nhds (0 : ℝ)) := by
    rw [hδseq_def]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  set fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k => shiftDownFun (n := n) (δseq k) f with hf_seq_def
  have hf_seq_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fSeq k) := by
    intro k; exact contDiff_shiftDownFun (n := n) (δseq k) hf
  have hf_seq_support_open : ∀ k,
      tsupport (fSeq k) ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := by
    intro k
    exact tsupport_shiftDownFun_subset_openHalfSpace (hδ_pos k) hf_support
  have h_seq_ibp : ∀ k,
      ∫ x in Ω, evenReflect n (fSeq k) x *
          (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
        -∫ x in Ω, evenReflectGrad n (fSeq k) x i * φ x := by
    intro k
    have h_grad_seq :
        DeGiorgi.HasWeakGrad (evenReflectGrad n (fSeq k))
          (evenReflect n (fSeq k)) Ω :=
      hasWeakGrad_evenReflectGrad_evenReflect (hf_seq_smooth k)
        (hf_seq_support_open k) hΩ
    exact h_grad_seq i φ hφ_smooth hφ_compact hφ_sub
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have h_fderiv_cont : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have h_fderiv_compact : HasCompactSupport (fderiv ℝ f) :=
    hf_compact.fderiv ℝ
  have h_norm_fderiv_cont : Continuous (fun z => ‖fderiv ℝ f z‖) :=
    h_fderiv_cont.norm
  have h_norm_fderiv_compact : HasCompactSupport (fun z => ‖fderiv ℝ f z‖) := by
    apply HasCompactSupport.intro h_fderiv_compact.isCompact
    intro x hx
    have : fderiv ℝ f x = 0 := by
      by_contra h
      exact hx (subset_tsupport _ h)
    rw [this]
    simp
  obtain ⟨C₀, hC₀_bound⟩ : ∃ C₀ : ℝ, ∀ z, ‖f z‖ ≤ C₀ :=
    hf.continuous.bounded_above_of_compact_support hf_compact
  obtain ⟨C₁, hC₁_bound⟩ : ∃ C₁ : ℝ, ∀ z, ‖fderiv ℝ f z‖ ≤ C₁ := by
    obtain ⟨C₁, hC₁⟩ := h_norm_fderiv_cont.bounded_above_of_compact_support h_norm_fderiv_compact
    refine ⟨C₁, fun z => ?_⟩
    have h := hC₁ z
    simpa using h
  have hdφ_cont : Continuous (fun x =>
      (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    (hφ_smooth.continuous_fderiv
      (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
  have hdφ_compact : HasCompactSupport (fun x =>
      (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    hφ_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have h_LHS_tendsto :
      Filter.Tendsto
        (fun k : ℕ =>
          ∫ x in Ω, evenReflect n (fSeq k) x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        Filter.atTop
        (nhds (∫ x in Ω, evenReflect n f x *
          (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    set bound_LHS : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => C₀ * ‖(fderiv ℝ φ x) (EuclideanSpace.single i 1)‖ with hbound_LHS_def
    have h_bound_LHS_cont : Continuous bound_LHS :=
      continuous_const.mul hdφ_cont.norm
    have h_bound_LHS_support : HasCompactSupport bound_LHS := by
      apply HasCompactSupport.intro hdφ_compact.isCompact
      intro x hx
      have hx0 : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        by_contra h
        exact hx (subset_tsupport _ h)
      change C₀ * ‖(fderiv ℝ φ x) (EuclideanSpace.single i 1)‖ = 0
      rw [hx0]
      simp
    have h_bound_LHS_int : Integrable bound_LHS (volume.restrict Ω) :=
      (h_bound_LHS_cont.integrable_of_hasCompactSupport h_bound_LHS_support).restrict
    have h_F_meas : ∀ k, AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) =>
          evenReflect n (fSeq k) x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1)) (volume.restrict Ω) := by
      intro k
      refine AEStronglyMeasurable.mul ?_ ?_
      · exact (continuous_evenReflect (hf_seq_smooth k).continuous).aestronglyMeasurable
      · exact hdφ_cont.aestronglyMeasurable
    have h_F_lim_meas : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) =>
          evenReflect n f x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1)) (volume.restrict Ω) := by
      refine AEStronglyMeasurable.mul ?_ ?_
      · exact (continuous_evenReflect hf.continuous).aestronglyMeasurable
      · exact hdφ_cont.aestronglyMeasurable
    have h_F_bound : ∀ k, ∀ᵐ x ∂(volume.restrict Ω),
        ‖evenReflect n (fSeq k) x *
          (fderiv ℝ φ x) (EuclideanSpace.single i 1)‖ ≤ bound_LHS x := by
      intro k
      refine Filter.Eventually.of_forall (fun x => ?_)
      change ‖evenReflect n (fSeq k) x *
          (fderiv ℝ φ x) (EuclideanSpace.single i 1)‖ ≤
        C₀ * ‖(fderiv ℝ φ x) (EuclideanSpace.single i 1)‖
      rw [norm_mul]
      have h1 : ‖evenReflect n (fSeq k) x‖ ≤ C₀ :=
        norm_evenReflect_shiftDownFun_le_sup (δseq k) hC₀_bound x
      have h2 : (0 : ℝ) ≤ ‖(fderiv ℝ φ x) (EuclideanSpace.single i 1)‖ :=
        norm_nonneg _
      exact mul_le_mul_of_nonneg_right h1 h2
    have h_F_lim : ∀ᵐ x ∂(volume.restrict Ω),
        Filter.Tendsto (fun k : ℕ =>
            evenReflect n (fSeq k) x *
              (fderiv ℝ φ x) (EuclideanSpace.single i 1))
          Filter.atTop
          (nhds (evenReflect n f x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
      refine Filter.Eventually.of_forall (fun x => ?_)
      have h_evRefl_lim :
          Filter.Tendsto (fun k : ℕ => evenReflect n (fSeq k) x)
            Filter.atTop (nhds (evenReflect n f x)) :=
        (tendsto_evenReflect_shiftDownFun (n := n) hf.continuous x).comp hδ_tendsto
      exact h_evRefl_lim.mul tendsto_const_nhds
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      bound_LHS h_F_meas h_bound_LHS_int h_F_bound h_F_lim
  have h_RHS_tendsto :
      Filter.Tendsto
        (fun k : ℕ => -∫ x in Ω, evenReflectGrad n (fSeq k) x i * φ x)
        Filter.atTop
        (nhds (-∫ x in Ω, evenReflectGrad n f x i * φ x)) := by
    have h_inner :
        Filter.Tendsto
          (fun k : ℕ => ∫ x in Ω, evenReflectGrad n (fSeq k) x i * φ x)
          Filter.atTop
          (nhds (∫ x in Ω, evenReflectGrad n f x i * φ x)) := by
      set bound_RHS : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x => C₁ * ‖φ x‖ with hbound_RHS_def
      have h_bound_RHS_cont : Continuous bound_RHS :=
        continuous_const.mul hφ_smooth.continuous.norm
      have h_bound_RHS_support : HasCompactSupport bound_RHS := by
        apply HasCompactSupport.intro hφ_compact.isCompact
        intro x hx
        have hx0 : φ x = 0 := by
          by_contra h
          exact hx (subset_tsupport _ h)
        change C₁ * ‖φ x‖ = 0
        rw [hx0]
        simp
      have h_bound_RHS_int : Integrable bound_RHS (volume.restrict Ω) :=
        (h_bound_RHS_cont.integrable_of_hasCompactSupport h_bound_RHS_support).restrict
      have h_G_meas : ∀ k, AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin n) =>
            evenReflectGrad n (fSeq k) x i * φ x) (volume.restrict Ω) := by
        intro k
        refine AEStronglyMeasurable.mul ?_ ?_
        · exact aestronglyMeasurable_evenReflectGrad_component_of_contDiff
            (hf_seq_smooth k) i |>.mono_measure (Measure.restrict_le_self)
        · exact hφ_smooth.continuous.aestronglyMeasurable
      have h_G_bound : ∀ k, ∀ᵐ x ∂(volume.restrict Ω),
          ‖evenReflectGrad n (fSeq k) x i * φ x‖ ≤ bound_RHS x := by
        intro k
        refine Filter.Eventually.of_forall (fun x => ?_)
        change ‖evenReflectGrad n (fSeq k) x i * φ x‖ ≤ C₁ * ‖φ x‖
        rw [norm_mul]
        have h1 : ‖evenReflectGrad n (fSeq k) x i‖ ≤ C₁ :=
          norm_evenReflectGrad_shiftDownFun_apply_le_sup (δseq k) hf hC₁_bound x i
        have h2 : (0 : ℝ) ≤ ‖φ x‖ := norm_nonneg _
        exact mul_le_mul_of_nonneg_right h1 h2
      have h_G_lim : ∀ᵐ x ∂(volume.restrict Ω),
          Filter.Tendsto (fun k : ℕ =>
              evenReflectGrad n (fSeq k) x i * φ x)
            Filter.atTop
            (nhds (evenReflectGrad n f x i * φ x)) := by
        have h_ae : ∀ᵐ x ∂volume,
            Filter.Tendsto (fun k : ℕ => evenReflectGrad n (fSeq k) x i)
              Filter.atTop (nhds (evenReflectGrad n f x i)) :=
          tendsto_evenReflectGrad_shiftDownFun_ae hf i |>.mp
            (Filter.Eventually.of_forall (fun x h_lim_δ =>
              h_lim_δ.comp hδ_tendsto))
        exact (ae_restrict_of_ae h_ae).mono fun x hx => hx.mul tendsto_const_nhds
      exact MeasureTheory.tendsto_integral_of_dominated_convergence
        bound_RHS h_G_meas h_bound_RHS_int h_G_bound h_G_lim
    exact h_inner.neg
  have h_lhs_eq_rhs :
      (fun k : ℕ =>
          ∫ x in Ω, evenReflect n (fSeq k) x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
        fun k : ℕ => -∫ x in Ω, evenReflectGrad n (fSeq k) x i * φ x := by
    funext k
    exact h_seq_ibp k
  have h_LHS_eq_lim :
      Filter.Tendsto
        (fun k : ℕ =>
          ∫ x in Ω, evenReflect n (fSeq k) x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        Filter.atTop
        (nhds (-∫ x in Ω, evenReflectGrad n f x i * φ x)) := by
    rw [h_lhs_eq_rhs]
    exact h_RHS_tendsto
  exact tendsto_nhds_unique h_LHS_tendsto h_LHS_eq_lim

noncomputable def evenReflectMemW1pOfSmoothClosedHalfSpace
    {n : ℕ} [NeZero n]
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {R : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_support : tsupport f ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace ∩
          Metric.ball x₀ R)
    {p : ℝ≥0∞} :
    DeGiorgi.MemW1pWitness p (evenReflect (n := n) f) (Metric.ball x₀ R)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  classical
  have hf_compact : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall x₀ R)
    intro x hx
    have h_x_not_in_ball : x ∉ Metric.ball x₀ R := by
      intro hx_in
      exact hx (Metric.ball_subset_closedBall hx_in)
    apply image_eq_zero_of_notMem_tsupport
    intro h_x_in_tsupp
    exact h_x_not_in_ball ((hf_support h_x_in_tsupp).2)
  have hf_support_closed :
      tsupport f ⊆ DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace :=
    hf_support.trans Set.inter_subset_left
  refine
    { memLp := ?_
      weakGrad := evenReflectGrad n f
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · have h_full : MemLp (evenReflect n f) p
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      memLp_evenReflect_of_contDiff_hasCompactSupport hf_smooth hf_compact p
    exact h_full.restrict (Metric.ball x₀ R)
  · intro i
    have h_full : MemLp (fun y : EuclideanSpace ℝ (Fin n) => evenReflectGrad n f y i) p
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      memLp_evenReflectGrad_component_of_contDiff_hasCompactSupport hf_smooth hf_compact p i
    exact h_full.restrict (Metric.ball x₀ R)
  · exact hasWeakGrad_evenReflectGrad_evenReflect_closedHalfSpace
      hf_smooth hf_compact hf_support_closed Metric.isOpen_ball

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/EvenReflectionExtension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/MorreyManifold.lean ======
section



noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def chartSmoothExt (α : M) (f : M → ℝ) : EuN → ℝ := by
  classical
  exact fun y =>
    if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0

omit [IsManifold I_hs ∞ M] in
private lemma chartSmoothExt_apply_of_mem_target
    (α : M) (f : M → ℝ) {y : EuN}
    (hy : y ∈ (extChartAt I_hs α).target) :
    chartSmoothExt (n := n) (M := M) α f y =
      f ((extChartAt I_hs α).symm y) := by
  classical
  change (if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0) = f ((extChartAt I_hs α).symm y)
  rw [ite_eq_left hy]

omit [IsManifold I_hs ∞ M] in
private lemma chartSmoothExt_apply_of_notMem_target
    (α : M) (f : M → ℝ) {y : EuN}
    (hy : y ∉ (extChartAt I_hs α).target) :
    chartSmoothExt (n := n) (M := M) α f y = 0 := by
  classical
  change (if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0) = 0
  rw [ite_eq_right hy]

omit [IsManifold I_hs ∞ M] in
private lemma chartSmoothExt_eq_chartPushed_on_target
    (ρ : SmoothPartitionOfUnity M I_hs M Set.univ)
    (α : M) (u : M → ℝ) {y : EuN}
    (hy : y ∈ (extChartAt I_hs α).target) :
    chartSmoothExt (n := n) (M := M) α
        (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x) y =
      chartPushed (n := n) (M := M) ρ α u y := by
  classical
  rw [chartSmoothExt_apply_of_mem_target (n := n) (M := M) α _ hy]
  unfold chartPushed
  rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma image_extChartAt_tsupport_compact_subset_target
    [CompactSpace M] {f : M → ℝ} {α : M}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    IsCompact ((extChartAt I_hs α) '' (tsupport f)) ∧
      (extChartAt I_hs α) '' (tsupport f) ⊆ (extChartAt I_hs α).target := by
  classical
  have h_support_compact : IsCompact (tsupport f) := (isClosed_tsupport _).isCompact
  have h_support_ext_source : tsupport f ⊆ (extChartAt I_hs α).source := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hf_support hx
  have h_cont : ContinuousOn (extChartAt I_hs α) (tsupport f) :=
    (continuousOn_extChartAt α).mono h_support_ext_source
  refine ⟨h_support_compact.image_of_continuousOn h_cont, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (extChartAt I_hs α).map_source (h_support_ext_source hx)

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma chartSmoothExt_eq_zero_off_image_tsupport
    (α : M) {f : M → ℝ}
    (_hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) {y : EuN}
    (hy_off : y ∉ (extChartAt I_hs α) '' (tsupport f)) :
    chartSmoothExt (n := n) (M := M) α f y = 0 := by
  classical
  by_cases hy_target : y ∈ (extChartAt I_hs α).target
  · rw [chartSmoothExt_apply_of_mem_target (n := n) (M := M) α f hy_target]
    by_contra hne
    apply hy_off
    have hsymm_in_support : (extChartAt I_hs α).symm y ∈ tsupport f :=
      subset_tsupport _ (Function.mem_support.mpr hne)
    have hy_eq : (extChartAt I_hs α) ((extChartAt I_hs α).symm y) = y :=
      (extChartAt I_hs α).right_inv hy_target
    refine ⟨(extChartAt I_hs α).symm y, hsymm_in_support, hy_eq⟩
  · exact chartSmoothExt_apply_of_notMem_target (n := n) (M := M) α f hy_target

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma hasCompactSupport_chartSmoothExt
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    HasCompactSupport (chartSmoothExt (n := n) (M := M) α f) := by
  classical
  set K : Set EuN := (extChartAt I_hs α) '' (tsupport f) with hK_def
  have hK_compact : IsCompact K :=
    (image_extChartAt_tsupport_compact_subset_target (n := n) (M := M)
      (f := f) (α := α) hf_support).1
  apply HasCompactSupport.of_support_subset_isCompact hK_compact
  intro y hy_support
  by_contra hyK
  apply hy_support
  exact chartSmoothExt_eq_zero_off_image_tsupport
    (n := n) (M := M) α (f := f) hf_support hyK

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma tsupport_chartSmoothExt_subset
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    tsupport (chartSmoothExt (n := n) (M := M) α f) ⊆
      (extChartAt I_hs α) '' (tsupport f) := by
  classical
  set K : Set EuN := (extChartAt I_hs α) '' (tsupport f) with hK_def
  have hK_compact : IsCompact K :=
    (image_extChartAt_tsupport_compact_subset_target (n := n) (M := M)
      (f := f) (α := α) hf_support).1
  have hK_closed : IsClosed K := hK_compact.isClosed
  have h_support_sub : Function.support (chartSmoothExt (n := n) (M := M) α f) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    exact chartSmoothExt_eq_zero_off_image_tsupport
      (n := n) (M := M) α (f := f) hf_support hyK
  rw [tsupport]
  exact hK_closed.closure_subset_iff.mpr h_support_sub

private lemma contDiffOn_chartSmoothExt_formula
    (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞
        (fun y : EuN => f ((extChartAt I_hs α).symm y))
        (extChartAt I_hs α).target := by
  classical
  exact DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE_contDiffOn
    (I := I_hs) α hf

def chartSmoothExtInteriorSupport
    (α : M) (f : M → ℝ) : Prop :=
  (extChartAt I_hs α) '' (tsupport f) ⊆
    DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace (d := n)

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma chartSmoothExtInteriorSupport_image_subset_interior
    {α : M} {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (h_int : chartSmoothExtInteriorSupport (n := n) (M := M) α f) :
    (extChartAt I_hs α) '' (tsupport f) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α) := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨?_, h_int ⟨x, hx, rfl⟩⟩
  have h_source : x ∈ (extChartAt I_hs α).source := by
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hf_support hx
  exact (extChartAt I_hs α).map_source h_source

private lemma contDiffAt_chartSmoothExt_of_mem_interior_target
    (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f) {y : EuN}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    ContDiffAt ℝ ∞ (chartSmoothExt (n := n) (M := M) α f) y := by
  classical
  have hOpen : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (d := n) (chartTargetEuclid (n := n) (M := M) α)) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
      (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  have hy_target : y ∈ (extChartAt I_hs α).target := hy.1
  have hContDiffOn := contDiffOn_chartSmoothExt_formula (n := n) (M := M) α hf
  have h_within : ContDiffWithinAt ℝ ∞
      (fun y : EuN => f ((extChartAt I_hs α).symm y))
      (extChartAt I_hs α).target y := hContDiffOn y hy_target
  have hInt_sub : DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (d := n) (chartTargetEuclid (n := n) (M := M) α) ⊆ (extChartAt I_hs α).target := by
    intro z hz
    exact hz.1
  have h_within_int : ContDiffWithinAt ℝ ∞
      (fun y : EuN => f ((extChartAt I_hs α).symm y))
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) y :=
    h_within.mono hInt_sub
  have h_contDiffAt : ContDiffAt ℝ ∞
      (fun y : EuN => f ((extChartAt I_hs α).symm y)) y :=
    h_within_int.contDiffAt (hOpen.mem_nhds hy)
  apply h_contDiffAt.congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hy] with z hz
  rw [chartSmoothExt_apply_of_mem_target (n := n) (M := M) α f hz.1]

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma contDiffAt_chartSmoothExt_of_notMem_image_tsupport
    (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (hf_compact : IsCompact (tsupport f)) {y : EuN}
    (hy_off : y ∉ (extChartAt I_hs α) '' (tsupport f)) :
    ContDiffAt ℝ ∞ (chartSmoothExt (n := n) (M := M) α f) y := by
  classical
  set K : Set EuN := (extChartAt I_hs α) '' (tsupport f) with hK_def
  have hK_compact : IsCompact K := by
    have hsub : tsupport f ⊆ (extChartAt I_hs α).source := by
      intro x hx
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I_hs) (M := M)]
      exact hf_support hx
    have hcont : ContinuousOn (extChartAt I_hs α) (tsupport f) :=
      (continuousOn_extChartAt α).mono hsub
    exact hf_compact.image_of_continuousOn hcont
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_compl_open : IsOpen Kᶜ := hK_closed.isOpen_compl
  have hy_compl : y ∈ Kᶜ := hy_off
  apply ContDiffAt.congr_of_eventuallyEq (f := fun _ : EuN => (0 : ℝ)) contDiffAt_const
  filter_upwards [hK_compl_open.mem_nhds hy_compl] with z hz
  exact chartSmoothExt_eq_zero_off_image_tsupport
    (n := n) (M := M) α (f := f) hf_support hz

private lemma contDiff_chartSmoothExt
    [CompactSpace M] (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f)
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (h_int : chartSmoothExtInteriorSupport (n := n) (M := M) α f) :
    ContDiff ℝ ∞ (chartSmoothExt (n := n) (M := M) α f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro y
  set K : Set EuN := (extChartAt I_hs α) '' (tsupport f) with hK_def
  by_cases hyK : y ∈ K
  · have hy_int : y ∈
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α) :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) hf_support h_int hyK
    exact contDiffAt_chartSmoothExt_of_mem_interior_target
      (n := n) (M := M) α hf hy_int
  · have hf_compact : IsCompact (tsupport f) := (isClosed_tsupport _).isCompact
    exact contDiffAt_chartSmoothExt_of_notMem_image_tsupport
      (n := n) (M := M) α hf_support hf_compact hyK

omit [IsManifold I_hs ∞ M] in
private lemma tsupport_pou_mul_subset_chart_source
    (ρ : SmoothPartitionOfUnity M I_hs M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt (EuclideanHalfSpace n) β).source))
    (α : M) (u : M → ℝ) :
    tsupport (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆
      (chartAt (EuclideanHalfSpace n) α).source := by
  have h1 : tsupport (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆
      tsupport ((ρ α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) := by
    have h_eq : (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x) =
        (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x • u x) := by funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((ρ α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x) (g := u)
  exact h1.trans (hρ α)

private lemma contDiff_chartSmoothExt_pou_mul
    [CompactSpace M]
    (α : M) (ρ : SmoothPartitionOfUnity M I_hs M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt (EuclideanHalfSpace n) β).source))
    {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : chartSmoothExtInteriorSupport (n := n) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x)) :
    ContDiff ℝ ∞ (chartSmoothExt (n := n) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x)) := by
  set f : M → ℝ := fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
  have hf_smooth : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f :=
    ((ρ α : C^∞⟮I_hs, M; ℝ⟯).contMDiff).mul hu
  have hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    tsupport_pou_mul_subset_chart_source (n := n) (M := M) ρ hρ α u
  exact contDiff_chartSmoothExt (n := n) (M := M) α hf_smooth hf_support h_int

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma hasCompactSupport_chartSmoothExt_pou_mul
    [CompactSpace M]
    (α : M) (ρ : SmoothPartitionOfUnity M I_hs M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt (EuclideanHalfSpace n) β).source))
    (u : M → ℝ) :
    HasCompactSupport (chartSmoothExt (n := n) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x)) := by
  set f : M → ℝ := fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
  have hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    tsupport_pou_mul_subset_chart_source (n := n) (M := M) ρ hρ α u
  exact hasCompactSupport_chartSmoothExt (n := n) (M := M) α hf_support

variable [T2Space M] [CompactSpace M]

private def chartCarrier (α : M) : Set EuN :=
  (extChartAt I_hs α) ''
    (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ))

private lemma chartCarrier_isCompact (α : M) :
    IsCompact (chartCarrier (n := n) (M := M) α) := by
  unfold chartCarrier
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_compact : IsCompact Tα := (isClosed_tsupport _).isCompact
  have hTα_chart_source : Tα ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α
  have hTα_ext_source : Tα ⊆ (extChartAt I_hs α).source := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hTα_chart_source hx
  have hcont_ext : ContinuousOn (extChartAt I_hs α) Tα :=
    (continuousOn_extChartAt α).mono hTα_ext_source
  exact hTα_compact.image_of_continuousOn hcont_ext

private lemma chartCarrier_subset_chartTarget (α : M) :
    chartCarrier (n := n) (M := M) α ⊆ (extChartAt I_hs α).target := by
  unfold chartCarrier
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_chart_source : Tα ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α
  have hTα_ext_source : Tα ⊆ (extChartAt I_hs α).source := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hTα_chart_source hx
  rintro y ⟨x, hx, rfl⟩
  exact (extChartAt I_hs α).map_source (hTα_ext_source hx)

private noncomputable def chartRadius (α : M) : ℝ :=
  (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuN)).choose) * 2 + 1

private lemma chartRadius_pos (α : M) : 0 < chartRadius (n := n) (M := M) α := by
  unfold chartRadius
  have h := ((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
    0 (0 : EuN)).choose_spec
  linarith [h.1]

private lemma chartCarrier_subset_half_ball (α : M) :
    chartCarrier (n := n) (M := M) α ⊆
      Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2) := by
  unfold chartRadius
  have h := ((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
    0 (0 : EuN)).choose_spec
  have h1 : 0 < (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuN)).choose) := h.1
  have h2 : chartCarrier (n := n) (M := M) α ⊆
      Metric.ball (0 : EuN)
        (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
          0 (0 : EuN)).choose) := h.2
  refine h2.trans ?_
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  have h_ineq : (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuN)).choose) ≤
      (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
        0 (0 : EuN)).choose * 2 + 1) / 2 := by
    linarith
  linarith

private lemma chartCarrier_subset_radius_ball (α : M) :
    chartCarrier (n := n) (M := M) α ⊆
      Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α) := by
  refine (chartCarrier_subset_half_ball (n := n) (M := M) α).trans ?_
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  have h := chartRadius_pos (n := n) (M := M) α
  linarith

def AllChartsInteriorSupport [SigmaCompactSpace M] (u : M → ℝ) : Prop :=
  ∀ α : M,
    chartSmoothExtInteriorSupport (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x)

private lemma tsupport_chartSmoothExt_pou_mul_subset_chartCarrier
    (α : M) (u : M → ℝ) :
    tsupport (chartSmoothExt (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x)) ⊆
      chartCarrier (n := n) (M := M) α := by
  classical
  unfold chartCarrier
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_chart_source : Tα ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α
  have h_pou_support_sub_tα : tsupport (fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆ Tα := by
    have h_eq : (fun x : M =>
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x) =
        (fun x : M =>
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x • u x) := by funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I_hs M α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x) (g := u)
  have h_pou_support_chart_source : tsupport (fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    h_pou_support_sub_tα.trans hTα_chart_source
  have hstep := tsupport_chartSmoothExt_subset (n := n) (M := M) α (f :=
    fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) h_pou_support_chart_source
  refine hstep.trans ?_
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h_pou_support_sub_tα hx, rfl⟩

private lemma chartSmoothExt_pou_mul_eq_zero_off_half_ball
    (α : M) (u : M → ℝ) {y : EuN}
    (hy : y ∉ Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2)) :
    chartSmoothExt (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) y = 0 := by
  by_contra hne
  apply hy
  have h_in_support : y ∈ Function.support (chartSmoothExt (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x)) := Function.mem_support.mpr hne
  have h_in_tsupport := subset_tsupport _ h_in_support
  exact chartCarrier_subset_half_ball (n := n) (M := M) α
    (tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u
      h_in_tsupport)

private lemma chartSmoothExt_morrey_sup_uniform
    (α : M) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ y : EuN, ‖chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x) y‖ ≤ C *
          ((eLpNorm (chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x)) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
           (eLpNorm (fun z => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) (ENNReal.ofReal p)
             (volume.restrict (Metric.ball (0 : EuN)
               (chartRadius (n := n) (M := M) α)))).toReal) := by
  classical
  have hR_pos : 0 < chartRadius (n := n) (M := M) α := chartRadius_pos (n := n) (M := M) α
  obtain ⟨C, hC_nn, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.smooth_morrey_sup_bound_uniform
      (d := n) hp
      (x₀ := (0 : EuN)) (R := chartRadius (n := n) (M := M) α) hR_pos
  refine ⟨C, hC_nn, ?_⟩
  intro u hu h_int y
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := by
    have : ContDiff ℝ ∞ f := hf_smooth
    exact this
  by_cases hy_half : y ∈ Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2)
  · exact hbound hf_smooth_top y hy_half
  · have hf_y_zero : f y = 0 :=
      chartSmoothExt_pou_mul_eq_zero_off_half_ball (n := n) (M := M) α u hy_half
    rw [hf_y_zero, norm_zero]
    have h_nn1 : 0 ≤ (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal :=
      ENNReal.toReal_nonneg
    have h_nn2 : 0 ≤ (eLpNorm (fun z => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal :=
      ENNReal.toReal_nonneg
    have h_RHS_nn : 0 ≤ C *
        ((eLpNorm f (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
         (eLpNorm (fun z => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuN)
              (chartRadius (n := n) (M := M) α)))).toReal) := by
      apply mul_nonneg hC_nn
      linarith
    exact h_RHS_nn

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] in
private lemma chartSmoothExt_eq_zero_off_target
    (α : M) (f : M → ℝ) {y : EuN}
    (hy : y ∉ (extChartAt I_hs α).target) :
    chartSmoothExt (n := n) (M := M) α f y = 0 :=
  chartSmoothExt_apply_of_notMem_target (n := n) (M := M) α f hy

omit [NeZero n] in
private lemma fderiv_eq_zero_off_tsupport_subset_closed
    {h : EuN → ℝ} {K : Set EuN} (hK_closed : IsClosed K)
    (hh_support : tsupport h ⊆ K) {y : EuN} (hy : y ∉ K) :
    fderiv ℝ h y = 0 := by
  have hy_off_tsupp : y ∉ tsupport h := fun hyt => hy (hh_support hyt)
  have h_compl : Kᶜ ∈ 𝓝 y := hK_closed.isOpen_compl.mem_nhds hy
  have hh_zero_eventually : h =ᶠ[𝓝 y] (fun _ : EuN => (0 : ℝ)) := by
    refine Filter.eventuallyEq_of_mem h_compl ?_
    intro z hz
    have hz_off_tsupp : z ∉ tsupport h := fun hzt => hz (hh_support hzt)
    exact image_eq_zero_of_notMem_tsupport hz_off_tsupp
  rw [Filter.EventuallyEq.fderiv_eq hh_zero_eventually]
  simp

private lemma eLpNorm_chartSmoothExt_pou_mul_restrict_ball
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q volume := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuN := chartCarrier (n := n) (M := M) α with hK_def
  set BR : Set EuN := Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)
    with hBR_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (n := n) (M := M) α).isClosed
  have hK_support : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u
  have hK_BR : K ⊆ BR :=
    chartCarrier_subset_radius_ball (n := n) (M := M) α
  have hBR_meas : MeasurableSet BR := measurableSet_ball
  have h_eq_BR : h = BR.indicator h := by
    funext y
    by_cases hy : y ∈ BR
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ K := fun h2 => hy (hK_BR h2)
      have hy_off_tsupp : y ∉ tsupport h := fun hyt => hyK (hK_support hyt)
      exact image_eq_zero_of_notMem_tsupport hy_off_tsupp
  calc eLpNorm h q (volume.restrict BR)
      = eLpNorm (BR.indicator h) q volume :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet).symm
    _ = eLpNorm h q volume := by rw [← h_eq_BR]

private lemma eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q volume := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuN := chartCarrier (n := n) (M := M) α with hK_def
  set BR : Set EuN := Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)
    with hBR_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (n := n) (M := M) α).isClosed
  have hK_support : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u
  have hK_BR : K ⊆ BR :=
    chartCarrier_subset_radius_ball (n := n) (M := M) α
  have hBR_meas : MeasurableSet BR := measurableSet_ball
  set fnNorm : EuN → ℝ := fun z => ‖fderiv ℝ h z‖ with hfnNorm_def
  have h_eq_BR : fnNorm = BR.indicator fnNorm := by
    funext y
    by_cases hy : y ∈ BR
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ K := fun h2 => hy (hK_BR h2)
      have h_fderiv_zero : fderiv ℝ h y = 0 :=
        fderiv_eq_zero_off_tsupport_subset_closed hK_closed hK_support hyK
      change ‖fderiv ℝ h y‖ = 0
      rw [h_fderiv_zero, norm_zero]
  calc eLpNorm fnNorm q (volume.restrict BR)
      = eLpNorm (BR.indicator fnNorm) q volume :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet).symm
    _ = eLpNorm fnNorm q volume := by rw [← h_eq_BR]

private lemma chartSmoothExt_ae_eq_chartPushed_interior
    (α : M) (u : M → ℝ) :
    chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x) =ᵐ[volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))]
      chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u := by
  have hOpen : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α)) :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  refine (MeasureTheory.ae_restrict_iff' hOpen.measurableSet).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  exact chartSmoothExt_eq_chartPushed_on_target
    (n := n) (M := M) (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u hy.1

private lemma eLpNorm_chartSmoothExt_interior_eq_eLpNorm_chartPushed_interior
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))) =
      eLpNorm (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) :=
  eLpNorm_congr_ae (chartSmoothExt_ae_eq_chartPushed_interior (n := n) (M := M) α u)

private lemma eLpNorm_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    {u : M → ℝ} (h_int : AllChartsInteriorSupport (n := n) (M := M) u)
    (α : M) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  rw [eLpNorm_chartSmoothExt_pou_mul_restrict_ball (n := n) (M := M) α u q]
  set IntΩ : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hIntΩ_def
  have hIntΩ_open : IsOpen IntΩ :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hIntΩ_meas : MeasurableSet IntΩ := hIntΩ_open.measurableSet
  have h_tsupport_in_int : tsupport h ⊆ IntΩ := by
    set f : M → ℝ := fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
    have hf_support_chart_source : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport f) ⊆ IntΩ :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := f) hf_support_chart_source (h_int α)
    have h1 : tsupport h ⊆ (extChartAt I_hs α) '' (tsupport f) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hf_support_chart_source
    exact h1.trans hint_image
  have h_eq_IntΩ : h = IntΩ.indicator h := by
    funext y
    by_cases hy : y ∈ IntΩ
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hy_off_tsupp : y ∉ tsupport h := fun hyt => hy (h_tsupport_in_int hyt)
      exact image_eq_zero_of_notMem_tsupport hy_off_tsupp
  calc eLpNorm h q volume
      = eLpNorm (IntΩ.indicator h) q volume := by rw [← h_eq_IntΩ]
    _ = eLpNorm h q (volume.restrict IntΩ) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hIntΩ_meas.nullMeasurableSet

private lemma eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    {u : M → ℝ} (h_int : AllChartsInteriorSupport (n := n) (M := M) u)
    (α : M) (q : ℝ≥0∞) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  rw [eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball (n := n) (M := M) α u q]
  set IntΩ : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hIntΩ_def
  have hIntΩ_open : IsOpen IntΩ :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hIntΩ_meas : MeasurableSet IntΩ := hIntΩ_open.measurableSet
  have h_tsupport_in_int : tsupport h ⊆ IntΩ := by
    set f : M → ℝ := fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
    have hf_support_chart_source : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport f) ⊆ IntΩ :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := f) hf_support_chart_source (h_int α)
    have h1 : tsupport h ⊆ (extChartAt I_hs α) '' (tsupport f) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hf_support_chart_source
    exact h1.trans hint_image
  have hK_closed_int : IsClosed (tsupport h) := isClosed_tsupport _
  set fnNorm : EuN → ℝ := fun z => ‖fderiv ℝ h z‖ with hfnNorm_def
  have h_eq_IntΩ : fnNorm = IntΩ.indicator fnNorm := by
    funext y
    by_cases hy : y ∈ IntΩ
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hy_off_tsupp : y ∉ tsupport h := fun hyt => hy (h_tsupport_in_int hyt)
      have h_fderiv_zero : fderiv ℝ h y = 0 := by
        have h_compl : (tsupport h)ᶜ ∈ 𝓝 y :=
          hK_closed_int.isOpen_compl.mem_nhds hy_off_tsupp
        have hh_zero_eventually : h =ᶠ[𝓝 y] (fun _ : EuN => (0 : ℝ)) := by
          refine Filter.eventuallyEq_of_mem h_compl ?_
          intro z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [Filter.EventuallyEq.fderiv_eq hh_zero_eventually]
        simp
      change ‖fderiv ℝ h y‖ = 0
      rw [h_fderiv_zero, norm_zero]
  calc eLpNorm fnNorm q volume
      = eLpNorm (IntΩ.indicator fnNorm) q volume := by rw [← h_eq_IntΩ]
    _ = eLpNorm fnNorm q (volume.restrict IntΩ) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hIntΩ_meas.nullMeasurableSet

private lemma eLpNorm_fderiv_apply_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    {u : M → ℝ} (h_int : AllChartsInteriorSupport (n := n) (M := M) u)
    (α : M) (q : ℝ≥0∞) (i : Fin n) :
    eLpNorm (fun z : EuN =>
        (fderiv ℝ (chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z) (EuclideanSpace.single i 1)) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (fun z : EuN =>
        (fderiv ℝ (chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z) (EuclideanSpace.single i 1)) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuN := chartCarrier (n := n) (M := M) α with hK_def
  set BR : Set EuN := Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)
    with hBR_def
  set IntΩ : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hIntΩ_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (n := n) (M := M) α).isClosed
  have hK_supp : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u
  have hK_BR : K ⊆ BR :=
    chartCarrier_subset_radius_ball (n := n) (M := M) α
  have hBR_meas : MeasurableSet BR := measurableSet_ball
  have hIntΩ_open : IsOpen IntΩ :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hIntΩ_meas : MeasurableSet IntΩ := hIntΩ_open.measurableSet
  have h_tsupport_in_int : tsupport h ⊆ IntΩ := by
    set f : M → ℝ := fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
    have hf_supp_chart_src : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport f) ⊆ IntΩ :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := f) hf_supp_chart_src (h_int α)
    have h1 : tsupport h ⊆ (extChartAt I_hs α) '' (tsupport f) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hf_supp_chart_src
    exact h1.trans hint_image
  set df : EuN → ℝ := fun z =>
    (fderiv ℝ h z) (EuclideanSpace.single i 1) with hdf_def
  have hdf_zero_off (y : EuN) (hy : y ∉ tsupport h) : df y = 0 := by
    have h_compl : (tsupport h)ᶜ ∈ 𝓝 y :=
      (isClosed_tsupport h).isOpen_compl.mem_nhds hy
    have hh_zero_eventually : h =ᶠ[𝓝 y] (fun _ : EuN => (0 : ℝ)) := by
      refine Filter.eventuallyEq_of_mem h_compl ?_
      intro z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have h_fderiv_zero : fderiv ℝ h y = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hh_zero_eventually]
      simp
    rw [hdf_def]
    change (fderiv ℝ h y) (EuclideanSpace.single i 1) = 0
    rw [h_fderiv_zero]
    simp
  have h_eq_BR : df = BR.indicator df := by
    funext y
    by_cases hy : y ∈ BR
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact hdf_zero_off y (fun hyt => hy (hK_BR (hK_supp hyt)))
  have h_eq_IntΩ : df = IntΩ.indicator df := by
    funext y
    by_cases hy : y ∈ IntΩ
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact hdf_zero_off y (fun hyt => hy (h_tsupport_in_int hyt))
  calc
    eLpNorm df q (volume.restrict BR) =
        eLpNorm (BR.indicator df) q volume :=
      (eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet).symm
    _ = eLpNorm df q volume := by rw [← h_eq_BR]
    _ = eLpNorm (IntΩ.indicator df) q volume := by rw [← h_eq_IntΩ]
    _ = eLpNorm df q (volume.restrict IntΩ) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hIntΩ_meas.nullMeasurableSet

private lemma eLpNorm_chartSmoothExt_ball_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {u : M → ℝ} (h_int : AllChartsInteriorSupport (n := n) (M := M) u)
    (α : M) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) ≤
      wkpNormChart (n := n) (M := M) 1 q u := by
  classical
  rw [eLpNorm_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    (n := n) (M := M) h_int α q]
  rw [eLpNorm_chartSmoothExt_interior_eq_eLpNorm_chartPushed_interior
    (n := n) (M := M) α u q]
  set Ω : Set EuN := chartTargetEuclid (n := n) (M := M) α with hΩ_def
  have h_zero_eq : eLpNorm (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω)) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 0 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) Ω := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace_zero]
  rw [h_zero_eq]
  have h_le_succ : DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 0 q
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) Ω ≤
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) Ω := by
    unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum 0 q,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum 1 q]
    rw [Finset.sum_range_one]
    rw [show (1 : ℕ) + 1 = 2 from rfl]
    rw [show Finset.range 2 = {0, 1} from rfl]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    refine le_add_of_nonneg_right ?_
    exact zero_le
  refine h_le_succ.trans ?_
  let _ := g
  unfold wkpNormChart
  rw [hΩ_def]
  let F : M → ℝ≥0∞ := fun β : M =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 1 q
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u)
      (chartTargetEuclid (n := n) (M := M) β)
  change F α ≤ ∑' β : M, F β
  exact ENNReal.le_tsum α

omit [NeZero n] in
private lemma euN_norm_le_sum_components_norms (w : EuN) :
    ‖w‖ ≤ ∑ i : Fin n, ‖w i‖ := by
  classical
  have h_w_sum :
      w = ∑ i : Fin n, EuclideanSpace.single i (w i) := by
    ext j
    simp [Finset.sum_apply]
  conv_lhs => rw [h_w_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simp

omit [NeZero n] in
private lemma norm_fderiv_eq_norm_partials_local
    {ψ : EuN → ℝ} (y : EuN) :
    ‖fderiv ℝ ψ y‖ =
      ‖(WithLp.toLp 2
        (fun i : Fin n =>
          (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) : EuN)‖ := by
  classical
  set v : EuN :=
    (InnerProductSpace.toDual ℝ EuN).symm (fderiv ℝ ψ y) with hv_def
  have hv_map : (InnerProductSpace.toDual ℝ EuN) v = fderiv ℝ ψ y := by simp [v]
  have h_fderiv_norm_eq_v : ‖fderiv ℝ ψ y‖ = ‖v‖ := by simp [v]
  have h_v_eq_components : v =
      WithLp.toLp 2
        (fun i : Fin n =>
          (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) := by
    ext i
    calc
      v i = inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
        simpa using
          (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) v).symm
      _ = ((InnerProductSpace.toDual ℝ EuN) v) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = (fderiv ℝ ψ y) (EuclideanSpace.single i (1 : ℝ)) := by rw [hv_map]
      _ = (WithLp.toLp 2
            (fun j : Fin n =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))) i := by simp
  rw [h_fderiv_norm_eq_v, h_v_eq_components]

omit [NeZero n] in
private lemma norm_fderiv_le_sum_partials_local
    (ψ : EuN → ℝ) (y : EuN) :
    ‖fderiv ℝ ψ y‖ ≤
      ∑ i : Fin n, ‖(fderiv ℝ ψ y) (EuclideanSpace.single i 1)‖ := by
  rw [norm_fderiv_eq_norm_partials_local (n := n) y]
  refine (euN_norm_le_sum_components_norms _).trans ?_
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i _
  simp

omit [NeZero n] in
private lemma eLpNorm_norm_fderiv_le_sum_eLpNorm_partials
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {μ : Measure EuN}
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) q μ ≤
      ∑ i : Fin n,
        eLpNorm (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) q μ := by
  classical
  have h_aesm_comp : ∀ i : Fin n,
      AEStronglyMeasurable
        (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) μ := by
    intro i
    have h_cont : Continuous
        (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) :=
      ((hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h_cont.aestronglyMeasurable
  have h_pt : ∀ z : EuN,
      ‖fderiv ℝ f z‖ ≤ ∑ i : Fin n,
        ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖ :=
    fun z => norm_fderiv_le_sum_partials_local f z
  have h_aesm_norm : AEStronglyMeasurable
      (fun z : EuN => ‖fderiv ℝ f z‖) μ := by
    have h_cont : Continuous (fun z : EuN => ‖fderiv ℝ f z‖) :=
      (hf_smooth.continuous_fderiv (by simp)).norm
    exact h_cont.aestronglyMeasurable
  have h_step1 : eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) q μ ≤
      eLpNorm (fun z : EuN =>
        ∑ i : Fin n,
          ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖) q μ := by
    apply eLpNorm_mono_real h_aesm_norm
    intro z
    have hh := h_pt z
    have h_norm : ‖‖fderiv ℝ f z‖‖ = ‖fderiv ℝ f z‖ :=
      Real.norm_of_nonneg (norm_nonneg _)
    rw [h_norm]
    exact hh
  refine h_step1.trans ?_
  have h_sum_le := eLpNorm_sum_le (μ := μ) (p := q)
    (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => fun z : EuN => ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖)
    hq_one
  have h_lhs_eq :
      (fun z : EuN =>
        ∑ i : Fin n,
          ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖) =
        ∑ i : Fin n,
          fun z : EuN => ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖ := by
    funext z
    simp [Finset.sum_apply]
  rw [h_lhs_eq]
  refine h_sum_le.trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [eLpNorm_norm _ (h_aesm_comp i)]

omit [NeZero n] in
private lemma classical_partial_ae_eq_chosenWeakPartial_local
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {Ω : Set EuN} (hΩ_open : IsOpen Ω)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f) (hf_support : tsupport f ⊆ Ω)
    (i : Fin n) :
    (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω := by
  classical
  have hf_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := n) 1 q f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := n) hΩ_open hf_smooth hf_compact hf_support hq_one 1
  have hf_W1p : DeGiorgi.MemW1p (d := n) q f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mp hf_mem
  have h_classical_isWeak :
      DeGiorgi.HasWeakPartialDeriv (d := n) i
        (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) f Ω :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i) (f := f)
      hΩ_open (hf_smooth.of_le (by norm_cast))
  have h_chosen_isWeak :
      DeGiorgi.HasWeakPartialDeriv (d := n) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω) f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      hf_W1p i
  have h_classical_local : LocallyIntegrable
      (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1))
      (volume.restrict Ω) := by
    have h_cont : Continuous
        (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) :=
      ((hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h_cont.locallyIntegrable.mono_measure Measure.restrict_le_self
  have h_chosen_local : LocallyIntegrable
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
      (volume.restrict Ω) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      hf_W1p i).locallyIntegrable hq_one
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq (Ω := Ω) hΩ_open
    h_classical_isWeak h_chosen_isWeak h_classical_local h_chosen_local

omit [NeZero n] in
private lemma sum_eLpNorm_fderiv_apply_le_wkpNorm
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {Ω : Set EuN} (hΩ_open : IsOpen Ω)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f) (hf_support : tsupport f ⊆ Ω) :
    (∑ i : Fin n,
      eLpNorm (fun z : EuN =>
        (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
        (volume.restrict Ω)) ≤
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := n) 1 q f Ω := by
  classical
  have h_each_eq : ∀ i : Fin n,
      eLpNorm (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
        (volume.restrict Ω) =
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
        q (volume.restrict Ω) := fun i =>
    eLpNorm_congr_ae (classical_partial_ae_eq_chosenWeakPartial_local
      hq_one hΩ_open hf_smooth hf_compact hf_support i)
  have h_step1 :
      ∑ i : Fin n,
        eLpNorm (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
          (volume.restrict Ω)
        = ∑ i : Fin n,
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun i _ => h_each_eq i)
  rw [h_step1]
  have hWkpEq :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := n) 1 q f Ω =
        ∑ j ∈ Finset.range 2,
          ∑ β : Fin j → Fin n,
            eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
                (d := n) q j β f Ω)
              q (volume.restrict Ω) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum 1 q f Ω
  have h_j1_term :
      (∑ β : Fin 1 → Fin n,
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := n) q 1 β f Ω) q (volume.restrict Ω)) =
        ∑ i : Fin n,
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω) := by
    have h_unfold : ∀ β : Fin 1 → Fin n,
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
            (d := n) q 1 β f Ω) q (volume.restrict Ω) =
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω)
            q (volume.restrict Ω) := by
      intro β
      have hit :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := n) q 1 β f Ω =
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω := by
        rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_succ]
        simp [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
      rw [hit]
    rw [Finset.sum_congr rfl (fun β _ => h_unfold β)]
    let e : (Fin 1 → Fin n) ≃ Fin n :=
      { toFun := fun β => β 0
        invFun := fun i _ => i
        left_inv := fun β => by
          funext j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj]
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e
      (fun β =>
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω)
          q (volume.restrict Ω))
      (fun i =>
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
          q (volume.restrict Ω))
      (fun _ => rfl)
  have h_le_wkp :
      (∑ i : Fin n,
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω)) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := n) 1 q f Ω := by
    rw [hWkpEq, Finset.sum_range_succ, Finset.sum_range_one, ← h_j1_term]
    refine le_add_of_nonneg_left ?_
    exact zero_le
  exact h_le_wkp

private lemma eLpNorm_norm_fderiv_le_n_mul_wkpNorm
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {Ω : Set EuN} (hΩ_open : IsOpen Ω)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f) (hf_supp : tsupport f ⊆ Ω) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) q (volume.restrict Ω) ≤
      ((n : ℕ) : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := n) 1 q f Ω := by
  have h_grad_le := eLpNorm_norm_fderiv_le_sum_eLpNorm_partials
    (q := q) hq_one (μ := volume.restrict Ω) hf_smooth
  refine h_grad_le.trans ((sum_eLpNorm_fderiv_apply_le_wkpNorm
    (n := n) hq_one hΩ_open hf_smooth hf_compact hf_supp).trans ?_)
  have hd_pos : 0 < n := NeZero.pos _
  have hd_one_le : (1 : ℝ≥0∞) ≤ ((n : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hd_pos
  conv_lhs => rw [show DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
    (d := n) 1 q f Ω = 1 *
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := n) 1 q f Ω from
    (one_mul _).symm]
  gcongr

private lemma eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_interior_le_wkpNormHalfSpace
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (α : M) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))) ≤
      ((n : ℕ) : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := n) 1 q
          (chartSmoothExt (n := n) (M := M) α
            (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u x))
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α)) := by
  classical
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  set Ω : Set EuN := DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
    (chartTargetEuclid (n := n) (M := M) α) with hΩ_def
  have hΩ_open : IsOpen Ω :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := hf_smooth
  have hf_compact : HasCompactSupport f := by
    rw [hf_def]
    exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M) u
  have hf_support : tsupport f ⊆ Ω := by
    rw [hf_def, hΩ_def]
    set ff : M → ℝ := fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hff_def
    have hff_support_chart_source : tsupport ff ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport ff) ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α) :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := ff) hff_support_chart_source (h_int α)
    have h1 : tsupport (chartSmoothExt (n := n) (M := M) α ff) ⊆
        (extChartAt I_hs α) '' (tsupport ff) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hff_support_chart_source
    exact h1.trans hint_image
  exact eLpNorm_norm_fderiv_le_n_mul_wkpNorm hq_one hΩ_open hf_smooth_top hf_compact hf_support

private lemma wkpNorm_chartSmoothExt_interior_eq_wkpNorm_chartPushed_interior
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) (α : M) (u : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := n) 1 q
        (chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x))
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α)) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α)) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
    (d := n) hq_one
    (interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α)
    (chartSmoothExt_ae_eq_chartPushed_interior (n := n) (M := M) α u)

private lemma wkpNormHalfSpace_chartPushed_target_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {q : ℝ≥0∞} (α : M) (u : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
        (chartTargetEuclid (n := n) (M := M) α) ≤
      wkpNormChart (n := n) (M := M) 1 q u := by
  classical
  let _ := g
  unfold wkpNormChart
  let F : M → ℝ≥0∞ := fun β : M =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 1 q
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u)
      (chartTargetEuclid (n := n) (M := M) β)
  change F α ≤ ∑' β : M, F β
  exact ENNReal.le_tsum α

private lemma sum_eLpNorm_fderiv_apply_chartSmoothExt_ball_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (α : M) :
    (∑ i : Fin n,
      eLpNorm (fun z : EuN =>
          (fderiv ℝ (chartSmoothExt (n := n) (M := M) α
            (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z) (EuclideanSpace.single i 1)) q
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))) ≤
      wkpNormChart (n := n) (M := M) 1 q u := by
  classical
  rw [Finset.sum_congr rfl (fun i _ =>
    eLpNorm_fderiv_apply_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
      (n := n) (M := M) h_int α q i)]
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  set Ω : Set EuN := DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
    (chartTargetEuclid (n := n) (M := M) α) with hΩ_def
  have hΩ_open : IsOpen Ω :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have hf_compact : HasCompactSupport f := by
    rw [hf_def]
    exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M) u
  have hf_supp : tsupport f ⊆ Ω := by
    rw [hf_def, hΩ_def]
    set ff : M → ℝ := fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hff_def
    have hff_supp_chart_src : tsupport ff ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport ff) ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α) :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := ff) hff_supp_chart_src (h_int α)
    have h1 : tsupport (chartSmoothExt (n := n) (M := M) α ff) ⊆
        (extChartAt I_hs α) '' (tsupport ff) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hff_supp_chart_src
    exact h1.trans hint_image
  refine (sum_eLpNorm_fderiv_apply_le_wkpNorm
    (n := n) hq_one hΩ_open hf_smooth hf_compact hf_supp).trans ?_
  rw [wkpNorm_chartSmoothExt_interior_eq_wkpNorm_chartPushed_interior
    (n := n) (M := M) hq_one α u]
  exact wkpNormHalfSpace_chartPushed_target_le_wkpNormChart
    (n := n) (M := M) g α u

private lemma eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (α : M) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) ≤
      ((n : ℕ) : ℝ≥0∞) *
        wkpNormChart (n := n) (M := M) 1 q u := by
  classical
  rw [eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    (n := n) (M := M) h_int α q]
  refine (eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_interior_le_wkpNormHalfSpace
    (n := n) (M := M) hq_one hu h_int α).trans ?_
  rw [wkpNorm_chartSmoothExt_interior_eq_wkpNorm_chartPushed_interior
    (n := n) (M := M) hq_one α u]
  gcongr
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
        (chartTargetEuclid (n := n) (M := M) α) ≤
    wkpNormChart (n := n) (M := M) 1 q u
  exact wkpNormHalfSpace_chartPushed_target_le_wkpNormChart
    (n := n) (M := M) g α u

private lemma per_chart_smooth_sup_bound
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ y : EuN, ‖chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x) y‖ ≤ C *
          (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hp_one : 1 ≤ p := by
    have hd_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast NeZero.pos n
    have hd_one_le : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := NeZero.one_le
      exact_mod_cast this
    linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  obtain ⟨Cmorrey, hCmorrey_nn, hbound⟩ :=
    chartSmoothExt_morrey_sup_uniform (n := n) (M := M) α hp
  refine ⟨Cmorrey * (1 + (n : ℝ)), ?_, ?_⟩
  · have hd_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    positivity
  · intro u hu h_int y
    have hbound_y := hbound hu h_int y
    set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
    have hLp_bd := eLpNorm_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g h_int α (ENNReal.ofReal p)
    have hgrad_bd := eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g hp_enn_one hu h_int α
    have hwkp_lt_top : wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u < ⊤ := by
      have h_per_α_mem : ∀ β : M,
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
            (d := n) 1 (ENNReal.ofReal p)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u)
            (chartTargetEuclid (n := n) (M := M) β) := by
        intro β
        set fβ : M → ℝ := fun x : M =>
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
            : C^∞⟮I_hs, M; ℝ⟯) x * u x with hfβ_def
        have hfβ_support_chart_source : tsupport fβ ⊆ (chartAt (EuclideanHalfSpace n) β).source :=
          tsupport_pou_mul_subset_chart_source (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
            β u
        have hint_image : (extChartAt I_hs β) '' (tsupport fβ) ⊆
            DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) β) :=
          chartSmoothExtInteriorSupport_image_subset_interior
            (n := n) (M := M) (α := β) (f := fβ) hfβ_support_chart_source (h_int β)
        set ext_β : EuN → ℝ := chartSmoothExt (n := n) (M := M) β fβ with hext_β_def
        have hext_β_smooth : ContDiff ℝ ∞ ext_β := by
          rw [hext_β_def]
          exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) β
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
            hu (h_int β)
        have hext_β_compact : HasCompactSupport ext_β := by
          rw [hext_β_def]
          exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) β
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M) u
        have hext_β_support : tsupport ext_β ⊆
            DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) β) := by
          have h1 : tsupport ext_β ⊆ (extChartAt I_hs β) '' (tsupport fβ) := by
            rw [hext_β_def]
            exact tsupport_chartSmoothExt_subset (n := n) (M := M) β hfβ_support_chart_source
          exact h1.trans hint_image
        have hOpen_int : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β)) :=
          interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) β
        have hext_β_W1p : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := n) 1 (ENNReal.ofReal p) ext_β
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) β)) :=
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
            (d := n) hOpen_int hext_β_smooth hext_β_compact hext_β_support hp_enn_one 1
        have h_ae : ext_β =ᵐ[volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) β))]
            chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u := by
          rw [hext_β_def, hfβ_def]
          exact chartSmoothExt_ae_eq_chartPushed_interior (n := n) (M := M) β u
        have h_chartPushed_W1p : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := n) 1 (ENNReal.ofReal p)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u)
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) β)) :=
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
            (d := n) hp_enn_one hOpen_int h_ae).mp hext_β_W1p
        exact h_chartPushed_W1p
      have h_mem_chart : MemWkpChart (n := n) (M := M) 1 (ENNReal.ofReal p) u :=
        h_per_α_mem
      exact wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp_enn_one h_mem_chart
    have hwkp_ne_top : wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
      hwkp_lt_top.ne
    set N : ℝ := (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal with hN_def
    have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
    have hLp_real : (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal
        ≤ N := by
      apply ENNReal.toReal_mono hwkp_ne_top
      exact hLp_bd
    have hgrad_real : (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal
        ≤ (n : ℝ) * N := by
      have h_ne_top : ((n : ℕ) : ℝ≥0∞) *
          wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hwkp_ne_top
      have h_le := ENNReal.toReal_mono h_ne_top hgrad_bd
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_le
    have h_combined : (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
      (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal ≤
      N + (n : ℝ) * N := by
      linarith
    have h_final : Cmorrey * ((eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
      (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal) ≤
      Cmorrey * (1 + (n : ℝ)) * N := by
      have h1 : Cmorrey * (N + (n : ℝ) * N) = Cmorrey * (1 + (n : ℝ)) * N := by ring
      calc Cmorrey * ((eLpNorm f (ENNReal.ofReal p)
          (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
        (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal)
          ≤ Cmorrey * (N + (n : ℝ) * N) :=
            mul_le_mul_of_nonneg_left h_combined hCmorrey_nn
        _ = Cmorrey * (1 + (n : ℝ)) * N := h1
    rw [hf_def] at h_final
    exact le_trans hbound_y h_final

private lemma chartSmoothExt_pou_mul_apply_at_chart_image
    (α : M) (u : M → ℝ) {x : M} (hx : x ∈ (chartAt (EuclideanHalfSpace n) α).source) :
    chartSmoothExt (n := n) (M := M) α
        (fun y : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) y * u y)
        (extChartAt I_hs α x) =
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x := by
  classical
  have hx_target : extChartAt I_hs α x ∈ (extChartAt I_hs α).target :=
    (extChartAt I_hs α).map_source (by
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I_hs) (M := M)]
      exact hx)
  rw [chartSmoothExt_apply_of_mem_target (n := n) (M := M) α _ hx_target]
  rw [(extChartAt I_hs α).left_inv (by
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hx)]

private lemma norm_pou_mul_le_norm_chartSmoothExt_at_some_point
    (α : M) (u : M → ℝ) (x : M) {Cmod : ℝ}
    (hbound : ∀ y : EuN, ‖chartSmoothExt (n := n) (M := M) α
      (fun z : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) z * u z) y‖ ≤ Cmod) (hCmod : 0 ≤ Cmod) :
    ‖(DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x‖ ≤ Cmod := by
  classical
  by_cases hx : x ∈ (chartAt (EuclideanHalfSpace n) α).source
  · have h_eq := chartSmoothExt_pou_mul_apply_at_chart_image (n := n) (M := M) α u hx
    rw [← h_eq]
    exact hbound _
  · have hρ_zero : (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x = 0 := by
      have hsubord :
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M).IsSubordinate
            (fun α : M => (chartAt (EuclideanHalfSpace n) α).source) :=
        DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M
      have h_support := hsubord α
      by_contra hne
      apply hx
      apply h_support
      apply subset_tsupport
      exact Function.mem_support.mpr hne
    rw [hρ_zero, zero_mul, norm_zero]
    exact hCmod

private noncomputable def perChartMorreyConst
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M) : ℝ :=
  Classical.choose (per_chart_smooth_sup_bound (n := n) (M := M) g hp α)

private lemma perChartMorreyConst_nn
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M) :
    0 ≤ perChartMorreyConst (n := n) (M := M) g hp α :=
  (Classical.choose_spec
    (per_chart_smooth_sup_bound (n := n) (M := M) g hp α)).1

private lemma perChartMorreyConst_bound
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M)
    {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (y : EuN) :
    ‖chartSmoothExt (n := n) (M := M) α
        (fun z : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) z * u z) y‖ ≤
      perChartMorreyConst (n := n) (M := M) g hp α *
        (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal :=
  (Classical.choose_spec
    (per_chart_smooth_sup_bound (n := n) (M := M) g hp α)).2 hu h_int y

theorem smooth_manifold_morrey_sup_bound_uniform_withBoundary
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ x : M, ‖u x‖ ≤ C *
          (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I_hs) (M := M)
    with hS_def
  refine ⟨∑ α ∈ S, perChartMorreyConst (n := n) (M := M) g hp α, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun α _ =>
      perChartMorreyConst_nn (n := n) (M := M) g hp α)
  intro u hu h_int x
  have h_decomp : u x = ∑ α ∈ S,
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α : M → ℝ) x * u x := by
    have hsum : ∑ α ∈ S,
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α : M → ℝ) x = 1 :=
      DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
        (I := I_hs) (M := M) x
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [h_decomp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro α _
  have hC_α_nn : 0 ≤ perChartMorreyConst (n := n) (M := M) g hp α :=
    perChartMorreyConst_nn (n := n) (M := M) g hp α
  have hCN_nn : 0 ≤ perChartMorreyConst (n := n) (M := M) g hp α *
      (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal :=
    mul_nonneg hC_α_nn ENNReal.toReal_nonneg
  refine norm_pou_mul_le_norm_chartSmoothExt_at_some_point
    (n := n) (M := M) α u x ?_ hCN_nn
  intro y
  exact perChartMorreyConst_bound (n := n) (M := M) g hp α hu h_int y

private lemma chartSmoothExt_holder_uniform_half_ball
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    (α : M) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ y₁ y₂ : EuN,
          y₁ ∈ Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2) →
          y₂ ∈ Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2) →
          ‖chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x) y₁ -
            chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x) y₂‖ ≤
            C * ‖y₁ - y₂‖ ^ (1 - (n : ℝ) / p) *
              (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  have hd_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast NeZero.pos n
  have hd_one_le : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := NeZero.one_le
    exact_mod_cast this
  have hp_pos : 0 < p := lt_of_le_of_lt hd_pos.le hp
  have hp_one : 1 ≤ p := by linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  set R : ℝ := chartRadius (n := n) (M := M) α with hR_def
  have hR_pos : 0 < R := chartRadius_pos (n := n) (M := M) α
  obtain ⟨C₀, hC₀_nn, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.smooth_morrey_pair_bound_uniform
      (d := n) hp
      (x₀ := (0 : EuN)) (R := R) hR_pos
  refine ⟨C₀ * (n : ℝ), mul_nonneg hC₀_nn (Nat.cast_nonneg _), ?_⟩
  intro u hu h_int y₁ y₂ hy₁ hy₂
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have h_pair := hbound (u := f) hf_smooth_top hy₁ hy₂
  have h_grad_bd := eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
    (n := n) (M := M) g (q := ENNReal.ofReal p) hp_enn_one hu h_int α
  have hwkp_lt_top : wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u < ⊤ := by
    have h_per_α_mem : ∀ β : M,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u)
          (chartTargetEuclid (n := n) (M := M) β) := by
      intro β
      set fβ : M → ℝ := fun x : M =>
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
          : C^∞⟮I_hs, M; ℝ⟯) x * u x with hfβ_def
      have hfβ_support_chart_source : tsupport fβ ⊆ (chartAt (EuclideanHalfSpace n) β).source :=
        tsupport_pou_mul_subset_chart_source (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
          β u
      have hint_image : (extChartAt I_hs β) '' (tsupport fβ) ⊆
          DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β) :=
        chartSmoothExtInteriorSupport_image_subset_interior
          (n := n) (M := M) (α := β) (f := fβ) hfβ_support_chart_source (h_int β)
      set ext_β : EuN → ℝ := chartSmoothExt (n := n) (M := M) β fβ with hext_β_def
      have hext_β_smooth : ContDiff ℝ ∞ ext_β := by
        rw [hext_β_def]
        exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) β
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
          hu (h_int β)
      have hext_β_compact : HasCompactSupport ext_β := by
        rw [hext_β_def]
        exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) β
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M) u
      have hext_β_support : tsupport ext_β ⊆
          DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β) := by
        have h1 : tsupport ext_β ⊆ (extChartAt I_hs β) '' (tsupport fβ) := by
          rw [hext_β_def]
          exact tsupport_chartSmoothExt_subset (n := n) (M := M) β hfβ_support_chart_source
        exact h1.trans hint_image
      have hOpen_int : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) β)) :=
        interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) β
      have hext_β_W1p : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := n) 1 (ENNReal.ofReal p) ext_β
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β)) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
          (d := n) hOpen_int hext_β_smooth hext_β_compact hext_β_support hp_enn_one 1
      have h_ae : ext_β =ᵐ[volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β))]
          chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u := by
        rw [hext_β_def, hfβ_def]
        exact chartSmoothExt_ae_eq_chartPushed_interior (n := n) (M := M) β u
      exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
        (d := n) hp_enn_one hOpen_int h_ae).mp hext_β_W1p
    exact wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp_enn_one h_per_α_mem
  have hwkp_ne_top : wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
    hwkp_lt_top.ne
  set N : ℝ := (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal with hN_def
  have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
  have h_d_wkp_ne_top : ((n : ℕ) : ℝ≥0∞) *
      wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hwkp_ne_top
  have h_grad_real :
      (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) R))).toReal ≤
        (n : ℝ) * N := by
    have h_le := ENNReal.toReal_mono h_d_wkp_ne_top h_grad_bd
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_le
    exact h_le
  have h_dist_eq : dist y₁ y₂ = ‖y₁ - y₂‖ := dist_eq_norm y₁ y₂
  have h_dist_pow_nn : 0 ≤ dist y₁ y₂ ^ (1 - (n : ℝ) / p) :=
    Real.rpow_nonneg dist_nonneg _
  calc ‖f y₁ - f y₂‖
      ≤ C₀ * dist y₁ y₂ ^ (1 - (n : ℝ) / p) *
          (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuN) R))).toReal := h_pair
    _ ≤ C₀ * dist y₁ y₂ ^ (1 - (n : ℝ) / p) * ((n : ℝ) * N) := by
        apply mul_le_mul_of_nonneg_left h_grad_real
        exact mul_nonneg hC₀_nn h_dist_pow_nn
    _ = C₀ * (n : ℝ) * ‖y₁ - y₂‖ ^ (1 - (n : ℝ) / p) * N := by
        rw [h_dist_eq]; ring

private lemma extChartAt_mem_half_ball_of_mem_tsupport_pou
    (α : M) {x : M}
    (hx : x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ)) :
    extChartAt I_hs α x ∈
      Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2) := by
  classical
  have h_in : extChartAt I_hs α x ∈ chartCarrier (n := n) (M := M) α :=
    ⟨x, hx, rfl⟩
  exact chartCarrier_subset_half_ball (n := n) (M := M) α h_in

private lemma pou_mul_holder_chart_uniform_tsupport
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    (α : M) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ),
        ∀ y ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ),
          ‖(DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u x -
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) y * u y‖ ≤
            C * ‖(extChartAt I_hs α x) - (extChartAt I_hs α y)‖ ^
                (1 - (n : ℝ) / p) *
              (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  obtain ⟨C, hC_nn, hbound⟩ :=
    chartSmoothExt_holder_uniform_half_ball (n := n) (M := M) g α hp
  refine ⟨C, hC_nn, ?_⟩
  intro u hu h_int x hx y hy
  have h_subord :
      tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α
  have hx_source : x ∈ (chartAt (EuclideanHalfSpace n) α).source := h_subord hx
  have hy_source : y ∈ (chartAt (EuclideanHalfSpace n) α).source := h_subord hy
  set y₁ : EuN := extChartAt I_hs α x with hy₁_def
  set y₂ : EuN := extChartAt I_hs α y with hy₂_def
  have hy₁_R2 : y₁ ∈ Metric.ball (0 : EuN)
      (chartRadius (n := n) (M := M) α / 2) :=
    extChartAt_mem_half_ball_of_mem_tsupport_pou (n := n) (M := M) α hx
  have hy₂_R2 : y₂ ∈ Metric.ball (0 : EuN)
      (chartRadius (n := n) (M := M) α / 2) :=
    extChartAt_mem_half_ball_of_mem_tsupport_pou (n := n) (M := M) α hy
  have h_pair := hbound hu h_int y₁ y₂ hy₁_R2 hy₂_R2
  have h_eq_x :
      chartSmoothExt (n := n) (M := M) α
          (fun z : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) z * u z) y₁ =
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x := by
    rw [hy₁_def]
    exact chartSmoothExt_pou_mul_apply_at_chart_image (n := n) (M := M) α u hx_source
  have h_eq_y :
      chartSmoothExt (n := n) (M := M) α
          (fun z : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) z * u z) y₂ =
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) y * u y := by
    rw [hy₂_def]
    exact chartSmoothExt_pou_mul_apply_at_chart_image (n := n) (M := M) α u hy_source
  rw [h_eq_x, h_eq_y] at h_pair
  exact h_pair

theorem smooth_manifold_morrey_holder_modulus_per_chart_withBoundary
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (chartAt (EuclideanHalfSpace n) α).source ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ x ∈ K, ∀ y ∈ K,
          ‖(DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u x -
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) y * u y‖ ≤
            C * ‖(extChartAt I_hs α x) - (extChartAt I_hs α y)‖ ^
                (1 - (n : ℝ) / p) *
              (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hTα_def
  refine ⟨Tα, (isClosed_tsupport _).isCompact, ?_, ?_⟩
  · exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α
  · obtain ⟨C, hC_nn, hbound⟩ :=
      pou_mul_holder_chart_uniform_tsupport (n := n) (M := M) g α hp
    exact ⟨C, hC_nn, fun {u} hu h_int x hx y hy => hbound hu h_int x hx y hy⟩

theorem norm_sub_le_sum_pou_diff_withBoundary
    (u : M → ℝ) (x y : M) :
    ‖u x - u y‖ ≤
      ∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I_hs) (M := M),
        ‖(DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x -
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) y * u y‖ := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I_hs) (M := M)
    with hS_def
  have hsum_x : ∑ α ∈ S,
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α : M → ℝ) x = 1 :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
      (I := I_hs) (M := M) x
  have hsum_y : ∑ α ∈ S,
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α : M → ℝ) y = 1 :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
      (I := I_hs) (M := M) y
  have h_diff_eq : u x - u y =
      ∑ α ∈ S,
        ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α : M → ℝ) x * u x -
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α : M → ℝ) y * u y) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hsum_x, hsum_y, one_mul, one_mul]
  rw [h_diff_eq]
  exact norm_sum_le (E := ℝ) S (fun α =>
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α : M → ℝ) x * u x -
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α : M → ℝ) y * u y)

theorem exists_chart_smooth_extension_sobolev_control
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M) :
    ∃ R : ℝ, 0 < R ∧ ∀ {q : ℝ≥0∞}, 1 ≤ q →
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        let f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x)
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
          tsupport f ⊆ Metric.ball (0 : EuN) R ∧
          eLpNorm f q (volume.restrict (Metric.ball (0 : EuN) R)) ≤
            wkpNormChart (n := n) (M := M) 1 q u ∧
          (∑ i : Fin n,
            eLpNorm (fun z : EuN =>
                (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
              (volume.restrict (Metric.ball (0 : EuN) R))) ≤
            wkpNormChart (n := n) (M := M) 1 q u ∧
          eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) q
              (volume.restrict (Metric.ball (0 : EuN) R)) ≤
            ((n : ℕ) : ℝ≥0∞) * wkpNormChart (n := n) (M := M) 1 q u := by
  refine ⟨chartRadius (n := n) (M := M) α,
    chartRadius_pos (n := n) (M := M) α, ?_⟩
  intro q hq u hu h_int
  dsimp only
  refine ⟨contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α),
    hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M) u,
    (tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u).trans
      (chartCarrier_subset_radius_ball (n := n) (M := M) α),
    eLpNorm_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g h_int α q,
    sum_eLpNorm_fderiv_apply_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g hq hu h_int α,
    eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g hq hu h_int α⟩

theorem wkpNormHalfSpace_chartPushed_eq_smooth_extension
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ}
    (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (α : M) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
        (chartTargetEuclid (n := n) (M := M) α) =
      eLpNorm
          (chartSmoothExt (n := n) (M := M) α
            (fun x : M =>
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x))
          q
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) +
        ∑ i : Fin n,
          eLpNorm
            (fun z : EuN =>
              (fderiv ℝ
                (chartSmoothExt (n := n) (M := M) α
                  (fun x : M =>
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                      : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z)
                (EuclideanSpace.single i 1))
            q
            (volume.restrict
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
                (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  set Ω : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hΩ_def
  have hΩ_open : IsOpen Ω :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have hf_compact : HasCompactSupport f := by
    rw [hf_def]
    exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M) u
  have hf_supp : tsupport f ⊆ Ω := by
    rw [hf_def, hΩ_def]
    set ff : M → ℝ := fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hff_def
    have hff_supp_chart_src :
        tsupport ff ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
        α u
    refine (tsupport_chartSmoothExt_subset
      (n := n) (M := M) α hff_supp_chart_src).trans ?_
    exact chartSmoothExtInteriorSupport_image_subset_interior
      (n := n) (M := M) hff_supp_chart_src (h_int α)
  rw [show DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 1 q
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
      (chartTargetEuclid (n := n) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) Ω from rfl]
  rw [← wkpNorm_chartSmoothExt_interior_eq_wkpNorm_chartPushed_interior
    (n := n) (M := M) hq_one α u]
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_succ_eq_eLpNorm_add_sum_partial]
  rw [Finset.sum_congr rfl (fun i _ =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero q
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := n) q i f Ω) Ω)]
  rw [Finset.sum_congr rfl (fun i _ =>
    eLpNorm_congr_ae
      (classical_partial_ae_eq_chosenWeakPartial_local
        hq_one hΩ_open hf_smooth hf_compact hf_supp i).symm)]

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/MorreyManifold.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Intrinsic/Algebra.lean ======
section



noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem chartPushed_mul_norm_le
    (α : M) {u v : M → ℝ} {uMax vMax : ℝ}
    (hu_bound : ∀ x : M, ‖u x‖ ≤ uMax) (hv_bound : ∀ x : M, ‖v x‖ ≤ vMax)
    (huMax_nn : 0 ≤ uMax) (y : EuN) :
    ‖chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x) y‖ ≤ uMax * vMax := by
  classical
  unfold chartPushed
  set x : M := (extChartAt I_hs α).symm y with hx_def
  set ρ : ℝ := ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
    : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x with hρ_def
  have hρ_nn : 0 ≤ ρ := by
    rw [hρ_def]
    exact (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M).nonneg α x
  have hρ_le_one : ρ ≤ 1 := by
    rw [hρ_def]
    exact (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M).le_one α x
  have h_uvx : ‖u x * v x‖ ≤ uMax * vMax := by
    rw [norm_mul]
    exact mul_le_mul (hu_bound x) (hv_bound x) (norm_nonneg _) huMax_nn
  calc ‖ρ * (u x * v x)‖
      = |ρ| * ‖u x * v x‖ := by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    _ = ρ * ‖u x * v x‖ := by rw [abs_of_nonneg hρ_nn]
    _ ≤ 1 * ‖u x * v x‖ := by gcongr
    _ = ‖u x * v x‖ := one_mul _
    _ ≤ uMax * vMax := h_uvx

theorem tsupport_pou_mul_uv_subset_pou_mul_u
    (α : M) (u v : M → ℝ) :
    tsupport (fun x : M => ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I_hs M α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x * (u x * v x)) ⊆
      tsupport (fun x : M => ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I_hs M α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x * u x) := by
  classical
  set ρ : M → ℝ := fun x : M => ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
    I_hs M α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x with hρ_def
  have h_support_sub : Function.support (fun x : M => ρ x * (u x * v x)) ⊆
      Function.support (fun x : M => ρ x * u x) := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Function.mem_support]
    intro h_eq
    apply hx
    rw [show (ρ x * (u x * v x) : ℝ) = (ρ x * u x) * v x from by ring, h_eq, zero_mul]
  exact closure_mono h_support_sub

theorem chart_image_tsupport_pou_mul_uv_subset
    (α : M) (u v : M → ℝ) :
    (extChartAt I_hs α) '' (tsupport (fun x : M =>
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x * (u x * v x))) ⊆
    (extChartAt I_hs α) '' (tsupport (fun x : M =>
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x * u x)) :=
  Set.image_mono (tsupport_pou_mul_uv_subset_pou_mul_u (n := n) (M := M) α u v)

theorem AllChartsInteriorSupport.mul_left
    {u : M → ℝ} (v : M → ℝ)
    (hu : AllChartsInteriorSupport (n := n) (M := M) u) :
    AllChartsInteriorSupport (n := n) (M := M) (fun x => u x * v x) := by
  classical
  intro α
  unfold chartSmoothExtInteriorSupport
  refine (chart_image_tsupport_pou_mul_uv_subset (n := n) (M := M) α u v).trans ?_
  exact hu α

theorem AllChartsInteriorSupport.mul_right
    (u : M → ℝ) {v : M → ℝ}
    (hv : AllChartsInteriorSupport (n := n) (M := M) v) :
    AllChartsInteriorSupport (n := n) (M := M) (fun x => u x * v x) := by
  classical
  have h_comm : (fun x : M => u x * v x) = (fun x : M => v x * u x) := by
    funext x; ring
  rw [h_comm]
  exact AllChartsInteriorSupport.mul_left (n := n) (M := M) u hv

theorem AllChartsInteriorSupport.mul
    {u v : M → ℝ}
    (hu : AllChartsInteriorSupport (n := n) (M := M) u)
    :
    AllChartsInteriorSupport (n := n) (M := M) (fun x => u x * v x) :=
  AllChartsInteriorSupport.mul_left (n := n) (M := M) v hu

theorem chartPushed_mul_norm_le_uMax_chartPushed
    (α : M) {u v : M → ℝ} {uMax : ℝ}
    (hu_bound : ∀ x : M, ‖u x‖ ≤ uMax) (y : EuN) :
    ‖chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x) y‖ ≤
      uMax * ‖chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v y‖ := by
  classical
  unfold chartPushed
  set x : M := (extChartAt I_hs α).symm y with hx_def
  set ρ : ℝ := ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
    : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x with hρ_def
  have h_norm_uv : ‖ρ * (u x * v x)‖ = ‖ρ‖ * ‖u x‖ * ‖v x‖ := by
    rw [norm_mul, norm_mul]; ring
  have h_norm_v : ‖ρ * v x‖ = ‖ρ‖ * ‖v x‖ := norm_mul _ _
  rw [h_norm_uv, h_norm_v]
  calc ‖ρ‖ * ‖u x‖ * ‖v x‖
      = (‖ρ‖ * ‖v x‖) * ‖u x‖ := by ring
    _ ≤ (‖ρ‖ * ‖v x‖) * uMax := by
        apply mul_le_mul_of_nonneg_left (hu_bound x)
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ = uMax * (‖ρ‖ * ‖v x‖) := by ring

theorem eLpNorm_chartPushed_mul_le_uMax_mul
    (α : M) {u v : M → ℝ} {uMax : ℝ}
    (hu_bound : ∀ x : M, ‖u x‖ ≤ uMax)
    (q : ℝ≥0∞) (μ : Measure EuN)
    (hf : AEStronglyMeasurable
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x)) μ) :
    eLpNorm (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x)) q μ ≤
      ENNReal.ofReal uMax *
        eLpNorm (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v) q μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := chartPushed (n := n) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v)
    (c := uMax) hf ?_ q
  refine Filter.Eventually.of_forall (fun y => ?_)
  exact chartPushed_mul_norm_le_uMax_chartPushed (n := n) (M := M) α hu_bound y

theorem wkpNormHalfSpace_zero_chartPushed_mul_le
    (α : M) {u v : M → ℝ} {uMax : ℝ}
    (hu_bound : ∀ x : M, ‖u x‖ ≤ uMax)
    (hf : AEStronglyMeasurable
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x))
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))))
    (p : ℝ≥0∞) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 0 p
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
          (fun x => u x * v x))
        (chartTargetEuclid (n := n) (M := M) α) ≤
      ENNReal.ofReal uMax *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 0 p
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v)
          (chartTargetEuclid (n := n) (M := M) α) := by
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace_zero
        (d := n) p _ _,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace_zero
        (d := n) p _ _]
  exact eLpNorm_chartPushed_mul_le_uMax_mul (n := n) (M := M) α hu_bound p _ hf

theorem wkpNormChart_zero_mul_le_const_mul_wkpNormChart_withBoundary
    {u v : M → ℝ} {uMax : ℝ}
    (hu_bound : ∀ x : M, ‖u x‖ ≤ uMax)
    (hf : ∀ α : M, AEStronglyMeasurable
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x))
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))))
    (p : ℝ≥0∞) :
    wkpNormChart (n := n) (M := M) 0 p (fun x => u x * v x) ≤
      ENNReal.ofReal uMax *
        wkpNormChart (n := n) (M := M) 0 p v := by
  classical
  unfold wkpNormChart
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun α => ?_)
  exact wkpNormHalfSpace_zero_chartPushed_mul_le (n := n) (M := M) α hu_bound (hf α) p

private noncomputable def chartPullbackZeroExtend (α : M) (f : M → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact fun y =>
    if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chartSmoothExt_local_apply_of_mem_target
    (α : M) (f : M → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt I_hs α).target) :
    chartPullbackZeroExtend (n := n) (M := M) α f y =
      f ((extChartAt I_hs α).symm y) := by
  classical
  change (if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0) = f ((extChartAt I_hs α).symm y)
  rw [ite_eq_left hy]

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chartSmoothExt_local_apply_of_notMem_target
    (α : M) (f : M → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ (extChartAt I_hs α).target) :
    chartPullbackZeroExtend (n := n) (M := M) α f y = 0 := by
  classical
  change (if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0) = 0
  rw [ite_eq_right hy]

private lemma chartSmoothExt_local_eq_chartPushed_on_target
    (α : M) (u : M → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt I_hs α).target) :
    chartPullbackZeroExtend (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x) y =
      chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u y := by
  classical
  rw [chartSmoothExt_local_apply_of_mem_target (n := n) (M := M) α _ hy]
  unfold chartPushed
  rfl

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chartSmoothExt_local_eq_zero_off_image_tsupport
    (α : M) {f : M → ℝ}
    (_hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy_off : y ∉ (extChartAt I_hs α) '' (tsupport f)) :
    chartPullbackZeroExtend (n := n) (M := M) α f y = 0 := by
  classical
  by_cases hy_target : y ∈ (extChartAt I_hs α).target
  · rw [chartSmoothExt_local_apply_of_mem_target (n := n) (M := M) α f hy_target]
    by_contra hne
    apply hy_off
    have hsymm_in_support : (extChartAt I_hs α).symm y ∈ tsupport f :=
      subset_tsupport _ (Function.mem_support.mpr hne)
    have hy_eq : (extChartAt I_hs α) ((extChartAt I_hs α).symm y) = y :=
      (extChartAt I_hs α).right_inv hy_target
    refine ⟨(extChartAt I_hs α).symm y, hsymm_in_support, hy_eq⟩
  · exact chartSmoothExt_local_apply_of_notMem_target (n := n) (M := M) α f hy_target

private def chartSmoothExtInteriorSupport_local
    (α : M) (f : M → ℝ) : Prop :=
  (extChartAt I_hs α) '' (tsupport f) ⊆
    DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace (d := n)

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chartSmoothExtInteriorSupport_image_subset_interior_local
    {β : M} {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) β).source)
    (h_int : chartSmoothExtInteriorSupport_local (n := n) (M := M) β f) :
    (extChartAt I_hs β) '' (tsupport f) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) β) := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨?_, h_int ⟨x, hx, rfl⟩⟩
  have h_source : x ∈ (extChartAt I_hs β).source := by
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hf_support hx
  exact (extChartAt I_hs β).map_source h_source

private lemma pou_mul_subset_chart_source_local
    (β : M) (u : M → ℝ) :
    tsupport (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆
      (chartAt (EuclideanHalfSpace n) β).source := by
  have h1 : tsupport (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆
      tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
        : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) := by
    have h_eq : (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) =
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
          : C^∞⟮I_hs, M; ℝ⟯) x • u x) := by funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I_hs M β : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x) (g := u)
  exact h1.trans (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M β)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma contDiffOn_chartSmoothExt_local_formula
    (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin n) => f ((extChartAt I_hs α).symm y))
        (extChartAt I_hs α).target := by
  classical
  exact DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE_contDiffOn
    (I := I_hs) α hf

omit [T2Space M] [SigmaCompactSpace M] in
private lemma contDiffAt_chartSmoothExt_local_of_mem_interior_target
    (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    ContDiffAt ℝ ∞ (chartPullbackZeroExtend (n := n) (M := M) α f) y := by
  classical
  have hOpen : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (d := n) (chartTargetEuclid (n := n) (M := M) α)) := by
    apply DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
    exact chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α
  have hy_target : y ∈ (extChartAt I_hs α).target := hy.1
  have hContDiffOn := contDiffOn_chartSmoothExt_local_formula (n := n) (M := M) α hf
  have h_within : ContDiffWithinAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin n) => f ((extChartAt I_hs α).symm y))
      (extChartAt I_hs α).target y := hContDiffOn y hy_target
  have hInt_sub : DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (d := n) (chartTargetEuclid (n := n) (M := M) α) ⊆ (extChartAt I_hs α).target := by
    intro z hz
    exact hz.1
  have h_within_int : ContDiffWithinAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin n) => f ((extChartAt I_hs α).symm y))
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) y :=
    h_within.mono hInt_sub
  have h_contDiffAt : ContDiffAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin n) => f ((extChartAt I_hs α).symm y)) y :=
    h_within_int.contDiffAt (hOpen.mem_nhds hy)
  apply h_contDiffAt.congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hy] with z hz
  rw [chartSmoothExt_local_apply_of_mem_target (n := n) (M := M) α f hz.1]

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma contDiffAt_chartSmoothExt_local_of_notMem_image_tsupport
    (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (hf_compact : IsCompact (tsupport f)) {y : EuclideanSpace ℝ (Fin n)}
    (hy_off : y ∉ (extChartAt I_hs α) '' (tsupport f)) :
    ContDiffAt ℝ ∞ (chartPullbackZeroExtend (n := n) (M := M) α f) y := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin n)) := (extChartAt I_hs α) '' (tsupport f)
  have hK_compact : IsCompact K := by
    have hsub : tsupport f ⊆ (extChartAt I_hs α).source := by
      intro x hx
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I_hs) (M := M)]
      exact hf_support hx
    have hcont : ContinuousOn (extChartAt I_hs α) (tsupport f) :=
      (continuousOn_extChartAt α).mono hsub
    exact hf_compact.image_of_continuousOn hcont
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_compl_open : IsOpen Kᶜ := hK_closed.isOpen_compl
  have hy_compl : y ∈ Kᶜ := hy_off
  apply ContDiffAt.congr_of_eventuallyEq (f := fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ))
    contDiffAt_const
  filter_upwards [hK_compl_open.mem_nhds hy_compl] with z hz
  exact chartSmoothExt_local_eq_zero_off_image_tsupport
    (n := n) (M := M) α (f := f) hf_support hz

variable [CompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma contDiff_chartSmoothExt_local
    (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f)
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (h_int : chartSmoothExtInteriorSupport_local (n := n) (M := M) α f) :
    ContDiff ℝ ∞ (chartPullbackZeroExtend (n := n) (M := M) α f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro y
  set K : Set (EuclideanSpace ℝ (Fin n)) := (extChartAt I_hs α) '' (tsupport f)
  by_cases hyK : y ∈ K
  · have hy_int : y ∈
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α) :=
      chartSmoothExtInteriorSupport_image_subset_interior_local
        (n := n) (M := M) hf_support h_int hyK
    exact contDiffAt_chartSmoothExt_local_of_mem_interior_target
      (n := n) (M := M) α hf hy_int
  · have hf_compact : IsCompact (tsupport f) := (isClosed_tsupport _).isCompact
    exact contDiffAt_chartSmoothExt_local_of_notMem_image_tsupport
      (n := n) (M := M) α hf_support hf_compact hyK

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma image_extChartAt_tsupport_compact_local
    {f : M → ℝ} {α : M}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    IsCompact ((extChartAt I_hs α) '' (tsupport f)) := by
  have h_support_compact : IsCompact (tsupport f) := (isClosed_tsupport _).isCompact
  have h_support_ext_source : tsupport f ⊆ (extChartAt I_hs α).source := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hf_support hx
  have h_cont : ContinuousOn (extChartAt I_hs α) (tsupport f) :=
    (continuousOn_extChartAt α).mono h_support_ext_source
  exact h_support_compact.image_of_continuousOn h_cont

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma hasCompactSupport_chartSmoothExt_local
    (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    HasCompactSupport (chartPullbackZeroExtend (n := n) (M := M) α f) := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin n)) := (extChartAt I_hs α) '' (tsupport f)
  have hK_compact : IsCompact K :=
    image_extChartAt_tsupport_compact_local (n := n) (M := M) (f := f) (α := α) hf_support
  apply HasCompactSupport.of_support_subset_isCompact hK_compact
  intro y hy_support
  by_contra hyK
  apply hy_support
  exact chartSmoothExt_local_eq_zero_off_image_tsupport
    (n := n) (M := M) α (f := f) hf_support hyK

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma tsupport_chartSmoothExt_local
    (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    tsupport (chartPullbackZeroExtend (n := n) (M := M) α f) ⊆
      (extChartAt I_hs α) '' (tsupport f) := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin n)) := (extChartAt I_hs α) '' (tsupport f)
  have hK_compact : IsCompact K :=
    image_extChartAt_tsupport_compact_local (n := n) (M := M) (f := f) (α := α) hf_support
  have hK_closed : IsClosed K := hK_compact.isClosed
  have h_support_sub : Function.support (chartPullbackZeroExtend (n := n) (M := M) α f) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    exact chartSmoothExt_local_eq_zero_off_image_tsupport
      (n := n) (M := M) α (f := f) hf_support hyK
  rw [tsupport]
  exact hK_closed.closure_subset_iff.mpr h_support_sub

omit [CompactSpace M] in
private lemma chartSmoothExt_ae_eq_chartPushed_interior_local
    (α : M) (u : M → ℝ) :
    chartPullbackZeroExtend (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x) =ᵐ[volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))]
      chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u := by
  have hOpen : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α)) := by
    apply DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
    exact chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α
  refine (MeasureTheory.ae_restrict_iff' hOpen.measurableSet).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  exact chartSmoothExt_local_eq_chartPushed_on_target α u hy.1

omit [CompactSpace M] in
theorem wkpNormChart_eq_finset_sum_withBoundary
    [CompactSpace M]
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (u : M → ℝ) :
    wkpNormChart (n := n) (M := M) k p u =
      ∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
              (I := I_hs) (M := M),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) k p
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
          (chartTargetEuclid (n := n) (M := M) α) := by
  classical
  unfold wkpNormChart
  set f : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) k p
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
      (chartTargetEuclid (n := n) (M := M) α) with hf_def
  have hf_zero_off : ∀ α : M, α ∉
      DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I_hs) (M := M) → f α = 0 := by
    intro α hα
    have hρ_zero : ∀ x : M, (DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I_hs M α : M → ℝ) x = 0 := by
      intro x
      exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_weight_zero_of_notMem
        (I := I_hs) (M := M) hα x
    have hChartPushed_zero : chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u =
        (fun _ => (0 : ℝ)) := by
      funext y
      unfold chartPushed
      rw [hρ_zero]
      ring
    change DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) k p
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
      (chartTargetEuclid (n := n) (M := M) α) = 0
    rw [hChartPushed_zero]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace_zero_fun_zero
      (d := n) hp
      (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  rw [tsum_eq_sum hf_zero_off]

omit [CompactSpace M] in
theorem mul_smooth_chart_bound_explicit_form_withBoundary_of_per_chart
    [CompactSpace M]
    {p : ℝ} (hp : (n : ℝ) < p)
    (Bα : M → ℝ)
    (hBα_nn : ∀ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
              (I := I_hs) (M := M), 0 ≤ Bα α)
    (hBα_per_chart : ∀ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
                (I := I_hs) (M := M),
        ∀ {u v : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u → ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ v →
          AllChartsInteriorSupport (n := n) (M := M) u →
          AllChartsInteriorSupport (n := n) (M := M) v →
          ∀ {uMax vMax : ℝ}, 0 ≤ uMax → 0 ≤ vMax →
            (∀ x : M, ‖u x‖ ≤ uMax) → (∀ x : M, ‖v x‖ ≤ vMax) →
            DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                (d := n) 1 (ENNReal.ofReal p)
                (chartPushed (n := n) (M := M)
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
                  (fun x => u x * v x))
                (chartTargetEuclid (n := n) (M := M) α) ≤
              ENNReal.ofReal vMax *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                  (d := n) 1 (ENNReal.ofReal p)
                  (chartPushed (n := n) (M := M)
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
                  (chartTargetEuclid (n := n) (M := M) α) +
              ENNReal.ofReal uMax *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                  (d := n) 1 (ENNReal.ofReal p)
                  (chartPushed (n := n) (M := M)
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v)
                  (chartTargetEuclid (n := n) (M := M) α) +
              ENNReal.ofReal (Bα α * uMax * vMax)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {u v : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u → ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ v →
        AllChartsInteriorSupport (n := n) (M := M) u →
        AllChartsInteriorSupport (n := n) (M := M) v →
        ∀ {uMax vMax : ℝ}, 0 ≤ uMax → 0 ≤ vMax →
          (∀ x : M, ‖u x‖ ≤ uMax) → (∀ x : M, ‖v x‖ ≤ vMax) →
          wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p)
              (fun x => u x * v x) ≤
            ENNReal.ofReal vMax *
              wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u +
            ENNReal.ofReal uMax *
              wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) v +
            ENNReal.ofReal (B * uMax * vMax) := by
  classical
  have hd_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hd_one_le : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := NeZero.one_le
    exact_mod_cast this
  have hp_pos : 0 < p := lt_of_le_of_lt hd_pos.le hp
  have hp_one : (1 : ℝ) ≤ p := by linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I_hs) (M := M)
    with hS_def
  refine ⟨∑ α ∈ S, Bα α, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun α hα => hBα_nn α hα)
  intro u v hu hv h_int_u h_int_v uMax vMax huMax_nn hvMax_nn hu_bound hv_bound
  rw [wkpNormChart_eq_finset_sum_withBoundary (n := n) (M := M) 1 hp_enn_one
      (fun x => u x * v x),
    wkpNormChart_eq_finset_sum_withBoundary (n := n) (M := M) 1 hp_enn_one u,
    wkpNormChart_eq_finset_sum_withBoundary (n := n) (M := M) 1 hp_enn_one v]
  have hBα_bound : ∀ α ∈ S,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
            (fun x => u x * v x))
          (chartTargetEuclid (n := n) (M := M) α) ≤
        ENNReal.ofReal vMax *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
            (d := n) 1 (ENNReal.ofReal p)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
            (chartTargetEuclid (n := n) (M := M) α) +
        ENNReal.ofReal uMax *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
            (d := n) 1 (ENNReal.ofReal p)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v)
            (chartTargetEuclid (n := n) (M := M) α) +
        ENNReal.ofReal (Bα α * uMax * vMax) := by
    intro α hα
    exact hBα_per_chart α hα hu hv h_int_u h_int_v huMax_nn hvMax_nn hu_bound hv_bound
  refine (Finset.sum_le_sum (fun α hα => hBα_bound α hα)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  set X : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 1 (ENNReal.ofReal p)
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
      (chartTargetEuclid (n := n) (M := M) α) with hX_def
  set Y : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 1 (ENNReal.ofReal p)
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v)
      (chartTargetEuclid (n := n) (M := M) α) with hY_def
  rw [show (∑ α ∈ S, ENNReal.ofReal vMax * X α) =
        ENNReal.ofReal vMax * ∑ α ∈ S, X α from
        (Finset.mul_sum _ _ _).symm,
      show (∑ α ∈ S, ENNReal.ofReal uMax * Y α) =
        ENNReal.ofReal uMax * ∑ α ∈ S, Y α from
        (Finset.mul_sum _ _ _).symm]
  refine add_le_add (le_refl _) ?_
  have h_sum_ofReal : ∑ α ∈ S, ENNReal.ofReal (Bα α * uMax * vMax) =
      ENNReal.ofReal (∑ α ∈ S, Bα α * uMax * vMax) := by
    refine (ENNReal.ofReal_sum_of_nonneg ?_).symm
    intro α hα
    exact mul_nonneg (mul_nonneg (hBα_nn α hα) huMax_nn) hvMax_nn
  rw [h_sum_ofReal]
  have h_factor : ∑ α ∈ S, Bα α * uMax * vMax = (∑ α ∈ S, Bα α) * uMax * vMax := by
    rw [show (∑ α ∈ S, Bα α * uMax * vMax) = ∑ α ∈ S, Bα α * (uMax * vMax) from
      Finset.sum_congr rfl (fun α _ => by ring),
      ← Finset.sum_mul]
    ring
  rw [h_factor]

omit [CompactSpace M] in
theorem mul_smooth_chart_bound_withBoundary_interior_of_per_chart
    [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p)
    (Bα : M → ℝ)
    (hBα_nn : ∀ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
              (I := I_hs) (M := M), 0 ≤ Bα α)
    (hBα_per_chart : ∀ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
                (I := I_hs) (M := M),
        ∀ {u v : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u → ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ v →
          AllChartsInteriorSupport (n := n) (M := M) u →
          AllChartsInteriorSupport (n := n) (M := M) v →
          ∀ {uMax vMax : ℝ}, 0 ≤ uMax → 0 ≤ vMax →
            (∀ x : M, ‖u x‖ ≤ uMax) → (∀ x : M, ‖v x‖ ≤ vMax) →
            DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                (d := n) 1 (ENNReal.ofReal p)
                (chartPushed (n := n) (M := M)
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
                  (fun x => u x * v x))
                (chartTargetEuclid (n := n) (M := M) α) ≤
              ENNReal.ofReal vMax *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                  (d := n) 1 (ENNReal.ofReal p)
                  (chartPushed (n := n) (M := M)
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
                  (chartTargetEuclid (n := n) (M := M) α) +
              ENNReal.ofReal uMax *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                  (d := n) 1 (ENNReal.ofReal p)
                  (chartPushed (n := n) (M := M)
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v)
                  (chartTargetEuclid (n := n) (M := M) α) +
              ENNReal.ofReal (Bα α * uMax * vMax))
    (hMembership : ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        MemWkpChart (n := n) (M := M) 1 (ENNReal.ofReal p) u) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u v : M → ℝ},
        ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u → ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ v →
        AllChartsInteriorSupport (n := n) (M := M) u →
        AllChartsInteriorSupport (n := n) (M := M) v →
        wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) (fun x => u x * v x) ≤
          ENNReal.ofReal C *
            wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u *
            wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) v := by
  classical
  obtain ⟨B, hB_nn, hB_bound⟩ :=
    mul_smooth_chart_bound_explicit_form_withBoundary_of_per_chart
      (n := n) (M := M) hp Bα hBα_nn hBα_per_chart
  obtain ⟨M_M, hM_M_nn, hM_M_bound⟩ :=
    smooth_manifold_morrey_sup_bound_uniform_withBoundary
      (n := n) (M := M) g hp
  set C : ℝ := 2 * M_M + B * M_M ^ 2 with hC_def
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ 2 * M_M := mul_nonneg (by norm_num) hM_M_nn
    have h2 : 0 ≤ B * M_M ^ 2 := mul_nonneg hB_nn (sq_nonneg _)
    linarith
  refine ⟨C, hC_nn, ?_⟩
  intro u v hu hv h_int_u h_int_v
  have hd_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hd_one_le : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := NeZero.one_le
    exact_mod_cast this
  have hp_pos : 0 < p := lt_of_le_of_lt hd_pos.le hp
  have hp_one : (1 : ℝ) ≤ p := by linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  set NU : ℝ≥0∞ := wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u with hNU_def
  set NV : ℝ≥0∞ := wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) v with hNV_def
  have hNU_lt : NU < ⊤ :=
    wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp_enn_one (hMembership hu h_int_u)
  have hNV_lt : NV < ⊤ :=
    wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp_enn_one (hMembership hv h_int_v)
  have hNU_ne_top : NU ≠ ⊤ := hNU_lt.ne
  have hNV_ne_top : NV ≠ ⊤ := hNV_lt.ne
  set uMax : ℝ := M_M * NU.toReal with huMax_def
  set vMax : ℝ := M_M * NV.toReal with hvMax_def
  have huMax_nn : 0 ≤ uMax := mul_nonneg hM_M_nn ENNReal.toReal_nonneg
  have hvMax_nn : 0 ≤ vMax := mul_nonneg hM_M_nn ENNReal.toReal_nonneg
  have hu_bound : ∀ x : M, ‖u x‖ ≤ uMax := fun x => hM_M_bound hu h_int_u x
  have hv_bound : ∀ x : M, ‖v x‖ ≤ vMax := fun x => hM_M_bound hv h_int_v x
  have h_explicit := hB_bound hu hv h_int_u h_int_v huMax_nn hvMax_nn hu_bound hv_bound
  refine h_explicit.trans ?_
  have h_ofReal_vMax : ENNReal.ofReal vMax = ENNReal.ofReal M_M * NV := by
    rw [hvMax_def]
    rw [ENNReal.ofReal_mul hM_M_nn, ENNReal.ofReal_toReal hNV_ne_top]
  have h_ofReal_uMax : ENNReal.ofReal uMax = ENNReal.ofReal M_M * NU := by
    rw [huMax_def]
    rw [ENNReal.ofReal_mul hM_M_nn, ENNReal.ofReal_toReal hNU_ne_top]
  have h_ofReal_B_uMax_vMax : ENNReal.ofReal (B * uMax * vMax) =
      ENNReal.ofReal (B * M_M ^ 2) * NU * NV := by
    have h_eq : B * uMax * vMax = B * M_M ^ 2 * NU.toReal * NV.toReal := by
      rw [huMax_def, hvMax_def]
      ring
    rw [h_eq]
    have h_BM2_nn : 0 ≤ B * M_M ^ 2 := mul_nonneg hB_nn (sq_nonneg _)
    have h_BM2_NU_nn : 0 ≤ B * M_M ^ 2 * NU.toReal :=
      mul_nonneg h_BM2_nn ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_mul h_BM2_NU_nn, ENNReal.ofReal_mul h_BM2_nn,
      ENNReal.ofReal_toReal hNU_ne_top, ENNReal.ofReal_toReal hNV_ne_top]
  rw [h_ofReal_vMax, h_ofReal_uMax, h_ofReal_B_uMax_vMax]
  have h_sum_le : ENNReal.ofReal M_M + ENNReal.ofReal M_M + ENNReal.ofReal (B * M_M ^ 2) ≤
      ENNReal.ofReal C := by
    rw [show (ENNReal.ofReal M_M + ENNReal.ofReal M_M : ℝ≥0∞) =
      ENNReal.ofReal (M_M + M_M) from
      (ENNReal.ofReal_add hM_M_nn hM_M_nn).symm,
      show (ENNReal.ofReal (M_M + M_M) + ENNReal.ofReal (B * M_M ^ 2) : ℝ≥0∞) =
        ENNReal.ofReal ((M_M + M_M) + (B * M_M ^ 2)) from
      (ENNReal.ofReal_add (by linarith) (mul_nonneg hB_nn (sq_nonneg _))).symm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hC_def]
    linarith
  have h_LHS_eq : ENNReal.ofReal M_M * NV * NU + ENNReal.ofReal M_M * NU * NV +
      ENNReal.ofReal (B * M_M ^ 2) * NU * NV =
    (ENNReal.ofReal M_M + ENNReal.ofReal M_M + ENNReal.ofReal (B * M_M ^ 2)) * NU * NV := by
    ring
  rw [h_LHS_eq]
  exact mul_le_mul' (mul_le_mul' h_sum_le (le_refl _)) (le_refl _)

omit [CompactSpace M] in
theorem MemWkpChart_of_contMDiff_AllChartsInteriorSupport
    [CompactSpace M]
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) :
    MemWkpChart (n := n) (M := M) 1 p u := by
  classical
  intro β
  set fβ : M → ℝ := fun x : M =>
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
      : C^∞⟮I_hs, M; ℝ⟯) x * u x
  have hfβ_smooth : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ fβ :=
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M β
        : C^∞⟮I_hs, M; ℝ⟯).contMDiff).mul hu
  have hΩ_open : IsOpen
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) β)) := by
    apply DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
    exact chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) β
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
    (d := n) 1 p
    (chartPushed (n := n) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u)
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) β))
  have h_pou_support_chart_source : tsupport fβ ⊆ (chartAt (EuclideanHalfSpace n) β).source :=
    pou_mul_subset_chart_source_local β u
  have h_int_image : (extChartAt I_hs β) '' (tsupport fβ) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) β) :=
    chartSmoothExtInteriorSupport_image_subset_interior_local
      (β := β) h_pou_support_chart_source (h_int β)
  set ext_β : EuclideanSpace ℝ (Fin n) → ℝ := chartPullbackZeroExtend β fβ with hext_β_def
  have hext_β_smooth : ContDiff ℝ ∞ ext_β :=
    contDiff_chartSmoothExt_local β hfβ_smooth h_pou_support_chart_source (h_int β)
  have hext_β_compact : HasCompactSupport ext_β :=
    hasCompactSupport_chartSmoothExt_local β h_pou_support_chart_source
  have hext_β_support : tsupport ext_β ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) β) :=
    (tsupport_chartSmoothExt_local β h_pou_support_chart_source).trans h_int_image
  have hext_β_W1p : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := n) 1 p ext_β
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) β)) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := n) hΩ_open hext_β_smooth hext_β_compact hext_β_support hp 1
  have h_ae : ext_β =ᵐ[volume.restrict
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) β))]
      chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) β u :=
    chartSmoothExt_ae_eq_chartPushed_interior_local β u
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (d := n) hp hΩ_open h_ae).mp hext_β_W1p

omit [CompactSpace M] in
theorem mul_smooth_chart_bound_withBoundary_interior
    [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p)
    (Bα : M → ℝ)
    (hBα_nn : ∀ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
              (I := I_hs) (M := M), 0 ≤ Bα α)
    (hBα_per_chart : ∀ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
                (I := I_hs) (M := M),
        ∀ {u v : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u → ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ v →
          AllChartsInteriorSupport (n := n) (M := M) u →
          AllChartsInteriorSupport (n := n) (M := M) v →
          ∀ {uMax vMax : ℝ}, 0 ≤ uMax → 0 ≤ vMax →
            (∀ x : M, ‖u x‖ ≤ uMax) → (∀ x : M, ‖v x‖ ≤ vMax) →
            DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                (d := n) 1 (ENNReal.ofReal p)
                (chartPushed (n := n) (M := M)
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
                  (fun x => u x * v x))
                (chartTargetEuclid (n := n) (M := M) α) ≤
              ENNReal.ofReal vMax *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                  (d := n) 1 (ENNReal.ofReal p)
                  (chartPushed (n := n) (M := M)
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
                  (chartTargetEuclid (n := n) (M := M) α) +
              ENNReal.ofReal uMax *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
                  (d := n) 1 (ENNReal.ofReal p)
                  (chartPushed (n := n) (M := M)
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v)
                  (chartTargetEuclid (n := n) (M := M) α) +
              ENNReal.ofReal (Bα α * uMax * vMax)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u v : M → ℝ},
        ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u → ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ v →
        AllChartsInteriorSupport (n := n) (M := M) u →
        AllChartsInteriorSupport (n := n) (M := M) v →
        wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) (fun x => u x * v x) ≤
          ENNReal.ofReal C *
            wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u *
            wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) v := by
  classical
  have hd_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hd_one_le : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := NeZero.one_le
    exact_mod_cast this
  have hp_pos : 0 < p := lt_of_le_of_lt hd_pos.le hp
  have hp_one : (1 : ℝ) ≤ p := by linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  exact mul_smooth_chart_bound_withBoundary_interior_of_per_chart
    (n := n) (M := M) g hp Bα hBα_nn hBα_per_chart
    (fun {u} hu h_int => MemWkpChart_of_contMDiff_AllChartsInteriorSupport
      (n := n) (M := M) hp_enn_one hu h_int)

private noncomputable def chartLifted_local (α : M) (v : M → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact fun y =>
    if y ∈ (extChartAt I_hs α).target then v ((extChartAt I_hs α).symm y) else 0

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma chartLifted_local_apply_of_mem_target
    (α : M) (v : M → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt I_hs α).target) :
    chartLifted_local (n := n) (M := M) α v y = v ((extChartAt I_hs α).symm y) := by
  classical
  change (if y ∈ (extChartAt I_hs α).target then v ((extChartAt I_hs α).symm y)
    else 0) = v ((extChartAt I_hs α).symm y)
  rw [ite_eq_left hy]

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma chartLifted_local_apply_of_notMem_target
    (α : M) (v : M → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ (extChartAt I_hs α).target) :
    chartLifted_local (n := n) (M := M) α v y = 0 := by
  classical
  change (if y ∈ (extChartAt I_hs α).target then v ((extChartAt I_hs α).symm y)
    else 0) = 0
  rw [ite_eq_right hy]

omit [CompactSpace M] in
private lemma chartPushed_eq_chartPushed_mul_chartLifted_local
    (α : M) (u v : M → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt I_hs α).target) :
    chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x) y =
      chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u y *
        chartLifted_local (n := n) (M := M) α v y := by
  classical
  rw [chartLifted_local_apply_of_mem_target (n := n) (M := M) α v hy]
  unfold chartPushed
  ring

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma chartLifted_local_apply_norm_le
    (α : M) (v : M → ℝ) {vMax : ℝ}
    (hv_bound : ∀ x : M, ‖v x‖ ≤ vMax) (hvMax_nn : 0 ≤ vMax)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖chartLifted_local (n := n) (M := M) α v y‖ ≤ vMax := by
  classical
  by_cases hy : y ∈ (extChartAt I_hs α).target
  · rw [chartLifted_local_apply_of_mem_target (n := n) (M := M) α v hy]
    exact hv_bound _
  · rw [chartLifted_local_apply_of_notMem_target (n := n) (M := M) α v hy, norm_zero]
    exact hvMax_nn

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma chartLifted_local_eq_chartSmoothExt_local
    (α : M) (v : M → ℝ) :
    chartLifted_local (n := n) (M := M) α v =
      chartPullbackZeroExtend (n := n) (M := M) α v := by
  funext y; rfl

omit [CompactSpace M] in
private lemma chartPushed_mul_eq_chartPushed_mul_chartLifted_local_ae
    (α : M) (u v : M → ℝ) :
    (fun y : EuclideanSpace ℝ (Fin n) => chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x) y) =ᵐ[volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))]
      fun y : EuclideanSpace ℝ (Fin n) =>
        chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u y *
          chartLifted_local (n := n) (M := M) α v y := by
  classical
  have hΩ_open : IsOpen
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) := by
    apply DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
    exact chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α
  refine (MeasureTheory.ae_restrict_iff' hΩ_open.measurableSet).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  exact chartPushed_eq_chartPushed_mul_chartLifted_local
    (n := n) (M := M) α u v hy.1

omit [CompactSpace M] in
private lemma eLpNorm_chartPushed_mul_le_vMax_eLpNorm_chartPushed_u
    (α : M) {u v : M → ℝ} {vMax : ℝ}
    (hv_bound : ∀ x : M, ‖v x‖ ≤ vMax) (_hvMax_nn : 0 ≤ vMax)
    (hf : AEStronglyMeasurable
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x))
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))))
    (q : ℝ≥0∞) :
    eLpNorm (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α
        (fun x => u x * v x)) q
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal vMax *
        eLpNorm (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := chartPushed (n := n) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
    (c := vMax) hf ?_ q
  refine Filter.Eventually.of_forall (fun y => ?_)
  unfold chartPushed
  set ρy : ℝ := ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
    : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) ((extChartAt I_hs α).symm y) with hρy_def
  set xy : M := (extChartAt I_hs α).symm y with hxy_def
  have hρy_nn : 0 ≤ ρy := by
    rw [hρy_def]
    exact (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M).nonneg α xy
  have h_norm_uv : ‖ρy * (u xy * v xy)‖ = ρy * ‖u xy‖ * ‖v xy‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρy_nn,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
  have h_norm_v : ‖ρy * u xy‖ = ρy * ‖u xy‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρy_nn, Real.norm_eq_abs]
  rw [h_norm_uv, h_norm_v]
  calc
    ρy * ‖u xy‖ * ‖v xy‖
        ≤ ρy * ‖u xy‖ * vMax := by
          gcongr
          exact hv_bound _
    _ = vMax * (ρy * ‖u xy‖) := by ring

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Intrinsic/Algebra.lean ======
