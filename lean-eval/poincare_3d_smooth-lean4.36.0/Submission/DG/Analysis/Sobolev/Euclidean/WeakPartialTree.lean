-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Lp/Multiplication.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialSource.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Submission.DG.Analysis.Sobolev.Euclidean.DivergenceForm
import Submission.DG.Analysis.Sobolev.Euclidean.SliceWkp
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/Multiplication.lean ======
section


noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

theorem exists_lp_sum_mul_norm_sq_le
    {P ι κ : Type*} [MeasurableSpace P] [Fintype ι] [Fintype κ] {μ : Measure P}
    (a : ι → κ → P → ℝ) (ha : ∀ i j, MemLp (a i j) ∞ μ)
    (C : ι → κ → ℝ)
    (hbound : ∀ i j, ∀ᵐ p ∂μ, ‖a i j p‖ ≤ C i j)
    (V : P → ℝ) (hV : MemLp V 2 μ) :
    ∃ E : κ → Lp ℝ 2 μ,
      (∀ j, E j =ᵐ[μ] fun p => ∑ i, a i j p * V p) ∧
      ∑ j, ‖E j‖ ^ 2 ≤ (∑ j, (∑ i, C i j) ^ 2) * ‖hV.toLp V‖ ^ 2 := by
  have hmem (j) : MemLp (fun p => ∑ i, a i j p * V p) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ => (ha i j).mul (r := 2) hV
  let E : κ → Lp ℝ 2 μ := fun j => (hmem j).toLp (fun p => ∑ i, a i j p * V p)
  have hE (j) : E j =ᵐ[μ] fun p => ∑ i, a i j p * V p := (hmem j).coeFn_toLp
  have hn (j) : ‖E j‖ ≤ (∑ i, C i j) * ‖hV.toLp V‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hE j, hV.coeFn_toLp, ae_all_iff.mpr (fun i => hbound i j)] with p hp hVp hCp
    rw [hp, hVp, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (norm_mul (a i j p) (V p)).le.trans
      (mul_le_mul_of_nonneg_right (hCp i) (norm_nonneg _))
  refine ⟨E, hE, ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc
    ‖E j‖ ^ 2 ≤ ((∑ i, C i j) * ‖hV.toLp V‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hn j) 2
    _ = (∑ i, C i j) ^ 2 * ‖hV.toLp V‖ ^ 2 := mul_pow _ _ _

end MeasureTheory

namespace MeasureTheory

theorem norm_varying_coefficient_sum_le
    {P ι : Type*} [MeasurableSpace P] [Fintype ι] {μ : Measure P}
    (a : ι → P → ℝ) (ha : ∀ i, MemLp (a i) ∞ μ)
    (C : ι → ℝ)
    (hbound : ∀ i, ∀ᵐ p ∂μ, ‖a i p‖ ≤ C i)
    (V : ι → Lp ℝ 2 μ) (F : Lp ℝ 2 μ)
    (hF : F =ᵐ[μ] fun p => ∑ i, a i p * V i p) :
    ‖F‖ ≤ ∑ i, C i * ‖V i‖ := by
  classical
  have hmem (i : ι) : MemLp (fun p => a i p * V i p) 2 μ :=
    (ha i).fun_mul (Lp.memLp (V i))
  let E : ι → Lp ℝ 2 μ := fun i => (hmem i).toLp (fun p => a i p * V i p)
  have hE (i : ι) : E i =ᵐ[μ] fun p => a i p * V i p := (hmem i).coeFn_toLp
  have hEnorm (i : ι) : ‖E i‖ ≤ C i * ‖V i‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hE i, hbound i] with p hp hbp
    rw [hp, norm_mul]
    exact mul_le_mul_of_nonneg_right hbp (norm_nonneg _)
  have hFE : F = ∑ i, E i := by
    apply Lp.ext
    have hsum : (∑ i, E i : Lp ℝ 2 μ) =ᵐ[μ] fun p => ∑ i, E i p := by
      filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset ι) E] with p hp
      simpa only [Finset.sum_apply] using hp
    filter_upwards [hF, hsum, ae_all_iff.mpr hE] with p hFp hs hEp
    calc
      F p = ∑ i, a i p * V i p := hFp
      _ = ∑ i, E i p := Finset.sum_congr rfl (fun i _ => (hEp i).symm)
      _ = (∑ i, E i) p := hs.symm
  rw [hFE]
  calc
    ‖∑ i, E i‖ ≤ ∑ i, ‖E i‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * ‖V i‖ := Finset.sum_le_sum (fun i _ => hEnorm i)

theorem norm_double_varying_coefficient_sum_le
    {P ι κ : Type*} [MeasurableSpace P] [Fintype ι] [Fintype κ] {μ : Measure P}
    (a : ι → κ → P → ℝ) (ha : ∀ i j, MemLp (a i j) ∞ μ)
    (C : ι → κ → ℝ)
    (hbound : ∀ i j, ∀ᵐ p ∂μ, ‖a i j p‖ ≤ C i j)
    (V : ι → Lp ℝ 2 μ) (F : Lp ℝ 2 μ)
    (hF : F =ᵐ[μ] fun p => ∑ i, ∑ j, a i j p * V i p) :
    ‖F‖ ≤ ∑ i, ∑ j, C i j * ‖V i‖ := by
  classical
  have hmem (i : ι) (j : κ) : MemLp (fun p => a i j p * V i p) 2 μ :=
    (ha i j).fun_mul (Lp.memLp (V i))
  let E : ι → κ → Lp ℝ 2 μ := fun i j =>
    (hmem i j).toLp (fun p => a i j p * V i p)
  have hE (i : ι) (j : κ) : E i j =ᵐ[μ] fun p => a i j p * V i p :=
    (hmem i j).coeFn_toLp
  have hEnorm (i : ι) (j : κ) : ‖E i j‖ ≤ C i j * ‖V i‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hE i j, hbound i j] with p hp hbp
    rw [hp, norm_mul]
    exact mul_le_mul_of_nonneg_right hbp (norm_nonneg _)
  have hsum : (∑ i, ∑ j, E i j : Lp ℝ 2 μ) =ᵐ[μ]
      fun p => ∑ i, ∑ j, E i j p := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset ι)
      (fun i => ∑ j, E i j),
      ae_all_iff.mpr (fun i => Lp.coeFn_finsetSum (Finset.univ : Finset κ) (E i))]
      with p hp hpi
    rw [hp, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (hpi i).trans (Finset.sum_apply p _ _)
  have hFE : F = ∑ i, ∑ j, E i j := by
    apply Lp.ext
    filter_upwards [hF, hsum, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hE i))]
      with p hFp hs hEp
    calc
      F p = ∑ i, ∑ j, a i j p * V i p := hFp
      _ = ∑ i, ∑ j, E i j p := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact (hEp i j).symm
      _ = (∑ i, ∑ j, E i j) p := hs.symm
  rw [hFE]
  calc
    ‖∑ i, ∑ j, E i j‖ ≤ ∑ i, ‖∑ j, E i j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖E i j‖ := by
      exact Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, C i j * ‖V i‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hEnorm i j

end MeasureTheory
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/Multiplication.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialSource.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem exists_lp_product_weakPartial_norm_le
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {Ω : Set E}
    (hΩ : IsOpen Ω) (k : Fin d)
    (u v : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    {A : Z × E → ℝ}
    (hA : MemLp A ∞ (μ.prod (volume.restrict Ω)))
    (hDA : MemLp (fun p => fderiv ℝ (fun x => A (p.1, x)) p.2 (EuclideanSpace.single k 1))
      ∞ (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A (t, x)) Ω)
    (hweak : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => v (t, x)) (fun x => u (t, x)) Ω)
    (C D : ℝ)
    (hC : ∀ᵐ p ∂μ.prod (volume.restrict Ω), ‖A p‖ ≤ C)
    (hD : ∀ᵐ p ∂μ.prod (volume.restrict Ω),
      ‖fderiv ℝ (fun x => A (p.1, x)) p.2 (EuclideanSpace.single k 1)‖ ≤ D) :
    ∃ w : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (w =ᵐ[μ.prod (volume.restrict Ω)] fun p =>
        A p * v p + fderiv ℝ (fun x => A (p.1, x)) p.2 (EuclideanSpace.single k 1) * u p) ∧
      (∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => w (t, x)) (fun x => A (t, x) * u (t, x)) Ω) ∧
      ‖w‖ ≤ C * ‖v‖ + D * ‖u‖ := by
  obtain ⟨w, hw, hweakw⟩ := exists_lp_product_weakPartial (by norm_num) hΩ k u v
    hA hDA hAsmooth hweak
  refine ⟨w, hw, hweakw, ?_⟩
  let a : Bool → Z × E → ℝ := fun b => if b then A else
    fun p => fderiv ℝ (fun x => A (p.1, x)) p.2 (EuclideanSpace.single k 1)
  let K : Bool → ℝ := fun b => if b then C else D
  let V : Bool → Lp ℝ 2 (μ.prod (volume.restrict Ω)) := fun b => if b then v else u
  have ha (b) : MemLp (a b) ∞ (μ.prod (volume.restrict Ω)) := by
    cases b
    · exact hDA
    · exact hA
  have hb (b) : ∀ᵐ p ∂μ.prod (volume.restrict Ω), ‖a b p‖ ≤ K b := by
    cases b
    · exact hD
    · exact hC
  have hsum : w =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ b, a b p * V b p := by
    simpa only [Fintype.sum_bool, a, V, Bool.false_eq_true, ↓reduceIte, add_comm] using hw
  have hn := norm_varying_coefficient_sum_le a ha K hb V w hsum
  simpa only [Fintype.sum_bool, K, V, Bool.false_eq_true, ↓reduceIte, add_comm] using hn

theorem exists_lp_sum_product_weakPartial_norm_le
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z} {Ω : Set E}
    (hΩ : IsOpen Ω) (k : Fin d)
    (V H : ι → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (A : ι → Z × E → ℝ)
    (hA : ∀ i, MemLp (A i) ∞ (μ.prod (volume.restrict Ω)))
    (hDA : ∀ i, MemLp (fun p => fderiv ℝ (fun x => A i (p.1, x)) p.2
      (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ i, ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A i (t, x)) Ω)
    (hweak : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => H i (t, x)) (fun x => V i (t, x)) Ω)
    (C D : ι → ℝ)
    (hC : ∀ i, ∀ᵐ p ∂μ.prod (volume.restrict Ω), ‖A i p‖ ≤ C i)
    (hD : ∀ i, ∀ᵐ p ∂μ.prod (volume.restrict Ω),
      ‖fderiv ℝ (fun x => A i (p.1, x)) p.2 (EuclideanSpace.single k 1)‖ ≤ D i) :
    ∃ S F : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (S =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i, A i p * V i p) ∧
      (F =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i,
        (A i p * H i p +
          fderiv ℝ (fun x => A i (p.1, x)) p.2 (EuclideanSpace.single k 1) * V i p)) ∧
      (∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => F (t, x)) (fun x => S (t, x)) Ω) ∧
      ‖F‖ ≤ ∑ i, (C i * ‖H i‖ + D i * ‖V i‖) := by
  classical
  let ν := μ.prod (volume.restrict Ω)
  choose W hW hWweak hWnorm using fun i => exists_lp_product_weakPartial_norm_le hΩ k
    (V i) (H i) (hA i) (hDA i) (hAsmooth i) (hweak i) (C i) (D i) (hC i) (hD i)
  have hS : MemLp (fun p => ∑ i, A i p * V i p) 2 ν :=
    memLp_finsetSum Finset.univ fun i _ => (hA i).mul (Lp.memLp (V i))
  let S := hS.toLp (fun p => ∑ i, A i p * V i p)
  let F : Lp ℝ 2 ν := ∑ i, W i
  have hF : F =ᵐ[ν] fun p => ∑ i, W i p := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset ι) W] with p hp
    simpa only [F, Finset.sum_apply] using hp
  have hFformula : F =ᵐ[ν] fun p => ∑ i,
      (A i p * H i p +
        fderiv ℝ (fun x => A i (p.1, x)) p.2 (EuclideanSpace.single k 1) * V i p) := by
    filter_upwards [hF, ae_all_iff.mpr hW] with p hp hWp
    rw [hp]
    exact Finset.sum_congr rfl fun i _ => hWp i
  refine ⟨S, F, hS.coeFn_toLp, hFformula, ?_, ?_⟩
  · have hVI := ae_all_iff.mpr (fun i =>
      (((hA i).mul (r := 2) (Lp.memLp (V i))).prodMk_left (by norm_num)))
    have hWI := ae_all_iff.mpr (fun i => (Lp.memLp (W i)).prodMk_left (by norm_num))
    filter_upwards [ae_all_iff.mpr hWweak, hVI, hWI,
      Measure.ae_ae_of_ae_prod hS.coeFn_toLp, Measure.ae_ae_of_ae_prod hF]
      with t hwt hvt hFt hSt hFvt
    intro φ hφ hφc hφs
    have hI i : Integrable (fun x => A i (t, x) * V i (t, x) *
        fderiv ℝ φ x (EuclideanSpace.single k 1)) (volume.restrict Ω) :=
      (hvt i).locallyIntegrable (by norm_num) |>.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ (EuclideanSpace.single k 1))
    have hJ i : Integrable (fun x => W i (t, x) * φ x) (volume.restrict Ω) :=
      (hFt i).locallyIntegrable (by norm_num) |>.integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφc
    calc
      (∫ x in Ω, S (t, x) * fderiv ℝ φ x (EuclideanSpace.single k 1)) =
          ∫ x in Ω, (∑ i, A i (t, x) * V i (t, x)) *
            fderiv ℝ φ x (EuclideanSpace.single k 1) := by
        apply integral_congr_ae
        filter_upwards [hSt] with x hx
        rw [hx]
      _ = ∑ i, ∫ x in Ω, A i (t, x) * V i (t, x) *
          fderiv ℝ φ x (EuclideanSpace.single k 1) := by
        simp_rw [Finset.sum_mul]
        exact integral_finsetSum _ fun i _ => hI i
      _ = -∑ i, ∫ x in Ω, W i (t, x) * φ x := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => hwt i φ hφ hφc hφs
      _ = -(∫ x in Ω, (∑ i, W i (t, x)) * φ x) := by
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum _ fun i _ => hJ i]
      _ = -(∫ x in Ω, F (t, x) * φ x) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hFvt] with x hx
        rw [hx]
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hWnorm i)

theorem exists_lp_spatial_weak_partials_of_ae_eq_finite_sum
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z}
    {Ω : Set E} (hΩ : IsOpen Ω)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (Y : ι → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (DY : ι → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (A : ι → Z × E → ℝ)
    (hA : ∀ i, MemLp (A i) ∞ (μ.prod (volume.restrict Ω)))
    (hDA : ∀ i k, MemLp (fun p => fderiv ℝ (fun x => A i (p.1, x)) p.2
      (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ i, ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A i (t, x)) Ω)
    (hYweak : ∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => DY i k (t, x)) (fun x => Y i (t, x)) Ω)
    (hf : f =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i, A i p * Y i p) :
    ∃ Df : Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => Df k (t, x)) (fun x => f (t, x)) Ω) ∧
      (∀ k, Df k =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i,
        (A i p * DY i k p +
          fderiv ℝ (fun x => A i (p.1, x)) p.2 (EuclideanSpace.single k 1) * Y i p)) ∧
      (∀ k, ‖Df k‖ ≤ ∑ i,
        (lpNorm (A i) ∞ (μ.prod (volume.restrict Ω)) * ‖DY i k‖ +
          lpNorm (fun p => fderiv ℝ (fun x => A i (p.1, x)) p.2
            (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖Y i‖)) ∧
    (∀ᵐ t ∂μ, MemWkp 1 2 (fun x => f (t, x)) Ω) ∧
    MemLp (fun t => (iteratedWeakSobolevNorm 1 2
      (fun x => f (t, x)) Ω).toReal) 2 μ := by
  let ν := μ.prod (volume.restrict Ω)
  let DA := fun i k (p : Z × E) =>
    fderiv ℝ (fun x => A i (p.1, x)) p.2 (EuclideanSpace.single k 1)
  let C := fun i => lpNorm (A i) ∞ ν
  let D := fun i k => lpNorm (DA i k) ∞ ν
  have hC (i) : ∀ᵐ p ∂ν, ‖A i p‖ ≤ C i :=
    ae_le_lpNorm_exponent_top (hA i)
  have hD (i k) : ∀ᵐ p ∂ν, ‖DA i k p‖ ≤ D i k :=
    ae_le_lpNorm_exponent_top (hDA i k)
  have hex (k : Fin d) : ∃ S G : Lp ℝ 2 ν,
      (S =ᵐ[ν] fun p => ∑ i, A i p * Y i p) ∧
      (G =ᵐ[ν] fun p => ∑ i, (A i p * DY i k p + DA i k p * Y i p)) ∧
      (∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => G (t, x)) (fun x => S (t, x)) Ω) ∧
      ‖G‖ ≤ ∑ i, (C i * ‖DY i k‖ + D i k * ‖Y i‖) := by
    exact exists_lp_sum_product_weakPartial_norm_le
      hΩ k Y (fun i => DY i k) A hA (fun i => hDA i k) hAsmooth
      (fun i => hYweak i k) C (fun i => D i k) hC (fun i => hD i k)
  choose S Df hS hDf hweak hnorm using hex
  have hDfweak (k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => Df k (t, x)) (fun x => f (t, x)) Ω := by
    filter_upwards [hweak k, Measure.ae_ae_of_ae_prod ((hS k).trans hf.symm)] with t ht he
    exact hasWeakPartialDeriv_congr_ae hΩ k he ht
  have hWkp := ae_memWkp_one_and_memLp_wkpNorm_of_weak_partials hΩ
    (by norm_num) (by norm_num) (Lp.memLp f) (fun k => Lp.memLp (Df k)) hDfweak
  exact ⟨Df, hDfweak, hDf, hnorm, hWkp.1, hWkp.2⟩

theorem exists_lp_spatial_weak_partials_of_ae_eq_finite_sum_family
    {Z ι κ : Type*} [Fintype ι] [MeasurableSpace Z]
    {μ : Measure Z} {Ω : Set E} (hΩ : IsOpen Ω)
    (F : κ → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (Y : κ → ι → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (DY : κ → ι → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (A : κ → ι → Z × E → ℝ)
    (hA : ∀ k i, MemLp (A k i) ∞ (μ.prod (volume.restrict Ω)))
    (hDA : ∀ k i j, MemLp
      (fun p => fderiv ℝ (fun x => A k i (p.1, x)) p.2
        (EuclideanSpace.single j 1)) ∞ (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ k i, ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A k i (t, x)) Ω)
    (hYweak : ∀ k i j, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv j
        (fun x => DY k i j (t, x)) (fun x => Y k i (t, x)) Ω)
    (hF : ∀ k, F k =ᵐ[μ.prod (volume.restrict Ω)]
      fun p => ∑ i, A k i p * Y k i p) :
    ∃ DF : κ → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (∀ k j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun x => DF k j (t, x)) (fun x => F k (t, x)) Ω) ∧
      (∀ k j, DF k j =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i,
        (A k i p * DY k i j p +
          fderiv ℝ (fun x => A k i (p.1, x)) p.2
            (EuclideanSpace.single j 1) * Y k i p)) ∧
      (∀ k j, ‖DF k j‖ ≤ ∑ i,
        (lpNorm (A k i) ∞ (μ.prod (volume.restrict Ω)) * ‖DY k i j‖ +
          lpNorm (fun p => fderiv ℝ (fun x => A k i (p.1, x)) p.2
            (EuclideanSpace.single j 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖Y k i‖)) := by
  classical
  choose DF hDF hDFformula hDFnorm using fun k =>
    exists_lp_spatial_weak_partials_of_ae_eq_finite_sum hΩ (F k) (Y k) (DY k) (A k)
      (fun i => hA k i) (fun i j => hDA k i j) (fun i => hAsmooth k i)
      (fun i j => hYweak k i j) (hF k)
  exact ⟨DF, (fun k j => hDF k j), (fun k j => hDFformula k j),
    (fun k j => (hDFnorm k).1 j)⟩


theorem exists_lp_second_spatial_weak_partials_of_ae_eq_finite_sum
    {Z ι κ : Type*} [Fintype ι] [MeasurableSpace Z]
    {μ : Measure Z} {Ω : Set E} (hΩ : IsOpen Ω)
    (F : κ → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (Y : κ → ι → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (DY : κ → ι → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (DDY : κ → ι → Fin d → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (A : κ → ι → Z × E → ℝ)
    (hA : ∀ k i, MemLp (A k i) ∞ (μ.prod (volume.restrict Ω)))
    (hDA : ∀ k i j, MemLp
      (fun p => fderiv ℝ (fun x => A k i (p.1, x)) p.2
        (EuclideanSpace.single j 1)) ∞ (μ.prod (volume.restrict Ω)))
    (hDDA : ∀ k i j l, MemLp
      (fun p => fderiv ℝ (fun x => fderiv ℝ (fun y => A k i (p.1, y)) x
        (EuclideanSpace.single j 1)) p.2 (EuclideanSpace.single l 1)) ∞
          (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ k i, ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A k i (t, x)) Ω)
    (hDAsmooth : ∀ k i j, ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => fderiv ℝ (fun y => A k i (t, y)) x (EuclideanSpace.single j 1)) Ω)
    (hYweak : ∀ k i j, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv j
        (fun x => DY k i j (t, x)) (fun x => Y k i (t, x)) Ω)
    (hDYweak : ∀ k i j l, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv l
        (fun x => DDY k i j l (t, x)) (fun x => DY k i j (t, x)) Ω)
    (hF : ∀ k, F k =ᵐ[μ.prod (volume.restrict Ω)]
      fun p => ∑ i, A k i p * Y k i p)
    : ∃ DF : κ → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (∀ k j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun x => DF k j (t, x)) (fun x => F k (t, x)) Ω) ∧
      (∀ k j, DF k j =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i,
        (A k i p * DY k i j p +
          fderiv ℝ (fun x => A k i (p.1, x)) p.2
            (EuclideanSpace.single j 1) * Y k i p)) ∧
      (∀ k j, ‖DF k j‖ ≤ ∑ i,
        (lpNorm (A k i) ∞ (μ.prod (volume.restrict Ω)) * ‖DY k i j‖ +
          lpNorm (fun p => fderiv ℝ (fun x => A k i (p.1, x)) p.2
            (EuclideanSpace.single j 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖Y k i‖)) ∧
      ∃ DDF : κ → Fin d → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)),
        (∀ k l m, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv m
          (fun x => DDF k l m (t, x)) (fun x => DF k l (t, x)) Ω) ∧
        (∀ k l m, DDF k l m =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i,
          (A k i p * DDY k i l m p +
            fderiv ℝ (fun x => A k i (p.1, x)) p.2
              (EuclideanSpace.single m 1) * DY k i l p +
            fderiv ℝ (fun x => A k i (p.1, x)) p.2
              (EuclideanSpace.single l 1) * DY k i m p +
            fderiv ℝ (fun x => fderiv ℝ (fun y => A k i (p.1, y)) x
              (EuclideanSpace.single l 1)) p.2 (EuclideanSpace.single m 1) * Y k i p)) ∧
        (∀ k l m, ‖DDF k l m‖ ≤ ∑ i,
          (lpNorm (A k i) ∞ (μ.prod (volume.restrict Ω)) * ‖DDY k i l m‖ +
            lpNorm (fun p => fderiv ℝ (fun x => A k i (p.1, x)) p.2
              (EuclideanSpace.single m 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖DY k i l‖ +
            lpNorm (fun p => fderiv ℝ (fun x => A k i (p.1, x)) p.2
              (EuclideanSpace.single l 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖DY k i m‖ +
            lpNorm (fun p => fderiv ℝ (fun x => fderiv ℝ (fun y => A k i (p.1, y)) x
                (EuclideanSpace.single l 1)) p.2 (EuclideanSpace.single m 1)) ∞
              (μ.prod (volume.restrict Ω)) * ‖Y k i‖)) := by
  classical
  obtain ⟨DF, hDF, hDFformula, hDFnorm⟩ :=
    exists_lp_spatial_weak_partials_of_ae_eq_finite_sum_family hΩ F Y DY A hA hDA hAsmooth hYweak hF
  let ι' := ι ⊕ ι
  have hex (k₀ : κ) : ∃ DDF : Fin d → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (∀ l m, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv m
        (fun x => DDF l m (t, x)) (fun x => DF k₀ l (t, x)) Ω) ∧
      (∀ l m, DDF l m =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i,
        (A k₀ i p * DDY k₀ i l m p +
          fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2
            (EuclideanSpace.single m 1) * DY k₀ i l p +
          fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2
            (EuclideanSpace.single l 1) * DY k₀ i m p +
          fderiv ℝ (fun x => fderiv ℝ (fun y => A k₀ i (p.1, y)) x
            (EuclideanSpace.single l 1)) p.2 (EuclideanSpace.single m 1) * Y k₀ i p)) ∧
      (∀ l m, ‖DDF l m‖ ≤ ∑ i,
        (lpNorm (A k₀ i) ∞ (μ.prod (volume.restrict Ω)) * ‖DDY k₀ i l m‖ +
          lpNorm (fun p => fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2
            (EuclideanSpace.single m 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖DY k₀ i l‖ +
          lpNorm (fun p => fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2
            (EuclideanSpace.single l 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖DY k₀ i m‖ +
          lpNorm (fun p => fderiv ℝ (fun x => fderiv ℝ (fun y => A k₀ i (p.1, y)) x
              (EuclideanSpace.single l 1)) p.2 (EuclideanSpace.single m 1)) ∞
            (μ.prod (volume.restrict Ω)) * ‖Y k₀ i‖)) := by
    let Y' : Fin d → ι' → Lp ℝ 2 (μ.prod (volume.restrict Ω)) := fun l s =>
      match s with
      | Sum.inl i => DY k₀ i l
      | Sum.inr i => Y k₀ i
    let DY' : Fin d → ι' → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)) := fun l s m =>
      match s with
      | Sum.inl i => DDY k₀ i l m
      | Sum.inr i => DY k₀ i m
    let A' : Fin d → ι' → Z × E → ℝ := fun l s =>
      match s with
      | Sum.inl i => A k₀ i
      | Sum.inr i => fun p => fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2 (EuclideanSpace.single l 1)
    have hA' : ∀ j s, MemLp (A' j s) ∞ (μ.prod (volume.restrict Ω)) := by
      intro j s; rcases s with i | i
      · exact hA k₀ i
      · exact hDA k₀ i j
    have hDA' : ∀ j s l, MemLp (fun p => fderiv ℝ (fun x => A' j s (p.1, x)) p.2
        (EuclideanSpace.single l 1)) ∞ (μ.prod (volume.restrict Ω)) := by
      intro j s l; rcases s with i | i
      · exact hDA k₀ i l
      · exact hDDA k₀ i j l
    have hAsmooth' : ∀ j s, ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A' j s (t, x)) Ω := by
      intro j s; rcases s with i | i
      · exact hAsmooth k₀ i
      · exact hDAsmooth k₀ i j
    have hYweak' : ∀ j s l, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv l
        (fun x => DY' j s l (t, x)) (fun x => Y' j s (t, x)) Ω := by
      intro j s l; rcases s with i | i
      · exact hDYweak k₀ i j l
      · exact hYweak k₀ i l
    have hF' : ∀ l, DF k₀ l =ᵐ[μ.prod (volume.restrict Ω)]
        fun p => ∑ s, A' l s p * Y' l s p := by
      intro l
      have hj := hDFformula k₀ l
      filter_upwards [hj] with p hp
      rw [hp]
      rw [Fintype.sum_sum_type]
      simp only [A', Y']
      simp_rw [Finset.sum_add_distrib]
    obtain ⟨DDF, hDDF, hDDFformula, hDDFnorm⟩ :=
      exists_lp_spatial_weak_partials_of_ae_eq_finite_sum_family hΩ (fun l => DF k₀ l) Y' DY' A'
        hA' hDA' hAsmooth' hYweak' hF'
    have hformula : ∀ l m, DDF l m =ᵐ[μ.prod (volume.restrict Ω)] fun p => ∑ i,
        (A k₀ i p * DDY k₀ i l m p +
          fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2
            (EuclideanSpace.single m 1) * DY k₀ i l p +
          fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2
            (EuclideanSpace.single l 1) * DY k₀ i m p +
          fderiv ℝ (fun x => fderiv ℝ (fun y => A k₀ i (p.1, y)) x
            (EuclideanSpace.single l 1)) p.2 (EuclideanSpace.single m 1) * Y k₀ i p) := by
      intro l m
      filter_upwards [hDDFformula l m] with p hp
      rw [hp, Fintype.sum_sum_type]
      simp only [A', Y', DY']
      simp_rw [Finset.sum_add_distrib]
      ring
    have hnorm : ∀ l m, ‖DDF l m‖ ≤ ∑ i,
        (lpNorm (A k₀ i) ∞ (μ.prod (volume.restrict Ω)) * ‖DDY k₀ i l m‖ +
          lpNorm (fun p => fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2
            (EuclideanSpace.single m 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖DY k₀ i l‖ +
          lpNorm (fun p => fderiv ℝ (fun x => A k₀ i (p.1, x)) p.2
            (EuclideanSpace.single l 1)) ∞ (μ.prod (volume.restrict Ω)) * ‖DY k₀ i m‖ +
          lpNorm (fun p => fderiv ℝ (fun x => fderiv ℝ (fun y => A k₀ i (p.1, y)) x
              (EuclideanSpace.single l 1)) p.2 (EuclideanSpace.single m 1)) ∞
            (μ.prod (volume.restrict Ω)) * ‖Y k₀ i‖) := by
      intro l m
      have hn := hDDFnorm l m
      rw [Fintype.sum_sum_type] at hn
      simp only [A', Y', DY'] at hn
      simp_rw [Finset.sum_add_distrib] at hn
      simpa only [Finset.sum_add_distrib, add_assoc] using hn
    exact ⟨DDF, hDDF, hformula, hnorm⟩
  choose DDF hDDF hDDFformula hDDFnorm using hex
  exact ⟨DF, hDF, hDFformula, hDFnorm, DDF, hDDF, hDDFformula, hDDFnorm⟩
end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem memWkp_of_weak_partial_tree
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (u : ∀ n : ℕ, (Fin n → Fin d) → E → ℝ)
    (hLp : ∀ n α, MemLp (u n α) p (volume.restrict Ω))
    (hweak : ∀ n α i,
      DeGiorgi.HasWeakPartialDeriv i (u (n + 1) (Fin.cons i α)) (u n α) Ω) :
    ∀ k, MemWkp k p (u 0 (fun i : Fin 0 => Fin.elim0 i)) Ω := by
  have hnode : ∀ k n α, MemWkp k p (u n α) Ω := by
    intro k
    induction k with
    | zero =>
        intro n α
        exact hLp n α
    | succ k ih =>
        intro n α
        apply memWkp_succ_of_hasWeakPartialDeriv hp hΩ (hLp n α)
        · intro i
          exact ih (n + 1) (Fin.cons i α)
        · intro i
          exact hweak n α i
  intro k
  exact hnode k 0 (fun i : Fin 0 => Fin.elim0 i)

theorem ae_memWkp_of_weak_partial_tree
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (u : ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ)
    (hLp : ∀ n α, MemLp (u n α) p (μ.prod (volume.restrict Ω)))
    (hweak : ∀ n α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => u (n + 1) (Fin.cons i α) (t, x))
        (fun x => u n α (t, x)) Ω) :
    ∀ k, ∀ᵐ t ∂μ,
      MemWkp k p (fun x => u 0 (fun i : Fin 0 => Fin.elim0 i) (t, x)) Ω := by
  have hslices {f : Z × E → ℝ}
      (hf : MemLp f p (μ.prod (volume.restrict Ω))) :
      ∀ᵐ t ∂μ, MemLp (fun x => f (t, x)) p (volume.restrict Ω) := by
    by_cases hptop : p = ⊤
    · subst p
      exact hf.prodMk_left_top
    · exact hf.prodMk_left hptop
  have hnode : ∀ k n α, ∀ᵐ t ∂μ,
      MemWkp k p (fun x => u n α (t, x)) Ω := by
    intro k
    induction k with
    | zero =>
        intro n α
        exact hslices (hLp n α)
    | succ k ih =>
        intro n α
        have hchild : ∀ i : Fin d, ∀ᵐ t ∂μ,
            MemWkp k p
              (fun x => u (n + 1) (Fin.cons i α) (t, x)) Ω := by
          intro i
          exact ih (n + 1) (Fin.cons i α)
        have hchild' := ae_all_iff.mpr hchild
        have hderiv : ∀ i : Fin d, ∀ᵐ t ∂μ,
            DeGiorgi.HasWeakPartialDeriv i
              (fun x => u (n + 1) (Fin.cons i α) (t, x))
              (fun x => u n α (t, x)) Ω :=
          fun i => hweak n α i
        have hderiv' := ae_all_iff.mpr hderiv
        have hbase := hslices (hLp n α)
        filter_upwards [hbase, hchild', hderiv'] with t ht htc htd
        apply memWkp_succ_of_hasWeakPartialDeriv hp hΩ ht
          (g := fun i x => u (n + 1) (Fin.cons i α) (t, x))
        · exact htc
        · exact htd
  intro k
  exact hnode k 0 (fun i : Fin 0 => Fin.elim0 i)

theorem ae_memWkp_and_memLp_wkpNorm_of_finite_weak_partial_tree
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {Ω : Set E} (hΩ : IsOpen Ω) (K : ℕ)
    (u : ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ)
    (hLp : ∀ n ≤ K, ∀ α, MemLp (u n α) p (μ.prod (volume.restrict Ω)))
    (hweak : ∀ n < K, ∀ α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => u (n + 1) (Fin.cons i α) (t, x))
        (fun x => u n α (t, x)) Ω) :
    (∀ᵐ t ∂μ,
      MemWkp K p
        (fun x => u 0 (fun i : Fin 0 => Fin.elim0 i) (t, x)) Ω) ∧
      MemLp
        (fun t =>
          (iteratedWeakSobolevNorm K p
            (fun x => u 0 (fun i : Fin 0 => Fin.elim0 i) (t, x)) Ω).toReal) p μ := by
  have hnode : ∀ k n α, n + k ≤ K → (∀ᵐ t ∂μ,
      MemWkp k p (fun x => u n α (t, x)) Ω) ∧
      MemLp
        (fun t => (iteratedWeakSobolevNorm k p
          (fun x => u n α (t, x)) Ω).toReal) p μ := by
    intro k
    induction k with
    | zero =>
        intro n α hn
        have hslice := (hLp n (by omega) α).prodMk_left hpt
        refine ⟨hslice, ?_⟩
        simpa only [wkpNorm_zero] using (hLp n (by omega) α).eLpNorm_toReal hpt
    | succ k ih =>
        intro n α hn
        let V : Z × E → ℝ := u n α
        let W : Fin d → Z × E → ℝ := fun i => u (n + 1) (Fin.cons i α)
        have hW : ∀ i, ∀ᵐ t ∂μ,
            MemWkp k p (fun x => W i (t, x)) Ω := by
          intro i
          exact (ih (n + 1) (Fin.cons i α) (by omega)).1
        have hWnorm : ∀ i, MemLp
            (fun t => (iteratedWeakSobolevNorm k p
              (fun x => W i (t, x)) Ω).toReal) p μ := by
          intro i
          exact (ih (n + 1) (Fin.cons i α) (by omega)).2
        have hstep := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials
          hΩ hp hpt (V := V) (W := W) (hLp n (by omega) α) hW hWnorm
          (hweak n (by omega) α)
        simpa only [V, W] using hstep
  exact hnode K 0 (fun i : Fin 0 => Fin.elim0 i) (by omega)

theorem ae_memWkp_and_memLp_wkpNorm_of_weak_partial_tree
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {Ω : Set E} (hΩ : IsOpen Ω)
    (u : ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ)
    (hLp : ∀ n α, MemLp (u n α) p (μ.prod (volume.restrict Ω)))
    (hweak : ∀ n α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => u (n + 1) (Fin.cons i α) (t, x))
        (fun x => u n α (t, x)) Ω) :
    ∀ k, (∀ᵐ t ∂μ,
      MemWkp k p
        (fun x => u 0 (fun i : Fin 0 => Fin.elim0 i) (t, x)) Ω) ∧
      MemLp
        (fun t =>
          (iteratedWeakSobolevNorm k p
            (fun x => u 0 (fun i : Fin 0 => Fin.elim0 i) (t, x)) Ω).toReal) p μ := by
  intro k
  exact ae_memWkp_and_memLp_wkpNorm_of_finite_weak_partial_tree hp hpt hΩ k u
    (fun n _ => hLp n) (fun n _ => hweak n)

theorem eq_of_finite_weak_partial_trees
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) (N : ℕ)
    (P Q : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (hP : ∀ m < N, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω)
    (hQ : ∀ m < N, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω)
    (hroot : P 0 (fun i => Fin.elim0 i) = Q 0 (fun i => Fin.elim0 i)) :
    ∀ m ≤ N, ∀ β, P m β = Q m β := by
  have hslice (V : Lp ℝ p (μ.prod (volume.restrict Ω))) :
      ∀ᵐ t ∂μ, MemLp (fun z => V (t, z)) p (volume.restrict Ω) := by
    by_cases hpt : p = ⊤
    · subst p
      exact (Lp.memLp V).prodMk_left_top
    · exact (Lp.memLp V).prodMk_left hpt
  intro m
  induction m with
  | zero =>
    intro hm β
    have he : β = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
    simpa only [he] using hroot
  | succ m ih =>
    intro hm β
    obtain ⟨i, γ, rfl⟩ : ∃ (i : Fin d) (γ : Fin m → Fin d), β = Fin.cons i γ :=
      ⟨β 0, Fin.tail β, (Fin.cons_self_tail β).symm⟩
    have hprev := ih (by omega) γ
    have hqw := hQ m (by omega) γ i
    rw [← hprev] at hqw
    apply Lp.ext_curry
    filter_upwards [hP m (by omega) γ i, hqw,
      hslice (P (m + 1) (Fin.cons i γ)), hslice (Q (m + 1) (Fin.cons i γ))] with t ht hu hv hw
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ ht hu (hv.locallyIntegrable hp) (hw.locallyIntegrable hp)

theorem exists_lp_weak_partial_tree_of_finite_orders
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (U : Z × E → ℝ)
    (h : ∀ N : ℕ, ∃ P : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)),
      (P 0 (fun i => Fin.elim0 i) =ᵐ[μ.prod (volume.restrict Ω)] U) ∧
      ∀ m < N, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω) :
    ∃ P : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)),
      (P 0 (fun i => Fin.elim0 i) =ᵐ[μ.prod (volume.restrict Ω)] U) ∧
      ∀ m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω := by
  choose T hT hTw using h
  let P := fun m β => T m m β
  refine ⟨P, hT 0, ?_⟩
  intro m β i
  have hroot : T (m + 1) 0 (fun i => Fin.elim0 i) = T m 0 (fun i => Fin.elim0 i) :=
    Lp.ext ((hT (m + 1)).trans (Filter.EventuallyEq.symm (hT m)))
  have he := eq_of_finite_weak_partial_trees hp hΩ m (T (m + 1)) (T m)
    (fun k hk γ j => hTw (m + 1) k (by omega) γ j) (hTw m) hroot m le_rfl β
  have hw := hTw (m + 1) m (by omega) β i
  rw [he] at hw
  exact hw

theorem continuousOn_wkpNorm_of_finite_weak_partial_tree
    {A : Type*} [TopologicalSpace A] {s : Set A}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} (hΩ : IsOpen Ω) (N : ℕ)
    (U : ∀ m : ℕ, (Fin m → Fin d) → A → Lp ℝ p (volume.restrict Ω))
    (hcont : ∀ m ≤ N, ∀ β, ContinuousOn (U m β) s)
    (hweak : ∀ m < N, ∀ β i, ∀ t ∈ s, DeGiorgi.HasWeakPartialDeriv i
      (U (m + 1) (Fin.cons i β) t) (U m β t) Ω) :
    ContinuousOn (fun t => (iteratedWeakSobolevNorm N p
      (U 0 (fun i => Fin.elim0 i) t) Ω).toReal) s := by
  have hp : 1 ≤ p := Fact.out
  have hmem : ∀ k n β, n + k ≤ N → ∀ t ∈ s, MemWkp k p (U n β t) Ω := by
    intro k
    induction k with
    | zero =>
      intro n β hn t ht
      exact Lp.memLp (U n β t)
    | succ k ih =>
      intro n β hn t ht
      exact memWkp_succ_of_hasWeakPartialDeriv hp hΩ (Lp.memLp (U n β t))
        (fun i => ih (n + 1) (Fin.cons i β) (by omega) t ht) (fun i => hweak n (by omega) β i t ht)
  have hnode : ∀ k n β, n + k ≤ N → ContinuousOn
      (fun t => (iteratedWeakSobolevNorm k p (U n β t) Ω).toReal) s := by
    intro k
    induction k with
    | zero =>
      intro n β hn
      simpa only [wkpNorm_zero, Lp.norm_def] using (hcont n (by omega) β).norm
    | succ k ih =>
      intro n β hn
      have heq : EqOn (fun t => (iteratedWeakSobolevNorm (k + 1) p (U n β t) Ω).toReal)
          (fun t => ‖U n β t‖ + ∑ i : Fin d,
            (iteratedWeakSobolevNorm k p (U (n + 1) (Fin.cons i β) t) Ω).toReal) s := by
        intro t ht
        have hu := hmem (k + 1) n β hn t ht
        have he (i : Fin d) : chosenWeakPartialOrZero p i (U n β t) Ω =ᵐ[volume.restrict Ω]
            U (n + 1) (Fin.cons i β) t :=
          DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ
            (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p i)
            (hweak n (by omega) β i t ht)
            ((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p i).locallyIntegrable hp)
            ((Lp.memLp (U (n + 1) (Fin.cons i β) t)).locallyIntegrable hp)
        dsimp only
        rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial]
        simp_rw [wkpNorm_congr_ae hp hΩ (he _)]
        rw [ENNReal.toReal_add (Lp.memLp (U n β t)).ne
          (ENNReal.sum_ne_top.mpr fun i _ =>
            (wkpNorm_lt_top_of_memWkp (hmem k (n + 1) (Fin.cons i β) (by omega) t ht)).ne),
          ENNReal.toReal_sum (fun i _ =>
            (wkpNorm_lt_top_of_memWkp (hmem k (n + 1) (Fin.cons i β) (by omega) t ht)).ne)]
        rfl
      exact ((hcont n (by omega) β).norm.add
        (continuousOn_finsetSum _ fun i _ => ih (n + 1) (Fin.cons i β) (by omega))).congr heq
  exact hnode N 0 (fun i => Fin.elim0 i) (by omega)

theorem tendsto_wkpNorm_sub_of_finite_weak_partial_tree
    {A : Type*} [TopologicalSpace A] {s : Set A}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} (hΩ : IsOpen Ω) (N : ℕ)
    (U : ∀ m : ℕ, (Fin m → Fin d) → A → Lp ℝ p (volume.restrict Ω))
    (hcont : ∀ m ≤ N, ∀ β, ContinuousOn (U m β) s)
    (hweak : ∀ m < N, ∀ β i, ∀ t ∈ s, DeGiorgi.HasWeakPartialDeriv i
      (U (m + 1) (Fin.cons i β) t) (U m β t) Ω)
    {t₀ : A} (ht₀ : t₀ ∈ s) :
    Tendsto (fun t => (iteratedWeakSobolevNorm N p
      (fun z => U 0 (fun i => Fin.elim0 i) t z - U 0 (fun i => Fin.elim0 i) t₀ z) Ω).toReal)
      (𝓝[s] t₀) (𝓝 0) := by
  have hp : 1 ≤ p := Fact.out
  have hlp (m β t) : LocallyIntegrable (U m β t) (volume.restrict Ω) :=
    (Lp.memLp (U m β t)).locallyIntegrable hp
  have hw (m) (hm : m < N) (β i) (t) (ht : t ∈ s) : DeGiorgi.HasWeakPartialDeriv i
      (U (m + 1) (Fin.cons i β) t - U (m + 1) (Fin.cons i β) t₀ : Lp ℝ p (volume.restrict Ω))
      (U m β t - U m β t₀ : Lp ℝ p (volume.restrict Ω)) Ω := by
    have hadd := DeGiorgi.HasWeakPartialDeriv.add (hweak m hm β i t ht)
      (DeGiorgi.HasWeakPartialDeriv.const_smul (hweak m hm β i t₀ ht₀) (-1))
      (hlp m β t) (by simpa only [smul_eq_mul, neg_one_mul, Pi.neg_def] using (hlp m β t₀).neg)
      (hlp (m + 1) (Fin.cons i β) t)
      (by simpa only [smul_eq_mul, neg_one_mul, Pi.neg_def] using (hlp (m + 1) (Fin.cons i β) t₀).neg)
    have hsub : DeGiorgi.HasWeakPartialDeriv i
        (fun z => U (m + 1) (Fin.cons i β) t z - U (m + 1) (Fin.cons i β) t₀ z)
        (fun z => U m β t z - U m β t₀ z) Ω := by
      simpa only [Pi.add_def, smul_eq_mul, neg_one_mul, sub_eq_add_neg] using hadd
    exact hsub.congr_ae (Filter.EventuallyEq.symm (Lp.coeFn_sub _ _))
      (Filter.EventuallyEq.symm (Lp.coeFn_sub _ _))
  have hc := continuousOn_wkpNorm_of_finite_weak_partial_tree hΩ N
    (fun m β t => U m β t - U m β t₀)
    (fun m hm β => (hcont m hm β).sub continuousOn_const) hw
  have hc' : ContinuousOn (fun t => (iteratedWeakSobolevNorm N p
      (fun z => U 0 (fun i => Fin.elim0 i) t z - U 0 (fun i => Fin.elim0 i) t₀ z) Ω).toReal) s :=
    hc.congr fun t _ => congrArg ENNReal.toReal
      (wkpNorm_congr_ae hp hΩ (Lp.coeFn_sub _ _)).symm
  have hlim := hc' t₀ ht₀
  simpa only [ContinuousWithinAt, sub_self, wkpNorm_zero_fun_zero hp hΩ, ENNReal.toReal_zero] using hlim


end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem memWkp_of_finite_weak_partial_tree
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) (K : ℕ)
    (u : ∀ n : ℕ, (Fin n → Fin d) → E → ℝ)
    (hLp : ∀ n ≤ K, ∀ α, MemLp (u n α) p (volume.restrict Ω))
    (hweak : ∀ n < K, ∀ α i,
      DeGiorgi.HasWeakPartialDeriv i (u (n + 1) (Fin.cons i α)) (u n α) Ω) :
    MemWkp K p (u 0 (fun i : Fin 0 => Fin.elim0 i)) Ω := by
  have hnode : ∀ k n α, n + k ≤ K → MemWkp k p (u n α) Ω := by
    intro k
    induction k with
    | zero =>
        intro n α hn
        exact hLp n (by omega) α
    | succ k ih =>
        intro n α hn
        apply memWkp_succ_of_hasWeakPartialDeriv hp hΩ (hLp n (by omega) α)
        · intro i
          exact ih (n + 1) (Fin.cons i α) (by omega)
        · intro i
          exact hweak n (by omega) α i
  exact hnode K 0 (fun i : Fin 0 => Fin.elim0 i) (by omega)


end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree.lean ======
