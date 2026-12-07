-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/EnergyDecay.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/GradientRegularity.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/HarmonicComparison.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/HolderRegularity.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/GradientRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Euclidean.Harmonic.Comparison
import Submission.DG.Analysis.Asymptotics.PowerDecay
import Submission.DG.Analysis.Asymptotics.GeometricDecay
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Submission.DG.Analysis.Integration.Integral.MeanSquareDeviation
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.CampanatoGradient
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import Submission.DG.Analysis.Convex.CoordinateBox

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/EnergyDecay.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_weak_energy_power_bound_of_arbitrarily_small_harmonic_error
    {z : V → F} {R : ℝ}
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∀ (c : V) (s : ℝ), 0 < s → ‖c‖ + s < r →
        ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c s)),
          (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c s) φ →
            (∫ x in ball c s, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
          (∑ i, ∫ x in ball c s, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
            δ * ∑ i, ∫ x in ball c s, ‖(hz i).weakGrad x‖ ^ 2)
    {q : ℝ} (hq : 0 < q) (hq2 : q < 2) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < R ∧ 0 ≤ K ∧
      ∀ c ∈ ball (0 : V) σ, ∀ s : ℝ, 0 < s → s ≤ σ →
        (∑ i, ∫ x in ball c s, ‖(hz i).weakGrad x‖ ^ 2) ≤ K * s ^ q := by
  obtain ⟨θ, hθ, hθ4, hθsmall⟩ := Real.exists_pos_lt_mul_rpow_lt_mul_rpow
    (A := (512 : ℝ)) (p := (2 : ℝ)) (q := q) hq2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
  have hθ1 : θ < 1 := by linarith
  have hθq : 0 < θ ^ q := Real.rpow_pos_of_pos hθ q
  let δ := min 1 (θ ^ q / 4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδq : 2 * δ ≤ θ ^ q / 2 := by
    have h := min_le_right (1 : ℝ) (θ ^ q / 4)
    dsimp only [δ]
    linarith
  have hcontract : 256 * (1 + δ) * θ ^ 2 + 2 * δ ≤ θ ^ q := by
    rw [Real.rpow_two] at hθsmall
    have h := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg θ)
    nlinarith
  obtain ⟨r, hr, hrR, hcomp⟩ := happrox δ hδ
  let σ := r / 3
  have hσ : 0 < σ := div_pos hr (by norm_num)
  have hσR : σ < R := by dsimp only [σ]; linarith
  let M := ∑ i, ∫ x in ball (0 : V) R, ‖(hz i).weakGrad x‖ ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  let K := M / (θ * σ) ^ q
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨σ, K, hσ, hσR, hK, ?_⟩
  intro c hc s hs hsσ
  have hcr : ‖c‖ + σ < r := by
    have hcn := mem_ball_zero_iff.mp hc
    dsimp only [σ] at hcn ⊢
    linarith
  have hball : ball c σ ⊆ ball (0 : V) R := by
    intro x hx
    have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
    exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
  let En (t : ℝ) := ∑ i, ∫ x in ball c t, ‖(hz i).weakGrad x‖ ^ 2
  have hmono : MonotoneOn En (Ioc (0 : ℝ) σ) := by
    intro a ha b hb hab
    apply Finset.sum_le_sum
    intro i hi
    have hbR : ball c b ⊆ ball (0 : V) R := (ball_subset_ball hb.2).trans hball
    have hi : IntegrableOn (fun x => ‖(hz i).weakGrad x‖ ^ 2) (ball (0 : V) R) :=
      (hz i).weakGrad_memLp.norm.integrable_sq
    exact setIntegral_mono_set (hi.mono_set hbR)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (ball_subset_ball hab))
  have hstep (t : ℝ) (ht : 0 < t) (htσ : t ≤ σ) : En (θ * t) ≤ θ ^ q * En t := by
    have htR : ball c t ⊆ ball (0 : V) R := (ball_subset_ball htσ).trans hball
    obtain ⟨h, hh, hEuler, herr⟩ := hcomp c t ht (by linarith)
    let hzt (i : ι) := (hz i).restrict isOpen_ball htR
    have hdec := integral_weakGrad_sq_le_of_harmonic_comparison_error ht
      (mul_nonneg hθ.le ht.le) (by nlinarith : θ * t ≤ t / 4) hzt hh hEuler herr
    rw [mul_div_cancel_right₀ θ ht.ne'] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_right hcontract
      (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _))
  have hgeom (n : ℕ) : En (θ ^ n * σ) ≤ (θ ^ q) ^ n * M := by
    have hnpos (k : ℕ) : 0 < θ ^ k * σ := mul_pos (pow_pos hθ k) hσ
    have hnle (k : ℕ) : θ ^ k * σ ≤ σ :=
      mul_le_of_le_one_left hσ.le (pow_le_one₀ hθ.le hθ1.le)
    have h := le_geom (u := fun k => En (θ ^ k * σ)) hθq.le n (fun k _ => by
      have ht := hstep (θ ^ k * σ) (hnpos k) (hnle k)
      have he : θ ^ (k + 1) * σ = θ * (θ ^ k * σ) := by rw [pow_succ]; ring
      rwa [he])
    have hbase : En σ ≤ M := by
      apply Finset.sum_le_sum
      intro i hi
      exact setIntegral_mono_set (hz i).weakGrad_memLp.norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hball)
    simp only [pow_zero, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hbase (pow_nonneg hθq.le n))
  exact DifferentialGeometry.Analysis.radius_power_bound_of_geometric_decay hθ hθ1 hσ hq.le hM
    hmono hgeom s ⟨hs, hsσ⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/EnergyDecay.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/GradientRegularity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Analysis
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_gradient_excess_power_bound_of_harmonic_error_power_bound
    {z : V → F} {R σ A q : ℝ} (hσ : 0 < σ) (hσR : 2 * σ ≤ R)
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hq4 : q < 4)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (happrox : ∀ c ∈ ball (0 : V) σ, ∀ r : ℝ, 0 < r → r ≤ σ →
      ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c r)),
        (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c r) φ →
          (∫ x in ball c r, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
        (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤ A * r ^ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c ∈ ball (0 : V) σ, ∀ r : ℝ, 0 < r → r ≤ σ →
      (∑ i, ∫ x in ball c r,
        ‖(hz i).weakGrad x - ⨍ y in ball c r, (hz i).weakGrad y‖ ^ 2) ≤ K * r ^ q := by
  let M := ∑ i, ∫ x in ball (0 : V) R, ‖(hz i).weakGrad x‖ ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨K, hK, hpower⟩ := exists_uniform_radius_power_bound_of_decay
    (M := M) (p := 4) (q := q) hσ (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) ≤ 16384) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16386) hA) hM hq hq4
  refine ⟨K, hK, ?_⟩
  intro c hc r hr hrσ
  have hball : ball c σ ⊆ ball (0 : V) R := by
    intro x hx
    have hxc := mem_ball.mp hx
    have hc0 := mem_ball_zero_iff.mp hc
    have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
    exact mem_ball_zero_iff.mpr (by linarith)
  let : IsFiniteMeasure (volume.restrict (ball c σ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let Ex (s : ℝ) := ∑ i, ∫ x in ball c s,
    ‖(hz i).weakGrad x - ⨍ y in ball c s, (hz i).weakGrad y‖ ^ 2
  have hLp (i : ι) : MemLp (hz i).weakGrad 2 (volume.restrict (ball c σ)) :=
    (hz i).weakGrad_memLp.mono_measure (Measure.restrict_mono_set volume hball)
  have hmono : MonotoneOn Ex (Ioc (0 : ℝ) σ) := by
    intro a ha b hb hab
    exact Finset.sum_le_sum fun i _ =>
      monotoneOn_integral_norm_sub_average_sq_ball (hLp i) ha hb hab
  have hEx : 0 ≤ Ex σ := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hExM : Ex σ ≤ M := by
    apply Finset.sum_le_sum
    intro i hi
    have h := integral_norm_sub_average_sq_le_integral_norm_sub_sq (hLp i) (0 : V)
    simp only [sub_zero] at h
    exact h.trans (setIntegral_mono_set (hz i).weakGrad_memLp.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hball))
  apply hpower Ex hmono hEx hExM _ r ⟨hr, hrσ⟩
  intro a ha s hs hsa
  have haR : ball c a ⊆ ball (0 : V) R := (ball_subset_ball ha.2).trans hball
  let hza (i : ι) := (hz i).restrict isOpen_ball haR
  obtain ⟨h, hh, hEuler, herr⟩ := happrox c hc a ha.1 ha.2
  have hexcess := integral_weakGrad_sub_average_sq_le_of_harmonic_comparison
    ha.1 hs.le (by linarith : s ≤ a / 8) hza hh hEuler
  have hratio : 0 ≤ s / a ∧ s / a ≤ 1 :=
    ⟨div_nonneg hs.le ha.1.le, (div_le_one ha.1).mpr (by linarith)⟩
  have hcoef : 2 + 16384 * (s / a) ^ 4 ≤ 16386 := by
    have hp := pow_le_one₀ hratio.1 hratio.2 (n := 4)
    linarith
  have hD0 : 0 ≤ ∑ i, ∫ x in ball c a, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have herror : (2 + 16384 * (s / a) ^ 4) *
      (∑ i, ∫ x in ball c a, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
      (16386 * A) * a ^ q := by
    exact ((mul_le_mul_of_nonneg_right hcoef hD0).trans
      (mul_le_mul_of_nonneg_left herr (by norm_num))).trans_eq (by ring)
  simpa only [Ex, hza, DeGiorgi.MemW1pWitness.restrict, Real.rpow_ofNat] using
    hexcess.trans (add_le_add le_rfl herror)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_contDiffOn_one_of_harmonic_error_power_bound
    {z : V → F} {R σ A q : ℝ} (hσ : 0 < σ) (hσR : 2 * σ ≤ R)
    (hA : 0 ≤ A) (hq2 : 2 < q) (hq4 : q < 4)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousOn z (ball (0 : V) R))
    (happrox : ∀ c ∈ ball (0 : V) σ, ∀ r : ℝ, 0 < r → r ≤ σ →
      ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c r)),
        (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c r) φ →
          (∫ x in ball c r, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
        (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤ A * r ^ q) :
    ContDiffOn ℝ 1 z (ball (0 : V) (σ / 2)) ∧
      ∃ (G : ι → V → V) (C : ι → ℝ),
        (∀ i, 0 ≤ C i) ∧
        (∀ i, G i =ᵐ[volume.restrict (ball (0 : V) (σ / 2))] (hz i).weakGrad) ∧
        (∀ i, ∀ x ∈ ball (0 : V) (σ / 2),
          HasFDerivAt (fun y => z y i) (innerSL ℝ (G i x)) x) ∧
        ∀ i, ∀ x ∈ ball (0 : V) (σ / 2), ∀ y ∈ ball (0 : V) (σ / 2),
          ‖G i x - G i y‖ ≤ C i * ‖x - y‖ ^ ((q - 2) / 2) := by
  obtain ⟨K, hK, hpower⟩ := exists_gradient_excess_power_bound_of_harmonic_error_power_bound
    hσ hσR hA (by linarith : 0 ≤ q) hq4 hz happrox
  have hσR' : σ ≤ R := by linarith
  have hball : ball (0 : V) σ ⊆ ball (0 : V) R := ball_subset_ball hσR'
  have hα : 0 < (q - 2) / 2 := by linarith
  have hα1 : (q - 2) / 2 ≤ 1 := by linarith
  obtain ⟨G, C, hC, hGae, hGc, hHolder⟩ := exists_holder_representative_of_gradient_excess_bound
    hσ hα hα1 hK
    (fun i => (hz i).weakGrad_memLp.mono_measure (Measure.restrict_mono_set volume hball))
    (by
      intro b
      have hb := hpower b.center (b.subset_ball (mem_ball_self b.radius_pos))
        b.radius b.radius_pos b.radius_le
      have he : 2 + 2 * ((q - 2) / 2) = q := by ring
      simpa only [he] using hb)
  have hhalf : ball (0 : V) (σ / 2) ⊆ ball (0 : V) σ := ball_subset_ball (by linarith)
  have hhalfR : ball (0 : V) (σ / 2) ⊆ ball (0 : V) R := hhalf.trans hball
  let hzh (i : ι) := (hz i).restrict isOpen_ball hhalfR
  have hG (i : ι) : G i =ᵐ[volume.restrict (ball (0 : V) (σ / 2))] (hzh i).weakGrad :=
    ae_restrict_of_ae_restrict_of_subset hhalf (hGae i)
  have hzi (i : ι) : ContinuousOn (fun x => z x i) (ball (0 : V) (σ / 2)) :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn (hzc.mono hhalfR)
  have hdiff (i : ι) : ContDiffOn ℝ 1 (fun x => z x i) (ball (0 : V) (σ / 2)) :=
    (hzh i).contDiffOn_one_of_continuousOn_weakGrad isOpen_ball (hzi i) (hGc i) (hG i)
  refine ⟨PiLp.contDiff_toLp.comp_contDiffOn (contDiffOn_pi.mpr hdiff), G, C, hC, hG, ?_, hHolder⟩
  intro i x hx
  exact (hzh i).hasFDerivAt_of_continuousOn_weakGrad isOpen_ball (hzi i) (hGc i) (hG i) hx

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/GradientRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/HarmonicComparison.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_harmonic_replacement_error_bound_of_metric_minimality
    {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {z : V → F} (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) Ω)
    (C : ι → ℝ) (hzC : ∀ᵐ x ∂volume.restrict Ω, ∀ i, |z x i| ≤ C i)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ)
    (hB : ContinuousOn B {y : F | ∀ i, |y i| ≤ C i})
    (A₀ : F →L[ℝ] F →L[ℝ] ℝ) (hsym : ∀ v w, A₀ v w = A₀ w v)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hcoerce : ∀ v, lam * ‖v‖ ^ 2 ≤ A₀ v v)
    (hclose : ∀ y : F, (∀ i, |y i| ≤ C i) → ‖B y - A₀‖ ≤ ε)
    (hmin : ∀ (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) Ω),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) Ω) →
      (∀ᵐ x ∂volume.restrict Ω, ∀ i, |q x i| ≤ C i) →
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in Ω, B (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in Ω, B (q x)
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)))) :
    ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) Ω),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => h x i - z x i) Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, ∀ i, |h x i| ≤ C i) ∧
      (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
        (∫ x in Ω, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
      (∑ i, ∫ x in Ω, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
        (2 * ε / lam) * ∑ i, ∫ x in Ω, ‖(hz i).weakGrad x‖ ^ 2 := by
  classical
  obtain ⟨h, hh, htrace, hhC, hEuler, _⟩ :=
    exists_harmonic_replacement_with_coordinate_bounds (by norm_num : 2 ≤ 2) hΩ hΩb hz C hzC
  let K := {y : F | ∀ i, |y i| ≤ C i}
  have hK : IsCompact K := DifferentialGeometry.Analysis.isCompact_coordinate_box C
  have hBm : Measurable (K.piecewise B 0) :=
    hB.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
  have hm (f : V → F) (hf : MemLp f 2 (volume.restrict Ω))
      (hfK : ∀ᵐ x ∂volume.restrict Ω, f x ∈ K) :
      AEStronglyMeasurable (fun x => B (f x)) (volume.restrict Ω) :=
    (hBm.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable.congr
      (hfK.mono fun x hx => Set.piecewise_eq_of_mem K B 0 hx)
  have hBz := hm z (MemLp.of_eval_piLp fun i => (hz i).memLp) hzC
  have hBh := hm h (MemLp.of_eval_piLp fun i => (hh i).memLp) hhC
  have hle := hmin h hh htrace hhC
  have hle' : (∑ j : Fin 2, ∫ x in Ω, B (z x)
      (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Ω, B (h x)
        (WithLp.toLp 2 (fun i => (hh i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hh i).weakGrad x j)) := by linarith
  refine ⟨h, hh, htrace, hhC, hEuler, ?_⟩
  exact integral_weakGrad_difference_sq_le_of_harmonic_comparison hΩ hz hh htrace hEuler
    A₀ hsym hlam hε hcoerce B
    (fun v w => (hBz.apply_continuousLinearMap v).apply_continuousLinearMap w)
    (fun v w => (hBh.apply_continuousLinearMap v).apply_continuousLinearMap w)
    (hzC.mono fun x hx => hclose (z x) hx) (hhC.mono fun x hx => hclose (h x) hx) hle'

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin m)

theorem exists_uniform_harmonic_comparison_error_of_continuous_metric_minimizer
    {z : V → F} {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousAt z 0) (hz0 : z 0 = 0)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (hB : ContinuousOn B (closedBall (0 : F) a))
    (hsym : ∀ v w, B 0 v w = B 0 w v)
    {lam : ℝ} (hlam : 0 < lam) (hcoerce : ∀ v, lam * ‖v‖ ^ 2 ≤ B 0 v v)
    (hmin : ∀ (c : V) (s : ℝ), 0 < s → ‖c‖ + s < R →
      ∀ (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball c s)),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball c s)) →
      (∀ᵐ x ∂volume.restrict (ball c s), q x ∈ closedBall (0 : F) a) →
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c s, B (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c s, B (q x)
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ (c : V) (s : ℝ),
      0 < s → ‖c‖ + s < r →
      ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c s)),
        (∀ i, DeGiorgi.MemW01p 2 (fun x => h x i - z x i) (ball c s)) ∧
        (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c s) φ →
          (∫ x in ball c s, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
        (∑ i : Fin m, ∫ x in ball c s, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
          δ * ∑ i : Fin m, ∫ x in ball c s, ‖(hz i).weakGrad x‖ ^ 2 := by
  let : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let ε := δ * lam / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hB0 : ContinuousAt B (0 : F) := hB.continuousAt
    (closedBall_mem_nhds (0 : F) ha)
  have hnear : closedBall (0 : F) a ∩ {y | ‖B y - B 0‖ < ε} ∈ 𝓝 (0 : F) :=
    inter_mem (closedBall_mem_nhds _ ha) (by
      have h := hB0.preimage_mem_nhds (ball_mem_nhds _ hε)
      have heq : B ⁻¹' ball (B 0) ε = {y | ‖B y - B 0‖ < ε} := by
        ext y
        simp only [mem_preimage, mem_ball, dist_eq_norm, mem_ofPred_eq]
      rwa [heq] at h)
  obtain ⟨τ, hτ, hbox⟩ :=
    DifferentialGeometry.Analysis.exists_pos_coordinate_box_subset_of_mem_nhds_zero hnear
  obtain ⟨r₀, hr₀, hrange⟩ := DifferentialGeometry.Analysis.exists_source_ball_mapsTo_coordinate_box
    hzc hz0 hτ
  let r := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  refine ⟨r, hr, hrR, ?_⟩
  intro c s hs hcs
  have hball : ball c s ⊆ ball (0 : V) R := by
    intro x hx
    have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
    exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
  have hball₀ : ball c s ⊆ closedBall (0 : V) r₀ := by
    intro x hx
    have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
    exact mem_closedBall_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
  let hzs (i : Fin m) := (hz i).restrict isOpen_ball hball
  have hzbox : ∀ᵐ x ∂volume.restrict (ball c s), ∀ i, |z x i| ≤ τ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hrange x (hball₀ hx)
  have hBbox : ContinuousOn B {y : F | ∀ i, |y i| ≤ τ} :=
    hB.mono (fun y hy => (hbox hy).1)
  have hclose : ∀ y : F, (∀ i, |y i| ≤ τ) → ‖B y - B 0‖ ≤ ε :=
    fun y hy => (hbox hy).2.le
  obtain ⟨h, hh, htrace, _, hEuler, herr⟩ :=
    exists_harmonic_replacement_error_bound_of_metric_minimality isOpen_ball isBounded_ball hzs
      (fun _ => τ) hzbox B hBbox (B 0) hsym hlam hε.le hcoerce hclose
      (fun q hq hqz hqbox => hmin c s hs (hcs.trans hrR) q hq hqz
        (hqbox.mono fun x hx => (hbox hx).1))
  refine ⟨h, hh, htrace, hEuler, ?_⟩
  have heq : 2 * ε / lam = δ := by dsimp only [ε]; field_simp
  simpa only [heq, hzs, DeGiorgi.MemW1pWitness.restrict] using herr

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_holder_harmonic_comparison_of_metric_minimality
    {z : V → F} {c : V} {R α Lz lam : ℝ} (hR : 0 < R) (hα : 0 ≤ α) (hLz : 0 ≤ Lz)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball c R))
    (C : ι → ℝ) (hzC : ∀ᵐ x ∂volume.restrict (ball c R), ∀ i, |z x i| ≤ C i)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) {L : ℝ≥0}
    (hBLip : LipschitzOnWith L B {y : F | ∀ i, |y i| ≤ C i})
    (hzc : ∀ i, |z c i| ≤ C i)
    (hsym : ∀ v w, B (z c) v w = B (z c) w v)
    (hlam : 0 < lam) (hcoerce : ∀ v, lam * ‖v‖ ^ 2 ≤ B (z c) v v)
    (hHolder : ∀ x ∈ ball c R, ‖z x - z c‖ ≤ Lz * ‖x - c‖ ^ α)
    (hmin : ∀ (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball c R)),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball c R)) →
      (∀ᵐ x ∂volume.restrict (ball c R), ∀ i, |q x i| ≤ C i) →
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c R, B (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c R, B (q x)
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)))) :
    ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c R)),
      (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c R) φ →
        (∫ x in ball c R, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
      (∑ i, ∫ x in ball c R, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
        (2 * (L : ℝ) * (Fintype.card ι + 1) * Lz / lam) * R ^ α *
          ∑ i, ∫ x in ball c R, ‖(hz i).weakGrad x‖ ^ 2 := by
  obtain ⟨h, hh, htrace, hhC, hEuler, _⟩ :=
    exists_harmonic_replacement_with_coordinate_bounds (by norm_num : 2 ≤ 2)
      isOpen_ball isBounded_ball hz C hzC
  have hle := hmin h hh htrace hhC
  have hle' : (∑ j : Fin 2, ∫ x in ball c R, B (z x)
      (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in ball c R, B (h x)
        (WithLp.toLp 2 (fun i => (hh i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hh i).weakGrad x j)) := by linarith
  refine ⟨h, hh, hEuler, ?_⟩
  exact integral_weakGrad_difference_sq_le_of_holder_harmonic_comparison hR hα hLz hz hh
    htrace hEuler B (DifferentialGeometry.Analysis.isCompact_coordinate_box C)
    hzC hhC hzc hBLip hsym hlam hcoerce hHolder hle'

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/HarmonicComparison.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/HolderRegularity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_holder_bound_of_local_weak_energy_power_bound
    {z : V → F} {R q K : ℝ} (hR : 0 < R) (hq : 0 < q) (hq2 : q ≤ 2) (hK : 0 ≤ K)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousOn z (ball (0 : V) R))
    (hpower : ∀ c ∈ ball (0 : V) R, ∀ s : ℝ, 0 < s → s ≤ R →
      (∑ i, ∫ x in ball c s, ‖(hz i).weakGrad x‖ ^ 2) ≤ K * s ^ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : V) (R / 2), ∀ y ∈ ball (0 : V) (R / 2),
      ‖z x - z y‖ ≤ C * ‖x - y‖ ^ (q / 2) := by
  apply exists_holder_bound_of_continuous_weak_gradient_power_bound hR
    (by linarith : 0 < q / 2) (by linarith : q / 2 ≤ 1) hz hzc hK
  intro b
  have hb := hpower b.center (b.subset_ball (mem_ball_self b.radius_pos))
    b.radius b.radius_pos b.radius_le
  have heq : 2 * (q / 2) = q := by ring
  simpa only [heq] using hb

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin m)

theorem exists_energy_and_holder_bounds_of_continuous_metric_minimizer
    {z : V → F} {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousOn z (ball (0 : V) R)) (hz0 : z 0 = 0)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (hB : ContinuousOn B (closedBall (0 : F) a))
    (hsym : ∀ v w, B 0 v w = B 0 w v)
    {lam : ℝ} (hlam : 0 < lam) (hcoerce : ∀ v, lam * ‖v‖ ^ 2 ≤ B 0 v v)
    (hmin : ∀ (c : V) (s : ℝ), 0 < s → ‖c‖ + s < R →
      ∀ (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball c s)),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball c s)) →
      (∀ᵐ x ∂volume.restrict (ball c s), q x ∈ closedBall (0 : F) a) →
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c s, B (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c s, B (q x)
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)))) :
    ∃ σ K H : ℝ, 0 < σ ∧ σ < R ∧ 0 ≤ K ∧ 0 ≤ H ∧
      (∀ c ∈ ball (0 : V) σ, ∀ s : ℝ, 0 < s → s ≤ σ →
        (∑ i, ∫ x in ball c s, ‖(hz i).weakGrad x‖ ^ 2) ≤ K * s ^ ((3 : ℝ) / 2)) ∧
      ∀ x ∈ ball (0 : V) (σ / 2), ∀ y ∈ ball (0 : V) (σ / 2),
        ‖z x - z y‖ ≤ H * ‖x - y‖ ^ ((3 : ℝ) / 4) := by
  have hzc0 : ContinuousAt z 0 := hzc.continuousAt (ball_mem_nhds _ hR)
  have happ : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∀ (c : V) (s : ℝ), 0 < s → ‖c‖ + s < r →
        ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c s)),
          (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c s) φ →
            (∫ x in ball c s, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
          (∑ i, ∫ x in ball c s, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
            δ * ∑ i, ∫ x in ball c s, ‖(hz i).weakGrad x‖ ^ 2 := by
    intro δ hδ
    obtain ⟨r, hr, hrR, hc⟩ :=
      exists_uniform_harmonic_comparison_error_of_continuous_metric_minimizer
        hR ha hz hzc0 hz0 B hB hsym hlam hcoerce hmin hδ
    refine ⟨r, hr, hrR, ?_⟩
    intro c s hs hcs
    obtain ⟨h, hh, _, hEuler, herr⟩ := hc c s hs hcs
    exact ⟨h, hh, hEuler, herr⟩
  obtain ⟨σ, K, hσ, hσR, hK, hpower⟩ :=
    exists_weak_energy_power_bound_of_arbitrarily_small_harmonic_error hz happ
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  have hsub : ball (0 : V) σ ⊆ ball (0 : V) R := ball_subset_ball hσR.le
  let hzσ (i : Fin m) := (hz i).restrict isOpen_ball hsub
  obtain ⟨H, hH, hHolder⟩ := exists_holder_bound_of_local_weak_energy_power_bound hσ
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2) hK hzσ (hzc.mono hsub)
    hpower
  refine ⟨σ, K, H, hσ, hσR, hK, hH, hpower, ?_⟩
  norm_num only [show ((3 : ℝ) / 2) / 2 = 3 / 4 by norm_num] at hHolder
  exact hHolder

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/HolderRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/GradientRegularity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin m)

theorem exists_contDiffOn_one_of_continuous_metric_minimizer
    {z : V → F} {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousOn z (ball (0 : V) R)) (hz0 : z 0 = 0)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) {L : ℝ≥0}
    (hBLip : LipschitzOnWith L B (closedBall (0 : F) a))
    (hsym : ∀ y ∈ closedBall (0 : F) a, ∀ v w, B y v w = B y w v)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoerce : ∀ y ∈ closedBall (0 : F) a, ∀ v, lam * ‖v‖ ^ 2 ≤ B y v v)
    (hmin : ∀ (c : V) (s : ℝ), 0 < s → ‖c‖ + s < R →
      ∀ (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball c s)),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball c s)) →
      (∀ᵐ x ∂volume.restrict (ball c s), q x ∈ closedBall (0 : F) a) →
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c s, B (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c s, B (q x)
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)))) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ContDiffOn ℝ 1 z (ball (0 : V) r) ∧
      ∃ (G : Fin m → V → V) (C : Fin m → ℝ),
        (∀ i, 0 ≤ C i) ∧
        (∀ i, G i =ᵐ[volume.restrict (ball (0 : V) r)] (hz i).weakGrad) ∧
        (∀ i, ∀ x ∈ ball (0 : V) r, HasFDerivAt (fun y => z y i) (innerSL ℝ (G i x)) x) ∧
        ∀ i, ∀ x ∈ ball (0 : V) r, ∀ y ∈ ball (0 : V) r,
          ‖G i x - G i y‖ ≤ C i * ‖x - y‖ ^ ((1 : ℝ) / 8) := by
  have h0 : (0 : F) ∈ closedBall 0 a := mem_closedBall_self ha.le
  obtain ⟨σ₀, K, H, hσ₀, hσ₀R, hK, hH, hpower, hHolder⟩ :=
    exists_energy_and_holder_bounds_of_continuous_metric_minimizer hR ha hz hzc hz0 B
      hBLip.continuousOn (hsym 0 h0) hlam (hcoerce 0 h0) hmin
  obtain ⟨τ, hτ, hbox⟩ :=
    DifferentialGeometry.Analysis.exists_pos_coordinate_box_subset_of_mem_nhds_zero
      (closedBall_mem_nhds (0 : F) ha)
  obtain ⟨r₀, hr₀, hrange⟩ := DifferentialGeometry.Analysis.exists_source_ball_mapsTo_coordinate_box
    (hzc.continuousAt (ball_mem_nhds _ hR)) hz0 hτ
  let σ := min (r₀ / 3) (σ₀ / 5)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hσr₀ : σ ≤ r₀ / 3 := min_le_left _ _
  have hσσ₀ : σ ≤ σ₀ / 5 := min_le_right _ _
  have hσR : 2 * σ ≤ R := by linarith
  let C₀ := 2 * (L : ℝ) * (m + 1) * H / lam
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  let A := C₀ * K
  have hA : 0 ≤ A := mul_nonneg hC₀ hK
  have happ : ∀ c ∈ ball (0 : V) σ, ∀ r : ℝ, 0 < r → r ≤ σ →
      ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c r)),
        (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c r) φ →
          (∫ x in ball c r, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
        (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
          A * r ^ ((9 : ℝ) / 4) := by
    intro c hc r hr hrσ
    have hc0 : ‖c‖ < σ := mem_ball_zero_iff.mp hc
    have hball : ball c r ⊆ ball (0 : V) R := by
      intro x hx
      have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
      exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
    have hball₀ : ball c r ⊆ closedBall (0 : V) r₀ := by
      intro x hx
      have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
      exact mem_closedBall_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
    have hballH : ball c r ⊆ ball (0 : V) (σ₀ / 2) := by
      intro x hx
      have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
      exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
    have hcH : c ∈ ball (0 : V) (σ₀ / 2) := mem_ball_zero_iff.mpr (by linarith)
    let hzr (i : Fin m) := (hz i).restrict isOpen_ball hball
    have hzC : ∀ᵐ x ∂volume.restrict (ball c r), ∀ i, |z x i| ≤ τ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hrange x (hball₀ hx)
    have hzcC : ∀ i, |z c i| ≤ τ := hrange c (hball₀ (mem_ball_self hr))
    obtain ⟨h, hh, hEuler, herr⟩ := exists_holder_harmonic_comparison_of_metric_minimality hr
      (by norm_num : (0 : ℝ) ≤ 3 / 4) hH hzr (fun _ => τ) hzC B
      (hBLip.mono hbox) hzcC (hsym _ (hbox hzcC)) hlam (hcoerce _ (hbox hzcC))
      (fun x hx => hHolder x (hballH hx) c hcH)
      (fun q hq hqz hqC => hmin c r hr (by linarith) q hq hqz
        (hqC.mono fun x hx => hbox hx))
    have hEp : (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x‖ ^ 2) ≤ K * r ^ ((3 : ℝ) / 2) :=
      hpower c (mem_ball_zero_iff.mpr (by linarith)) r hr (by linarith)
    have herr' : (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
        C₀ * r ^ ((3 : ℝ) / 4) * ∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x‖ ^ 2 := by
      simpa only [hzr, DeGiorgi.MemW1pWitness.restrict, Fintype.card_fin, C₀] using herr
    refine ⟨h, hh, hEuler, herr'.trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left hEp
      (mul_nonneg hC₀ (Real.rpow_nonneg hr.le ((3 : ℝ) / 4)))
    have heq : C₀ * r ^ ((3 : ℝ) / 4) * (K * r ^ ((3 : ℝ) / 2)) = A * r ^ ((9 : ℝ) / 4) := by
      rw [show (9 : ℝ) / 4 = 3 / 4 + 3 / 2 by norm_num, Real.rpow_add hr]
      dsimp only [A]
      ring
    exact hp.trans_eq heq
  obtain ⟨hC1, G, C, hC, hG, hD, hHolderG⟩ := exists_contDiffOn_one_of_harmonic_error_power_bound
    hσ hσR hA (by norm_num : (2 : ℝ) < 9 / 4) (by norm_num : (9 / 4 : ℝ) < 4) hz hzc happ
  refine ⟨σ / 2, half_pos hσ, by linarith, hC1, G, C, hC, hG, hD, ?_⟩
  norm_num only [show (((9 : ℝ) / 4) - 2) / 2 = 1 / 8 by norm_num] at hHolderG
  exact hHolderG

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/GradientRegularity.lean ======
