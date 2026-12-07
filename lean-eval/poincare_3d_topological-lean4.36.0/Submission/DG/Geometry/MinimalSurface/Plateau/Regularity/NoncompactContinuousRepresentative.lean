-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Asymptotics/AffineContraction.lean, DifferentialGeometry/Topology/MetricSpace/DistanceContinuity.lean, DifferentialGeometry/Analysis/Integration/Measure/MetricTargetRepresentative.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/UniformCampanato.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicEnergyDecay.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ProbeEnergy.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactContinuousRepresentative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Submission.DG.Analysis.Sobolev.Euclidean.Poincare
import Submission.DG.External.DeGiorgi.Oscillation.Campanato
import Submission.DG.Analysis.Asymptotics.PowerDecay
import Submission.DG.Topology.MetricSpace.HolderContinuity
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Nonconcentration
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.ScalarProbes
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Geometry.Metric.SmoothLipschitz
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.BoundedProbes
import Mathlib.Geometry.Manifold.Metrizable
import Submission.DG.Topology.MetricSpace.TruncatedDistance
import Submission.DG.Analysis.Integration.Measure.ContinuousRepresentative
import Submission.DG.Geometry.Metric.Completeness.ConnectedComponent
import Submission.DG.Geometry.Comparison.HopfRinow.Component

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Asymptotics/AffineContraction.lean ======
section


section

namespace DifferentialGeometry.Analysis

theorem le_pow_mul_add_defect_of_affine_contraction
    {e : ℕ → ℝ} {θ δ : ℝ} (hθ : 0 ≤ θ)
    (hstep : ∀ j, e (j + 1) ≤ θ * e j + (1 - θ) * δ) (k : ℕ) :
    e k ≤ θ ^ k * e 0 + (1 - θ ^ k) * δ := by
  have h := le_geom (u := fun j => e j - δ) hθ k (fun j _ => by
    nlinarith [hstep j])
  nlinarith

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Asymptotics/AffineContraction.lean ======

-- ====== begin DifferentialGeometry/Topology/MetricSpace/DistanceContinuity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [MetricSpace X]

theorem min_dist_one_le_of_dense_truncated_distance_bounds
    {ι : Type*} {a : ι → X} (ha : DenseRange a) (x y : X) {c : ℝ}
    (h : ∀ i, |min (dist x (a i)) 1 - min (dist y (a i)) 1| ≤ c) :
    min (dist x y) 1 ≤ c := by
  have hc : IsClosed {p : X | |min (dist x p) 1 - min (dist y p) 1| ≤ c} :=
    isClosed_le (by fun_prop) continuous_const
  have hs : closure (range a) ⊆ {p : X | |min (dist x p) 1 - min (dist y p) 1| ≤ c} :=
    closure_minimal (by rintro p ⟨i, rfl⟩; exact h i) hc
  have hx := hs (ha x)
  simpa only [mem_ofPred_eq, dist_self, min_eq_left zero_le_one, zero_sub, abs_neg,
    abs_of_nonneg (le_min dist_nonneg zero_le_one), dist_comm y x] using hx

theorem uniformContinuous_of_truncated_distance_modulus
    {A : Type*} [PseudoMetricSpace A] {f : A → X} {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝 (0 : ℝ)) (𝓝 0))
    (h : ∀ x y, min (dist (f x) (f y)) 1 ≤ ω (dist x y)) :
    UniformContinuous f := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have he := hω (Iio_mem_nhds (lt_min hε zero_lt_one))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  have hnear : dist x y ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_of_nonneg dist_nonneg] using hxy
  have hmin : min (dist (f x) (f y)) 1 < min ε 1 := (h x y).trans_lt (hδsub hnear)
  have hdist : dist (f x) (f y) < min ε 1 := by
    rcases min_lt_iff.mp hmin with hd | hone
    · exact hd
    · exact False.elim ((not_lt_of_ge (min_le_right ε 1)) hone)
  exact hdist.trans_le (min_le_left ε 1)

theorem uniformContinuous_of_dense_truncated_distance_modulus
    {A ι : Type*} [PseudoMetricSpace A] {a : ι → X} (ha : DenseRange a)
    {f : A → X} {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝 (0 : ℝ)) (𝓝 0))
    (h : ∀ i x y, |min (dist (f x) (a i)) 1 - min (dist (f y) (a i)) 1| ≤ ω (dist x y)) :
    UniformContinuous f :=
  uniformContinuous_of_truncated_distance_modulus hω
    (fun x y => min_dist_one_le_of_dense_truncated_distance_bounds
      ha (f x) (f y) (fun i => h i x y))

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/DistanceContinuity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/MetricTargetRepresentative.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace DifferentialGeometry.Topology

variable {A X ι : Type*} [PseudoMetricSpace A] [MeasurableSpace A]
  {μ : Measure A} [Measure.IsOpenPosMeasure μ]
  [MetricSpace X] [CompleteSpace X] [Countable ι]

theorem exists_uniformContinuous_ae_eq_of_truncated_distance_modulus
    {a : ι → X} (ha : DenseRange a) (f : A → X) (w : ι → A → ℝ)
    (hw : ∀ i, w i =ᵐ[μ] (fun x => min (dist (f x) (a i)) 1))
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝 (0 : ℝ)) (𝓝 0))
    (hmod : ∀ i x y, |w i x - w i y| ≤ ω (dist x y)) :
    ∃ F : A → X, UniformContinuous F ∧ F =ᵐ[μ] f := by
  let S : Set A := {x | ∀ i, w i x = min (dist (f x) (a i)) 1}
  have hSae : ∀ᵐ x ∂μ, x ∈ S := ae_all_iff.mpr hw
  have hSdense : Dense S := Measure.dense_of_ae hSae
  let fS : S → X := fun x => f x
  have hfS : UniformContinuous fS :=
    uniformContinuous_of_dense_truncated_distance_modulus ha hω (fun i x y => by
      change |min (dist (f x) (a i)) 1 - min (dist (f y) (a i)) 1| ≤ ω (dist x y)
      rw [← x.property i, ← y.property i]
      exact hmod i x y)
  refine ⟨hSdense.extend fS, hSdense.uniformContinuous_extend hfS, ?_⟩
  filter_upwards [hSae] with x hx
  exact hSdense.extend_of_ind hfS ⟨x, hx⟩

end DifferentialGeometry.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace DifferentialGeometry.Topology

variable {A X ι : Type*} [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [Measure.IsOpenPosMeasure μ]
  [MetricSpace X] [CompleteSpace X] [Countable ι]

theorem exists_continuousOn_ae_eq_of_truncated_distance_modulus_on_open
    {Ω : Set A} (hΩ : IsOpen Ω) {a : ι → X} (ha : DenseRange a)
    (f : A → X) (w : ι → A → ℝ)
    (hw : ∀ i, w i =ᵐ[μ.restrict Ω] (fun x => min (dist (f x) (a i)) 1))
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝 (0 : ℝ)) (𝓝 0))
    (hmod : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, |w i x - w i y| ≤ ω (dist x y)) :
    ∃ F : A → X, ContinuousOn F Ω ∧ F =ᵐ[μ.restrict Ω] f := by
  classical
  let ν : Measure Ω := μ.comap Subtype.val
  let : Measure.IsOpenPosMeasure ν := Measure.IsOpenPosMeasure.comap μ hΩ.isOpenEmbedding_subtypeVal
  have hwae (i : ι) : (fun x : Ω => w i x) =ᵐ[ν]
      (fun x : Ω => min (dist (f x) (a i)) 1) :=
    (ae_restrict_iff_subtype hΩ.measurableSet).mp (hw i)
  obtain ⟨F, hF, hFeq⟩ := exists_uniformContinuous_ae_eq_of_truncated_distance_modulus
    (μ := ν) ha (fun x : Ω => f x) (fun i x => w i x) hwae hω
    (fun i x y => hmod i x x.property y y.property)
  let G : A → X := fun x => if h : x ∈ Ω then F ⟨x, h⟩ else f x
  have hG : ContinuousOn G Ω := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (fun x : Ω => G x) = F := by
      funext x
      simp only [G, dite_eq_left x.property]
    exact hF.continuous.congr (fun x => (congrFun heq x).symm)
  refine ⟨G, hG, ?_⟩
  apply (ae_restrict_iff_subtype hΩ.measurableSet).mpr
  filter_upwards [hFeq] with x hx
  simpa only [G, dite_eq_left x.property] using hx

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/MetricTargetRepresentative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/UniformCampanato.lean ======
section


section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem campanato_bound_of_weak_gradient_energy
    {Ω : Set E} {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    {x₀ : E} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2) ≤
        C * b.radius ^ (2 * α)) :
    DeGiorgi.HasCampanatoBound u x₀ R α
      (DeGiorgi.CPoincVal 2 * Real.sqrt (C / Real.pi)) := by
  have hp : 0 ≤ DeGiorgi.CPoincVal 2 :=
    (DeGiorgi.C_poinc_val_pos (by norm_num : 0 < (2 : ℕ))).le
  intro b
  let r : ℝ := b.radius
  let B : Set E := Metric.ball b.center r
  let μ : Measure E := volume.restrict B
  have hr : 0 < r := b.radius_pos
  have hBΩ : B ⊆ Ω := b.subset_ball.trans hball
  let huB : DeGiorgi.MemW1pWitness 2 u B := hu.restrict Metric.isOpen_ball hBΩ
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huLp : MemLp u 2 μ := huB.memLp
  have huInt : IntegrableOn u B := huLp.integrable (by norm_num)
  refine ⟨huInt, ?_⟩
  let m : ℝ := ⨍ y in B, u y
  let J : ℝ := ∫ x in B, |u x - m|
  let Q : ℝ := ∫ x in B, (u x - m) ^ 2
  let t : ℝ := r ^ α
  have ht : 0 < t := Real.rpow_pos_of_pos hr α
  have hosc : MemLp (fun x => u x - m) 2 μ := huLp.sub (memLp_const m)
  have hsq : IntegrableOn (fun x => (u x - m) ^ 2) B := hosc.integrable_sq
  have hIone : (∫ x in B, (1 : ℝ)) = volume.real B := by simp
  have hcs : J ^ 2 ≤ volume.real B * Q := by
    have hh := DeGiorgi.weighted_power_mean_setIntegral
      (μ := volume) (s := B) (show MeasurableSet B from Metric.isOpen_ball.measurableSet)
      (p := (2 : ℝ)) (by norm_num)
      (f := fun x => |u x - m|) (w := fun _ => (1 : ℝ))
      (fun x => abs_nonneg _) (fun _ => zero_le_one)
      (by simpa only [Real.norm_eq_abs] using hosc.norm.aemeasurable)
      (show IntegrableOn (fun _ : E => (1 : ℝ)) B from integrable_const 1)
      (by simpa only [Real.rpow_two, mul_one, sq_abs] using hsq)
    simp only [mul_one, Real.rpow_two, sq_abs,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hIone] at hh
    exact hh
  have hvolume : volume.real B = Real.pi * r ^ 2 := by
    simp only [B, Measure.real, EuclideanSpace.volume_ball_fin_two,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  have hrpow : r ^ (2 * α) = t ^ 2 := by
    dsimp only [t]
    rw [mul_comm (2 : ℝ) α, Real.rpow_mul hr.le, Real.rpow_two]
  have hvar := integral_sub_average_sq_le_radius_sq_mul_weakGrad hr huB
  change Q ≤ (DeGiorgi.CPoincVal 2) ^ 2 * r ^ 2 *
    ∫ x in B, ‖hu.weakGrad x‖ ^ 2 at hvar
  have hE : (∫ x in B, ‖hu.weakGrad x‖ ^ 2) ≤ C * t ^ 2 := by
    have h := henergy b
    change (∫ x in B, ‖hu.weakGrad x‖ ^ 2) ≤ C * r ^ (2 * α) at h
    rwa [hrpow] at h
  have hQ : Q ≤ (DeGiorgi.CPoincVal 2) ^ 2 * r ^ 2 * C * t ^ 2 := by
    calc
      Q ≤ (DeGiorgi.CPoincVal 2) ^ 2 * r ^ 2 *
          ∫ x in B, ‖hu.weakGrad x‖ ^ 2 := hvar
      _ ≤ (DeGiorgi.CPoincVal 2) ^ 2 * r ^ 2 * (C * t ^ 2) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  have hJnonneg : 0 ≤ J := integral_nonneg fun x => abs_nonneg _
  have hJsq : J ^ 2 ≤
      (DeGiorgi.CPoincVal 2 * Real.sqrt (C / Real.pi) * t * (Real.pi * r ^ 2)) ^ 2 := by
    calc
      J ^ 2 ≤ (Real.pi * r ^ 2) * Q := by simpa only [hvolume] using hcs
      _ ≤ (Real.pi * r ^ 2) *
          ((DeGiorgi.CPoincVal 2) ^ 2 * r ^ 2 * C * t ^ 2) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg Real.pi_pos.le (sq_nonneg _))
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt (div_nonneg hC Real.pi_pos.le)]
        field_simp [Real.pi_pos.ne']
  have hJ : J ≤ DeGiorgi.CPoincVal 2 * Real.sqrt (C / Real.pi) * t *
      (Real.pi * r ^ 2) :=
    (sq_le_sq₀ hJnonneg (by positivity)).mp hJsq
  change r⁻¹ ^ α * (⨍ x in B, |u x - m|) ≤
    DeGiorgi.CPoincVal 2 * Real.sqrt (C / Real.pi)
  rw [setAverage_eq, hvolume, smul_eq_mul]
  change r⁻¹ ^ α * ((Real.pi * r ^ 2)⁻¹ * J) ≤ _
  calc
    _ ≤ r⁻¹ ^ α * ((Real.pi * r ^ 2)⁻¹ *
        (DeGiorgi.CPoincVal 2 * Real.sqrt (C / Real.pi) * t * (Real.pi * r ^ 2))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hJ (by positivity))
        (Real.rpow_nonneg (inv_nonneg.mpr hr.le) α)
    _ = DeGiorgi.CPoincVal 2 * Real.sqrt (C / Real.pi) := by
      rw [Real.inv_rpow hr.le α]
      dsimp only [t]
      field_simp [hr.ne', Real.pi_pos.ne', (Real.rpow_pos_of_pos hr α).ne']


end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_uniform_local_holder_representative_of_dyadic_energy_bound
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ (N : ℕ) (B : ℝ), 0 ≤ B → ∀ x₀ : V, ‖x₀‖ < 1 →
        ∃ r H : ℝ, 0 < r ∧ 0 ≤ H ∧ ball x₀ r ⊆ ball (0 : V) 1 ∧
          ∀ (f : V → ℝ) (hw : DeGiorgi.MemW1pWitness 2 f (ball 0 1)),
            (∀ (b : V) (R : ℝ), 0 < R → ‖b‖ + R < 1 → ∀ k : ℕ,
              (∫ x in ball b (R / 2 ^ (N + k)), ‖hw.weakGrad x‖ ^ 2) ≤ θ ^ k * B) →
            ∃ w : V → ℝ, w =ᵐ[volume.restrict (ball x₀ r)] f ∧
              ContinuousOn w (ball x₀ (r / 2)) ∧
              ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
                ‖w x - w y‖ ≤ H * ‖x - y‖ ^ α := by
  let σ : ℝ := max θ (1 / 2)
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hσ1 : σ < 1 := max_lt hθ1 (by norm_num)
  have hloghalf : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  let q : ℝ := Real.log σ / Real.log (1 / 2 : ℝ)
  have hq : 0 < q := div_pos_of_neg_of_neg (Real.log_neg hσ hσ1) hloghalf
  have hq1 : q ≤ 1 := (div_le_one_of_neg hloghalf).mpr
    (Real.log_le_log (by norm_num) (le_max_right _ _))
  have hpow : (1 / 2 : ℝ) ^ q = σ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log (1 / 2 : ℝ) * q = Real.log σ := by
      dsimp only [q]
      field_simp [hloghalf.ne]
    rw [he, Real.exp_log hσ]
  let α : ℝ := q / 2
  have hα : 0 < α := half_pos hq
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hαq : 2 * α = q := by dsimp only [α]; ring
  refine ⟨α, hα, hα1, ?_⟩
  intro N B hB x₀ hx₀
  let R₀ : ℝ := (1 - ‖x₀‖) / 4
  have hR₀ : 0 < R₀ := div_pos (sub_pos.mpr hx₀) (by norm_num)
  let S : ℝ := R₀ / 2 ^ N
  have hS : 0 < S := div_pos hR₀ (by positivity)
  have hSR : S ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ (by norm_num))
  have hmargin : ‖x₀‖ + 2 * R₀ < 1 := by dsimp only [R₀]; linarith
  have hbase (b : V) (hb : b ∈ ball x₀ S) : ‖b‖ + R₀ < 1 := by
    have hn : ‖b‖ ≤ dist b x₀ + ‖x₀‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (b - x₀) x₀
    have hd := mem_ball.mp hb
    linarith
  have hball : ball x₀ S ⊆ ball (0 : V) 1 := by
    intro b hb
    rw [mem_ball, dist_zero_right]
    have hh := hbase b hb
    linarith
  let C : ℝ := B / ((1 / 2 : ℝ) * S) ^ q
  have hC : 0 ≤ C := div_nonneg hB (Real.rpow_nonneg (by positivity) q)
  let Ccamp : ℝ := DeGiorgi.CPoincVal 2 * Real.sqrt (C / Real.pi)
  let H : ℝ := max (DeGiorgi.CCampanatoHolder 2 α * Ccamp) 0
  have hH : 0 ≤ H := le_max_right _ _
  refine ⟨S, H, hS, hH, hball, ?_⟩
  intro f hw hdyadic
  have hpower (b : V) (hb : b ∈ ball x₀ S) :
      ∀ s ∈ Ioc (0 : ℝ) S, (∫ x in ball b s, ‖hw.weakGrad x‖ ^ 2) ≤ C * s ^ q := by
    have hbin : ‖b‖ + R₀ < 1 := hbase b hb
    have hsub : ball b S ⊆ ball (0 : V) 1 := by
      intro x hx
      have hn : ‖x‖ ≤ dist x b + ‖b‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - b) b
      have hd := mem_ball.mp hx
      exact mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hi0 : IntegrableOn (fun x => ‖hw.weakGrad x‖ ^ 2) (ball (0 : V) 1) :=
      hw.weakGrad_memLp.norm.integrable_sq
    have hi : IntegrableOn (fun x => ‖hw.weakGrad x‖ ^ 2) (ball b S) := hi0.mono_set hsub
    have hmono : MonotoneOn (fun s => ∫ x in ball b s, ‖hw.weakGrad x‖ ^ 2) (Ioc (0 : ℝ) S) := by
      intro a ha c hc hac
      exact setIntegral_mono_set (hi.mono_set (ball_subset_ball hc.2))
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (ball_subset_ball hac))
    have hdec (k : ℕ) : (∫ x in ball b ((1 / 2 : ℝ) ^ k * S), ‖hw.weakGrad x‖ ^ 2) ≤
        ((1 / 2 : ℝ) ^ q) ^ k * B := by
      have hscale : (1 / 2 : ℝ) ^ k * S = R₀ / 2 ^ (N + k) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow,
          show S = R₀ / 2 ^ N from rfl, pow_add, div_mul_eq_div_div, div_eq_mul_inv]
        ring
      rw [hscale, hpow]
      exact (hdyadic b R₀ hR₀ hbin k).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ (le_max_left _ _) k) hB)
    exact DifferentialGeometry.Analysis.radius_power_bound_of_geometric_decay
      (by norm_num) (by norm_num) hS hq.le hB hmono hdec
  have hcamp : DeGiorgi.HasCampanatoBound f x₀ S α Ccamp := by
    apply campanato_bound_of_weak_gradient_energy hw hball hC
    intro b
    have hb : b.center ∈ ball x₀ S := b.subset_ball (mem_ball_self b.radius_pos)
    rw [hαq]
    exact hpower b.center hb b.radius ⟨b.radius_pos, b.radius_le⟩
  obtain ⟨w, hwae, hwholder⟩ := DeGiorgi.campanato_implies_holder hα hα1 hS hcamp
  have hbound : ∀ x ∈ ball x₀ (S / 2), ∀ y ∈ ball x₀ (S / 2),
      ‖w x - w y‖ ≤ H * ‖x - y‖ ^ α := by
    intro x hx y hy
    rw [Real.norm_eq_abs]
    exact (hwholder x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  exact ⟨w, hwae, DifferentialGeometry.Analysis.continuousOn_of_norm_sub_le_rpow hH hα hbound,
    hbound⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/UniformCampanato.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicEnergyDecay.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_eventually_dyadic_energy_bound_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ)))) :
    ∃ (N : ℕ) (B θ : ℝ), 0 < N ∧ 0 < B ∧ 0 < θ ∧ θ < 1 ∧
      ∀ᶠ n in atTop, ∀ (b : ℂ) (R : ℝ), 0 < R → ‖b‖ + R < 1 → ∀ k : ℕ,
        (∫ z in closedBall b (R / 2 ^ (N + k)),
          diskMapEnergyDensity g (diskExtension (u n)) z) ≤
          θ ^ k * B + (1 - θ ^ k) *
            (riemannianDiskEnergy g (u n) -
              sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
                weaklyMonotoneDiskCompetitors g γ)) := by
  obtain ⟨ε, θ, hε, hθ, hθ1, hcontract⟩ :=
    exists_local_energy_contraction_with_minimizing_defect g hregular
  obtain ⟨N, hN, hevent⟩ := exists_eventually_uniform_small_ball_energy_of_minimizing_sequence
    g hregular γ u hu hmin (half_pos hε)
  refine ⟨N, ε / 2, θ, hN, half_pos hε, hθ, hθ1, ?_⟩
  filter_upwards [hevent] with n hn
  intro b R hR hbr k
  let r : ℝ := R / 2 ^ N
  let e : ℕ → ℝ := fun j => ∫ z in closedBall b (r / 2 ^ j),
    diskMapEnergyDensity g (diskExtension (u n)) z
  let δ : ℝ := riemannianDiskEnergy g (u n) -
    sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
      weaklyMonotoneDiskCompetitors g γ)
  have hr : 0 < r := div_pos hR (by positivity)
  have hrR : r ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  have hball : closedBall b r ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    have hn : ‖z‖ ≤ dist z b + ‖b‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - b) b
    have hd := mem_closedBall.mp hz
    exact mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
  have hi := (weaklyMonotoneDiskCompetitor_integrable_energy g (hu n)).mono_set hball
  have hnonneg (z : ℂ) : 0 ≤ diskMapEnergyDensity g (diskExtension (u n)) z :=
    div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _) (metric_inner_self_nonneg g _ _))
      (by norm_num)
  have he0 : e 0 ≤ ε / 2 := by simpa only [e, pow_zero, div_one] using hn b R hR hbr
  have hjr (j : ℕ) : r / 2 ^ j ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hstep (j : ℕ) : e (j + 1) ≤ θ * e j + (1 - θ) * δ := by
    have hjpos : 0 < r / 2 ^ j := div_pos hr (by positivity)
    have hjle := hjr j
    have hsmall : e j < ε := by
      have hmono : e j ≤ e 0 := by
        dsimp only [e]
        rw [pow_zero, div_one]
        exact setIntegral_mono_set hi (Eventually.of_forall hnonneg)
          (Eventually.of_forall (closedBall_subset_closedBall hjle))
      exact hmono.trans_lt (he0.trans_lt (half_lt_self hε))
    have h := hcontract γ (u n) (hu n) b (r / 2 ^ j) hjpos (by linarith) hsmall
    simpa only [e, pow_succ, div_mul_eq_div_div] using h
  have h := Analysis.le_pow_mul_add_defect_of_affine_contraction hθ.le hstep k
  have heq : r / 2 ^ k = R / 2 ^ (N + k) := by
    rw [pow_add, div_mul_eq_div_div]
  rw [← heq]
  change e k ≤ _
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left he0 (pow_nonneg hθ.le k)) _)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicEnergyDecay.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ProbeEnergy.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integral_weakGrad_comp_sq_le_of_local_energy_upper_tendsto
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {P : M → ℝ}
    (hP : Continuous P) {D : ℝ} (hD : ∀ p, ‖P p‖ ≤ D) {K : ℝ≥0}
    (hPLip : ∀ p q, edist (P p) (P q) ≤ (K : ℝ≥0∞) * riemannianEDistOf g p q)
    (u : ℕ → C(closedDisk, M)) (v : ℂ → M) {B : ℝ}
    (hLip : ∀ n, ∃ L : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (L : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (henergy : ∀ n, riemannianDiskEnergy g (u n) ≤ B)
    (hw : DeGiorgi.MemW1pWitness 2
      (fun x => P (v (Complex.orthonormalBasisOneI.repr.symm x))) (ball 0 1))
    (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hball : ball b R ⊆ ball 0 1)
    {upper : ℕ → ℝ} {a : ℝ} (hlim : Tendsto upper atTop (𝓝 a))
    (hupper : ∀ᶠ n in atTop,
      (∫ z in ball (Complex.orthonormalBasisOneI.repr.symm b) R,
        diskMapEnergyDensity g (diskExtension (u n)) z) ≤ upper n) :
    (∫ x in ball b R, ‖hw.weakGrad x‖ ^ 2) ≤ 2 * (K : ℝ) ^ 2 * a := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x => P (diskExtension (u n) (e x))
  let q : ℕ → ℝ := fun n => ∫ x in ball b R, ‖fderiv ℝ (f n) x‖ ^ 2
  have hLipe (n : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (f n) := by
    obtain ⟨L, hL⟩ := hLip n
    refine ⟨K * L, ?_⟩
    intro x y
    exact (hPLip _ _).trans ((mul_le_mul_right
      (diskExtension_riemannian_lipschitz g hL (e x) (e y)) (K : ℝ≥0∞)).trans_eq (by
        rw [e.isometry.edist_eq, ENNReal.coe_mul, mul_assoc]))
  have hpre : e ⁻¹' ball (0 : ℂ) 1 = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, mem_ball_zero_iff, e.norm_map]
  have he := e.measurePreserving.restrict_preimage (s := ball (0 : ℂ) 1) measurableSet_ball
  rw [hpre] at he
  have haee := ae_restrict_of_ae_restrict_of_subset hball (he.quasiMeasurePreserving.ae hae)
  have hsource : ball (e b) R ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    have hx : e.symm z ∈ ball b R := by
      rw [mem_ball, ← e.isometry.dist_eq]
      simpa only [e.apply_symm_apply, mem_ball] using hz
    have hu := hball hx
    rw [mem_ball_zero_iff, e.symm.norm_map] at hu
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using hu.le)
  have hlocal (n : ℕ) : q n ≤ 2 * (K : ℝ) ^ 2 *
      ∫ z in ball (e b) R, diskMapEnergyDensity g (diskExtension (u n)) z := by
    obtain ⟨L, hL⟩ := hLip n
    exact integral_norm_fderiv_sq_comp_plane_le_mul_disk_energy_on_ball g (u n) hL hPLip b R
  have hqB (n : ℕ) : q n ≤ 2 * (K : ℝ) ^ 2 * B := by
    obtain ⟨L, hL⟩ := hLip n
    have hmono := setIntegral_mono_set (integrable_diskMapEnergyDensity g hL)
      (Eventually.of_forall fun z => div_nonneg
        (add_nonneg (metric_inner_self_nonneg g _ _) (metric_inner_self_nonneg g _ _))
          (by norm_num)) (Eventually.of_forall hsource)
    exact (hlocal n).trans (mul_le_mul_of_nonneg_left (hmono.trans (henergy n)) (by positivity))
  let : IsFiniteMeasure (volume.restrict (ball b R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hls := Analysis.Sobolev.Euclidean.integral_weakGrad_sq_le_liminf_comp_fderiv_on_subset
    isOpen_ball hball hP hD (fun n x => diskExtension (u n) (e x)) (fun x => v (e x))
    hLipe haee hqB hw
  have hq0 (n : ℕ) : 0 ≤ q n := integral_nonneg fun x => sq_nonneg _
  have hqlo : IsBoundedUnder (· ≥ ·) atTop q := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ q n
    exact Eventually.of_forall hq0
  have hqhi : IsBoundedUnder (· ≤ ·) atTop q := by
    refine ⟨2 * (K : ℝ) ^ 2 * B, ?_⟩
    change ∀ᶠ n in atTop, q n ≤ 2 * (K : ℝ) ^ 2 * B
    exact Eventually.of_forall hqB
  have hup : Tendsto (fun n => 2 * (K : ℝ) ^ 2 * upper n) atTop
      (𝓝 (2 * (K : ℝ) ^ 2 * a)) := hlim.const_mul _
  have hle : q ≤ᶠ[atTop] (fun n => 2 * (K : ℝ) ^ 2 * upper n) := by
    filter_upwards [hupper] with n hn
    exact (hlocal n).trans (mul_le_mul_of_nonneg_left hn (by positivity))
  exact hls.trans ((liminf_le_limsup hqhi hqlo).trans
    ((limsup_le_limsup hle hqlo.isCoboundedUnder_le hup.isBoundedUnder_le).trans_eq hup.limsup_eq))

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_bounded_probe_dyadic_energy_bound_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M)) (v : ℂ → M)
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z))) :
    ∃ (N : ℕ) (B θ : ℝ), 0 < N ∧ 0 < B ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (P : M → ℝ) (D : ℝ) (K : ℝ≥0), Continuous P → (∀ p, ‖P p‖ ≤ D) →
        (∀ p q, edist (P p) (P q) ≤ (K : ℝ≥0∞) * riemannianEDistOf g p q) →
          ∀ hw : DeGiorgi.MemW1pWitness 2
            (fun x => P (v (Complex.orthonormalBasisOneI.repr.symm x))) (ball 0 1),
            ∀ (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R → ‖b‖ + R < 1 → ∀ k : ℕ,
              (∫ x in ball b (R / 2 ^ (N + k)), ‖hw.weakGrad x‖ ^ 2) ≤
                2 * (K : ℝ) ^ 2 * (θ ^ k * B) := by
  obtain ⟨N, B, θ, hN, hB, hθ, hθ1, hevent⟩ :=
    exists_eventually_dyadic_energy_bound_of_minimizing_sequence g hregular γ u hu hmin
  obtain ⟨B₀, hB₀⟩ := hmin.isBoundedUnder_le.bddAbove_range
  have htotal (n : ℕ) : riemannianDiskEnergy g (u n) ≤ B₀ := hB₀ (mem_range_self n)
  refine ⟨N, B, θ, hN, hB, hθ, hθ1, ?_⟩
  intro P D K hP hD hPLip hw b R hR hbr k
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let r : ℝ := R / 2 ^ (N + k)
  have hr : 0 < r := div_pos hR (by positivity)
  have hrR : r ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  have hball : ball b r ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    have hn : ‖x‖ ≤ dist x b + ‖b‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - b) b
    have hd := mem_ball.mp hx
    exact mem_ball.mpr (by rw [dist_zero_right]; linarith)
  let infimum := sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
    weaklyMonotoneDiskCompetitors g γ)
  let upper : ℕ → ℝ := fun n => θ ^ k * B + (1 - θ ^ k) *
    (riemannianDiskEnergy g (u n) - infimum)
  have hδ : Tendsto (fun n => riemannianDiskEnergy g (u n) - infimum) atTop (𝓝 0) := by
    simpa only [infimum, sub_self] using hmin.sub_const infimum
  have hupp : Tendsto upper atTop (𝓝 (θ ^ k * B)) := by
    simpa only [upper, mul_zero, add_zero] using
      (hδ.const_mul (1 - θ ^ k)).const_add (θ ^ k * B)
  have hupper : ∀ᶠ n in atTop,
      (∫ z in ball (e b) r, diskMapEnergyDensity g (diskExtension (u n)) z) ≤ upper n := by
    filter_upwards [hevent] with n hn
    have h := hn (e b) R hR (by simpa only [e.norm_map] using hbr) k
    obtain ⟨L, hL⟩ := (hu n).2
    let : IsFiniteMeasure (volume.restrict (closedBall (e b) r)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall (e b) r).measure_lt_top.ne
    have hi := integrableOn_diskMapEnergyDensity_of_lipschitz g
      (diskExtension_riemannian_lipschitz g hL) (closedBall (e b) r) (μ := volume)
    have hmono := setIntegral_mono_set hi (Eventually.of_forall fun z => div_nonneg
      (add_nonneg (metric_inner_self_nonneg g _ _) (metric_inner_self_nonneg g _ _))
        (by norm_num)) (Eventually.of_forall (ball_subset_closedBall :
          ball (e b) r ⊆ closedBall (e b) r))
    exact hmono.trans h
  exact integral_weakGrad_comp_sq_le_of_local_energy_upper_tendsto g hP hD hPLip
    u v (fun n => (hu n).2) hae htotal hw b hball hupp hupper

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_memW1pWitness_bounded_probe_dyadic_energy_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M)) (v : ℂ → M)
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z))) :
    ∃ (N : ℕ) (B θ : ℝ), 0 < N ∧ 0 < B ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (P : M → ℝ) (D : ℝ) (K : ℝ≥0), Continuous P → (∀ p, ‖P p‖ ≤ D) →
        (∀ p q, edist (P p) (P q) ≤ (K : ℝ≥0∞) * riemannianEDistOf g p q) →
          ∃ hw : DeGiorgi.MemW1pWitness 2
            (fun x => P (v (Complex.orthonormalBasisOneI.repr.symm x))) (ball 0 1),
            ∀ (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R → ‖b‖ + R < 1 → ∀ k : ℕ,
              (∫ x in ball b (R / 2 ^ (N + k)), ‖hw.weakGrad x‖ ^ 2) ≤
                2 * (K : ℝ) ^ 2 * (θ ^ k * B) := by
  obtain ⟨N, B, θ, hN, hB, hθ, hθ1, hbound⟩ :=
    exists_bounded_probe_dyadic_energy_bound_of_minimizing_sequence g hregular γ u v hu hmin hae
  obtain ⟨A, hA⟩ := hmin.isBoundedUnder_le.bddAbove_range
  refine ⟨N, B, θ, hN, hB, hθ, hθ1, ?_⟩
  intro P D K hP hD hPLip
  obtain ⟨hw, _, _, _⟩ := exists_memW1pWitness_bounded_intrinsic_probe_of_ae_tendsto
    g hP hD K hPLip u v (fun n => (hu n).2) hae (fun n => hA (mem_range_self n))
  exact ⟨hw, hbound P D K hP hD hPLip hw⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ProbeEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactContinuousRepresentative.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
  [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_continuous_representative_of_minimizing_sequence_in_complete_target
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M)) (v : ℂ → X)
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (ι (v z)))) :
    ∃ V : EuclideanSpace ℝ (Fin 2) → X,
      ContinuousOn V (ball 0 1) ∧
      V =ᵐ[volume.restrict (ball 0 1)] (fun x => v (Complex.orthonormalBasisOneI.repr.symm x)) := by
  classical
  let : Nonempty X := ⟨v 0⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨N, B, θ, _, hB, hθ, hθ1, hprobe⟩ :=
    exists_memW1pWitness_bounded_probe_dyadic_energy_of_minimizing_sequence
      g hregular γ u (ι ∘ v) hu hmin hae
  obtain ⟨α, hα, _, hHolder⟩ :=
    Analysis.Sobolev.Euclidean.exists_uniform_local_holder_representative_of_dyadic_energy_bound
      hθ.le hθ1
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq X
  let P : ℕ → M → ℝ := fun i p => (min (riemannianEDistOf g p (ι (a i))) 1).toReal
  have hPLip (i : ℕ) : LipschitzWith 1 (P i) := EMetric.lipschitzWith_truncated_edist (ι (a i))
  have hPBound (i : ℕ) (p : M) : ‖P i p‖ ≤ (1 : ℝ) := EMetric.norm_truncated_edist_le_one p _
  have hPX (i : ℕ) (x : X) : P i (ι x) = min (dist x (a i)) 1 := by
    change (min (riemannianEDistOf g (ι x) (ι (a i))) 1).toReal = _
    rw [← hι, ENNReal.toReal_min (edist_ne_top _ _) (by simp),
      ENNReal.toReal_one, ← dist_edist]
  have hexists (i : ℕ) : ∃ hw : DeGiorgi.MemW1pWitness 2
      (fun x => P i (ι (v (e x)))) (ball 0 1),
      ∀ (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R → ‖b‖ + R < 1 → ∀ k : ℕ,
        (∫ x in ball b (R / 2 ^ (N + k)), ‖hw.weakGrad x‖ ^ 2) ≤ θ ^ k * (2 * B) := by
    obtain ⟨hw, hbound⟩ := hprobe (P i) 1 1 (hPLip i).continuous (hPBound i) (hPLip i)
    refine ⟨hw, ?_⟩
    intro b R hR hbr k
    have hh := hbound b R hR hbr k
    norm_num only [NNReal.coe_one, one_pow, mul_one] at hh
    exact hh.trans_eq (by ring)
  choose hw hdec using hexists
  apply MeasureTheory.exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq volume
  intro x₀ hx₀
  have hxnorm : ‖x₀‖ < 1 := mem_ball_zero_iff.mp hx₀
  obtain ⟨r, H, hr, hH, hball, hHrep⟩ := hHolder N (2 * B) (by positivity) x₀ hxnorm
  have hscalar (i : ℕ) : ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      w =ᵐ[volume.restrict (ball x₀ r)] (fun x => P i (ι (v (e x)))) ∧
      ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
        |w x - w y| ≤ H * ‖x - y‖ ^ α := by
    obtain ⟨w, hwae, _, hwh⟩ := hHrep _ (hw i) (hdec i)
    exact ⟨w, hwae, fun x hx y hy => by simpa only [Real.norm_eq_abs] using hwh x hx y hy⟩
  choose w hwae hwh using hscalar
  let Ω := ball x₀ (r / 2)
  have hsmall : Ω ⊆ ball x₀ r := ball_subset_ball (by linarith)
  have hwae' (i : ℕ) : w i =ᵐ[volume.restrict Ω] (fun x => min (dist (v (e x)) (a i)) 1) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmall (hwae i)] with x hx
    exact hx.trans (hPX i (v (e x)))
  have hω : Tendsto (fun s : ℝ => H * s ^ α) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => s ^ α) 0 :=
      (continuousAt_id.rpow_const (Or.inr hα.le))
    simpa only [Real.zero_rpow hα.ne', mul_zero] using hc.tendsto.const_mul H
  obtain ⟨F, hF, hFae⟩ :=
    DifferentialGeometry.Topology.exists_continuousOn_ae_eq_of_truncated_distance_modulus_on_open
      (μ := volume) isOpen_ball ha (fun x => v (e x)) w hwae' hω
      (fun i x hx y hy => by simpa only [dist_eq_norm] using hwh i x hx y hy)
  exact ⟨Ω, F, isOpen_ball, mem_ball_self (half_pos hr), hsmall.trans hball, hF, hFae⟩

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_continuous_component_representative_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (v : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z : M))) :
    ∃ V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0),
      ContinuousOn V (ball (0 : ℂ) 1) ∧ V =ᵐ[volume.restrict (ball (0 : ℂ) 1)] v := by
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) (γ 0)
  let : SigmaCompactSpace C := sigmaCompactSpace_connectedComponent_of_riemannianMetric g (γ 0)
  let : IsManifold 𝓘(ℝ, E) 1 C := IsManifold.of_le (I := 𝓘(ℝ, E)) (M := C) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : C → Type _) := ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let eC : EMetricSpace C := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) C
  let : EMetricSpace C := eC
  let : CompleteSpace C := hg.restrict_connectedComponent g (γ 0)
  let mC : MetricSpace C := EMetricSpace.toMetricSpace
    (fun x y : C => DifferentialGeometry.Analysis.edist_ne_top_of_preconnected x y)
  let : MetricSpace C := mC
  have hsep : TopologicalSpace.SeparableSpace C := inferInstance
  let : TopologicalSpace.SeparableSpace C := hsep
  have hdist (x y : C) : edist x y = riemannianEDistOf g (x : M) (y : M) :=
    Metric.edistOf_restrictOpen_connCompOpen g (γ 0) x y
  obtain ⟨W, hW, hWae⟩ :=
    exists_continuous_representative_of_minimizing_sequence_in_complete_target
      g hregular (Subtype.val : C → M) hdist γ u v hu hmin hae
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hmap : MapsTo e (ball (0 : ℂ) 1) (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    intro z hz
    simpa only [mem_ball_zero_iff, e.norm_map] using hz
  refine ⟨W ∘ e, hW.comp e.continuous.continuousOn hmap, ?_⟩
  have hpre : e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = ball (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, e.norm_map]
  have he := e.measurePreserving.restrict_preimage
    (s := ball (0 : EuclideanSpace ℝ (Fin 2)) 1) measurableSet_ball
  rw [hpre] at he
  have hh := he.quasiMeasurePreserving.ae hWae
  filter_upwards [hh] with z hz
  simpa only [Function.comp_apply, e, LinearIsometryEquiv.symm_apply_apply] using hz

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactContinuousRepresentative.lean ======
