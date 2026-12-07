-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Asymptotics/TruncatedBallPower.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/UniformTruncatedCampanato.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryIdentity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/TargetBoundaryIdentity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicEnergyPower.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundedProbeEnergy.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactClosedDiskExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Normalize
import Submission.DG.Analysis.Asymptotics.GeometricDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.TruncatedCampanato
import Submission.DG.Analysis.Sobolev.Euclidean.Trace.BoundaryApproach
import Submission.DG.Geometry.Measure.Area.EuclideanDisk
import Mathlib.Topology.TietzeExtension
import Submission.DG.Topology.MetricSpace.TruncatedDistance
import Submission.DG.Geometry.Measure.Energy.ScalarComposition
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Analysis.Calculus.DiskTraceApproximation
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Nonconcentration
import Submission.DG.Analysis.Asymptotics.LimsupDecay
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.IntrinsicBoundaryPower
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.ScalarProbes
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.BoundedProbes
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Submission.DG.Geometry.Metric.Completeness.ConnectedComponent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Asymptotics/TruncatedBallPower.lean ======
section


section

noncomputable section

open Set Metric

namespace DifferentialGeometry.Analysis

private theorem dist_normalize_of_norm_le_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) :
    dist x (NormedSpace.normalize x) = 1 - ‖x‖ := by
  have he : x - NormedSpace.normalize x = (‖x‖ - 1) • NormedSpace.normalize x := by
    rw [sub_smul, one_smul, NormedSpace.norm_smul_normalize]
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hx,
    mul_one, abs_of_nonpos (by linarith)]
  ring

theorem exists_uniform_truncated_ball_power_bound_of_boundary_bound_of_half_contraction
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : Set V → ℝ)
    (hmono : ∀ {S T : Set V}, S ⊆ T → T ⊆ ball (0 : V) 1 → ν S ≤ ν T)
    (hν : 0 ≤ ν (ball (0 : V) 1))
    {β Kb δb δi θ : ℝ} (hβ : 0 < β) (hKb : 0 ≤ Kb)
    (hδb : 0 < δb) (hδi : 0 < δi) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hboundary : ∀ c ∈ sphere (0 : V) 1, ∀ s : ℝ, 0 < s → s ≤ δb →
      ν (ball (0 : V) 1 ∩ closedBall c s) ≤ Kb * s ^ β)
    (hstep : ∀ (x : V) (s : ℝ), 0 < s → s ≤ δi → ‖x‖ + s < 1 →
      ν (closedBall x (s / 2)) ≤ θ * ν (closedBall x s)) :
    ∃ p δ K : ℝ, 0 < p ∧ p ≤ β ∧ p ≤ 2 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 ≤ K ∧
      ∀ x ∈ closedBall (0 : V) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        ν (ball (0 : V) 1 ∩ closedBall x s) ≤ K * s ^ p := by
  obtain ⟨α, hα, hα1, hpower⟩ := exists_power_bound_of_half_contraction hθ hθ1
  let pI : ℝ := 2 * α
  have hpI : 0 < pI := mul_pos (by norm_num) hα
  let p := min β pI
  have hp : 0 < p := lt_min hβ hpI
  have hpβ : p ≤ β := min_le_left _ _
  have hppI : p ≤ pI := min_le_right _ _
  have hp2 : p ≤ 2 := hppI.trans (by dsimp only [pI]; linarith)
  let δ := min δi (min (δb / 4) (1 / 8))
  have hδ : 0 < δ := lt_min hδi (lt_min (by positivity) (by norm_num))
  have hδi' : δ ≤ δi := min_le_left _ _
  have hδb' : δ ≤ δb / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ8 : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let M := ν (ball (0 : V) 1)
  have hM : 0 ≤ M := hν
  let Kb' := Kb * (3 : ℝ) ^ β
  have hKb' : 0 ≤ Kb' := mul_nonneg hKb (Real.rpow_nonneg (by norm_num) β)
  let M₀ := Kb' + M / δ ^ p
  have hM₀ : 0 ≤ M₀ := add_nonneg hKb' (div_nonneg hM (Real.rpow_nonneg hδ.le p))
  have hKM : Kb' ≤ M₀ := le_add_of_nonneg_right (by positivity)
  let K := (1 + (2 : ℝ) ^ pI) * M₀
  have hK : 0 ≤ K := mul_nonneg (by positivity) hM₀
  have hM₀K : M₀ ≤ K := by
    dsimp only [K]
    nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) pI) hM₀]
  have hnear (x : V) (hx : x ∈ closedBall (0 : V) 1)
      (s : ℝ) (hs : 0 < s) (hsδ : s ≤ δ) (hclose : 1 - ‖x‖ ≤ 2 * s) :
      ν (ball (0 : V) 1 ∩ closedBall x s) ≤ Kb' * s ^ p := by
    have hx1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hx0 : x ≠ 0 := by
      intro hx0
      rw [hx0, norm_zero] at hclose
      linarith [hδ8]
    let c := NormedSpace.normalize x
    have hc : c ∈ sphere (0 : V) 1 := by
      rw [mem_sphere, dist_zero_right]
      exact NormedSpace.norm_normalize hx0
    have hxc : dist x c = 1 - ‖x‖ := dist_normalize_of_norm_le_one hx0 hx1
    have hcap : ball (0 : V) 1 ∩ closedBall x s ⊆
        ball (0 : V) 1 ∩ closedBall c (3 * s) := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      have hdist := dist_triangle z x c
      rw [hxc] at hdist
      change dist z c ≤ 3 * s
      have hzx : dist z x ≤ s := hz.2
      linarith
    have h3s : 3 * s ≤ δb := by linarith [hδb']
    have hβp : s ^ β ≤ s ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hs (by linarith [hδ8]) hpβ
    calc
      ν (ball (0 : V) 1 ∩ closedBall x s) ≤
          ν (ball (0 : V) 1 ∩ closedBall c (3 * s)) := hmono hcap inter_subset_left
      _ ≤ Kb * (3 * s) ^ β := hboundary c hc (3 * s) (by positivity) h3s
      _ = Kb' * s ^ β := by
        rw [Real.mul_rpow (by norm_num) hs.le]
        dsimp only [Kb']
        ring
      _ ≤ Kb' * s ^ p := mul_le_mul_of_nonneg_left hβp hKb'
  refine ⟨p, δ, K, hp, hpβ, hp2, hδ, hδ8, hK, ?_⟩
  intro x hx s hs hsδ
  by_cases hclose : 1 - ‖x‖ ≤ 2 * s
  · exact (hnear x hx s hs hsδ hclose).trans
      (mul_le_mul_of_nonneg_right (hKM.trans hM₀K) (Real.rpow_nonneg hs.le p))
  have hd : 0 < 1 - ‖x‖ := by linarith
  let R := min δ ((1 - ‖x‖) / 2)
  have hR : 0 < R := lt_min hδ (by linarith)
  have hRδ : R ≤ δ := min_le_left _ _
  have hRd : R ≤ (1 - ‖x‖) / 2 := min_le_right _ _
  have hsR : s ≤ R := le_min hsδ (by linarith)
  have hxR : ‖x‖ + R < 1 := by linarith
  have hball {t : ℝ} (ht : t ≤ R) : closedBall x t ⊆ ball (0 : V) 1 := by
    intro z hz
    have hn : ‖z‖ ≤ dist z x + ‖x‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - x) x
    have hd := mem_closedBall.mp hz
    exact mem_ball.mpr (by rw [dist_zero_right]; linarith)
  have hbase : ν (closedBall x R) ≤ M₀ * R ^ p := by
    by_cases hdist : 1 - ‖x‖ ≤ 2 * δ
    · have hReq : R = (1 - ‖x‖) / 2 := min_eq_right (by linarith)
      have hn := hnear x hx R hR hRδ (by rw [hReq]; linarith)
      rw [inter_eq_right.mpr (hball le_rfl)] at hn
      exact hn.trans (mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg hR.le p))
    · have hReq : R = δ := min_eq_left (by linarith)
      have hm : ν (closedBall x R) ≤ M := hmono (hball le_rfl) Subset.rfl
      apply hm.trans
      rw [hReq]
      calc
        M = (M / δ ^ p) * δ ^ p := by
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ p).ne']
        _ ≤ M₀ * δ ^ p :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hKb')
            (Real.rpow_nonneg hδ.le p)
  let Energy : ℝ → ℝ := fun t => ν (closedBall x t)
  have hmonotone : MonotoneOn Energy (Ioc (0 : ℝ) R) := by
    intro a ha b hb hab
    exact hmono (closedBall_subset_closedBall hab) (hball hb.2)
  have hrec (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) R) : Energy (t / 2) ≤ θ * Energy t :=
    hstep x t ht.1 (ht.2.trans (hRδ.trans hδi')) (by linarith [ht.2])
  have hpow := hpower Energy R (M₀ * R ^ p) hR
    (mul_nonneg hM₀ (Real.rpow_nonneg hR.le p)) hbase hmonotone hrec s ⟨hs, hsR⟩
  have hratio : (s / R) ^ pI ≤ (s / R) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hs hR) ((div_le_one hR).mpr hsR) hppI
  have hscaled : ((2 : ℝ) ^ pI * (M₀ * R ^ p) / R ^ pI) * s ^ pI ≤
      ((2 : ℝ) ^ pI * M₀) * s ^ p := by
    calc
      _ = ((2 : ℝ) ^ pI * M₀ * R ^ p) * (s / R) ^ pI := by
        rw [Real.div_rpow hs.le hR.le]
        ring
      _ ≤ ((2 : ℝ) ^ pI * M₀ * R ^ p) * (s / R) ^ p :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((2 : ℝ) ^ pI * M₀) * s ^ p := by
        rw [Real.div_rpow hs.le hR.le]
        field_simp [(Real.rpow_pos_of_pos hR p).ne']
  have hfactor : (2 : ℝ) ^ pI * M₀ ≤ K := by
    dsimp only [K]
    nlinarith
  rw [inter_eq_right.mpr (hball hsR)]
  exact (hpow.trans hscaled).trans
    (mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hs.le p))

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Asymptotics/TruncatedBallPower.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/UniformTruncatedCampanato.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0 : E) 1

private theorem norm_setAverage_truncated_sub_double_le
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D)) {x y : E}
    (hy : y ∈ closedBall (0 : E) 1) {r α V : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hV : 0 ≤ V)
    (hsub : D ∩ ball y r ⊆ D ∩ ball x (2 * r))
    (hvar : (∫ z in D ∩ ball x (2 * r),
      ‖v z - ⨍ w in D ∩ ball x (2 * r), v w‖ ^ 2) ≤ V * (2 * r) ^ (2 + 2 * α)) :
    ‖(⨍ z in D ∩ ball y r, v z) - (⨍ z in D ∩ ball x (2 * r), v z)‖ ≤
      Real.sqrt (16 * V / Real.pi) * (2 * r) ^ α := by
  let S := D ∩ ball y r
  let T := D ∩ ball x (2 * r)
  have hdensity : Real.pi * r ^ 2 / 4 ≤ volume.real S :=
    volume_real_ball_inter_ball_fin_two_lower_bound (by norm_num : (0 : ℝ) < 1)
      hy hr (by linarith)
  have hSpos : 0 < volume.real S := (by positivity : 0 < Real.pi * r ^ 2 / 4).trans_le hdensity
  have hTfin : volume T ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hfT : MemLp v 2 (volume.restrict T) :=
    hvm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hmean := norm_setAverage_sub_setAverage_sq_le hsub hSpos hTfin hfT
  have hinv : (volume.real S)⁻¹ ≤ (Real.pi * r ^ 2 / 4)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hdensity
  have hrpow : (2 * r) ^ (2 + 2 * α) = (2 * r) ^ 2 * ((2 * r) ^ α) ^ 2 := by
    rw [Real.rpow_add (by positivity : 0 < 2 * r), Real.rpow_two]
    congr 1
    rw [mul_comm (2 : ℝ) α, Real.rpow_mul (by positivity : 0 ≤ 2 * r), Real.rpow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (by positivity : 0 ≤ 2 * r) _))).mp
  calc
    _ ≤ (volume.real S)⁻¹ * ∫ z in T, ‖v z - ⨍ w in T, v w‖ ^ 2 := hmean
    _ ≤ (volume.real S)⁻¹ * (V * (2 * r) ^ (2 + 2 * α)) :=
      mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr hSpos.le)
    _ ≤ (Real.pi * r ^ 2 / 4)⁻¹ * (V * (2 * r) ^ (2 + 2 * α)) :=
      mul_le_mul_of_nonneg_right hinv (mul_nonneg hV (Real.rpow_nonneg (by positivity) _))
    _ = (Real.sqrt (16 * V / Real.pi) * (2 * r) ^ α) ^ 2 := by
      rw [hrpow]
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 16 * V / Real.pi)]
      field_simp
      ring

theorem exists_uniform_holder_bound_of_truncated_variance_bound
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : R₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E → F,
      MemLp v 2 (volume.restrict D) → ContinuousOn v D →
      (∀ x ∈ closedBall (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ R₀ →
        (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
          V * r ^ (2 + 2 * α)) →
      ∀ x ∈ D, ∀ y ∈ D, dist x y < R₀ / 2 →
        ‖v x - v y‖ ≤ C * (dist x y) ^ α := by
  let A := Real.sqrt (16 * V / Real.pi)
  let q := (1 / 2 : ℝ) ^ α
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hden : 0 < 1 - q := sub_pos.mpr hq
  let C := 2 * A * ((1 - q)⁻¹ + (2 : ℝ) ^ α)
  have hC : 0 ≤ C := by dsimp only [C, A]; positivity
  refine ⟨C, hC, ?_⟩
  intro v hvm hv hvar x hx y hy hdist
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self, Real.zero_rpow hα.ne', mul_zero, le_refl]
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  have hrR : r ≤ R₀ := by dsimp only [r]; linarith
  have hr1 : r ≤ 1 := hrR.trans hR₀
  have h2rR : 2 * r ≤ R₀ := by dsimp only [r]; linarith
  let mx := ⨍ z in D ∩ ball x r, v z
  let my := ⨍ z in D ∩ ball y r, v z
  let m := ⨍ z in D ∩ ball x (2 * r), v z
  have htailx : ‖v x - mx‖ ≤ A * r ^ α / (1 - q) :=
    norm_sub_setAverage_truncated_ball_le_of_variance_bound hvm hv hV hα hR₀ hx
      (hvar x (ball_subset_closedBall hx)) hr hrR
  have htaily : ‖v y - my‖ ≤ A * r ^ α / (1 - q) :=
    norm_sub_setAverage_truncated_ball_le_of_variance_bound hvm hv hV hα hR₀ hy
      (hvar y (ball_subset_closedBall hy)) hr hrR
  have hdouble := hvar x (ball_subset_closedBall hx) (2 * r) (by positivity) h2rR
  have hcrossx : ‖mx - m‖ ≤ A * (2 * r) ^ α :=
    norm_setAverage_truncated_sub_double_le hvm (ball_subset_closedBall hx) hr hr1 hV
      (inter_subset_inter_right D (ball_subset_ball (by linarith))) hdouble
  have hsuby : D ∩ ball y r ⊆ D ∩ ball x (2 * r) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hzy : dist z y < r := hz.2
    have hyx : dist y x = r := dist_comm y x
    exact Metric.mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith))
  have hcrossy : ‖my - m‖ ≤ A * (2 * r) ^ α :=
    norm_setAverage_truncated_sub_double_le hvm (ball_subset_closedBall hy) hr hr1 hV hsuby hdouble
  have htri : ‖v x - v y‖ ≤ ‖v x - mx‖ + ‖mx - m‖ + ‖my - m‖ + ‖v y - my‖ := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (v x) mx (v y)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub mx m (v y)
    have h₃ := norm_sub_le_norm_sub_add_norm_sub m my (v y)
    rw [norm_sub_rev m my, norm_sub_rev my (v y)] at h₃
    linarith
  calc
    ‖v x - v y‖ ≤ 2 * (A * r ^ α / (1 - q)) + 2 * (A * (2 * r) ^ α) := by
      linarith
    _ = C * (dist x y) ^ α := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      dsimp only [C, r]
      ring

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_uniform_holder_bound_of_truncated_weak_gradient_power
    {A p δ : ℝ} (hA : 0 ≤ A) (hp : 0 < p) (hδ : δ ≤ 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ f : Plane → ℝ,
      ∀ hw : DeGiorgi.MemW1pWitness 2 f (ball (0 : Plane) 1),
      ContinuousOn f (ball (0 : Plane) 1) →
      (∀ x ∈ closedBall (0 : Plane) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        (∫ y in ball (0 : Plane) 1 ∩ ball x s, ‖hw.weakGrad y‖ ^ 2) ≤ A * s ^ p) →
      ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, dist x y < δ / 2 →
        |f x - f y| ≤ H * (dist x y) ^ (p / 2) := by
  obtain ⟨H, hH, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_holder_bound_of_truncated_variance_bound
    (F := ℝ) (V := 16 * A) (α := p / 2) (R₀ := δ) (by positivity) (half_pos hp) hδ
  refine ⟨H, hH, ?_⟩
  intro f hw hfc hgrad x hx y hy hxy
  have hvar : ∀ c ∈ closedBall (0 : Plane) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
      (∫ z in ball (0 : Plane) 1 ∩ ball c s,
        ‖f z - ⨍ w in ball (0 : Plane) 1 ∩ ball c s, f w‖ ^ 2) ≤
        (16 * A) * s ^ (2 + 2 * (p / 2)) := by
    intro c hc s hs hsδ
    have hdiam : ∀ x ∈ ball (0 : Plane) 1 ∩ ball c s,
        ∀ y ∈ ball (0 : Plane) 1 ∩ ball c s, ‖x - y‖ ≤ 2 * s := by
      intro x hx y hy
      have hh := dist_triangle x c y
      rw [dist_comm c y] at hh
      rw [← dist_eq_norm]
      exact hh.trans (by linarith [mem_ball.mp hx.2, mem_ball.mp hy.2])
    have hP := integral_sub_average_sq_le_of_convex_subset_unitBall
      (isOpen_ball.inter isOpen_ball).measurableSet
      ((convex_ball (0 : Plane) 1).inter (convex_ball c s)) inter_subset_left hw hdiam
    have hg := hgrad c hc s hs hsδ
    have hcoeff : (2 : ℝ) ^ 2 * (2 * s) ^ 2 = 16 * s ^ 2 := by ring
    rw [hcoeff] at hP
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ 16 * s ^ 2 * ∫ z in ball (0 : Plane) 1 ∩ ball c s, ‖hw.weakGrad z‖ ^ 2 := hP
      _ ≤ 16 * s ^ 2 * (A * s ^ p) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by
        rw [show 2 + 2 * (p / 2) = 2 + p by ring, Real.rpow_add hs, Real.rpow_two]
        ring
  simpa only [Real.norm_eq_abs] using hbound f hw.memLp hfc hvar x hx y hy hxy

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/UniformTruncatedCampanato.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryIdentity.lean ======
section


section

noncomputable section

open Filter MeasureTheory
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem disk_boundary_eq_of_lipschitz_sequence_energy_bound
    (f : ℕ → ℂ → E) (q : C(Topology.closedDisk, E)) (η : ℂ → E) (K : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (K n) (f n))
    (hae : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      Tendsto (fun n => f n z) atTop (𝓝 (Geometry.diskExtension q z)))
    (hboundary : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun n => f n z) atTop (𝓝 (η z)))
    (hη : ContinuousOn η (Metric.sphere (0 : ℂ) 1))
    {B : ℝ} (henergy : ∀ n,
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤ B) :
    ∀ p (hp : p ∈ Metric.sphere (0 : ℂ) 1),
      q ⟨p, Metric.sphere_subset_closedBall hp⟩ = η p := by
  have hq : Continuous (Geometry.diskExtension q) :=
    q.continuous.comp Geometry.diskRetraction_lipschitz.continuous
  intro p hp
  have heq : Geometry.diskExtension q p = η p := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨R, hR, hclose⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x := p))
      (ε / 2) (half_pos hε)
    obtain ⟨z, _, hzp, hzη⟩ :=
      exists_interior_boundary_approach_of_lipschitz_sequence_energy_bound
        f (Geometry.diskExtension q) η K hf hq.continuousOn hae hboundary hη henergy
        p hp (ε / 2) (half_pos hε) R hR
    have hqz : dist (Geometry.diskExtension q p) (Geometry.diskExtension q z) < ε / 2 := by
      rw [dist_comm]
      exact hclose hzp
    exact (dist_triangle (Geometry.diskExtension q p) (Geometry.diskExtension q z) (η p)).trans
      ((add_lt_add hqz hzη).trans_eq (add_halves ε)).le
  exact (Geometry.diskExtension_coe q
    (⟨p, Metric.sphere_subset_closedBall hp⟩ : Topology.closedDisk)).symm.trans heq

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryIdentity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/TargetBoundaryIdentity.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
  [MetricSpace X]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem diskTrace_eq_of_intrinsic_energy_bounded_ae_limit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (u : ℕ → C(closedDisk, M)) (q : C(closedDisk, X)) (η : C(loopCircle, X))
    (hLip : ∀ n, ∃ L : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (L : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (ι (diskExtension q z))))
    (hboundary : ∀ θ : loopCircle,
      Tendsto (fun n => u n (diskBoundary θ)) atTop (𝓝 (ι (η θ))))
    {B : ℝ} (henergy : ∀ n, riemannianDiskEnergy g (u n) ≤ B) :
    diskTrace q = η := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hedist (a b : M) : edist a b = riemannianEDistOf g a b := rfl
  ext θ₀
  let a : X := q (diskBoundary θ₀)
  let P : M → ℝ := fun z => (min (edist z (ι a)) 1).toReal
  have hP : LipschitzWith 1 P := EMetric.lipschitzWith_truncated_edist _
  have hPX (x : X) : P (ι x) = min (dist x a) 1 := by
    change (min (edist (ι x) (ι a)) 1).toReal = _
    rw [hedist, ← hι, ENNReal.toReal_min (edist_ne_top _ _) (by simp),
      ENNReal.toReal_one, ← dist_edist]
  let qP : C(closedDisk, ℝ) := ⟨fun z => min (dist (q z) a) 1, by fun_prop⟩
  let ηP : C(loopCircle, ℝ) := ⟨fun θ => min (dist (η θ) a) 1, by fun_prop⟩
  let b : loopCircle → ℂ := fun θ => (diskBoundary θ : ℂ)
  have hb : Continuous b := continuous_subtype_val.comp diskBoundary.continuous
  have hbinj : Function.Injective b := by
    intro x y hxy
    apply AddCircle.injective_toCircle one_ne_zero
    exact Subtype.ext hxy
  obtain ⟨ηbar, hηbar⟩ := ηP.exists_extension' (hb.isClosedEmbedding hbinj)
  choose L hL using hLip
  let f : ℕ → ℂ → ℝ := fun n => P ∘ diskExtension (u n)
  have hf (n : ℕ) : LipschitzWith (L n) (f n) := by
    intro z w
    have h := hP (diskExtension (u n) z) (diskExtension (u n) w)
    simp only [ENNReal.coe_one, one_mul, hedist] at h
    exact h.trans (diskExtension_riemannian_lipschitz g (hL n) z w)
  have haef : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => f n z) atTop (𝓝 (diskExtension qP z)) := by
    filter_upwards [hae] with z hz
    have h := hP.continuous.continuousAt.tendsto.comp hz
    have heq : P (ι (diskExtension q z)) = diskExtension qP z := hPX _
    rwa [heq] at h
  have hboundaryf (z : ℂ) (hz : ‖z‖ = 1) :
      Tendsto (fun n => f n z) atTop (𝓝 (ηbar z)) := by
    obtain ⟨θ, hθ⟩ := exists_diskBoundary_eq_of_norm_eq_one hz
    have h := hP.continuous.continuousAt.tendsto.comp (hboundary θ)
    have heq : ηbar (diskBoundary θ) = P (ι (η θ)) := by
      have hh := congrFun hηbar θ
      change ηbar (b θ) = ηP θ at hh
      exact hh.trans (hPX _).symm
    rw [← hθ, heq]
    simpa only [f, Function.comp_apply, diskExtension_coe] using! h
  have hEf (n : ℕ) : (∫ z in closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤ 2 * B := by
    have hh := integral_norm_fderiv_sq_le_mul_disk_energy g (u n) (K := 1) (hL n)
      (f := f n) (fun z w => by
        simpa only [hedist, f, Function.comp_apply] using
          hP (diskExtension (u n) z) (diskExtension (u n) w))
    norm_num only [NNReal.coe_one, one_pow, mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (henergy n) (by norm_num))
  have hidentity := Analysis.disk_boundary_eq_of_lipschitz_sequence_energy_bound
    f qP ηbar L hf haef hboundaryf ηbar.continuous.continuousOn hEf
  have hp : (diskBoundary θ₀ : ℂ) ∈ sphere (0 : ℂ) 1 := by
    simpa only [mem_sphere, dist_zero_right] using diskBoundary_norm_coe θ₀
  have hh := hidentity (diskBoundary θ₀) hp
  have hbval : ηbar (diskBoundary θ₀) = ηP θ₀ := congrFun hηbar θ₀
  have hz : min (dist (η θ₀) a) 1 = 0 := by
    rw [hbval] at hh
    change min (dist (q (diskBoundary θ₀)) a) 1 = min (dist (η θ₀) a) 1 at hh
    simpa only [a, dist_self, min_eq_left zero_le_one] using hh.symm
  change a = η θ₀
  apply dist_eq_zero.mp
  rw [dist_comm]
  by_contra hn
  have hd : 0 < dist (η θ₀) a := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
  have hm := lt_min hd zero_lt_one
  rw [hz] at hm
  exact (lt_irrefl (0 : ℝ)) hm

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/TargetBoundaryIdentity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicEnergyPower.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [T3Space M] in
private theorem disk_energy_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : C(closedDisk, M)) (z : ℂ) : 0 ≤ diskMapEnergyDensity g (diskExtension u) z :=
  div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
    (metric_inner_self_nonneg g _ _)) (by norm_num)

private theorem integral_disk_energy_le_total
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : u ∈ weaklyMonotoneDiskCompetitors g γ) {S : Set ℂ}
    (hS : S ⊆ closedBall (0 : ℂ) 1) :
    (∫ z in S, diskMapEnergyDensity g (diskExtension u) z) ≤ riemannianDiskEnergy g u :=
  setIntegral_mono_set (weaklyMonotoneDiskCompetitor_integrable_energy g hu)
    (Eventually.of_forall (disk_energy_nonneg g u)) (Eventually.of_forall hS)

private theorem limsup_disk_energy_mono
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    {B : ℝ} (hB : ∀ n, riemannianDiskEnergy g (u n) ≤ B)
    {S T : Set ℂ} (hST : S ⊆ T) (hT : T ⊆ closedBall (0 : ℂ) 1) :
    limsup (fun n => ∫ z in S, diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤
      limsup (fun n => ∫ z in T, diskMapEnergyDensity g (diskExtension (u n)) z) atTop := by
  apply limsup_le_limsup
    (Eventually.of_forall fun n => setIntegral_mono_set
      ((weaklyMonotoneDiskCompetitor_integrable_energy g (hu n)).mono_set hT)
      (Eventually.of_forall (disk_energy_nonneg g (u n))) (Eventually.of_forall hST))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
      integral_nonneg (disk_energy_nonneg g (u n)))).isCoboundedUnder_le
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
      (integral_disk_energy_le_total g (hu n) hT).trans (hB n)))

private theorem dist_normalize_of_norm_le_one {x : ℂ} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) :
    dist x (NormedSpace.normalize x) = 1 - ‖x‖ := by
  have he : x - NormedSpace.normalize x = (‖x‖ - 1) • NormedSpace.normalize x := by
    rw [sub_smul, one_smul, NormedSpace.norm_smul_normalize]
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hx,
    mul_one, abs_of_nonpos (by linarith)]
  ring

theorem exists_uniform_small_limsup_disk_energy_of_boundary_power
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    {β Kb δb : ℝ} (hβ : 0 < β) (hδb : 0 < δb)
    (hboundary : ∀ c ∈ sphere (0 : ℂ) 1, ∀ s : ℝ, 0 < s → s ≤ δb →
      limsup (fun n => ∫ z in ball (0 : ℂ) 1 ∩ closedBall c s,
        diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤ Kb * s ^ β)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ x ∈ closedBall (0 : ℂ) 1,
      ∀ s : ℝ, 0 < s → s ≤ δ →
        limsup (fun n => ∫ z in ball (0 : ℂ) 1 ∩ closedBall x s,
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤ η := by
  obtain ⟨B, hB⟩ := hmin.bddAbove_range
  have htotal (n : ℕ) : riemannianDiskEnergy g (u n) ≤ B := hB (mem_range_self n)
  obtain ⟨N, _, hevent⟩ := exists_eventually_uniform_small_ball_energy_of_minimizing_sequence
    g hregular γ u hu hmin hη
  have hlim : Tendsto (fun t : ℝ => Kb * (3 * t) ^ β) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => Kb * (3 * t) ^ β) :=
      continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp
        (continuous_const.mul continuous_id))
    simpa only [mul_zero, Real.zero_rpow hβ.ne'] using hc.tendsto 0
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hlim (Iio_mem_nhds hη))
  let d₀ := min (r / 2) (min (δb / 3) (1 / 8))
  have hd₀ : 0 < d₀ := lt_min (half_pos hr) (lt_min (by positivity) (by norm_num))
  have hd₀r : d₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hd₀b : d₀ ≤ δb / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₀8 : d₀ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : Kb * (3 * d₀) ^ β < η := hrsub (by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hd₀] using hd₀r)
  let δ := d₀ / (2 : ℝ) ^ N
  have hδ : 0 < δ := div_pos hd₀ (by positivity)
  have hδd : δ ≤ d₀ := div_le_self hd₀.le (one_le_pow₀ (by norm_num))
  refine ⟨δ, hδ, hδd.trans hd₀8, ?_⟩
  intro x hx s hs hsδ
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  by_cases hnear : 1 - ‖x‖ ≤ 2 * d₀
  · have hx0 : x ≠ 0 := by
      intro heq
      rw [heq, norm_zero] at hnear
      linarith [hd₀8]
    let c := NormedSpace.normalize x
    have hc : c ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx0)
    have hxc : dist x c = 1 - ‖x‖ := dist_normalize_of_norm_le_one hx0 hx1
    have hcap : ball (0 : ℂ) 1 ∩ closedBall x s ⊆
        ball (0 : ℂ) 1 ∩ closedBall c (3 * d₀) := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      have hdist := dist_triangle z x c
      rw [hxc] at hdist
      have hzx : dist z x ≤ s := hz.2
      change dist z c ≤ 3 * d₀
      linarith [hsδ.trans hδd]
    exact (limsup_disk_energy_mono g u hu htotal hcap
      (inter_subset_left.trans ball_subset_closedBall)).trans
        ((hboundary c hc (3 * d₀) (by positivity) (by linarith [hd₀b])).trans hsmall.le)
  · have hxR : ‖x‖ + d₀ < 1 := by linarith
    have hset : ball (0 : ℂ) 1 ∩ closedBall x s ⊆ closedBall x δ :=
      fun z hz => closedBall_subset_closedBall hsδ hz.2
    have hT : closedBall x δ ⊆ closedBall (0 : ℂ) 1 := by
      intro z hz
      have hnorm : ‖z‖ ≤ dist z x + ‖x‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - x) x
      exact mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall.mp hz])
    apply (limsup_disk_energy_mono g u hu htotal hset hT).trans
    apply limsup_le_of_le
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
        integral_nonneg (disk_energy_nonneg g (u n)))).isCoboundedUnder_le
    filter_upwards [hevent] with n hn
    exact hn x d₀ hd₀ hxR

theorem exists_limsup_disk_energy_half_contraction_of_boundary_power
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    {β Kb δb : ℝ} (hβ : 0 < β) (hδb : 0 < δb)
    (hboundary : ∀ c ∈ sphere (0 : ℂ) 1, ∀ s : ℝ, 0 < s → s ≤ δb →
      limsup (fun n => ∫ z in ball (0 : ℂ) 1 ∩ closedBall c s,
        diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤ Kb * s ^ β) :
    ∃ ε δ θ : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < θ ∧ θ < 1 ∧
      (∀ x ∈ closedBall (0 : ℂ) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        limsup (fun n => ∫ z in ball (0 : ℂ) 1 ∩ closedBall x s,
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤ ε / 2) ∧
      ∀ (x : ℂ) (s : ℝ), 0 < s → s ≤ δ → ‖x‖ + s < 1 →
        (∀ᶠ n in atTop, (∫ z in closedBall x s,
          diskMapEnergyDensity g (diskExtension (u n)) z) < ε) ∧
        limsup (fun n => ∫ z in closedBall x (s / 2),
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤
          θ * limsup (fun n => ∫ z in closedBall x s,
            diskMapEnergyDensity g (diskExtension (u n)) z) atTop := by
  obtain ⟨ε, θ, hε, hθ, hθ1, hcontract⟩ :=
    exists_local_energy_contraction_with_minimizing_defect g hregular
  obtain ⟨δ, hδ, hδ8, hsmall⟩ := exists_uniform_small_limsup_disk_energy_of_boundary_power
    g hregular γ u hu hmin hβ hδb hboundary (half_pos hε)
  obtain ⟨B, hB⟩ := hmin.bddAbove_range
  have htotal (n : ℕ) : riemannianDiskEnergy g (u n) ≤ B := hB (mem_range_self n)
  refine ⟨ε, δ, θ, hε, hδ, hδ8, hθ, hθ1, hsmall, ?_⟩
  intro x s hs hsδ hxs
  have hx : x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by linarith)
  have hsub : closedBall x s ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    have hn : ‖z‖ ≤ dist z x + ‖x‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - x) x
    exact mem_ball_zero_iff.mpr (by linarith [mem_closedBall.mp hz])
  let a (n : ℕ) := ∫ z in closedBall x s, diskMapEnergyDensity g (diskExtension (u n)) z
  let b (n : ℕ) := ∫ z in closedBall x (s / 2), diskMapEnergyDensity g (diskExtension (u n)) z
  have ha0 : ∀ᶠ n in atTop, 0 ≤ a n :=
    Eventually.of_forall fun n => integral_nonneg (disk_energy_nonneg g (u n))
  have hb0 : ∀ᶠ n in atTop, 0 ≤ b n :=
    Eventually.of_forall fun n => integral_nonneg (disk_energy_nonneg g (u n))
  have haB : IsBoundedUnder (· ≤ ·) atTop a :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
      (integral_disk_energy_le_total g (hu n) (hsub.trans ball_subset_closedBall)).trans (htotal n))
  have halim : limsup a atTop ≤ ε / 2 := by
    have h := hsmall x hx s hs hsδ
    rwa [inter_eq_right.mpr hsub] at h
  have hevent : ∀ᶠ n in atTop, a n < ε :=
    eventually_lt_of_limsup_lt (halim.trans_lt (half_lt_self hε)) haB
  let defect (n : ℕ) := riemannianDiskEnergy g (u n) -
    sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
      weaklyMonotoneDiskCompetitors g γ)
  have hdefect : Tendsto defect atTop (𝓝 0) := by
    simpa only [defect, sub_self] using hmin.sub_const
      (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))
  have herr : Tendsto (fun n => (1 - θ) * defect n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdefect.const_mul (1 - θ)
  refine ⟨hevent, ?_⟩
  apply limsup_le_mul_limsup_of_eventually_le_add_tendsto_zero hθ.le ha0 haB hb0 herr
  filter_upwards [hevent] with n hn
  exact hcontract γ (u n) (hu n) x s hs hxs hn

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_intrinsic_truncated_ball_power_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3) :
    ∃ p δ C : ℝ, 0 < p ∧ p ≤ 2 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 ≤ C ∧
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        limsup (fun n => ∫ z in ball (0 : ℂ) 1 ∩ closedBall x s,
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤ C * s ^ p := by
  obtain ⟨β, Kb, δb, hβ, _, hKb, hδb, hboundary⟩ :=
    exists_uniform_intrinsic_boundary_power_bound g γ hγ u hu hmin ψ hψ htrace hthird htwothird
  obtain ⟨_, δi, θ, _, hδi, _, hθ, hθ1, _, hhalf⟩ :=
    exists_limsup_disk_energy_half_contraction_of_boundary_power
      g hregular γ u hu hmin hβ hδb hboundary
  let e (n : ℕ) := diskMapEnergyDensity g (diskExtension (u n))
  let ν (S : Set ℂ) := limsup (fun n => ∫ z in S, e n z) atTop
  obtain ⟨B, hB⟩ := hmin.bddAbove_range
  have htotal (n : ℕ) : riemannianDiskEnergy g (u n) ≤ B := hB (mem_range_self n)
  have h0 (n : ℕ) (z : ℂ) : 0 ≤ e n z := by
    unfold e diskMapEnergyDensity
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have hi (n : ℕ) := weaklyMonotoneDiskCompetitor_integrable_energy g (hu n)
  have hsubsetBound {S : Set ℂ} (hS : S ⊆ closedBall (0 : ℂ) 1) (n : ℕ) :
      (∫ z in S, e n z) ≤ B :=
    (setIntegral_mono_set (hi n) (Eventually.of_forall (h0 n))
      (Eventually.of_forall hS)).trans (htotal n)
  have hmono : ∀ {S T : Set ℂ}, S ⊆ T → T ⊆ ball (0 : ℂ) 1 → ν S ≤ ν T := by
    intro S T hST hTD
    exact limsup_le_limsup (Eventually.of_forall fun n =>
      setIntegral_mono_set ((hi n).mono_set (hTD.trans ball_subset_closedBall))
        (Eventually.of_forall (h0 n)) (Eventually.of_forall hST))
      (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun n => integral_nonneg (h0 n))).isCoboundedUnder_le
      (isBoundedUnder_of_eventually_le
        (Eventually.of_forall (hsubsetBound (hTD.trans ball_subset_closedBall))))
  have hν : 0 ≤ ν (ball (0 : ℂ) 1) :=
    le_limsup_of_frequently_le (Eventually.of_forall (fun n => integral_nonneg (h0 n))).frequently
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (hsubsetBound ball_subset_closedBall)))
  obtain ⟨p, δ, C, hp, _, hp2, hδ, hδ8, hC, hpower⟩ :=
    exists_uniform_truncated_ball_power_bound_of_boundary_bound_of_half_contraction ν
      hmono hν hβ hKb hδb hδi hθ.le hθ1 hboundary
      (fun x s hs hsδ hxs => (hhalf x s hs hsδ hxs).2)
  exact ⟨p, δ, C, hp, hp2, hδ, hδ8, hC, hpower⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicEnergyPower.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundedProbeEnergy.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_bounded_probe_truncated_ball_power_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (v : ℂ → M)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z))) :
    ∃ p δ A : ℝ, 0 < p ∧ p ≤ 2 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 ≤ A ∧
      ∀ (P : M → ℝ) (D : ℝ) (K : ℝ≥0), Continuous P → (∀ p, ‖P p‖ ≤ D) →
        (∀ p q, edist (P p) (P q) ≤ (K : ℝ≥0∞) * riemannianEDistOf g p q) →
        ∃ hw : DeGiorgi.MemW1pWitness 2
          (fun x => P (v (Complex.orthonormalBasisOneI.repr.symm x))) (ball 0 1),
          ∀ c ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ ball c s,
              ‖hw.weakGrad x‖ ^ 2) ≤ 2 * (K : ℝ) ^ 2 * (A * s ^ p) := by
  obtain ⟨p, δ, A, hp, hp2, hδ, hδ8, hA, hdec⟩ :=
    exists_uniform_intrinsic_truncated_ball_power_bound g hregular γ hγ u hu hmin
      ψ hψ htrace hthird htwothird
  obtain ⟨B, hB⟩ := hmin.bddAbove_range
  have henergy (n : ℕ) : riemannianDiskEnergy g (u n) ≤ B := hB (mem_range_self n)
  refine ⟨p, δ, A, hp, hp2, hδ, hδ8, hA, ?_⟩
  intro P D K hP hD hPLip
  obtain ⟨hw, _, _, _⟩ := exists_memW1pWitness_bounded_intrinsic_probe_of_ae_tendsto
    g hP hD K hPLip u v (fun n => (hu n).2) hae henergy
  refine ⟨hw, ?_⟩
  intro c hc s hs hsδ
  let e := Complex.orthonormalBasisOneI.repr.symm
  let S := ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ ball c s
  let T := ball (0 : ℂ) 1 ∩ closedBall (e c) s
  have hc' : e c ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall, dist_zero_right, e.norm_map] using hc
  have hsub : e '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    constructor
    · simpa only [mem_ball, dist_zero_right, e.norm_map] using hx.1
    · simpa only [mem_closedBall, e.isometry.dist_eq] using (mem_ball.mp hx.2).le
  have hTsub : T ⊆ closedBall (0 : ℂ) 1 := inter_subset_left.trans ball_subset_closedBall
  have hnonneg (n : ℕ) (z : ℂ) : 0 ≤ diskMapEnergyDensity g (diskExtension (u n)) z := by
    unfold diskMapEnergyDensity
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  let a (n : ℕ) := ∫ z in e '' S, diskMapEnergyDensity g (diskExtension (u n)) z
  let b (n : ℕ) := ∫ z in T, diskMapEnergyDensity g (diskExtension (u n)) z
  have hab (n : ℕ) : a n ≤ b n := by
    obtain ⟨L, hL⟩ := (hu n).2
    exact setIntegral_mono_set ((integrable_diskMapEnergyDensity g hL).mono_set hTsub)
      (Eventually.of_forall (hnonneg n)) (Eventually.of_forall hsub)
  have ha0 : ∀ᶠ n in atTop, 0 ≤ a n := Eventually.of_forall fun n => integral_nonneg (hnonneg n)
  have hbB (n : ℕ) : b n ≤ B := by
    obtain ⟨L, hL⟩ := (hu n).2
    exact (setIntegral_mono_set (integrable_diskMapEnergyDensity g hL)
      (Eventually.of_forall (hnonneg n)) (Eventually.of_forall hTsub)).trans (henergy n)
  have hablim : limsup a atTop ≤ limsup b atTop :=
    limsup_le_limsup (Eventually.of_forall hab)
      (isBoundedUnder_of_eventually_ge ha0).isCoboundedUnder_le
      (isBoundedUnder_of_eventually_le (Eventually.of_forall hbB))
  have hbdec : limsup b atTop ≤ A * s ^ p := hdec (e c) hc' s hs hsδ
  have hlocal := integral_weakGrad_probe_sq_le_limsup_energy_on_subset g hP hD hPLip u v
    (fun n => (hu n).2) hae henergy hw (isOpen_ball.inter isOpen_ball) (show S ⊆ ball 0 1 from
      inter_subset_left)
  exact hlocal.trans (mul_le_mul_of_nonneg_left (hablim.trans hbdec) (by positivity))

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundedProbeEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactClosedDiskExtension.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
  [MetricSpace X]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem uniformContinuousOn_minimizing_target_representative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (v : ℂ → X) (hvc : ContinuousOn v (ball (0 : ℂ) 1))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (ι (v z)))) :
    UniformContinuousOn v (ball (0 : ℂ) 1) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hedist (a b : M) : edist a b = riemannianEDistOf g a b := rfl
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨p, δ, A, hp, _, hδ, hδ8, hA, hprobe⟩ :=
    exists_bounded_probe_truncated_ball_power_bound g hregular γ hγ u hu hmin
      ψ hψ htrace hthird htwothird (ι ∘ v) hae
  obtain ⟨H, hH, hholder⟩ :=
    Analysis.Sobolev.Euclidean.exists_uniform_holder_bound_of_truncated_weak_gradient_power
      (A := 2 * A) (p := p) (δ := δ) (by positivity) hp (by linarith)
  have hpair (x y : ℂ) (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1)
      (hxy : dist x y < δ / 2) : min (dist (v x) (v y)) 1 ≤ H * (dist x y) ^ (p / 2) := by
    let P : M → ℝ := fun z => (min (edist z (ι (v x))) 1).toReal
    have hP : LipschitzWith 1 P := EMetric.lipschitzWith_truncated_edist _
    obtain ⟨hw, hgrad⟩ := hprobe P 1 1 hP.continuous
      (fun z => EMetric.norm_truncated_edist_le_one _ _) (fun z w => by
        simpa only [ENNReal.coe_one, one_mul, hedist] using hP z w)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => min (dist (v (e z)) (v x)) 1
    have hPexact (z : EuclideanSpace ℝ (Fin 2)) : P (ι (v (e z))) = f z := by
      change (min (edist (ι (v (e z))) (ι (v x))) 1).toReal = _
      rw [hedist]
      rw [← hι, ENNReal.toReal_min (edist_ne_top _ _) (by simp), ENNReal.toReal_one,
        ← dist_edist]
    have hsame : (fun z => P (ι (v (e z)))) = f := funext hPexact
    have hve : ContinuousOn (v ∘ e) (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      hvc.comp e.continuous.continuousOn (fun z hz => by
        simpa only [mem_ball_zero_iff, e.norm_map] using hz)
    have hdist : ContinuousOn (fun z => dist (v (e z)) (v x))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      continuous_dist.comp_continuousOn (hve.prodMk continuousOn_const)
    have hf : ContinuousOn f (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      continuous_min.comp_continuousOn (hdist.prodMk (continuousOn_const (c := (1 : ℝ))))
    have hx' : e.symm x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa only [mem_ball_zero_iff, e.symm.norm_map] using hx
    have hy' : e.symm y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa only [mem_ball_zero_iff, e.symm.norm_map] using hy
    have hgrad' : ∀ c ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ s : ℝ, 0 < s → s ≤ δ →
        (∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ ball c s,
          ‖hw.weakGrad z‖ ^ 2) ≤ (2 * A) * s ^ p := by
      intro c hc s hs hsδ
      simpa only [NNReal.coe_one, one_pow, mul_one, mul_assoc] using hgrad c hc s hs hsδ
    have hh := hholder (fun z => P (ι (v (e z)))) hw (hsame.symm ▸ hf) hgrad'
      (e.symm x) hx' (e.symm y) hy' (by simpa only [e.symm.isometry.dist_eq] using hxy)
    simp only [hPexact] at hh
    simpa only [f, e.apply_symm_apply, dist_self, min_eq_left zero_le_one,
      zero_sub, abs_neg, abs_of_nonneg (le_min dist_nonneg zero_le_one),
      e.symm.isometry.dist_eq, dist_comm (v y) (v x)] using hh
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  have hzero : Tendsto (fun r : ℝ => H * r ^ (p / 2)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => H * r ^ (p / 2)) 0 := continuousAt_const.mul
      (Real.continuousAt_rpow_const 0 (p / 2) (Or.inr (half_pos hp).le))
    simpa only [Real.zero_rpow (half_pos hp).ne', mul_zero] using hc.tendsto
  obtain ⟨η, hη, hηbound⟩ := Metric.mem_nhds_iff.mp (hzero (Iio_mem_nhds (lt_min hε zero_lt_one)))
  refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), ?_⟩
  intro x hx y hy hxy
  have hnear : dist x y ∈ ball (0 : ℝ) η := by
    simpa only [mem_ball, dist_zero_right, Real.norm_of_nonneg dist_nonneg] using
      hxy.trans_le (min_le_left _ _)
  have hmin : min (dist (v x) (v y)) 1 < min ε 1 :=
    (hpair x y hx hy (hxy.trans_le (min_le_right _ _))).trans_lt (hηbound hnear)
  have hd : dist (v x) (v y) < min ε 1 := by
    rcases min_lt_iff.mp hmin with hd | hn
    · exact hd
    · exact False.elim ((not_lt_of_ge (min_le_right ε 1)) hn)
  exact hd.trans_le (min_le_left ε 1)

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
  [MetricSpace X] [CompleteSpace X]

theorem exists_closed_disk_minimizing_target_representative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (v : ℂ → X) (hvc : ContinuousOn v (ball (0 : ℂ) 1))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (ι (v z)))) :
    ∃ q : C(closedDisk, X), UniformContinuous q ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1), q ⟨z, ball_subset_closedBall hz⟩ = v z) ∧
      IsCompact (range q) ∧ MapsTo v (ball (0 : ℂ) 1) (range q) := by
  have hv := uniformContinuousOn_minimizing_target_representative g hregular ι hι γ hγ u hu hmin
    ψ hψ htrace hthird htwothird v hvc hae
  let D : Set ℂ := ball 0 1
  let i : D → closedDisk := Set.inclusion ball_subset_closedBall
  have hi : Isometry i := fun _ _ => rfl
  have hdense : DenseRange i := (denseRange_inclusion_iff ball_subset_closedBall).mpr (by
    rw [closure_ball (0 : ℂ) one_ne_zero])
  let q₀ := (hi.isUniformInducing.isDenseInducing hdense).extend (fun z : D => v z)
  have hq : UniformContinuous q₀ :=
    uniformContinuous_uniformly_extend hi.isUniformInducing hdense hv.restrict
  have heq (z : D) : q₀ (i z) = v z :=
    uniformly_extend_of_ind hi.isUniformInducing hdense hv.restrict z
  let q : C(closedDisk, X) := ⟨q₀, hq.continuous⟩
  refine ⟨q, hq, (fun z hz => heq ⟨z, hz⟩), isCompact_range q.continuous, ?_⟩
  intro z hz
  exact ⟨i ⟨z, hz⟩, heq ⟨z, hz⟩⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_closed_disk_component_limit_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (v : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hvc : ContinuousOn v (ball (0 : ℂ) 1))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z : M))) :
    ∃ q : C(closedDisk, connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)),
      (∀ z (hz : z ∈ ball (0 : ℂ) 1), q ⟨z, ball_subset_closedBall hz⟩ = v z) ∧
      IsCompact (range q) ∧ MapsTo v (ball (0 : ℂ) 1) (range q) := by
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) (γ 0)
  let : IsManifold 𝓘(ℝ, E) 1 C :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := C) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : C → Type _) := ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let eC : EMetricSpace C := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) C
  let : EMetricSpace C := eC
  let : CompleteSpace C := hg.restrict_connectedComponent g (γ 0)
  let mC : MetricSpace C := EMetricSpace.toMetricSpace
    (fun x y : C => DifferentialGeometry.Analysis.edist_ne_top_of_preconnected x y)
  let : MetricSpace C := mC
  have hdist (x y : C) : edist x y = riemannianEDistOf g (x : M) (y : M) :=
    Metric.edistOf_restrictOpen_connCompOpen g (γ 0) x y
  obtain ⟨q, _, hq, hcompact, hrange⟩ := exists_closed_disk_minimizing_target_representative
    g hregular (Subtype.val : C → M) hdist γ hγ u hu hmin ψ hψ htrace hthird htwothird v hvc hae
  exact ⟨q, hq, hcompact, hrange⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_closed_disk_component_limit_with_trace_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (v : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hvc : ContinuousOn v (ball (0 : ℂ) 1))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z : M)))
    (η : C(loopCircle, connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)))
    (hboundary : ∀ θ : loopCircle,
      Tendsto (fun n => u n (diskBoundary θ)) atTop (𝓝 (η θ : M))) :
    ∃ q : C(closedDisk, connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)),
      (∀ z (hz : z ∈ ball (0 : ℂ) 1), q ⟨z, ball_subset_closedBall hz⟩ = v z) ∧
      diskTrace q = η ∧ IsCompact (range q) ∧ MapsTo v (ball (0 : ℂ) 1) (range q) := by
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) (γ 0)
  let : IsManifold 𝓘(ℝ, E) 1 C :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := C) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : C → Type _) := ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let eC : EMetricSpace C := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) C
  let : EMetricSpace C := eC
  let : CompleteSpace C := hg.restrict_connectedComponent g (γ 0)
  let mC : MetricSpace C := EMetricSpace.toMetricSpace
    (fun x y : C => DifferentialGeometry.Analysis.edist_ne_top_of_preconnected x y)
  let : MetricSpace C := mC
  have hdist (x y : C) : edist x y = riemannianEDistOf g (x : M) (y : M) :=
    Metric.edistOf_restrictOpen_connCompOpen g (γ 0) x y
  obtain ⟨q, _, hq, hcompact, hrange⟩ := exists_closed_disk_minimizing_target_representative
    g hregular (Subtype.val : C → M) hdist γ hγ u hu hmin ψ hψ htrace hthird htwothird v hvc hae
  have haeQ : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 ((diskExtension q z : C) : M)) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with z hz hzD
    have heq : diskExtension q z = v z :=
      (diskExtension_coe q ⟨z, ball_subset_closedBall hzD⟩).trans (hq z hzD)
    rwa [heq]
  obtain ⟨B, hB⟩ := hmin.bddAbove_range
  have htraceQ := diskTrace_eq_of_intrinsic_energy_bounded_ae_limit g
    (Subtype.val : C → M) hdist u q η (fun n => (hu n).2) haeQ hboundary
      (fun n => hB (mem_range_self n))
  exact ⟨q, hq, htraceQ, hcompact, hrange⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactClosedDiskExtension.lean ======
