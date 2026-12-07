-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RayClampedParameter.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornCommonArms.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornApproximatePair.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRayApproximation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDeepMinimizers
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornTwoArmSubsequence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RayClampedParameter.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

private theorem clamp_gap_bound {r R s : ℝ} (hrR : r ≤ R) (hsR : s ≤ R) :
    |min s r - s| ≤ R - r := by
  by_cases hsr : s ≤ r
  · rw [min_eq_left hsr, sub_self, abs_zero]
    exact sub_nonneg.mpr hrR
  · rw [min_eq_right (not_le.mp hsr).le, abs_of_nonpos (by linarith : r - s ≤ 0)]
    linarith


theorem clamped_ray_parameter_mem {L r s : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 ≤ s) :
    L * (min s r / r) ∈ Icc (0 : ℝ) L := by
  have hmin : 0 ≤ min s r := le_min hs hr.le
  refine ⟨mul_nonneg hL (div_nonneg hmin hr.le), ?_⟩
  have hfrac : min s r / r ≤ 1 := (div_le_one hr).mpr (min_le_right _ _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac hL


theorem clamped_ray_parameter_monotone {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    Monotone (fun s : ℝ => L * (min s r / r)) := by
  intro s t hst
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (min_le_min_right r hst) hr.le) hL

theorem clamped_ray_parameter_error {L r R s : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hs : s ∈ Icc (0 : ℝ) R) :
    |L * (min s r / r) - s| ≤ |L - r| + (R - r) := by
  have hfrac0 : 0 ≤ min s r / r := div_nonneg (le_min hs.1 hr.le) hr.le
  have hfrac1 : min s r / r ≤ 1 := (div_le_one hr).mpr (min_le_right _ _)
  have heq : L * (min s r / r) - s = (L - r) * (min s r / r) + (min s r - s) := by
    field_simp [hr.ne']
    ring
  calc
    _ = |(L - r) * (min s r / r) + (min s r - s)| := congrArg abs heq
    _ ≤ |(L - r) * (min s r / r)| + |min s r - s| := abs_add_le _ _
    _ = |L - r| * (min s r / r) + |min s r - s| := by rw [abs_mul, abs_of_nonneg hfrac0]
    _ ≤ |L - r| + (R - r) := add_le_add
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac1 (abs_nonneg (L - r)))
      (clamp_gap_bound hrR hs.2)

variable {W : Type*} [MetricSpace W]

theorem EndRay.dist_lt_of_clamped_approximation {E : UniformSpace.Completion W}
    (a : EndRay E) {r R L eps : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ a.length)
    (gamma : ℝ → W)
    (happrox : ∀ t ∈ Ioc (0 : ℝ) r, dist (gamma (L * (t / r))) (a.point t) < eps)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) R) :
    dist (gamma (L * (min s r / r))) (a.point s) < eps + (R - r) := by
  have hm : min s r ∈ Ioc (0 : ℝ) r := ⟨lt_min hs.1 hr, min_le_right _ _⟩
  have hma : min s r ∈ Ioc (0 : ℝ) a.length := ⟨hm.1, hm.2.trans (hrR.trans hR)⟩
  have hsa : s ∈ Ioc (0 : ℝ) a.length := ⟨hs.1, hs.2.trans hR⟩
  have hgap : dist (a.point (min s r)) (a.point s) ≤ R - r := by
    rw [a.minimizing _ hma _ hsa]
    exact clamp_gap_bound hrR hs.2
  exact (dist_triangle _ (a.point (min s r)) _).trans_lt
    (add_lt_add_of_lt_of_le (happrox _ hm) hgap)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RayClampedParameter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornCommonArms.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

theorem exists_finiteHorn_common_arms_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ outer : ℕ, ∃ target middle : ℕ,
        closure (H.subend target) ⊆ H.subend middle ∧
        closure (H.subend middle) ⊆ H.subend outer ∧
        ∀ p : Fin 2 → W, (∀ k, p k ∈ H.subend target) →
        ∃ (base : ℕ → W) (arm : Fin 2 → ℕ → ℝ → W) (length : Fin 2 → ℕ → ℝ),
          Tendsto (fun n => (base n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) ∧
          (∀ n, base n ∈ H.subend target) ∧
          (∀ k n, 0 < length k n) ∧
          (∀ k n, ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (arm k n)) ∧
          (∀ k n, arm k n 0 = base n) ∧ (∀ k n, arm k n (length k n) = p k) ∧
          (∀ k n s, s ∈ Icc 0 (length k n) → arm k n s ∈ H.subend middle) ∧
          (∀ k n s, s ∈ Icc 0 (length k n) → ∀ t ∈ Icc 0 (length k n),
            dist (arm k n s) (arm k n t) = |s - t|) ∧
          (∀ k, Tendsto (length k) atTop
            (𝓝 (dist (p k : UniformSpace.Completion W) H.endpoint))) ∧
          ∀ n s, s ∈ Icc 0 (length 0 n) → ∀ t ∈ Icc 0 (length 1 n),
            ∃ c : ℝ → W, c 0 = arm 0 n s ∧ c 1 = arm 1 n t ∧
              ContMDiff 𝓘(ℝ, ℝ) I3 ∞ c ∧
              (∀ u ∈ Icc (0 : ℝ) 1, c u ∈ H.subend outer) ∧
              ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
                dist (c u) (c v) = |u - v| * dist (arm 0 n s) (arm 1 n t) := by
  classical
  obtain ⟨H₀, hH₀, hmin⟩ := exists_finiteHorn_deep_minimizer_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth outer
  obtain ⟨middle, hmiddle, hconnect⟩ := hmin g H hdepth outer
  obtain ⟨target, htarget, harmpair⟩ := hmin g H hdepth middle
  refine ⟨target, middle, htarget, hmiddle, ?_⟩
  intro p hp
  obtain ⟨d, hd, hdL, htail⟩ := H.cofinal_axial target
  let r (k : Fin 2) : ℝ := dist (p k : UniformSpace.Completion W) H.endpoint
  have hr (k : Fin 2) : 0 < r k := dist_pos.mpr (H.endpoint_missing (p k))
  let m : ℝ := min (r 0) (r 1)
  have hm : 0 < m := lt_min (hr 0) (hr 1)
  have hmk (k : Fin 2) : m ≤ r k := by
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  let radius : ℝ := min d m / 2
  have hrad : 0 < radius := half_pos (lt_min hd hm)
  have hradd : radius ≤ d := by
    have h := min_le_left d m
    dsimp [radius]
    linarith
  have hradr (k : Fin 2) : radius < r k := by
    have h := min_le_right d m
    have h' := hmk k
    dsimp [radius]
    linarith
  let rho (n : ℕ) : ℝ := radius / ((n : ℝ) + 1)
  have hrho (n : ℕ) : 0 < rho n := by positivity
  have hrho_le (n : ℕ) : rho n ≤ radius := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    apply (div_le_iff₀ hden).mpr
    nlinarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hdom (n : ℕ) : rho n ∈ Ioc (0 : ℝ) H.axial.length :=
    ⟨hrho n, ((hrho_le n).trans hradd).trans hdL⟩
  let base (n : ℕ) : W := H.axial.point (rho n)
  have hbaseMem (n : ℕ) : base n ∈ H.subend target :=
    htail (rho n) ⟨hrho n, (hrho_le n).trans hradd⟩
  have hbaseRad (n : ℕ) : dist (base n : UniformSpace.Completion W) H.endpoint = rho n :=
    H.axial.radial (rho n) (hdom n)
  have hrhoT : Tendsto rho atTop (𝓝 (0 : ℝ)) := by
    simpa only [rho, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul radius
  have hbaseT : Tendsto (fun n => (base n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hbaseRad] using hrhoT
  have hbaseNe (k : Fin 2) (n : ℕ) : base n ≠ p k := by
    intro heq
    have h := hbaseRad n
    rw [heq] at h
    have hlt := (hrho_le n).trans_lt (hradr k)
    change rho n < dist (p k : UniformSpace.Completion W) H.endpoint at hlt
    exact (ne_of_lt hlt) h.symm
  have hcurves (k : Fin 2) (n : ℕ) := harmpair (base n) (hbaseMem n) (p k) (hp k)
  choose gamma hg0 hg1 hgSmooth hgMem hgDist using hcurves
  let length (k : Fin 2) (n : ℕ) : ℝ := dist (base n) (p k)
  have hlength (k : Fin 2) (n : ℕ) : 0 < length k n := dist_pos.mpr (hbaseNe k n)
  let arm (k : Fin 2) (n : ℕ) (s : ℝ) : W := gamma k n (s / length k n)
  have hparam (k : Fin 2) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (length k n)) :
      s / length k n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 (hlength k n).le, (div_le_one (hlength k n)).mpr hs.2⟩
  have harmMem (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 (length k n)) :
      arm k n s ∈ H.subend middle := hgMem k n _ (hparam k n hs)
  have harmSmooth (k : Fin 2) (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (arm k n) :=
    (hgSmooth k n).comp (contMDiff_id.div_const (length k n))
  have harm0 (k : Fin 2) (n : ℕ) : arm k n 0 = base n := by
    simpa only [arm, zero_div] using hg0 k n
  have harmEnd (k : Fin 2) (n : ℕ) : arm k n (length k n) = p k := by
    simpa only [arm, div_self (hlength k n).ne'] using hg1 k n
  have harmDist (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 (length k n))
      (t : ℝ) (ht : t ∈ Icc 0 (length k n)) : dist (arm k n s) (arm k n t) = |s - t| := by
    change dist (gamma k n (s / length k n)) (gamma k n (t / length k n)) = |s - t|
    rw [hgDist k n _ (hparam k n hs) _ (hparam k n ht), ← sub_div]
    change |(s - t) / length k n| * length k n = |s - t|
    rw [abs_div, abs_of_pos (hlength k n), div_mul_cancel₀ _ (hlength k n).ne']
  have hlengthT (k : Fin 2) : Tendsto (length k) atTop
      (𝓝 (dist (p k : UniformSpace.Completion W) H.endpoint)) := by
    simpa only [length, UniformSpace.Completion.dist_eq, dist_comm H.endpoint] using
      hbaseT.dist (tendsto_const_nhds (x := (p k : UniformSpace.Completion W)))
  refine ⟨base, arm, length, hbaseT, hbaseMem, hlength, harmSmooth, harm0,
    harmEnd, harmMem, harmDist, hlengthT, ?_⟩
  intro n s hs t ht
  exact hconnect (arm 0 n s) (harmMem 0 n s hs) (arm 1 n t) (harmMem 1 n t ht)


omit [SigmaCompactSpace W] in
theorem finiteHorn_common_arms_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    (hsave : ∀ a b : EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∀ outer : ℕ, ∃ target middle : ℕ,
        closure (H.subend target) ⊆ H.subend middle ∧
        closure (H.subend middle) ⊆ H.subend outer ∧
        ∀ p : Fin 2 → W, (∀ k, p k ∈ H.subend target) →
        ∃ (base : ℕ → W) (arm : Fin 2 → ℕ → ℝ → W) (length : Fin 2 → ℕ → ℝ),
          Tendsto (fun n => (base n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) ∧
          (∀ n, base n ∈ H.subend target) ∧
          (∀ k n, 0 < length k n) ∧
          (∀ k n, ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (arm k n)) ∧
          (∀ k n, arm k n 0 = base n) ∧ (∀ k n, arm k n (length k n) = p k) ∧
          (∀ k n s, s ∈ Icc 0 (length k n) → arm k n s ∈ H.subend middle) ∧
          (∀ k n s, s ∈ Icc 0 (length k n) → ∀ t ∈ Icc 0 (length k n),
            dist (arm k n s) (arm k n t) = |s - t|) ∧
          (∀ k, Tendsto (length k) atTop
            (𝓝 (dist (p k : UniformSpace.Completion W) H.endpoint))) ∧
          ∀ n s, s ∈ Icc 0 (length 0 n) → ∀ t ∈ Icc 0 (length 1 n),
            ∃ c : ℝ → W, c 0 = arm 0 n s ∧ c 1 = arm 1 n t ∧
              ContMDiff 𝓘(ℝ, ℝ) I3 ∞ c ∧
              (∀ u ∈ Icc (0 : ℝ) 1, c u ∈ H.subend outer) ∧
              ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
                dist (c u) (c v) = |u - v| * dist (arm 0 n s) (arm 1 n t) := by
  classical
  intro outer
  obtain ⟨middle, hmiddle, hconnect⟩ := finiteHorn_deep_minimizers_of_endRay_dist_lt_sum g H hsave outer
  obtain ⟨target, htarget, harmpair⟩ := finiteHorn_deep_minimizers_of_endRay_dist_lt_sum g H hsave middle
  refine ⟨target, middle, htarget, hmiddle, ?_⟩
  intro p hp
  obtain ⟨d, hd, hdL, htail⟩ := H.cofinal_axial target
  let r (k : Fin 2) : ℝ := dist (p k : UniformSpace.Completion W) H.endpoint
  have hr (k : Fin 2) : 0 < r k := dist_pos.mpr (H.endpoint_missing (p k))
  let m : ℝ := min (r 0) (r 1)
  have hm : 0 < m := lt_min (hr 0) (hr 1)
  have hmk (k : Fin 2) : m ≤ r k := by
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  let radius : ℝ := min d m / 2
  have hrad : 0 < radius := half_pos (lt_min hd hm)
  have hradd : radius ≤ d := by
    have h := min_le_left d m
    dsimp [radius]
    linarith
  have hradr (k : Fin 2) : radius < r k := by
    have h := min_le_right d m
    have h' := hmk k
    dsimp [radius]
    linarith
  let rho (n : ℕ) : ℝ := radius / ((n : ℝ) + 1)
  have hrho (n : ℕ) : 0 < rho n := by positivity
  have hrho_le (n : ℕ) : rho n ≤ radius := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    apply (div_le_iff₀ hden).mpr
    nlinarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hdom (n : ℕ) : rho n ∈ Ioc (0 : ℝ) H.axial.length :=
    ⟨hrho n, ((hrho_le n).trans hradd).trans hdL⟩
  let base (n : ℕ) : W := H.axial.point (rho n)
  have hbaseMem (n : ℕ) : base n ∈ H.subend target :=
    htail (rho n) ⟨hrho n, (hrho_le n).trans hradd⟩
  have hbaseRad (n : ℕ) : dist (base n : UniformSpace.Completion W) H.endpoint = rho n :=
    H.axial.radial (rho n) (hdom n)
  have hrhoT : Tendsto rho atTop (𝓝 (0 : ℝ)) := by
    simpa only [rho, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul radius
  have hbaseT : Tendsto (fun n => (base n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hbaseRad] using hrhoT
  have hbaseNe (k : Fin 2) (n : ℕ) : base n ≠ p k := by
    intro heq
    have h := hbaseRad n
    rw [heq] at h
    have hlt := (hrho_le n).trans_lt (hradr k)
    change rho n < dist (p k : UniformSpace.Completion W) H.endpoint at hlt
    exact (ne_of_lt hlt) h.symm
  have hcurves (k : Fin 2) (n : ℕ) := harmpair (base n) (hbaseMem n) (p k) (hp k)
  choose gamma hg0 hg1 hgSmooth hgMem hgDist using hcurves
  let length (k : Fin 2) (n : ℕ) : ℝ := dist (base n) (p k)
  have hlength (k : Fin 2) (n : ℕ) : 0 < length k n := dist_pos.mpr (hbaseNe k n)
  let arm (k : Fin 2) (n : ℕ) (s : ℝ) : W := gamma k n (s / length k n)
  have hparam (k : Fin 2) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (length k n)) :
      s / length k n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 (hlength k n).le, (div_le_one (hlength k n)).mpr hs.2⟩
  have harmMem (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 (length k n)) :
      arm k n s ∈ H.subend middle := hgMem k n _ (hparam k n hs)
  have harmSmooth (k : Fin 2) (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (arm k n) :=
    (hgSmooth k n).comp (contMDiff_id.div_const (length k n))
  have harm0 (k : Fin 2) (n : ℕ) : arm k n 0 = base n := by
    simpa only [arm, zero_div] using hg0 k n
  have harmEnd (k : Fin 2) (n : ℕ) : arm k n (length k n) = p k := by
    simpa only [arm, div_self (hlength k n).ne'] using hg1 k n
  have harmDist (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 (length k n))
      (t : ℝ) (ht : t ∈ Icc 0 (length k n)) : dist (arm k n s) (arm k n t) = |s - t| := by
    change dist (gamma k n (s / length k n)) (gamma k n (t / length k n)) = |s - t|
    rw [hgDist k n _ (hparam k n hs) _ (hparam k n ht), ← sub_div]
    change |(s - t) / length k n| * length k n = |s - t|
    rw [abs_div, abs_of_pos (hlength k n), div_mul_cancel₀ _ (hlength k n).ne']
  have hlengthT (k : Fin 2) : Tendsto (length k) atTop
      (𝓝 (dist (p k : UniformSpace.Completion W) H.endpoint)) := by
    simpa only [length, UniformSpace.Completion.dist_eq, dist_comm H.endpoint] using
      hbaseT.dist (tendsto_const_nhds (x := (p k : UniformSpace.Completion W)))
  refine ⟨base, arm, length, hbaseT, hbaseMem, hlength, harmSmooth, harm0,
    harmEnd, harmMem, harmDist, hlengthT, ?_⟩
  intro n s hs t ht
  exact hconnect (arm 0 n s) (harmMem 0 n s hs) (arm 1 n t) (harmMem 1 n t ht)


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornCommonArms.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornApproximatePair.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

theorem exists_finiteHorn_approximate_pair_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ outer : ℕ, ∃ (target middle : ℕ) (D : ℝ),
        0 < D ∧ closure (H.subend target) ⊆ H.subend middle ∧
        closure (H.subend middle) ⊆ H.subend outer ∧
        (∀ x : W, dist (x : UniformSpace.Completion W) H.endpoint < D → x ∈ H.subend target) ∧
        ∀ (a : Fin 2 → EndRay H.endpoint) (r : Fin 2 → ℝ),
          (∀ k, 0 < r k) → (∀ k, r k < min (a k).length D) → ∀ eps : ℝ, 0 < eps →
          ∃ (p : W) (arm : Fin 2 → ℝ → W) (length : Fin 2 → ℝ),
            dist (p : UniformSpace.Completion W) H.endpoint < eps ∧ p ∈ H.subend target ∧
            (∀ k, 0 < length k) ∧ (∀ k, ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (arm k)) ∧
            (∀ k, arm k 0 = p) ∧ (∀ k, arm k (length k) = (a k).point (r k)) ∧
            (∀ k s, s ∈ Icc 0 (length k) → arm k s ∈ H.subend middle) ∧
            (∀ k s, s ∈ Icc 0 (length k) → ∀ t ∈ Icc 0 (length k),
              dist (arm k s) (arm k t) = |s - t|) ∧
            (∀ k, |length k - r k| < eps) ∧
            (∀ k s, s ∈ Ioc 0 (r k) → dist (arm k (length k * (s / r k))) ((a k).point s) < eps) ∧
            ∀ s ∈ Icc 0 (length 0), ∀ t ∈ Icc 0 (length 1),
              ∃ c : ℝ → W, c 0 = arm 0 s ∧ c 1 = arm 1 t ∧
                ContMDiff 𝓘(ℝ, ℝ) I3 ∞ c ∧
                (∀ u ∈ Icc (0 : ℝ) 1, c u ∈ H.subend outer) ∧
                ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
                  dist (c u) (c v) = |u - v| * dist (arm 0 s) (arm 1 t) := by
  obtain ⟨H₀, hH₀, harmpairs⟩ := exists_finiteHorn_common_arms_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth outer
  obtain ⟨target, middle, htarget, hmiddle, harmpair⟩ := harmpairs g H hdepth outer
  obtain ⟨d, hd, hsub⟩ := finiteHorn_two_arm_subsequence_eq_endRay g H
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H target
  let D : ℝ := min d delta
  have hD : 0 < D := lt_min hd hdelta
  have hcapture (x : W) (hx : dist (x : UniformSpace.Completion W) H.endpoint < D) :
      x ∈ H.subend target := hball x (hx.trans_le (min_le_right _ _))
  refine ⟨target, middle, D, hD, htarget, hmiddle, hcapture, ?_⟩
  intro a r hr hrd eps heps
  have hrlen (k : Fin 2) : r k < (a k).length := (hrd k).trans_le (min_le_left _ _)
  have hrD (k : Fin 2) : r k < D := (hrd k).trans_le (min_le_right _ _)
  have hrd' (k : Fin 2) : r k < min (a k).length d :=
    lt_min (hrlen k) ((hrD k).trans_le (min_le_left _ _))
  have hp (k : Fin 2) : (a k).point (r k) ∈ H.subend target := by
    apply hcapture
    rw [(a k).radial (r k) ⟨hr k, (hrlen k).le⟩]
    exact hrD k
  obtain ⟨base, arm, length, hbaseT, hbaseMem, hlength, hsmooth, hstart, hend,
      harmMem, harmDist, hlengthT, hconnect⟩ := harmpair (fun k => (a k).point (r k)) hp
  let C (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) : W := arm k n (length k n * s)
  have hparam (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) :
      length k n * s ∈ Icc (0 : ℝ) (length k n) :=
    ⟨mul_nonneg (hlength k n).le s.property.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 (hlength k n).le⟩
  have hCMem (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) : C k n s ∈ H.subend middle :=
    harmMem k n _ (hparam k n s)
  have hCDist (k : Fin 2) (n : ℕ) (s t : Icc (0 : ℝ) 1) :
      dist (C k n s) (C k n t) = length k n * dist s t := by
    change dist (arm k n (length k n * s)) (arm k n (length k n * t)) = length k n * dist s t
    rw [harmDist k n _ (hparam k n s) _ (hparam k n t)]
    change |length k n * (s : ℝ) - length k n * (t : ℝ)| = length k n * |(s : ℝ) - t|
    rw [← mul_sub, abs_mul, abs_of_pos (hlength k n)]
  have hlengthR (k : Fin 2) : Tendsto (length k) atTop (𝓝 (r k)) := by
    simpa only [(a k).radial (r k) ⟨hr k, (hrlen k).le⟩] using hlengthT k
  have hCbase (k : Fin 2) : Tendsto
      (fun n => (C k n ⟨0, by norm_num⟩ : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    simpa only [C, mul_zero, hstart] using hbaseT
  have hCend (k : Fin 2) (n : ℕ) : C k n ⟨1, by norm_num⟩ = (a k).point (r k) := by
    simpa only [C, mul_one] using hend k n
  obtain ⟨phi, hphi, huniform⟩ := hsub a r hr hrd' middle length C
    (fun k n => (hlength k n).le) hlengthR hCMem hCDist hCbase hCend
  have hbaseSmall : ∀ᶠ n in atTop,
      dist (base (phi n) : UniformSpace.Completion W) H.endpoint < eps :=
    (hbaseT.comp hphi.tendsto_atTop).eventually (Metric.ball_mem_nhds H.endpoint heps)
  have hlengthSmall : ∀ᶠ n in atTop, ∀ k : Fin 2, |length k (phi n) - r k| < eps := by
    rw [Filter.eventually_all]
    intro k
    simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using
      ((hlengthR k).comp hphi.tendsto_atTop).eventually (Metric.ball_mem_nhds (r k) heps)
  have hclose : ∀ᶠ n in atTop, ∀ k : Fin 2, ∀ s : Icc (0 : ℝ) 1,
      dist (if (s : ℝ) = 0 then H.endpoint else ((a k).point (r k * s) : UniformSpace.Completion W))
        (C k (phi n) s : UniformSpace.Completion W) < eps := by
    rw [Filter.eventually_all]
    intro k
    exact Metric.tendstoUniformly_iff.mp (huniform k) eps heps
  obtain ⟨n, hbaseSmall, hlengthSmall, hclose⟩ := (hbaseSmall.and (hlengthSmall.and hclose)).exists
  refine ⟨base (phi n), fun k => arm k (phi n), fun k => length k (phi n),
    hbaseSmall, hbaseMem (phi n), fun k => hlength k (phi n), fun k => hsmooth k (phi n),
    fun k => hstart k (phi n), fun k => hend k (phi n),
    fun k s hs => harmMem k (phi n) s hs, fun k s hs t ht => harmDist k (phi n) s hs t ht,
    hlengthSmall, ?_, hconnect (phi n)⟩
  intro k s hs
  let z : Icc (0 : ℝ) 1 := ⟨s / r k,
    ⟨div_nonneg hs.1.le (hr k).le, (div_le_one (hr k)).mpr hs.2⟩⟩
  have hz : (z : ℝ) ≠ 0 := (div_pos hs.1 (hr k)).ne'
  have h := hclose k z
  rw [ite_eq_right hz] at h
  simpa only [C, z, mul_div_cancel₀ _ (hr k).ne', UniformSpace.Completion.dist_eq, dist_comm] using h


omit [SigmaCompactSpace W] in
theorem finiteHorn_approximate_pair_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    (hsave : ∀ a b : EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∀ outer : ℕ, ∃ (target middle : ℕ) (D : ℝ),
        0 < D ∧ closure (H.subend target) ⊆ H.subend middle ∧
        closure (H.subend middle) ⊆ H.subend outer ∧
        (∀ x : W, dist (x : UniformSpace.Completion W) H.endpoint < D → x ∈ H.subend target) ∧
        ∀ (a : Fin 2 → EndRay H.endpoint) (r : Fin 2 → ℝ),
          (∀ k, 0 < r k) → (∀ k, r k < min (a k).length D) → ∀ eps : ℝ, 0 < eps →
          ∃ (p : W) (arm : Fin 2 → ℝ → W) (length : Fin 2 → ℝ),
            dist (p : UniformSpace.Completion W) H.endpoint < eps ∧ p ∈ H.subend target ∧
            (∀ k, 0 < length k) ∧ (∀ k, ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (arm k)) ∧
            (∀ k, arm k 0 = p) ∧ (∀ k, arm k (length k) = (a k).point (r k)) ∧
            (∀ k s, s ∈ Icc 0 (length k) → arm k s ∈ H.subend middle) ∧
            (∀ k s, s ∈ Icc 0 (length k) → ∀ t ∈ Icc 0 (length k),
              dist (arm k s) (arm k t) = |s - t|) ∧
            (∀ k, |length k - r k| < eps) ∧
            (∀ k s, s ∈ Ioc 0 (r k) → dist (arm k (length k * (s / r k))) ((a k).point s) < eps) ∧
            ∀ s ∈ Icc 0 (length 0), ∀ t ∈ Icc 0 (length 1),
              ∃ c : ℝ → W, c 0 = arm 0 s ∧ c 1 = arm 1 t ∧
                ContMDiff 𝓘(ℝ, ℝ) I3 ∞ c ∧
                (∀ u ∈ Icc (0 : ℝ) 1, c u ∈ H.subend outer) ∧
                ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
                  dist (c u) (c v) = |u - v| * dist (arm 0 s) (arm 1 t) := by
  let : LocallyCompactSpace H.tube.map.source := H.tube.map.open_source.locallyCompactSpace
  have hsource : IsSigmaCompact H.tube.map.source :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have himage := hsource.image_of_continuousOn H.tube.map.contMDiffOn_toFun.continuousOn
  rw [H.tube.map.toPartialEquiv.image_source_eq_target, H.tube.target_eq] at himage
  let : SigmaCompactSpace W := isSigmaCompact_univ_iff.mp himage
  intro outer
  obtain ⟨target, middle, htarget, hmiddle, harmpair⟩ :=
    finiteHorn_common_arms_of_endRay_dist_lt_sum g H hsave outer
  obtain ⟨d, hd, hsub⟩ := finiteHorn_two_arm_subsequence_eq_endRay g H
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H target
  let D : ℝ := min d delta
  have hD : 0 < D := lt_min hd hdelta
  have hcapture (x : W) (hx : dist (x : UniformSpace.Completion W) H.endpoint < D) :
      x ∈ H.subend target := hball x (hx.trans_le (min_le_right _ _))
  refine ⟨target, middle, D, hD, htarget, hmiddle, hcapture, ?_⟩
  intro a r hr hrd eps heps
  have hrlen (k : Fin 2) : r k < (a k).length := (hrd k).trans_le (min_le_left _ _)
  have hrD (k : Fin 2) : r k < D := (hrd k).trans_le (min_le_right _ _)
  have hrd' (k : Fin 2) : r k < min (a k).length d :=
    lt_min (hrlen k) ((hrD k).trans_le (min_le_left _ _))
  have hp (k : Fin 2) : (a k).point (r k) ∈ H.subend target := by
    apply hcapture
    rw [(a k).radial (r k) ⟨hr k, (hrlen k).le⟩]
    exact hrD k
  obtain ⟨base, arm, length, hbaseT, hbaseMem, hlength, hsmooth, hstart, hend,
      harmMem, harmDist, hlengthT, hconnect⟩ := harmpair (fun k => (a k).point (r k)) hp
  let C (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) : W := arm k n (length k n * s)
  have hparam (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) :
      length k n * s ∈ Icc (0 : ℝ) (length k n) :=
    ⟨mul_nonneg (hlength k n).le s.property.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 (hlength k n).le⟩
  have hCMem (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) : C k n s ∈ H.subend middle :=
    harmMem k n _ (hparam k n s)
  have hCDist (k : Fin 2) (n : ℕ) (s t : Icc (0 : ℝ) 1) :
      dist (C k n s) (C k n t) = length k n * dist s t := by
    change dist (arm k n (length k n * s)) (arm k n (length k n * t)) = length k n * dist s t
    rw [harmDist k n _ (hparam k n s) _ (hparam k n t)]
    change |length k n * (s : ℝ) - length k n * (t : ℝ)| = length k n * |(s : ℝ) - t|
    rw [← mul_sub, abs_mul, abs_of_pos (hlength k n)]
  have hlengthR (k : Fin 2) : Tendsto (length k) atTop (𝓝 (r k)) := by
    simpa only [(a k).radial (r k) ⟨hr k, (hrlen k).le⟩] using hlengthT k
  have hCbase (k : Fin 2) : Tendsto
      (fun n => (C k n ⟨0, by norm_num⟩ : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    simpa only [C, mul_zero, hstart] using hbaseT
  have hCend (k : Fin 2) (n : ℕ) : C k n ⟨1, by norm_num⟩ = (a k).point (r k) := by
    simpa only [C, mul_one] using hend k n
  obtain ⟨phi, hphi, huniform⟩ := hsub a r hr hrd' middle length C
    (fun k n => (hlength k n).le) hlengthR hCMem hCDist hCbase hCend
  have hbaseSmall : ∀ᶠ n in atTop,
      dist (base (phi n) : UniformSpace.Completion W) H.endpoint < eps :=
    (hbaseT.comp hphi.tendsto_atTop).eventually (Metric.ball_mem_nhds H.endpoint heps)
  have hlengthSmall : ∀ᶠ n in atTop, ∀ k : Fin 2, |length k (phi n) - r k| < eps := by
    rw [Filter.eventually_all]
    intro k
    simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using
      ((hlengthR k).comp hphi.tendsto_atTop).eventually (Metric.ball_mem_nhds (r k) heps)
  have hclose : ∀ᶠ n in atTop, ∀ k : Fin 2, ∀ s : Icc (0 : ℝ) 1,
      dist (if (s : ℝ) = 0 then H.endpoint else ((a k).point (r k * s) : UniformSpace.Completion W))
        (C k (phi n) s : UniformSpace.Completion W) < eps := by
    rw [Filter.eventually_all]
    intro k
    exact Metric.tendstoUniformly_iff.mp (huniform k) eps heps
  obtain ⟨n, hbaseSmall, hlengthSmall, hclose⟩ := (hbaseSmall.and (hlengthSmall.and hclose)).exists
  refine ⟨base (phi n), fun k => arm k (phi n), fun k => length k (phi n),
    hbaseSmall, hbaseMem (phi n), fun k => hlength k (phi n), fun k => hsmooth k (phi n),
    fun k => hstart k (phi n), fun k => hend k (phi n),
    fun k s hs => harmMem k (phi n) s hs, fun k s hs t ht => harmDist k (phi n) s hs t ht,
    hlengthSmall, ?_, hconnect (phi n)⟩
  intro k s hs
  let z : Icc (0 : ℝ) 1 := ⟨s / r k,
    ⟨div_nonneg hs.1.le (hr k).le, (div_le_one (hr k)).mpr hs.2⟩⟩
  have hz : (z : ℝ) ≠ 0 := (div_pos hs.1 (hr k)).ne'
  have h := hclose k z
  rw [ite_eq_right hz] at h
  simpa only [C, z, mul_div_cancel₀ _ (hr k).ne', UniformSpace.Completion.dist_eq, dist_comm] using h


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornApproximatePair.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRayApproximation.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

theorem exists_finiteHorn_ray_approximation_in_subend_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ outer : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
        ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) → (∀ k, lo k ≤ hi k) →
          hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
          ∃ A : RayApproximation H a b lo hi, A.connectorIndex = outer := by
  classical
  obtain ⟨H₀, hH₀, hpairs⟩ := exists_finiteHorn_approximate_pair_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth outer
  obtain ⟨target, middle, D, hD, htarget, hmiddle, hcapture, hpair⟩ := hpairs g H hdepth outer
  refine ⟨D / 4, by positivity, ?_⟩
  intro a b lo hi hlo _hlohi hia hib hid
  let ray : Fin 2 → EndRay H.endpoint := ![a, b]
  have hilength (k : Fin 2) : hi k ≤ (ray k).length := by
    fin_cases k
    · exact hia
    · exact hib
  let R (k : Fin 2) : ℝ := min (ray k).length (D / 2)
  have hR (k : Fin 2) : 0 < R k := lt_min (ray k).length_pos (half_pos hD)
  have hRlength (k : Fin 2) : R k ≤ (ray k).length := min_le_left _ _
  have hRD (k : Fin 2) : R k < D :=
    (min_le_right _ _).trans_lt (half_lt_self hD)
  have hiR (k : Fin 2) : hi k ≤ R k :=
    le_min (hilength k) ((hid k).trans (by linarith : D / 4 ≤ D / 2))
  have htargetMem (k : Fin 2) (s : ℝ) (hs : s ∈ Icc (lo k) (hi k)) :
      (ray k).point s ∈ H.subend target := by
    apply hcapture
    rw [(ray k).radial s ⟨(hlo k).trans_le hs.1, hs.2.trans (hilength k)⟩]
    exact (hs.2.trans (hid k)).trans_lt (by linarith : D / 4 < D)
  let eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have heps (n : ℕ) : 0 < eps n := by positivity
  have heps1 (n : ℕ) : eps n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hepsT : Tendsto eps atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let rho (k : Fin 2) (n : ℕ) : ℝ := R k * (1 - eps n / 2)
  have hrho (k : Fin 2) (n : ℕ) : 0 < rho k n :=
    mul_pos (hR k) (by linarith [heps1 n])
  have hrhoR (k : Fin 2) (n : ℕ) : rho k n < R k := by
    have h := mul_lt_mul_of_pos_left (by linarith [heps n] : 1 - eps n / 2 < 1) (hR k)
    simpa only [mul_one] using h
  have hrhoSmall (k : Fin 2) (n : ℕ) : rho k n < min (ray k).length D :=
    lt_min ((hrhoR k n).trans_le (hRlength k)) ((hrhoR k n).trans (hRD k))
  have hrhoT (k : Fin 2) : Tendsto (rho k) atTop (𝓝 (R k)) := by
    simpa only [rho, zero_div, sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hepsT.div_const 2)).const_mul (R k)
  have hdata (n : ℕ) := hpair ray (fun k => rho k n) (fun k => hrho k n)
    (fun k => hrhoSmall k n) (eps n) (heps n)
  choose base arm length hbase hbaseMem hlength hsmooth hstarts hends hmem hmin hlenError hpoint hconnect
    using hdata
  let parameter (k : Fin 2) (n : ℕ) (s : ℝ) : ℝ :=
    length n k * (min s (rho k n) / rho k n)
  let error (k : Fin 2) (n : ℕ) : ℝ := eps n + (R k - rho k n)
  have herrorT (k : Fin 2) : Tendsto (error k) atTop (𝓝 (0 : ℝ)) := by
    simpa only [error, sub_self, add_zero] using
      hepsT.add ((tendsto_const_nhds (x := R k)).sub (hrhoT k))
  have hparameterError (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc (lo k) (hi k)) :
      |parameter k n s - s| < error k n :=
    (clamped_ray_parameter_error (hrho k n) (hrhoR k n).le
      ⟨((hlo k).trans_le hs.1).le, hs.2.trans (hiR k)⟩).trans_lt
        (by
          simpa only [error, add_comm] using
            add_lt_add_right (hlenError n k) (R k - rho k n))
  have hpointError (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc (lo k) (hi k)) :
      dist (arm n k (parameter k n s)) ((ray k).point s) < error k n :=
    (ray k).dist_lt_of_clamped_approximation (hrho k n) (hrhoR k n).le (hRlength k)
      (arm n k) (hpoint n k) ⟨(hlo k).trans_le hs.1, hs.2.trans (hiR k)⟩
  refine ⟨{
    targetIndex := target
    armIndex := middle
    connectorIndex := outer
    target_buffer := htarget
    arm_buffer := hmiddle
    target_mem := ⟨htargetMem 0, htargetMem 1⟩
    base := base
    arm := fun k n => arm n k
    length := fun k n => length n k
    length_pos := fun k n => hlength n k
    arm_smooth := fun k n => (hsmooth n k).contMDiffOn
    arm_mem := fun k n s hs => hmem n k s hs
    parameter := parameter
    starts := fun k n => hstarts n k
    minimizing := fun k n s hs t ht => hmin n k s hs t ht
    parameter_mono := fun k n => by
      change MonotoneOn
        (fun s : ℝ => length n k * (min s (rho k n) / rho k n)) (Icc (lo k) (hi k))
      exact (clamped_ray_parameter_monotone (hlength n k).le (hrho k n)).monotoneOn _
    parameter_mem := fun k n s hs => clamped_ray_parameter_mem (hlength n k).le (hrho k n)
      ((hlo k).trans_le hs.1).le
    connectors := fun n s hs t ht => by
      obtain ⟨c, hc0, hc1, hcSmooth, hcMem, hcDist⟩ := hconnect n s hs t ht
      exact ⟨c, hc0, hc1, hcSmooth.contMDiffOn, hcMem, hcDist⟩
    uniform := by
      intro eta heta
      have hepsEta : ∀ᶠ n in atTop, eps n < eta := hepsT.eventually_lt_const heta
      have herrorEta : ∀ᶠ n in atTop, ∀ k : Fin 2, error k n < eta / 4 := by
        rw [Filter.eventually_all]
        intro k
        exact (herrorT k).eventually_lt_const (by positivity)
      filter_upwards [hepsEta, herrorEta] with n hn herror
      refine ⟨(hbase n).trans hn, ?_⟩
      intro s hs t ht
      have hpa := (hparameterError 0 n s hs).trans (herror 0)
      have hpb := (hparameterError 1 n t ht).trans (herror 1)
      have hxa := (hpointError 0 n s hs).trans (herror 0)
      have hxb := (hpointError 1 n t ht).trans (herror 1)
      have hquarter : eta / 4 < eta := by linarith
      refine ⟨hpa.trans hquarter, hpb.trans hquarter, hxa.trans hquarter, hxb.trans hquarter, ?_⟩
      have htri₁ := dist_triangle (arm n 0 (parameter 0 n s)) (a.point s)
        (arm n 1 (parameter 1 n t))
      have htri₂ := dist_triangle (a.point s) (b.point t) (arm n 1 (parameter 1 n t))
      have htri₃ := dist_triangle (a.point s) (arm n 0 (parameter 0 n s)) (b.point t)
      have htri₄ := dist_triangle (arm n 0 (parameter 0 n s)) (arm n 1 (parameter 1 n t)) (b.point t)
      rw [dist_comm (b.point t) (arm n 1 (parameter 1 n t))] at htri₂
      rw [dist_comm (a.point s) (arm n 0 (parameter 0 n s))] at htri₃
      change dist (arm n 0 (parameter 0 n s)) (a.point s) < eta / 4 at hxa
      change dist (arm n 1 (parameter 1 n t)) (b.point t) < eta / 4 at hxb
      apply abs_lt.mpr
      constructor <;> linarith
  }, rfl⟩

theorem exists_finiteHorn_ray_approximation_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
        ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) → (∀ k, lo k ≤ hi k) →
          hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
          Nonempty (RayApproximation H a b lo hi) := by
  obtain ⟨H₀, hH₀, happ⟩ := exists_finiteHorn_ray_approximation_in_subend_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth
  obtain ⟨d, hd, hlocal⟩ := happ g H hdepth 0
  refine ⟨d, hd, ?_⟩
  intro a b lo hi hlo hlohi hia hib hid
  obtain ⟨A, _hA⟩ := hlocal a b lo hi hlo hlohi hia hib hid
  exact ⟨A⟩


omit [SigmaCompactSpace W] in
theorem finiteHorn_ray_approximation_in_subend_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    (hsave : ∀ a b : EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∀ outer : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
        ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) →
          hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
          ∃ A : RayApproximation H a b lo hi, A.connectorIndex = outer := by
  classical
  intro outer
  obtain ⟨target, middle, D, hD, htarget, hmiddle, hcapture, hpair⟩ :=
    finiteHorn_approximate_pair_of_endRay_dist_lt_sum g H hsave outer
  refine ⟨D / 4, by positivity, ?_⟩
  intro a b lo hi hlo hia hib hid
  let ray : Fin 2 → EndRay H.endpoint := ![a, b]
  have hilength (k : Fin 2) : hi k ≤ (ray k).length := by
    fin_cases k
    · exact hia
    · exact hib
  let R (k : Fin 2) : ℝ := min (ray k).length (D / 2)
  have hR (k : Fin 2) : 0 < R k := lt_min (ray k).length_pos (half_pos hD)
  have hRlength (k : Fin 2) : R k ≤ (ray k).length := min_le_left _ _
  have hRD (k : Fin 2) : R k < D :=
    (min_le_right _ _).trans_lt (half_lt_self hD)
  have hiR (k : Fin 2) : hi k ≤ R k :=
    le_min (hilength k) ((hid k).trans (by linarith : D / 4 ≤ D / 2))
  have htargetMem (k : Fin 2) (s : ℝ) (hs : s ∈ Icc (lo k) (hi k)) :
      (ray k).point s ∈ H.subend target := by
    apply hcapture
    rw [(ray k).radial s ⟨(hlo k).trans_le hs.1, hs.2.trans (hilength k)⟩]
    exact (hs.2.trans (hid k)).trans_lt (by linarith : D / 4 < D)
  let eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have heps (n : ℕ) : 0 < eps n := by positivity
  have heps1 (n : ℕ) : eps n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hepsT : Tendsto eps atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let rho (k : Fin 2) (n : ℕ) : ℝ := R k * (1 - eps n / 2)
  have hrho (k : Fin 2) (n : ℕ) : 0 < rho k n :=
    mul_pos (hR k) (by linarith [heps1 n])
  have hrhoR (k : Fin 2) (n : ℕ) : rho k n < R k := by
    have h := mul_lt_mul_of_pos_left (by linarith [heps n] : 1 - eps n / 2 < 1) (hR k)
    simpa only [mul_one] using h
  have hrhoSmall (k : Fin 2) (n : ℕ) : rho k n < min (ray k).length D :=
    lt_min ((hrhoR k n).trans_le (hRlength k)) ((hrhoR k n).trans (hRD k))
  have hrhoT (k : Fin 2) : Tendsto (rho k) atTop (𝓝 (R k)) := by
    simpa only [rho, zero_div, sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hepsT.div_const 2)).const_mul (R k)
  have hdata (n : ℕ) := hpair ray (fun k => rho k n) (fun k => hrho k n)
    (fun k => hrhoSmall k n) (eps n) (heps n)
  choose base arm length hbase hbaseMem hlength hsmooth hstarts hends hmem hmin hlenError hpoint hconnect
    using hdata
  let parameter (k : Fin 2) (n : ℕ) (s : ℝ) : ℝ :=
    length n k * (min s (rho k n) / rho k n)
  let error (k : Fin 2) (n : ℕ) : ℝ := eps n + (R k - rho k n)
  have herrorT (k : Fin 2) : Tendsto (error k) atTop (𝓝 (0 : ℝ)) := by
    simpa only [error, sub_self, add_zero] using
      hepsT.add ((tendsto_const_nhds (x := R k)).sub (hrhoT k))
  have hparameterError (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc (lo k) (hi k)) :
      |parameter k n s - s| < error k n :=
    (clamped_ray_parameter_error (hrho k n) (hrhoR k n).le
      ⟨((hlo k).trans_le hs.1).le, hs.2.trans (hiR k)⟩).trans_lt
        (by
          simpa only [error, add_comm] using
            add_lt_add_right (hlenError n k) (R k - rho k n))
  have hpointError (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc (lo k) (hi k)) :
      dist (arm n k (parameter k n s)) ((ray k).point s) < error k n :=
    (ray k).dist_lt_of_clamped_approximation (hrho k n) (hrhoR k n).le (hRlength k)
      (arm n k) (hpoint n k) ⟨(hlo k).trans_le hs.1, hs.2.trans (hiR k)⟩
  refine ⟨{
    targetIndex := target
    armIndex := middle
    connectorIndex := outer
    target_buffer := htarget
    arm_buffer := hmiddle
    target_mem := ⟨htargetMem 0, htargetMem 1⟩
    base := base
    arm := fun k n => arm n k
    length := fun k n => length n k
    length_pos := fun k n => hlength n k
    arm_smooth := fun k n => (hsmooth n k).contMDiffOn
    arm_mem := fun k n s hs => hmem n k s hs
    parameter := parameter
    starts := fun k n => hstarts n k
    minimizing := fun k n s hs t ht => hmin n k s hs t ht
    parameter_mono := fun k n => by
      change MonotoneOn
        (fun s : ℝ => length n k * (min s (rho k n) / rho k n)) (Icc (lo k) (hi k))
      exact (clamped_ray_parameter_monotone (hlength n k).le (hrho k n)).monotoneOn _
    parameter_mem := fun k n s hs => clamped_ray_parameter_mem (hlength n k).le (hrho k n)
      ((hlo k).trans_le hs.1).le
    connectors := fun n s hs t ht => by
      obtain ⟨c, hc0, hc1, hcSmooth, hcMem, hcDist⟩ := hconnect n s hs t ht
      exact ⟨c, hc0, hc1, hcSmooth.contMDiffOn, hcMem, hcDist⟩
    uniform := by
      intro eta heta
      have hepsEta : ∀ᶠ n in atTop, eps n < eta := hepsT.eventually_lt_const heta
      have herrorEta : ∀ᶠ n in atTop, ∀ k : Fin 2, error k n < eta / 4 := by
        rw [Filter.eventually_all]
        intro k
        exact (herrorT k).eventually_lt_const (by positivity)
      filter_upwards [hepsEta, herrorEta] with n hn herror
      refine ⟨(hbase n).trans hn, ?_⟩
      intro s hs t ht
      have hpa := (hparameterError 0 n s hs).trans (herror 0)
      have hpb := (hparameterError 1 n t ht).trans (herror 1)
      have hxa := (hpointError 0 n s hs).trans (herror 0)
      have hxb := (hpointError 1 n t ht).trans (herror 1)
      have hquarter : eta / 4 < eta := by linarith
      refine ⟨hpa.trans hquarter, hpb.trans hquarter, hxa.trans hquarter, hxb.trans hquarter, ?_⟩
      have htri₁ := dist_triangle (arm n 0 (parameter 0 n s)) (a.point s)
        (arm n 1 (parameter 1 n t))
      have htri₂ := dist_triangle (a.point s) (b.point t) (arm n 1 (parameter 1 n t))
      have htri₃ := dist_triangle (a.point s) (arm n 0 (parameter 0 n s)) (b.point t)
      have htri₄ := dist_triangle (arm n 0 (parameter 0 n s)) (arm n 1 (parameter 1 n t)) (b.point t)
      rw [dist_comm (b.point t) (arm n 1 (parameter 1 n t))] at htri₂
      rw [dist_comm (a.point s) (arm n 0 (parameter 0 n s))] at htri₃
      change dist (arm n 0 (parameter 0 n s)) (a.point s) < eta / 4 at hxa
      change dist (arm n 1 (parameter 1 n t)) (b.point t) < eta / 4 at hxb
      apply abs_lt.mpr
      constructor <;> linarith
  }, rfl⟩


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRayApproximation.lean ======
