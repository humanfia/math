-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndAngleMonotone.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndRayLocality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndGeometryDepth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornArmComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornEndAngle
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornRayApproximation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDeepMinimizers
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornAnnulusCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornTwoArmSubsequence
import Submission.DG.Geometry.Comparison.Toponogov.LimitingRadialAngle

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndAngleMonotone.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Toponogov

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

omit [ChartedSpace ThreeSpace W] [IsManifold I3 ∞ W] [SigmaCompactSpace W] in
theorem endComparisonAngle_eq_comparisonAngle {E : UniformSpace.Completion W} (a b : EndRay E)
    (s t : ℝ) :
    endComparisonAngle a b s t = comparisonAngle s t (dist (a.point s) (b.point t)) :=
  rfl

private theorem tendsto_comparisonAngle' {A : Type*} {l : Filter A} {a b c : A → ℝ}
    {a₀ b₀ c₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    Tendsto (fun i => comparisonAngle (a i) (b i) (c i)) l (𝓝 (comparisonAngle a₀ b₀ c₀)) := by
  simp only [comparisonAngle, comparisonCosine]
  exact Real.continuous_arccos.continuousAt.tendsto.comp
    (((ha.pow 2).add (hb.pow 2)).sub (hc.pow 2) |>.div
      ((tendsto_const_nhds.mul ha).mul hb) (by positivity))

omit [SigmaCompactSpace W] in
private theorem endComparisonAngle_mono_of_ray_approximation {g : SmoothRiemannianMetric I3 W}
    (H : FiniteHorn g) {inner : ℕ} {d : ℝ}
    (hcmp : ∀ (arm : Fin 2 → ℝ → W) (L : Fin 2 → ℝ), (∀ k, 0 < L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ) I3 ∞ (arm k) (Icc 0 (L k))) →
      (∀ k s, s ∈ Icc 0 (L k) → arm k s ∈ H.subend inner) →
      arm 0 0 = arm 1 0 →
      (∀ k s, s ∈ Icc 0 (L k) → ∀ t ∈ Icc 0 (L k), dist (arm k s) (arm k t) = |s - t|) →
      ∀ a1 a2 b1 b2 : ℝ, 0 < a1 → a1 ≤ a2 → a2 ≤ L 0 → 0 < b1 → b1 ≤ b2 → b2 ≤ L 1 →
        comparisonAngle a2 b2 (dist (arm 0 a2) (arm 1 b2)) ≤
          comparisonAngle a1 b1 (dist (arm 0 a1) (arm 1 b1)))
    (hrx : ∀ a b : EndRay H.endpoint, ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) →
      (∀ k, lo k ≤ hi k) → hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
      ∃ A : RayApproximation H a b lo hi, A.connectorIndex = inner)
    (a b : EndRay H.endpoint) {s₁ s₂ t₁ t₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ min a.length d)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ min b.length d) :
    endComparisonAngle a b s₂ t₂ ≤ endComparisonAngle a b s₁ t₁ := by
  let lo : Fin 2 → ℝ := ![s₁ / 2, t₁ / 2]
  let hi : Fin 2 → ℝ := ![min a.length d, min b.length d]
  have hlo : ∀ k, 0 < lo k := by
    intro k
    fin_cases k
    · change 0 < s₁ / 2
      linarith
    · change 0 < t₁ / 2
      linarith
  have hlohi : ∀ k, lo k ≤ hi k := by
    intro k
    fin_cases k
    · change s₁ / 2 ≤ min a.length d
      linarith
    · change t₁ / 2 ≤ min b.length d
      linarith
  have hia : hi 0 ≤ a.length := by
    change min a.length d ≤ a.length
    exact min_le_left _ _
  have hib : hi 1 ≤ b.length := by
    change min b.length d ≤ b.length
    exact min_le_left _ _
  have hid : ∀ k, hi k ≤ d := by
    intro k
    fin_cases k
    · change min a.length d ≤ d
      exact min_le_right _ _
    · change min b.length d ≤ d
      exact min_le_right _ _
  obtain ⟨A, hA⟩ := hrx a b lo hi hlo hlohi hia hib hid
  have hs₁I : s₁ ∈ Icc (lo 0) (hi 0) := by
    constructor
    · change s₁ / 2 ≤ s₁
      linarith
    · change s₁ ≤ min a.length d
      linarith
  have hs₂I : s₂ ∈ Icc (lo 0) (hi 0) := by
    constructor
    · change s₁ / 2 ≤ s₂
      linarith
    · change s₂ ≤ min a.length d
      linarith
  have ht₁I : t₁ ∈ Icc (lo 1) (hi 1) := by
    constructor
    · change t₁ / 2 ≤ t₁
      linarith
    · change t₁ ≤ min b.length d
      linarith
  have ht₂I : t₂ ∈ Icc (lo 1) (hi 1) := by
    constructor
    · change t₁ / 2 ≤ t₂
      linarith
    · change t₂ ≤ min b.length d
      linarith
  have heta_s : min s₁ t₁ / 4 ≤ s₁ / 2 := by linarith [min_le_left s₁ t₁, hs₁]
  have heta_t : min s₁ t₁ / 4 ≤ t₁ / 2 := by linarith [min_le_right s₁ t₁, ht₁]
  have hineq : ∀ᶠ i in atTop,
      comparisonAngle (A.parameter 0 i s₂) (A.parameter 1 i t₂)
          (dist (A.arm 0 i (A.parameter 0 i s₂)) (A.arm 1 i (A.parameter 1 i t₂))) ≤
        comparisonAngle (A.parameter 0 i s₁) (A.parameter 1 i t₁)
          (dist (A.arm 0 i (A.parameter 0 i s₁)) (A.arm 1 i (A.parameter 1 i t₁))) := by
    filter_upwards [A.uniform (min s₁ t₁ / 4) (by positivity)] with i hi
    have h₁ := hi.2 s₁ hs₁I t₁ ht₁I
    have h₂ := hi.2 s₂ hs₂I t₂ ht₂I
    have hsub : ∀ k s, s ∈ Icc 0 (A.length k i) → A.arm k i s ∈ H.subend inner := by
      intro k s hs
      have h := A.arm_buffer (subset_closure (A.arm_mem k i s hs))
      rwa [hA] at h
    have hσ₁ : 0 < A.parameter 0 i s₁ := by
      have h := (abs_lt.mp h₁.1).1
      linarith
    have hσ₁₂ : A.parameter 0 i s₁ ≤ A.parameter 0 i s₂ :=
      A.parameter_mono 0 i hs₁I hs₂I hs₁₂
    have hσ₂ : A.parameter 0 i s₂ ≤ A.length 0 i := (A.parameter_mem 0 i s₂ hs₂I).2
    have hτ₁ : 0 < A.parameter 1 i t₁ := by
      have h := (abs_lt.mp h₁.2.1).1
      linarith
    have hτ₁₂ : A.parameter 1 i t₁ ≤ A.parameter 1 i t₂ :=
      A.parameter_mono 1 i ht₁I ht₂I ht₁₂
    have hτ₂ : A.parameter 1 i t₂ ≤ A.length 1 i := (A.parameter_mem 1 i t₂ ht₂I).2
    exact hcmp (fun k => A.arm k i) (fun k => A.length k i) (fun k => A.length_pos k i)
      (fun k => A.arm_smooth k i) hsub
      (by rw [A.starts 0 i, A.starts 1 i])
      (fun k s hs t ht => A.minimizing k i s hs t ht)
      (A.parameter 0 i s₁) (A.parameter 0 i s₂) (A.parameter 1 i t₁) (A.parameter 1 i t₂)
      hσ₁ hσ₁₂ hσ₂ hτ₁ hτ₁₂ hτ₂
  have hlimσ : ∀ σ ∈ Icc (lo 0) (hi 0), Tendsto (fun i => A.parameter 0 i σ) atTop (𝓝 σ) := by
    intro σ hσ
    rw [Metric.tendsto_nhds]
    intro eta heta
    filter_upwards [A.uniform eta heta] with i hi
    simpa only [Real.dist_eq] using (hi.2 σ hσ t₁ ht₁I).1
  have hlimτ : ∀ σ ∈ Icc (lo 1) (hi 1), Tendsto (fun i => A.parameter 1 i σ) atTop (𝓝 σ) := by
    intro σ hσ
    rw [Metric.tendsto_nhds]
    intro eta heta
    filter_upwards [A.uniform eta heta] with i hi
    simpa only [Real.dist_eq] using (hi.2 s₁ hs₁I σ hσ).2.1
  have hlimΔ : Tendsto
      (fun i => dist (A.arm 0 i (A.parameter 0 i s₂)) (A.arm 1 i (A.parameter 1 i t₂)))
      atTop (𝓝 (dist (a.point s₂) (b.point t₂))) := by
    rw [Metric.tendsto_nhds]
    intro eta heta
    filter_upwards [A.uniform eta heta] with i hi
    simpa only [Real.dist_eq] using (hi.2 s₂ hs₂I t₂ ht₂I).2.2.2.2
  have hlim₂ := tendsto_comparisonAngle' (hlimσ s₂ hs₂I) (hlimτ t₂ ht₂I) hlimΔ
    (hs₁.trans_le hs₁₂) (ht₁.trans_le ht₁₂)
  have hlimΔ₁ : Tendsto
      (fun i => dist (A.arm 0 i (A.parameter 0 i s₁)) (A.arm 1 i (A.parameter 1 i t₁)))
      atTop (𝓝 (dist (a.point s₁) (b.point t₁))) := by
    rw [Metric.tendsto_nhds]
    intro eta heta
    filter_upwards [A.uniform eta heta] with i hi
    simpa only [Real.dist_eq] using (hi.2 s₁ hs₁I t₁ ht₁I).2.2.2.2
  have hlim₁ := tendsto_comparisonAngle' (hlimσ s₁ hs₁I) (hlimτ t₁ ht₁I) hlimΔ₁ hs₁ ht₁
  have hfinal : comparisonAngle s₂ t₂ (dist (a.point s₂) (b.point t₂)) ≤
      comparisonAngle s₁ t₁ (dist (a.point s₁) (b.point t₁)) :=
    le_of_tendsto_of_tendsto hlim₂ hlim₁ hineq
  rw [endComparisonAngle_eq_comparisonAngle a b s₂ t₂,
    endComparisonAngle_eq_comparisonAngle a b s₁ t₁]
  exact hfinal

theorem finite_horn_end_angle_monotone :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
        CoordinatewiseNonincreasingOn (endRayLength H.endpoint d a) (endRayLength H.endpoint d b)
          (radialComparisonAngle (endRayFamily H.endpoint) a b) := by
  obtain ⟨H₁, hH₁, hcmp⟩ := exists_finiteHorn_arm_comparison_depth (W := W)
  obtain ⟨H₂, hH₂, happ⟩ := exists_finiteHorn_ray_approximation_in_subend_depth (W := W)
  refine ⟨max H₁ H₂, lt_max_of_lt_left hH₁, ?_⟩
  intro g H hdepth
  obtain ⟨inner, hinner⟩ := hcmp g H ((le_max_left H₁ H₂).trans hdepth)
  obtain ⟨d, hd, hlocal⟩ := happ g H ((le_max_right H₁ H₂).trans hdepth) inner
  have hfull : ∀ a b : EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (min a.length d) (min b.length d) (endComparisonAngle a b) := by
    intro a b
    constructor
    · intro s₁ s₂ t hs₁ hs₂ ht hs₁₂
      exact endComparisonAngle_mono_of_ray_approximation H hinner hlocal a b
        hs₁.1 hs₁₂ hs₂.2 ht.1 le_rfl ht.2
    · intro s t₁ t₂ hs ht₁ ht₂ ht₁₂
      exact endComparisonAngle_mono_of_ray_approximation H hinner hlocal a b
        hs.1 le_rfl hs.2 ht₁.1 ht₁₂ ht₂.2
  refine ⟨d, hd, fun a b => ?_⟩
  have hfun : radialComparisonAngle (endRayFamily H.endpoint) a b = endComparisonAngle a b :=
    funext fun s => funext fun t => radialComparisonAngle_endRay a b s t
  rw [endRayLength, endRayLength, hfun]
  exact hfull a b

theorem finite_horn_end_angle_of_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → Nonempty (EndAngles H) := by
  obtain ⟨H₀, hH₀, hmono⟩ := finite_horn_end_angle_monotone (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth
  obtain ⟨d, hd, hmono'⟩ := hmono g H hdepth
  exact finite_horn_end_angle_of_monotone H d hd hmono'


omit [SigmaCompactSpace W] in
theorem finiteHorn_end_angle_monotone_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    (hsave : ∀ a b : EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (endRayLength H.endpoint d a) (endRayLength H.endpoint d b)
        (radialComparisonAngle (endRayFamily H.endpoint) a b) := by
  obtain ⟨inner, hcmp⟩ := finiteHorn_arm_comparison_of_endRay_dist_lt_sum g H hsave
  obtain ⟨d, hd, hlocal⟩ :=
    finiteHorn_ray_approximation_in_subend_of_endRay_dist_lt_sum g H hsave inner
  have hfull : ∀ a b : EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (min a.length d) (min b.length d) (endComparisonAngle a b) := by
    intro a b
    constructor
    · intro s1 s2 t hs1 hs2 ht hs12
      exact endComparisonAngle_mono_of_ray_approximation H
        (fun arm L _hL _hsmooth hmem hstart hmetric => hcmp arm L hmem hstart hmetric)
        (fun a b lo hi hlo _hlohi hia hib hid => hlocal a b lo hi hlo hia hib hid) a b
        hs1.1 hs12 hs2.2 ht.1 le_rfl ht.2
    · intro s t1 t2 hs ht1 ht2 ht12
      exact endComparisonAngle_mono_of_ray_approximation H
        (fun arm L _hL _hsmooth hmem hstart hmetric => hcmp arm L hmem hstart hmetric)
        (fun a b lo hi hlo _hlohi hia hib hid => hlocal a b lo hi hlo hia hib hid) a b
        hs.1 le_rfl hs.2 ht1.1 ht12 ht2.2
  refine ⟨d, hd, fun a b => ?_⟩
  have hfun : radialComparisonAngle (endRayFamily H.endpoint) a b = endComparisonAngle a b :=
    funext fun s => funext fun t => radialComparisonAngle_endRay a b s t
  rw [endRayLength, endRayLength, hfun]
  exact hfull a b


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndAngleMonotone.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndRayLocality.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Integral.Measure

universe u
variable {W : Type u} [MetricSpace W]

namespace EndRay


def restrict {E : UniformSpace.Completion W} (a : EndRay E)
    (d : ℝ) (hd : 0 < d) (hda : d ≤ a.length) : EndRay E where
  length := d
  length_pos := hd
  point := a.point
  radial s hs := a.radial s ⟨hs.1, hs.2.trans hda⟩
  minimizing s hs t ht := a.minimizing s ⟨hs.1, hs.2.trans hda⟩
    t ⟨ht.1, ht.2.trans hda⟩


theorem restrict_eventuallyEqual {E : UniformSpace.Completion W} (a : EndRay E)
    (d : ℝ) (hd : 0 < d) (hda : d ≤ a.length) :
    (a.restrict d hd hda).EventuallyEqual a :=
  ⟨d, hd, le_min le_rfl hda, fun _ _ => rfl⟩


theorem eventuallyEqual_refl {E : UniformSpace.Completion W} (a : EndRay E) :
    a.EventuallyEqual a :=
  ⟨a.length, a.length_pos, le_min le_rfl le_rfl, fun _ _ => rfl⟩


theorem EventuallyEqual.symm {E : UniformSpace.Completion W} {a b : EndRay E}
    (h : a.EventuallyEqual b) : b.EventuallyEqual a := by
  obtain ⟨d, hd, hlen, heq⟩ := h
  exact ⟨d, hd, by simpa [min_comm] using hlen, fun s hs => (heq s hs).symm⟩


theorem EventuallyEqual.trans {E : UniformSpace.Completion W} {a b c : EndRay E}
    (hab : a.EventuallyEqual b) (hbc : b.EventuallyEqual c) : a.EventuallyEqual c := by
  obtain ⟨d, hd, hlen, heq⟩ := hab
  obtain ⟨e, he, helen, heeq⟩ := hbc
  refine ⟨min d e, lt_min hd he,
    le_min ((min_le_left _ _).trans (hlen.trans (min_le_left _ _)))
      ((min_le_right _ _).trans (helen.trans (min_le_right _ _))), ?_⟩
  intro s hs
  exact (heq s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).trans
    (heeq s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)

end EndRay

theorem endComparisonAngle_self_radius_eq_zero_iff
    {E : UniformSpace.Completion W} (a b : EndRay E) {s : ℝ} (hs : 0 < s) :
    endComparisonAngle a b s s = 0 ↔ a.point s = b.point s := by
  rw [endComparisonAngle, Real.arccos_eq_zero]
  have hden : 0 < 2 * s * s := by positivity
  rw [le_div_iff₀ hden]
  constructor
  · intro h
    have hd : dist (a.point s) (b.point s) = 0 := by
      nlinarith [sq_nonneg (dist (a.point s) (b.point s)),
        dist_nonneg (x := a.point s) (y := b.point s)]
    exact dist_eq_zero.mp hd
  · intro h
    rw [h, dist_self]
    nlinarith

variable [ChartedSpace Surgery.Topology.ThreeSpace W] [IsManifold I3 ∞ W]

theorem EndAngles.comparison_le_angle_near_endpoint
    {g : SmoothRiemannianMetric I3 W} {H : FiniteHorn g} (A : EndAngles H)
    (a b : EndRay H.endpoint) :
    ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
      ∀ s ∈ Set.Ioc 0 d, ∀ t ∈ Set.Ioc 0 d,
        endComparisonAngle a b s t ≤ A.angle a b := by
  obtain ⟨d, hd, hlen, hmono⟩ := A.monotone a b
  refine ⟨d, hd, hlen, ?_⟩
  intro s hs t ht
  by_contra hnot
  have hgap : 0 < (endComparisonAngle a b s t - A.angle a b) / 2 := by
    linarith [lt_of_not_ge hnot]
  obtain ⟨e, he, _helen, hlim⟩ := A.limit a b _ hgap
  let q := min e (min s t)
  have hq : 0 < q := lt_min he (lt_min hs.1 ht.1)
  have hqe : q ≤ e := min_le_left _ _
  have hqs : q ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hqt : q ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hcmp := hmono q s q t hq hqs hs.2 hq hqt ht.2
  have hclose := (abs_lt.mp (hlim q ⟨hq, hqe⟩ q ⟨hq, hqe⟩)).2
  linarith

theorem EndAngles.angle_eq_zero_iff_eventuallyEqual
    {g : SmoothRiemannianMetric I3 W} {H : FiniteHorn g} (A : EndAngles H)
    (a b : EndRay H.endpoint) : A.angle a b = 0 ↔ a.EventuallyEqual b := by
  let := A.metric
  constructor
  · intro hzero
    obtain ⟨d, hd, hlen, hcmp⟩ := A.comparison_le_angle_near_endpoint a b
    refine ⟨d, hd, hlen, ?_⟩
    intro s hs
    apply (endComparisonAngle_self_radius_eq_zero_iff a b hs.1).mp
    apply le_antisymm
    · simpa only [hzero] using hcmp s hs s hs
    · exact Real.arccos_nonneg _
  · intro heq
    rw [← A.distance, A.eventual_eq a b heq, dist_self]


theorem EndAngles.classOf_eq_iff_eventuallyEqual
    {g : SmoothRiemannianMetric I3 W} {H : FiniteHorn g} (A : EndAngles H)
    (a b : EndRay H.endpoint) : A.classOf a = A.classOf b ↔ a.EventuallyEqual b := by
  let := A.metric
  rw [← dist_eq_zero, A.distance, A.angle_eq_zero_iff_eventuallyEqual]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndRayLocality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeConvergence.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Toponogov

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] EndAngles.metric

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

def conePoint {g : SmoothRiemannianMetric I3 W} {H : FiniteHorn g} (angles : EndAngles H)
    (r : ℝ) (γ : EndRay H.endpoint) : ℝ × UniformSpace.Completion angles.quotient :=
  (r, angles.classOf γ)

def hornAnnulusRelation {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g)
    (angles : EndAngles H) (d : ℕ → ℝ) (a b : ℝ) (i : ℕ) :
    Set ((ℝ × UniformSpace.Completion angles.quotient) × W) :=
  {p | ∃ (r : ℝ) (γ : EndRay H.endpoint), r ∈ Set.Icc a b ∧
      r * d i ∈ Set.Ioc 0 γ.length ∧ p.1 = conePoint angles r γ ∧
      p.2 = γ.point (r * d i)}

structure ConeAnnulusRealization {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g)
    (angles : EndAngles H) (ray : EndRay H.endpoint) (d : ℕ → ℝ) : Prop where
  angles_le : ∃ D : ℝ, 0 < D ∧ ∀ (γ γ' : EndRay H.endpoint) (s t : ℝ),
    s ∈ Set.Ioc 0 (min γ.length D) → t ∈ Set.Ioc 0 (min γ'.length D) →
      endComparisonAngle γ γ' s t ≤ angles.angle γ γ'
  lower : ∀ a b : ℝ, 0 < a → a < b → ∃ err : ℕ → ℝ, (∀ i, 0 < err i) ∧
    Filter.Tendsto err Filter.atTop (nhds 0) ∧ ∀ᶠ i in Filter.atTop,
      ∀ (γ γ' : EndRay H.endpoint) (r r' : ℝ), r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
        r * d i ∈ Set.Ioc 0 γ.length → r' * d i ∈ Set.Ioc 0 γ'.length →
        Metric.coneDistance (conePoint angles r γ) (conePoint angles r' γ') ≤
          dist (γ.point (r * d i)) (γ'.point (r' * d i)) / d i + err i
  dense : ∀ a b : ℝ, 0 < a → a < b → ∃ err : ℕ → ℝ, (∀ i, 0 < err i) ∧
    Filter.Tendsto err Filter.atTop (nhds 0) ∧ ∀ᶠ i in Filter.atTop,
      ∀ r ∈ Set.Icc a b, ∀ q : UniformSpace.Completion angles.quotient,
        ∃ γ : EndRay H.endpoint, r * d i ∈ Set.Ioc 0 γ.length ∧
          Metric.coneDistance (r, q) (conePoint angles r γ) < err i

omit [SigmaCompactSpace W] in
theorem dist_div_le_openConeDistance {g : SmoothRiemannianMetric I3 W} {H : FiniteHorn g}
    (angles : EndAngles H) {γ γ' : EndRay H.endpoint} {s t q : ℝ}
    (hs : s ∈ Set.Ioc 0 γ.length) (ht : t ∈ Set.Ioc 0 γ'.length) (hq : 0 < q)
    (hcmp : endComparisonAngle γ γ' s t ≤ angles.angle γ γ') :
    dist (γ.point s) (γ'.point t) / q ≤
      Metric.coneDistance (conePoint angles (s / q) γ) (conePoint angles (t / q) γ') := by
  have hs0 : 0 < s := hs.1
  have ht0 : 0 < t := ht.1
  obtain ⟨hθ0, hθπ⟩ := angles.range γ γ'
  have hside₁ : |s - t| ≤ dist (γ.point s) (γ'.point t) := by
    have h := abs_dist_sub_le (γ.point s : UniformSpace.Completion W)
      (γ'.point t : UniformSpace.Completion W) H.endpoint
    rw [γ.radial s hs, γ'.radial t ht, UniformSpace.Completion.dist_eq] at h
    exact h
  have hside₂ : dist (γ.point s) (γ'.point t) ≤ s + t := by
    have h := dist_triangle (γ.point s : UniformSpace.Completion W) H.endpoint
      (γ'.point t : UniformSpace.Completion W)
    rw [γ.radial s hs, UniformSpace.Completion.dist_eq] at h
    have h₂ : dist H.endpoint (γ'.point t : UniformSpace.Completion W) = t := by
      rw [dist_comm, γ'.radial t ht]
    rw [h₂] at h
    exact h
  have hmain : dist (γ.point s) (γ'.point t) ^ 2 ≤
      s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (angles.angle γ γ') :=
    DifferentialGeometry.Toponogov.sq_le_cos_of_comparisonAngle_le hs0 ht0 hside₁ hside₂ hθπ hcmp
  have hnonneg : 0 ≤ s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (angles.angle γ γ') :=
    le_trans (sq_nonneg _) hmain
  have hsqrt : dist (γ.point s) (γ'.point t) ≤
      Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (angles.angle γ γ')) := by
    have h := Real.sqrt_le_sqrt hmain
    rwa [Real.sqrt_sq (dist_nonneg)] at h
  have hcone : Metric.coneDistance (conePoint angles (s / q) γ) (conePoint angles (t / q) γ') =
      Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (angles.angle γ γ')) / q := by
    have hdist : dist (angles.classOf γ : UniformSpace.Completion angles.quotient)
        (angles.classOf γ' : UniformSpace.Completion angles.quotient) = angles.angle γ γ' := by
      rw [UniformSpace.Completion.dist_eq, angles.distance]
    have harg : (s / q) ^ 2 + (t / q) ^ 2 - 2 * (s / q) * (t / q) *
        Real.cos (angles.angle γ γ') =
        (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (angles.angle γ γ')) / q ^ 2 := by
      field_simp
    have hmin : min Real.pi (dist (angles.classOf γ : UniformSpace.Completion angles.quotient)
        (angles.classOf γ' : UniformSpace.Completion angles.quotient)) = angles.angle γ γ' := by
      rw [hdist, min_eq_right hθπ]
    rw [show conePoint angles (s / q) γ =
        ((s / q : ℝ), (angles.classOf γ : UniformSpace.Completion angles.quotient)) from rfl,
      show conePoint angles (t / q) γ' =
        ((t / q : ℝ), (angles.classOf γ' : UniformSpace.Completion angles.quotient)) from rfl]
    rw [Metric.coneDistance, hmin, harg]
    rw [Real.sqrt_div' (x := s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (angles.angle γ γ'))
      (y := q ^ 2) (by positivity)]
    rw [Real.sqrt_sq hq.le]
  rw [hcone]
  exact (div_le_div_iff_of_pos_right hq).mpr hsqrt

theorem finiteHorn_eventually_exists_endRay_through (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) (d : ℕ → ℝ) (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    {b : ℝ} :
    ∀ᶠ i in Filter.atTop, ∀ w : W,
      dist (w : UniformSpace.Completion W) H.endpoint ≤ b * d i →
      ∃ γ : EndRay H.endpoint,
        γ.point (dist (w : UniformSpace.Completion W) H.endpoint) = w ∧
        γ.length = dist (w : UniformSpace.Completion W) H.endpoint := by
  obtain ⟨j, hrays⟩ := finiteHorn_intrinsic_rays g H
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H j
  have hbd : ∀ᶠ i in Filter.atTop, b * d i < delta := by
    have h0 : Filter.Tendsto (fun i => b * d i) Filter.atTop (nhds 0) := by
      simpa using hzero.const_mul b
    exact h0.eventually (eventually_lt_nhds hdelta)
  filter_upwards [hbd] with i hi w hw
  have hx : w ∈ H.subend j := hball w (lt_of_le_of_lt hw hi)
  obtain ⟨a, ha⟩ := hrays w hx
  have hlen : a.length = dist (w : UniformSpace.Completion W) H.endpoint := by
    rw [← ha]
    exact (a.radial a.length ⟨a.length_pos, le_rfl⟩).symm
  exact ⟨a, by rw [← hlen]; exact ha, hlen⟩

omit [SigmaCompactSpace W] in
theorem finiteHorn_isCompact_scaled_radial_annulus (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) (ray : EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length) (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ i in Filter.atTop, IsCompact {w : W |
      a ≤ dist (w : UniformSpace.Completion W) H.endpoint / d i ∧
      dist (w : UniformSpace.Completion W) H.endpoint / d i ≤ b} := by
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H 0
  let r : ℝ := delta / 2
  have hr : 0 < r := half_pos hdelta
  have hsub : Metric.closedBall H.endpoint r ⊆
      closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend 0) := by
    intro z hz
    change dist z H.endpoint ≤ delta / 2 at hz
    refine Metric.mem_closure_iff.mpr ?_
    intro eta heta
    obtain ⟨x, hx⟩ := (UniformSpace.Completion.denseRange_coe (α := W)).exists_dist_lt z
      (lt_min heta (half_pos hdelta))
    have hxd : dist (x : UniformSpace.Completion W) z < delta / 2 := by
      rw [dist_comm]
      exact hx.trans_le (min_le_right _ _)
    have hxend : dist (x : UniformSpace.Completion W) H.endpoint < delta := by
      have htri := dist_triangle (x : UniformSpace.Completion W) z H.endpoint
      linarith
    exact ⟨(x : UniformSpace.Completion W), ⟨x, hball x hxend, rfl⟩,
      hx.trans_le (min_le_left _ _)⟩
  have hcompactBall : IsCompact (Metric.closedBall H.endpoint r) :=
    (finiteHorn_isCompact_closure_subend g H 0).of_isClosed_subset Metric.isClosed_closedBall hsub
  have hev : ∀ᶠ i in Filter.atTop, b * d i ≤ r := by
    have h0 : Filter.Tendsto (fun i => b * d i) Filter.atTop (nhds 0) := by
      simpa using hzero.const_mul b
    exact (h0.eventually (eventually_lt_nhds hr)).mono (fun i hi => hi.le)
  refine hev.mono (fun i hi => ?_)
  have hc : 0 < d i := (hd i).1
  let S : Set (UniformSpace.Completion W) :=
    {z | a * d i ≤ dist z H.endpoint ∧ dist z H.endpoint ≤ b * d i}
  have hcont : Continuous (fun z : UniformSpace.Completion W => dist z H.endpoint) :=
    continuous_id.dist continuous_const
  have hSclosed : IsClosed S :=
    (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hSsub : S ⊆ Metric.closedBall H.endpoint r := by
    intro z hz
    change dist z H.endpoint ≤ r
    exact hz.2.trans hi
  have hScompact : IsCompact S := hcompactBall.of_isClosed_subset hSclosed hSsub
  have hSrange : S ⊆ range (fun x : W => (x : UniformSpace.Completion W)) := by
    intro z hz
    have hpos : 0 < dist z H.endpoint := lt_of_lt_of_le (mul_pos ha hc) hz.1
    refine finiteHorn_mem_range_of_mem_closure_subend g H 0 (hsub (hSsub hz)) ?_
    intro heq
    rw [heq, dist_self] at hpos
    exact lt_irrefl 0 hpos
  have hpre : IsCompact ((fun x : W => (x : UniformSpace.Completion W)) ⁻¹' S) :=
    ((UniformSpace.Completion.isUniformInducing_coe W).isInducing.isCompact_preimage_iff
      hSrange).mpr hScompact
  have hset : {w : W | a ≤ dist (w : UniformSpace.Completion W) H.endpoint / d i ∧
      dist (w : UniformSpace.Completion W) H.endpoint / d i ≤ b} =
      (fun x : W => (x : UniformSpace.Completion W)) ⁻¹' S := by
    ext w
    change (a ≤ dist (w : UniformSpace.Completion W) H.endpoint / d i ∧
        dist (w : UniformSpace.Completion W) H.endpoint / d i ≤ b) ↔
      (a * d i ≤ dist (w : UniformSpace.Completion W) H.endpoint ∧
        dist (w : UniformSpace.Completion W) H.endpoint ≤ b * d i)
    exact ⟨fun h => ⟨(le_div_iff₀ hc).mp h.1, (div_le_iff₀ hc).mp h.2⟩,
      fun h => ⟨(le_div_iff₀ hc).mpr h.1, (div_le_iff₀ hc).mpr h.2⟩⟩
  rw [hset]
  exact hpre

theorem EndAngles.classOf_eq_of_common_point {g : SmoothRiemannianMetric I3 W} {H : FiniteHorn g}
    (angles : EndAngles H) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint, ∀ t : ℝ, 0 < t → t < min a.length d →
      t ≤ b.length → a.point t = b.point t → angles.classOf a = angles.classOf b := by
  obtain ⟨d, hd, hunique⟩ := finiteHorn_endRay_unique_inward g H
  refine ⟨d, hd, ?_⟩
  intro a b t ht htd htb hcontact
  refine (EndAngles.classOf_eq_iff_eventuallyEqual angles a b).mpr ⟨t, ht, ?_, ?_⟩
  · exact le_min ((le_of_lt htd).trans (min_le_left _ _)) htb
  · intro s hs
    exact hunique a b t ht htd htb hcontact s hs

theorem nonempty_annularConvergence_of_coneAnnulusRealization
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (angles : EndAngles H)
    (ray : EndRay H.endpoint) (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hreal : ConeAnnulusRealization H angles ray d) :
    Nonempty (AnnularConvergence H angles ray d) := by
  classical
  have hpos : ∀ i, 0 < d i := fun i => (hd i).1
  obtain ⟨Dang, hDang, hangle⟩ := hreal.angles_le
  choose el helpos heltend helev using fun a b (ha : 0 < a) (hab : a < b) =>
    hreal.lower a b ha hab
  choose ed hedpos hedtend hedev using fun a b (ha : 0 < a) (hab : a < b) =>
    hreal.dense a b ha hab
  let err : ℝ → ℝ → ℕ → ℝ := fun a b i =>
    if h : 0 < a ∧ a < b then
      el a b h.1 h.2 i + ed a b h.1 h.2 i + 1 / ((i : ℝ) + 1)
    else 1
  have err_eq : ∀ a b (ha : 0 < a) (hab : a < b) i,
      err a b i = el a b ha hab i + ed a b ha hab i + 1 / ((i : ℝ) + 1) := by
    intro a b ha hab i
    simp only [err]
    rw [dite_eq_left ⟨ha, hab⟩]
  have herrpos : ∀ a b i, 0 < err a b i := by
    intro a b i
    by_cases h : 0 < a ∧ a < b
    · rw [err_eq a b h.1 h.2 i]
      have h2 := helpos a b h.1 h.2 i
      have h3 := hedpos a b h.1 h.2 i
      have h4 : 0 < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    · have herr : err a b i = 1 := by
        simp only [err]
        rw [dite_eq_right h]
      rw [herr]
      norm_num
  have herrtend : ∀ a b, 0 < a → a < b → Filter.Tendsto (err a b) Filter.atTop (nhds 0) := by
    intro a b ha hab
    have hslack : Filter.Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hsum : Filter.Tendsto (fun i : ℕ =>
        el a b ha hab i + ed a b ha hab i + 1 / ((i : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have h := (heltend a b ha hab).add ((hedtend a b ha hab).add hslack)
      simpa [add_assoc] using h
    refine hsum.congr' ?_
    filter_upwards with i
    rw [err_eq a b ha hab i]
  have herr_gt_el : ∀ a b (ha : 0 < a) (hab : a < b) i, el a b ha hab i < err a b i := by
    intro a b ha hab i
    rw [err_eq a b ha hab i]
    have h1 := hedpos a b ha hab i
    have h2 : 0 < 1 / ((i : ℝ) + 1) := by positivity
    linarith
  have herr_gt_ed : ∀ a b (ha : 0 < a) (hab : a < b) i, ed a b ha hab i < err a b i := by
    intro a b ha hab i
    rw [err_eq a b ha hab i]
    have h1 := helpos a b ha hab i
    have h2 : 0 < 1 / ((i : ℝ) + 1) := by positivity
    linarith
  have herr_ge_ed : ∀ a b (ha : 0 < a) (hab : a < b) i, ed a b ha hab i ≤ err a b i :=
    fun a b ha hab i => (herr_gt_ed a b ha hab i).le
  refine ⟨⟨hornAnnulusRelation H angles d, err, herrpos, herrtend, ?_⟩⟩
  intro a b ha hab
  have hcomp := finiteHorn_isCompact_scaled_radial_annulus g H ray d hd hzero (b := b) ha
  have hray := finiteHorn_eventually_exists_endRay_through g H d hzero (b := b)
  have hevD : ∀ᶠ i in Filter.atTop, b * d i ≤ Dang := by
    have h0 : Filter.Tendsto (fun i => b * d i) Filter.atTop (nhds 0) := by
      simpa using hzero.const_mul b
    exact (h0.eventually (eventually_lt_nhds hDang)).mono (fun i hi => hi.le)
  filter_upwards [helev a b ha hab, hedev a b ha hab, hcomp, hray, hevD] with
    i hl hdense hci hrayi hiD
  refine ⟨hci, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r₀, q₀⟩ w ⟨r, γ, hr, hrlen, hp1, hp2⟩
    have hx : (r₀, q₀) = conePoint angles r γ := hp1
    have hw : w = γ.point (r * d i) := hp2
    have hxr : (r₀, q₀).1 = r := by rw [hx]; rfl
    constructor
    · rw [hxr]
      exact hr
    · have hdist : dist (w : UniformSpace.Completion W) H.endpoint = r * d i := by
        rw [hw]
        exact γ.radial (r * d i) hrlen
      rw [hdist, mul_div_cancel_right₀ r (ne_of_gt (hpos i))]
      exact hr
  · rintro x hx
    obtain ⟨r, q⟩ := x
    obtain ⟨γ, hlen, hclose⟩ := hdense r hx q
    exact ⟨conePoint angles r γ, γ.point (r * d i), ⟨r, γ, hx, hlen, rfl, rfl⟩,
      hclose.trans_le (herr_ge_ed a b ha hab i)⟩
  · intro w hw
    have hw' : dist (w : UniformSpace.Completion W) H.endpoint ≤ b * d i :=
      (div_le_iff₀ (hpos i)).mp hw.2
    obtain ⟨γ, hγpt, hγlen⟩ := hrayi w hw'
    have hdiv : dist (w : UniformSpace.Completion W) H.endpoint / d i * d i =
        dist (w : UniformSpace.Completion W) H.endpoint :=
      div_mul_cancel₀ _ (ne_of_gt (hpos i))
    have hrlen : dist (w : UniformSpace.Completion W) H.endpoint / d i * d i ∈
        Set.Ioc 0 γ.length := by
      refine ⟨?_, ?_⟩
      · rw [hdiv]
        exact dist_pos.mpr (H.endpoint_missing w)
      · rw [hdiv, hγlen]
    have hpt : γ.point (dist (w : UniformSpace.Completion W) H.endpoint / d i * d i) = w := by
      rw [hdiv]
      exact hγpt
    refine ⟨conePoint angles (dist (w : UniformSpace.Completion W) H.endpoint / d i) γ, w,
      ⟨_, γ, hw, hrlen, rfl, hpt.symm⟩, ?_⟩
    · rw [dist_self, zero_div]
      exact herrpos a b i
  · rintro ⟨r₀, q₀⟩ w ⟨r₁, q₁⟩ z ⟨r, γ, hr, hrlen, hp1, hp2⟩
      ⟨r', γ', hr', hr'len, hp1', hp2'⟩
    have hx : (r₀, q₀) = conePoint angles r γ := hp1
    have hw : w = γ.point (r * d i) := hp2
    have hy : (r₁, q₁) = conePoint angles r' γ' := hp1'
    have hz : z = γ'.point (r' * d i) := hp2'
    have hl' := hl γ γ' r r' hr hr' hrlen hr'len
    have hsD : r * d i ∈ Set.Ioc 0 (min γ.length Dang) :=
      ⟨mul_pos (lt_of_lt_of_le ha hr.1) (hpos i),
        le_min hrlen.2 ((mul_le_mul_of_nonneg_right hr.2 (le_of_lt (hpos i))).trans hiD)⟩
    have htD : r' * d i ∈ Set.Ioc 0 (min γ'.length Dang) :=
      ⟨mul_pos (lt_of_lt_of_le ha hr'.1) (hpos i),
        le_min hr'len.2 ((mul_le_mul_of_nonneg_right hr'.2 (le_of_lt (hpos i))).trans hiD)⟩
    have hupp : dist (γ.point (r * d i)) (γ'.point (r' * d i)) / d i ≤
        Metric.coneDistance (conePoint angles r γ) (conePoint angles r' γ') := by
      have h := dist_div_le_openConeDistance angles hrlen hr'len (hpos i)
        (hangle γ γ' (r * d i) (r' * d i) hsD htD)
      rwa [mul_div_cancel_right₀ r (ne_of_gt (hpos i)),
        mul_div_cancel_right₀ r' (ne_of_gt (hpos i))] at h
    rw [hx, hy, hw, hz]
    rw [abs_lt]
    refine ⟨by linarith [hupp, herrpos a b i],
      by linarith [hl', herr_gt_el a b ha hab i]⟩
  · rintro ⟨r₀, q₀⟩ w ⟨r, γ, hr, hrlen, hp1, hp2⟩
    have hx : (r₀, q₀) = conePoint angles r γ := hp1
    have hw : w = γ.point (r * d i) := hp2
    have hxr : (r₀, q₀).1 = r := by rw [hx]; rfl
    have hdist : dist (w : UniformSpace.Completion W) H.endpoint = r * d i := by
      rw [hw]
      exact γ.radial (r * d i) hrlen
    rw [hxr, hdist, mul_div_cancel_right₀ r (ne_of_gt (hpos i)), sub_self, abs_zero]
    exact herrpos a b i
  · intro ha1 hb1
    refine ⟨1, ray, ⟨ha1.le, hb1.le⟩, by simpa using hd i, rfl, ?_⟩
    simp

theorem finite_horn_cone_convergence_of_coneAnnulusRealization
    (h : ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ (angles : EndAngles H) (ray : EndRay H.endpoint) (d : ℕ → ℝ),
        (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
        ConeAnnulusRealization H angles ray d) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ (angles : EndAngles H) (ray : EndRay H.endpoint) (d : ℕ → ℝ),
        (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
        Nonempty (AnnularConvergence H angles ray d) := by
  obtain ⟨H₀, hH₀, hcone⟩ := h
  exact ⟨H₀, hH₀, fun g H hdepth angles ray d hd hzero =>
    nonempty_annularConvergence_of_coneAnnulusRealization H angles ray d hd hzero
      (hcone g H hdepth angles ray d hd hzero)⟩

structure ConeDistanceRealization {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g)
    (angles : EndAngles H) (ray : EndRay H.endpoint) (d : ℕ → ℝ) : Prop where
  lower : ∀ a b : ℝ, 0 < a → a < b → ∃ err : ℕ → ℝ, (∀ i, 0 < err i) ∧
    Filter.Tendsto err Filter.atTop (nhds 0) ∧ ∀ᶠ i in Filter.atTop,
      ∀ (γ γ' : EndRay H.endpoint) (r r' : ℝ), r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
        r * d i ∈ Set.Ioc 0 γ.length → r' * d i ∈ Set.Ioc 0 γ'.length →
        Metric.coneDistance (conePoint angles r γ) (conePoint angles r' γ') ≤
          dist (γ.point (r * d i)) (γ'.point (r' * d i)) / d i + err i
  dense : ∀ a b : ℝ, 0 < a → a < b → ∃ err : ℕ → ℝ, (∀ i, 0 < err i) ∧
    Filter.Tendsto err Filter.atTop (nhds 0) ∧ ∀ᶠ i in Filter.atTop,
      ∀ r ∈ Set.Icc a b, ∀ q : UniformSpace.Completion angles.quotient,
        ∃ γ : EndRay H.endpoint, r * d i ∈ Set.Ioc 0 γ.length ∧
          Metric.coneDistance (r, q) (conePoint angles r γ) < err i

omit [SigmaCompactSpace W] in
theorem endComparisonAngle_le_endRayAngle {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g)
    (d : ℝ) (a b : EndRay H.endpoint) {s t : ℝ}
    (hs : s ∈ Set.Ioc 0 (min a.length d)) (ht : t ∈ Set.Ioc 0 (min b.length d)) :
    endComparisonAngle a b s t ≤ endRayAngle H.endpoint d a b := by
  rw [endRayAngle, limitingRadialAngle, ← radialComparisonAngle_endRay]
  exact le_csSup (positiveRectangleValues_radial_bddAbove (endRayLength H.endpoint d)
    (endRayFamily H.endpoint) a b) ⟨s, hs, t, ht, rfl⟩

omit [SigmaCompactSpace W] in
theorem endRayAngle_eq_of_endAngles {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g)
    {d : ℝ} (hd : 0 < d)
    (hmono : ∀ a b : EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (endRayLength H.endpoint d a) (endRayLength H.endpoint d b)
        (radialComparisonAngle (endRayFamily H.endpoint) a b))
    (angles : EndAngles H) (a b : EndRay H.endpoint) :
    angles.angle a b = endRayAngle H.endpoint d a b := by
  have hlim : Filter.Tendsto (fun p : ℝ × ℝ => endComparisonAngle a b p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (nhds (angles.angle a b)) := by
    rw [Metric.tendsto_nhds]
    intro eta heta
    obtain ⟨d', hd'pos, -, hmain⟩ := angles.limit a b eta heta
    rw [Filter.eventually_prod_iff]
    refine ⟨fun s => s ∈ Set.Ioc (0 : ℝ) d', Ioc_mem_nhdsGT hd'pos,
      fun t => t ∈ Set.Ioc (0 : ℝ) d', Ioc_mem_nhdsGT hd'pos, ?_⟩
    intro s hs t ht
    simpa only [Real.dist_eq] using hmain s hs t ht
  exact tendsto_nhds_unique hlim (tendsto_endRayAngle H hd hmono a b)

omit [SigmaCompactSpace W] in
theorem exists_d_endComparisonAngle_le_angle {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g)
    {d : ℝ} (hd : 0 < d)
    (hmono : ∀ a b : EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (endRayLength H.endpoint d a) (endRayLength H.endpoint d b)
        (radialComparisonAngle (endRayFamily H.endpoint) a b))
    (angles : EndAngles H) :
    ∃ D : ℝ, 0 < D ∧ ∀ (γ γ' : EndRay H.endpoint) (s t : ℝ),
      s ∈ Set.Ioc 0 (min γ.length D) → t ∈ Set.Ioc 0 (min γ'.length D) →
        endComparisonAngle γ γ' s t ≤ angles.angle γ γ' := by
  refine ⟨d, hd, ?_⟩
  intro γ γ' s t hs ht
  rw [endRayAngle_eq_of_endAngles H hd hmono angles γ γ']
  exact endComparisonAngle_le_endRayAngle H d γ γ' hs ht

theorem finite_horn_endComparisonAngle_le_angle :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ angles : EndAngles H,
      ∃ D : ℝ, 0 < D ∧ ∀ (γ γ' : EndRay H.endpoint) (s t : ℝ),
        s ∈ Set.Ioc 0 (min γ.length D) → t ∈ Set.Ioc 0 (min γ'.length D) →
          endComparisonAngle γ γ' s t ≤ angles.angle γ γ' := by
  obtain ⟨H₀, hH₀, hmono⟩ := finite_horn_end_angle_monotone (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth angles
  obtain ⟨d, hd, hmonoH⟩ := hmono g H hdepth
  exact exists_d_endComparisonAngle_le_angle H hd hmonoH angles

omit [SigmaCompactSpace W] in
theorem coneAnnulusRealization_of_coneDistanceRealization
    {g : SmoothRiemannianMetric I3 W} {H : FiniteHorn g} {angles : EndAngles H}
    {ray : EndRay H.endpoint} {d : ℕ → ℝ}
    (hangle : ∃ D : ℝ, 0 < D ∧ ∀ (γ γ' : EndRay H.endpoint) (s t : ℝ),
      s ∈ Set.Ioc 0 (min γ.length D) → t ∈ Set.Ioc 0 (min γ'.length D) →
        endComparisonAngle γ γ' s t ≤ angles.angle γ γ')
    (h : ConeDistanceRealization H angles ray d) : ConeAnnulusRealization H angles ray d :=
  ⟨hangle, h.lower, h.dense⟩

theorem finite_horn_cone_convergence_of_coneDistanceRealization
    (h : ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ (angles : EndAngles H) (ray : EndRay H.endpoint) (d : ℕ → ℝ),
        (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
        ConeDistanceRealization H angles ray d) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ (angles : EndAngles H) (ray : EndRay H.endpoint) (d : ℕ → ℝ),
        (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
        Nonempty (AnnularConvergence H angles ray d) := by
  obtain ⟨H₀, hH₀, hcone⟩ := h
  obtain ⟨H₁, hH₁, hangle⟩ := finite_horn_endComparisonAngle_le_angle (W := W)
  refine ⟨max H₀ H₁, lt_max_of_lt_left hH₀, ?_⟩
  intro g H hdepth angles ray d hd hzero
  have hdepth₀ : H₀ ≤ H.collarDepth := (le_max_left H₀ H₁).trans hdepth
  have hdepth₁ : H₁ ≤ H.collarDepth := (le_max_right H₀ H₁).trans hdepth
  exact nonempty_annularConvergence_of_coneAnnulusRealization H angles ray d hd hzero
    (coneAnnulusRealization_of_coneDistanceRealization (hangle g H hdepth₁ angles)
      (hcone g H hdepth₀ angles ray d hd hzero))

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndGeometryDepth.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_finiteHorn_end_geometry_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W]
      [IsManifold I3 ∞ W] [SigmaCompactSpace W], ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth →
      (∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
        ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) →
        hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
        Nonempty (RayApproximation H a b lo hi)) ∧
      Nonempty (EndAngles H) ∧
      ∀ angles : EndAngles H, ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
        ∀ s t : ℝ, s ∈ Ioc 0 (min a.length d) → t ∈ Ioc 0 (min b.length d) →
          endComparisonAngle a b s t ≤ angles.angle a b := by
  obtain ⟨H₀, hH₀, hsave⟩ := exists_no_endpoint_shortcut_depth_uniform_in_manifold.{u}
  refine ⟨H₀, hH₀, ?_⟩
  intro W _ _ _ _ g H hdepth
  have hno := hsave W g H hdepth
  obtain ⟨d, hd, hm⟩ := finiteHorn_end_angle_monotone_of_endRay_dist_lt_sum g H hno
  refine ⟨?_, finite_horn_end_angle_of_monotone H d hd hm, ?_⟩
  · obtain ⟨r, hr, happ⟩ := finiteHorn_ray_approximation_in_subend_of_endRay_dist_lt_sum g H hno 0
    refine ⟨r, hr, ?_⟩
    intro a b lo hi hlo hia hib hir
    obtain ⟨A, _⟩ := happ a b lo hi hlo hia hib hir
    exact ⟨A⟩
  · intro angles
    exact exists_d_endComparisonAngle_le_angle H hd hm angles

def hornEndGeometryDepth : ℝ :=
  Classical.choose exists_finiteHorn_end_geometry_depth.{u}

theorem hornEndGeometryDepth_pos : 0 < hornEndGeometryDepth.{u} :=
  (Classical.choose_spec exists_finiteHorn_end_geometry_depth.{u}).1

theorem hornEndGeometryDepth_spec
    (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W]
    [IsManifold I3 ∞ W] [SigmaCompactSpace W]
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    (hdepth : hornEndGeometryDepth.{u} ≤ H.collarDepth) :
    (∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
      ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) →
      hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
      Nonempty (RayApproximation H a b lo hi)) ∧
    Nonempty (EndAngles H) ∧
    ∀ angles : EndAngles H, ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint,
      ∀ s t : ℝ, s ∈ Ioc 0 (min a.length d) → t ∈ Ioc 0 (min b.length d) →
        endComparisonAngle a b s t ≤ angles.angle a b :=
  (Classical.choose_spec exists_finiteHorn_end_geometry_depth.{u}).2 W g H hdepth

noncomputable def hornDepthThreshold : ℝ := max hornEndGeometryDepth.{u} 1

theorem hornEndGeometryDepth_le_hornDepthThreshold :
    hornEndGeometryDepth.{u} ≤ hornDepthThreshold.{u} := le_max_left _ _

theorem one_le_hornDepthThreshold : (1 : ℝ) ≤ hornDepthThreshold.{u} := le_max_right _ _

theorem hornDepthThreshold_pos : 0 < hornDepthThreshold.{u} :=
  zero_lt_one.trans_le one_le_hornDepthThreshold.{u}

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndGeometryDepth.lean ======
