-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/MetricGeodesic.lean, DifferentialGeometry/Geometry/Metric/GeodesicInterpolation.lean, DifferentialGeometry/Geometry/Metric/InterpolationBounds.lean, DifferentialGeometry/Geometry/Metric/InterpolationSpeed.lean, DifferentialGeometry/Geometry/Measure/Area/CoordinateSpeeds.lean, DifferentialGeometry/Geometry/Measure/Area/GeodesicStrip.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.ShortGeodesicBounds
import Mathlib.Topology.Connected.TotallyDisconnected
import Submission.DG.Geometry.Metric.SmoothLipschitz
import Submission.DG.Geometry.Metric.CurveSpeedCalculus
import Submission.DG.Geometry.Measure.Area.ManifoldDensity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/MetricGeodesic.lean ======
section









noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace


def metricShortGeodesic (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : M → M → ℝ → M :=
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  letI : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
  shortGeodesic g hg



theorem metricShortGeodesic_spec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (∀ x y, metricShortGeodesic g x y 0 = x) ∧
    (∀ x y, riemannianEDistOf g x y ≠ ⊤ → metricShortGeodesic g x y 1 = y) ∧
    (∀ x t, metricShortGeodesic g x x t = x) ∧
    (∀ x y, riemannianEDistOf g x y ≠ ⊤ → ∀ t,
      Real.sqrt (g.inner (metricShortGeodesic g x y t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (metricShortGeodesic g x y) t 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (metricShortGeodesic g x y) t 1)) =
          (riemannianEDistOf g x y).toReal) ∧
    ∃ (ρ : ℝ≥0) (W : Set (ℝ × (M × M))), 0 < ρ ∧ IsOpen W ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
        riemannianEDistOf g x y ≤ (ρ : ℝ≥0∞) → (t, (x, y)) ∈ W) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
        (fun p : ℝ × (M × M) => metricShortGeodesic g p.2.1 p.2.2 p.1) W := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
  exact ⟨shortGeodesic_zero g hg, fun _ _ h => shortGeodesic_one g hg h,
    shortGeodesic_self g hg, fun _ _ h t => shortGeodesic_speed g hg h t,
    exists_uniform_smooth_shortGeodesic g hg⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/MetricGeodesic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/GeodesicInterpolation.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
theorem subsingleton_of_zero_model [PreconnectedSpace M]
    (h : Module.finrank ℝ E = 0) : Subsingleton M := by
  let : Subsingleton E := Module.finrank_zero_iff.mp h
  let : DiscreteTopology M := ChartedSpace.discreteTopology E M
  exact subsingleton_of_preconnected_totallyDisconnected



def geodesicInterpolation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x y : M) (t : ℝ) : M :=
  if h : Module.finrank ℝ E = 0 then x else
    letI : NeZero (Module.finrank ℝ E) := ⟨h⟩
    metricShortGeodesic g x y t



theorem geodesicInterpolation_spec [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (∀ x y, geodesicInterpolation g x y 0 = x) ∧
    (∀ x y, riemannianEDistOf g x y ≠ ⊤ → geodesicInterpolation g x y 1 = y) ∧
    (∀ x t, geodesicInterpolation g x x t = x) ∧
    (∀ x y, riemannianEDistOf g x y ≠ ⊤ → ∀ t,
      Real.sqrt (g.inner (geodesicInterpolation g x y t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (geodesicInterpolation g x y) t 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (geodesicInterpolation g x y) t 1)) =
          (riemannianEDistOf g x y).toReal) ∧
    ∃ (ρ : ℝ≥0) (W : Set (ℝ × (M × M))), 0 < ρ ∧ IsOpen W ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
        riemannianEDistOf g x y ≤ (ρ : ℝ≥0∞) → (t, (x, y)) ∈ W) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
        (fun p : ℝ × (M × M) => geodesicInterpolation g p.2.1 p.2.2 p.1) W := by
  by_cases h : Module.finrank ℝ E = 0
  · let : Subsingleton M := subsingleton_of_zero_model h
    have hG : geodesicInterpolation g = fun x _ _ => x := by
      funext x y t
      simp only [geodesicInterpolation, dite_eq_left h]
    rw [hG]
    refine ⟨fun _ _ => rfl, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl, ?_,
      1, univ, zero_lt_one, isOpen_univ, fun _ _ _ _ _ => mem_univ _, ?_⟩
    · intro x y _ t
      have hxy : y = x := Subsingleton.elim _ _
      subst y
      simp only [mfderiv_const, zero_apply, map_zero, Real.sqrt_zero]
      rw [riemannianEDistOf_self, ENNReal.toReal_zero]
    · exact (contMDiff_fst.comp (I' := 𝓘(ℝ, E).prod 𝓘(ℝ, E)) contMDiff_snd).contMDiffOn
  · let : NeZero (Module.finrank ℝ E) := ⟨h⟩
    have hG : geodesicInterpolation g = metricShortGeodesic g := by
      funext x y t
      simp only [geodesicInterpolation, dite_eq_right h]
    rw [hG]
    exact metricShortGeodesic_spec g

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/GeodesicInterpolation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/InterpolationBounds.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

set_option backward.isDefEq.respectTransparency false in



theorem exists_geodesicInterpolation_ambient_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)) (r : EuclideanSpace ℝ (Fin n) → M),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      (∀ x, r (e x) = x) ∧
      ∃ (ρ C : ℝ≥0) (O : Set (ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))),
        let F := fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
          geodesicInterpolation g (r p.2.1) (r p.2.2) p.1
        0 < ρ ∧ IsOpen O ∧
        ContMDiffOn 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
          𝓘(ℝ, E) ∞ F O ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
          riemannianEDistOf g x y ≤ (ρ : ℝ≥0∞) →
            (t, (e x, e y)) ∈ O ∧
            ∀ v : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
              Real.sqrt (g.inner (F (t, (e x, e y)))
                (mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
                  𝓘(ℝ, E) F (t, (e x, e y)) v)
                (mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
                  𝓘(ℝ, E) F (t, (e x, e y)) v)) ≤ C * ‖v‖ := by
  obtain ⟨n, e, r, U, he, _, _, hU, heU, hr, hleft⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  refine ⟨n, e, r, he, hleft, ?_⟩
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton M := subsingleton_of_zero_model hdim
    let q : M := Classical.choice ‹Nonempty M›
    have hconst : geodesicInterpolation g = fun _ _ _ => q := by
      funext x y t
      exact Subsingleton.elim _ _
    refine ⟨1, 0, univ, ?_⟩
    dsimp only
    rw [hconst]
    refine ⟨zero_lt_one, isOpen_univ, contMDiffOn_const, fun _ _ _ _ _ => ⟨mem_univ _, ?_⟩⟩
    intro v
    rw [mfderiv_const]
    change Real.sqrt (g.inner q (0 : E) 0) ≤ 0 * ‖v‖
    simp only [map_zero, Real.sqrt_zero, zero_mul, le_refl]
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
    let hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g :=
      fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
    have hG : geodesicInterpolation g = shortGeodesic g hg := by
      funext x y t
      simp only [geodesicInterpolation, dite_eq_right hdim]
      rfl
    erw [hG]
    exact exists_ambientShortGeodesic_bound g hg he.continuous hU heU hr hleft

omit [Nonempty M] in
theorem riemannianEDistOf_geodesicInterpolation
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x y : M}
    (h : riemannianEDistOf g x y ≠ ⊤) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    riemannianEDistOf g (geodesicInterpolation g x y s) (geodesicInterpolation g x y t) =
      ENNReal.ofReal |s - t| * riemannianEDistOf g x y := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton M := subsingleton_of_zero_model hdim
    have hyx : y = x := Subsingleton.elim y x
    subst hyx
    simp only [geodesicInterpolation, dite_eq_left hdim, riemannianEDistOf_self, mul_zero]
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
    let hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g :=
      fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
    set v : TangentSpace 𝓘(ℝ, E) x := minimizingLog g hg x y with hv
    set γ : ℝ → M := intrinsicGeodesic (I := 𝓘(ℝ, E)) g hg x v with hγ
    set r : ℝ := (riemannianEDistOf g x y).toReal with hr
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hshort (u : ℝ) : geodesicInterpolation g x y u = γ u := by
      have h1 : geodesicInterpolation g x y u = shortGeodesic g hg x y u := by
        simp only [geodesicInterpolation, dite_eq_right hdim]
        rfl
      rw [h1, shortGeodesic_eq_exp, expMapIntrinsic_def, intrinsicGeodesic_smul]
    have hγ0 : γ 0 = x := intrinsicGeodesic_zero (I := 𝓘(ℝ, E)) g hg x v
    have hgeo1 : intrinsicGeodesic (I := 𝓘(ℝ, E)) g hg x v 1 = y := minimizingLog_exp g hg h
    have hnorm : Real.sqrt (g.inner x v v) = r := minimizingLog_norm g hg h
    have hup (u w : ℝ) (huw : u ≤ w) :
        riemannianEDistOf g (γ u) (γ w) ≤ ENNReal.ofReal (r * (w - u)) := by
      have hle := intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hg x v huw
      rw [hnorm] at hle
      exact hle
    have hlow (u w : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (huw : u ≤ w) :
        ENNReal.ofReal (r * (w - u)) ≤ riemannianEDistOf g (γ u) (γ w) := by
      have hAu := intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hg x v
        (s := 0) (t := u) hu.1
      rw [intrinsicGeodesic_zero, hnorm, sub_zero] at hAu
      have hBw := intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hg x v
        (s := w) (t := 1) hw.2
      rw [hgeo1, hnorm] at hBw
      have ht1 : riemannianEDistOf g x y ≤
          riemannianEDistOf g x (γ u) + riemannianEDistOf g (γ u) y :=
        riemannianEDistOf_triangle g x (γ u) y
      have ht2 : riemannianEDistOf g (γ u) y ≤
          riemannianEDistOf g (γ u) (γ w) + riemannianEDistOf g (γ w) y :=
        riemannianEDistOf_triangle g (γ u) (γ w) y
      have hle : riemannianEDistOf g x y ≤ ENNReal.ofReal (r * u) +
          (riemannianEDistOf g (γ u) (γ w) + ENNReal.ofReal (r * (1 - w))) := by
        refine ht1.trans ?_
        refine (add_le_add hAu ?_)
        exact ht2.trans (add_le_add le_rfl hBw)
      rw [← ENNReal.ofReal_toReal h] at hle
      have hadd : ENNReal.ofReal (r * u) +
          (riemannianEDistOf g (γ u) (γ w) + ENNReal.ofReal (r * (1 - w))) =
          riemannianEDistOf g (γ u) (γ w) + ENNReal.ofReal (r * (u + (1 - w))) := by
        rw [mul_add, ENNReal.ofReal_add (mul_nonneg hr0 hu.1) (mul_nonneg hr0 (sub_nonneg.mpr hw.2))]
        ac_rfl
      rw [hadd] at hle
      have hsub := (tsub_le_iff_right).mpr hle
      rw [← ENNReal.ofReal_sub r (mul_nonneg hr0 (by linarith [hu.1, hw.2]))] at hsub
      have harg : r - r * (u + (1 - w)) = r * (w - u) := by ring
      rwa [harg] at hsub
    have hgoal (u w : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
        riemannianEDistOf g (γ u) (γ w) = ENNReal.ofReal |u - w| * riemannianEDistOf g x y := by
      rcases le_total u w with huw | hwu
      · have harg : ENNReal.ofReal (r * (w - u)) = ENNReal.ofReal |u - w| * riemannianEDistOf g x y := by
          rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul (abs_nonneg (u - w))]
          congr 1
          rw [abs_sub_comm (a := u) (b := w), abs_of_nonneg (sub_nonneg.mpr huw)]
          ring
        rw [← harg]
        exact le_antisymm (hup u w huw) (hlow u w hu hw huw)
      · have harg : ENNReal.ofReal (r * (u - w)) = ENNReal.ofReal |u - w| * riemannianEDistOf g x y := by
          rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul (abs_nonneg (u - w))]
          congr 1
          rw [abs_of_nonneg (sub_nonneg.mpr hwu)]
          ring
        have hcomm : riemannianEDistOf g (γ u) (γ w) = riemannianEDistOf g (γ w) (γ u) :=
          riemannianEDistOf_comm g (γ u) (γ w)
        rw [hcomm, ← harg]
        exact le_antisymm (hup w u hwu) (hlow w u hw hu hwu)
    rw [hshort s, hshort t]
    exact hgoal s t hs ht

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/InterpolationBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/InterpolationSpeed.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M] [PreconnectedSpace M]

set_option backward.isDefEq.respectTransparency false in



theorem exists_interpolation_endpoint_speed_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ ρ C : ℝ≥0, 0 < ρ ∧ 0 < C ∧ ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ (γ₀ γ₁ : ℝ → M) (t : ℝ),
        riemannianEDistOf g (γ₀ t) (γ₁ t) ≤ (ρ : ℝ≥0∞) →
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₀ t →
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₁ t →
        riemannianCurveSpeed g (fun s => geodesicInterpolation g (γ₀ s) (γ₁ s) v) t ≤
          C * (riemannianCurveSpeed g γ₀ t + riemannianCurveSpeed g γ₁ t) := by
  obtain ⟨n, e, r, he, hleft, ρ, C, O, hρ, hO, hF, hC⟩ :=
    exists_geodesicInterpolation_ambient_bound g
  obtain ⟨Ce, hCe⟩ := exists_metric_mfderiv_bound g (he.of_le (by simp))
  let F := fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
    geodesicInterpolation g (r p.2.1) (r p.2.2) p.1
  refine ⟨ρ, C * Ce + 1, hρ, by positivity, fun v hv γ₀ γ₁ t hdist h₀ h₁ => ?_⟩
  let B₀ : ℝ → EuclideanSpace ℝ (Fin n) := e ∘ γ₀
  let B₁ : ℝ → EuclideanSpace ℝ (Fin n) := e ∘ γ₁
  let P : ℝ → ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    fun s => (v, (B₀ s, B₁ s))
  have hB₀ : DifferentiableAt ℝ B₀ t :=
    ((he.mdifferentiableAt (by simp)).comp t h₀).differentiableAt
  have hB₁ : DifferentiableAt ℝ B₁ t :=
    ((he.mdifferentiableAt (by simp)).comp t h₁).differentiableAt
  have hP : DifferentiableAt ℝ P t := (differentiableAt_const v).prodMk (hB₀.prodMk hB₁)
  have hder : deriv P t = (0, (deriv B₀ t, deriv B₁ t)) :=
    (hasDerivAt_const t v |>.prodMk (hB₀.hasDerivAt.prodMk hB₁.hasDerivAt)).deriv
  have h₀der : deriv B₀ t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (γ₀ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₀ t 1) := by
    have h := mfderiv_comp t (he.mdifferentiableAt (by simp)) h₀
    rw [mfderiv_eq_fderiv] at h
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (γ₀ t))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
  have h₁der : deriv B₁ t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (γ₁ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₁ t 1) := by
    have h := mfderiv_comp t (he.mdifferentiableAt (by simp)) h₁
    rw [mfderiv_eq_fderiv] at h
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (γ₁ t))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
  have hb₀ : ‖deriv B₀ t‖ ≤ Ce * riemannianCurveSpeed g γ₀ t := by
    rw [h₀der]
    exact hCe _ _
  have hb₁ : ‖deriv B₁ t‖ ≤ Ce * riemannianCurveSpeed g γ₁ t := by
    rw [h₁der]
    exact hCe _ _
  have hnorm : ‖deriv P t‖ ≤ Ce * (riemannianCurveSpeed g γ₀ t + riemannianCurveSpeed g γ₁ t) := by
    rw [hder, Prod.norm_def, norm_zero, Prod.norm_def, max_eq_right (le_max_of_le_left (norm_nonneg _))]
    apply max_le
    · exact hb₀.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (riemannianCurveSpeed_nonneg g γ₁ t)) Ce.coe_nonneg)
    · exact hb₁.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (riemannianCurveSpeed_nonneg g γ₀ t)) Ce.coe_nonneg)
  obtain ⟨hpO, hbound⟩ := hC v hv (γ₀ t) (γ₁ t) hdist
  have hdf : MDifferentiableAt 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, E) F (P t) :=
    ((hF _ hpO).contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt (by simp)
  have heq : F ∘ P = fun s => geodesicInterpolation g (γ₀ s) (γ₁ s) v := by
    funext s
    simp only [F, P, B₀, B₁, Function.comp_apply, hleft]
  rw [← heq, riemannianCurveSpeed_comp g hdf hP]
  calc
    _ ≤ C * ‖deriv P t‖ := hbound _
    _ ≤ C * (Ce * (riemannianCurveSpeed g γ₀ t + riemannianCurveSpeed g γ₁ t)) :=
      mul_le_mul_of_nonneg_left hnorm C.coe_nonneg
    _ ≤ (C * Ce + 1 : ℝ≥0) * (riemannianCurveSpeed g γ₀ t + riemannianCurveSpeed g γ₁ t) := by
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (add_nonneg (riemannianCurveSpeed_nonneg g γ₀ t) (riemannianCurveSpeed_nonneg g γ₁ t))

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/InterpolationSpeed.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/CoordinateSpeeds.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in


theorem riemannianCurveSpeed_affine_line (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {z : ℂ} (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z)
    (w : ℂ) (a : ℝ) :
    riemannianCurveSpeed g (fun t => u (z + (t - a) • w)) a =
      Real.sqrt (g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z w)) := by
  have hδ : HasDerivAt (fun t : ℝ => z + (t - a) • w) w a := by
    simpa only [sub_zero, one_smul, zero_add, Pi.add_apply, id_eq] using!
      (hasDerivAt_const a z).add (((hasDerivAt_id a).sub_const a).smul_const w)
  have hu' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (z + (a - a) • w) := by
    simpa only [sub_self, zero_smul, add_zero] using hu
  have hs := riemannianCurveSpeed_comp g (r := u) (v := fun t : ℝ => z + (t - a) • w)
      (t := a) hu' hδ.differentiableAt
  erw [hδ.deriv, sub_self, zero_smul, add_zero] at hs
  exact hs




theorem riemannianAreaDensity_le_coordinate_speeds
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℂ → M) (z : ℂ) (a b : ℝ) :
    riemannianAreaDensity g u z ≤
      riemannianCurveSpeed g (fun t => u (z + (t - a) • (1 : ℂ))) a *
      riemannianCurveSpeed g (fun t => u (z + (t - b) • Complex.I)) b := by
  by_cases hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z
  · rw [riemannianCurveSpeed_affine_line g hu, riemannianCurveSpeed_affine_line g hu]
    exact tangentTwoJacobian_le g _ _
  · rw [riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt g hu]
    exact mul_nonneg (riemannianCurveSpeed_nonneg g _ _) (riemannianCurveSpeed_nonneg g _ _)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/CoordinateSpeeds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/GeodesicStrip.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]



def geodesicStrip (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ₀ γ₁ : ℝ → M) (z : ℂ) : M :=
  geodesicInterpolation g (γ₀ z.im) (γ₁ z.im) z.re

theorem geodesicStrip_horizontal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : ℝ → M) (z : ℂ) (t : ℝ) :
    geodesicStrip g γ₀ γ₁ (z + (t - z.re) • (1 : ℂ)) =
      geodesicInterpolation g (γ₀ z.im) (γ₁ z.im) t := by
  have hre : (z + (t - z.re) • (1 : ℂ)).re = t := by
    simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
    ring
  have him : (z + (t - z.re) • (1 : ℂ)).im = z.im := by
    simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, add_zero]
  simp only [geodesicStrip, hre, him]

theorem geodesicStrip_vertical (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : ℝ → M) (z : ℂ) (t : ℝ) :
    geodesicStrip g γ₀ γ₁ (z + (t - z.im) • Complex.I) =
      geodesicInterpolation g (γ₀ t) (γ₁ t) z.re := by
  have hre : (z + (t - z.im) • Complex.I).re = z.re := by
    simp only [Complex.add_re, Complex.smul_re, Complex.I_re, smul_eq_mul, mul_zero, add_zero]
  have him : (z + (t - z.im) • Complex.I).im = t := by
    simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
    ring
  simp only [geodesicStrip, hre, him]



theorem exists_geodesicStrip_density_bound [Nonempty M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ ρ C : ℝ≥0, 0 < ρ ∧ 0 < C ∧ ∀ (γ₀ γ₁ : ℝ → M) (z : ℂ),
      z.re ∈ Icc (0 : ℝ) 1 →
      riemannianEDistOf g (γ₀ z.im) (γ₁ z.im) ≤ (ρ : ℝ≥0∞) →
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₀ z.im →
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₁ z.im →
      riemannianAreaDensity g (geodesicStrip g γ₀ γ₁) z ≤
        C * (riemannianEDistOf g (γ₀ z.im) (γ₁ z.im)).toReal *
          (riemannianCurveSpeed g γ₀ z.im + riemannianCurveSpeed g γ₁ z.im) := by
  obtain ⟨ρ, C, hρ, hC, hspeed⟩ := exists_interpolation_endpoint_speed_bound g
  refine ⟨ρ, C, hρ, hC, fun γ₀ γ₁ z hz hd h₀ h₁ => ?_⟩
  have h := riemannianAreaDensity_le_coordinate_speeds g (geodesicStrip g γ₀ γ₁) z z.re z.im
  have hhor : (fun t => geodesicStrip g γ₀ γ₁ (z + (t - z.re) • (1 : ℂ))) =
      geodesicInterpolation g (γ₀ z.im) (γ₁ z.im) := by
    funext t
    exact geodesicStrip_horizontal g γ₀ γ₁ z t
  have hver : (fun t => geodesicStrip g γ₀ γ₁ (z + (t - z.im) • Complex.I)) =
      fun t => geodesicInterpolation g (γ₀ t) (γ₁ t) z.re := by
    funext t
    exact geodesicStrip_vertical g γ₀ γ₁ z t
  rw [hhor, hver] at h
  have hfin : riemannianEDistOf g (γ₀ z.im) (γ₁ z.im) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hd
  have hs : riemannianCurveSpeed g (geodesicInterpolation g (γ₀ z.im) (γ₁ z.im)) z.re =
      (riemannianEDistOf g (γ₀ z.im) (γ₁ z.im)).toReal :=
    (geodesicInterpolation_spec g).2.2.2.1 _ _ hfin z.re
  rw [hs] at h
  apply h.trans
  calc
    _ ≤ (riemannianEDistOf g (γ₀ z.im) (γ₁ z.im)).toReal *
        (C * (riemannianCurveSpeed g γ₀ z.im + riemannianCurveSpeed g γ₁ z.im)) :=
      mul_le_mul_of_nonneg_left (hspeed z.re hz γ₀ γ₁ z.im hd h₀ h₁) ENNReal.toReal_nonneg
    _ = _ := by ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/GeodesicStrip.lean ======
