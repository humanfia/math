-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Soul/DistanceLevelProduct.lean, DifferentialGeometry/Geometry/Comparison/Soul/NearestPointAngles.lean, DifferentialGeometry/Geometry/Comparison/Soul/SmoothFlowCrossing.lean, DifferentialGeometry/Geometry/Comparison/Soul/NormalTubeInjectivity.lean, DifferentialGeometry/Geometry/Comparison/Soul/NormalTube.lean, DifferentialGeometry/Geometry/Comparison/Soul/NormalFlowGluing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Soul.DistanceEscape
import Submission.DG.Geometry.Comparison.Soul.SoulExists
import Submission.DG.Geometry.Comparison.Toponogov.CompleteHinge
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Submission.DG.Geometry.Comparison.Soul.NormalExponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Submission.DG.Geometry.Comparison.Soul.NormalBundleCompactness
import Mathlib.Geometry.Manifold.Algebra.LieGroup

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/DistanceLevelProduct.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Function Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Topology

section LevelProduct

variable {X : Type*} [TopologicalSpace X]

private theorem level_strict_shift
    (ϕ : Flow ℝ X) (f : X → ℝ) (R : ℝ)
    (hinc : ∀ x : X, R ≤ f x → ∀ t : ℝ, 0 < t → f x < f (ϕ t x))
    (x : X) (a z : ℝ) (haz : a < z) (ha : R ≤ f (ϕ a x)) :
    f (ϕ a x) < f (ϕ z x) := by
  have hh := hinc (ϕ a x) ha (z - a) (sub_pos.mpr haz)
  rwa [← ϕ.map_add, sub_add_cancel] at hh

private theorem level_le_shift
    (ϕ : Flow ℝ X) (f : X → ℝ) (R : ℝ)
    (hinc : ∀ x : X, R ≤ f x → ∀ t : ℝ, 0 < t → f x < f (ϕ t x))
    (x : X) (a z : ℝ) (haz : a ≤ z) (ha : R ≤ f (ϕ a x)) :
    f (ϕ a x) ≤ f (ϕ z x) := by
  rcases lt_or_eq_of_le haz with haz | rfl
  · exact (level_strict_shift ϕ f R hinc x a z haz ha).le
  · exact le_rfl

theorem existsUnique_levelTime_of_annular_growth
    (ϕ : Flow ℝ X) (f : X → ℝ) (hf : Continuous f) (R : ℝ)
    (hinc : ∀ x : X, R ≤ f x → ∀ t : ℝ, 0 < t → f x < f (ϕ t x))
    (hann : ∀ U : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (x : X) (a z : ℝ), a ≤ z →
      (∀ t ∈ Ioc a z, R ≤ f (ϕ t x) ∧ f (ϕ t x) ≤ U) →
      c * (z - a) ≤ f (ϕ z x) - f (ϕ a x))
    (x : X) (hx : R ≤ f x) (r : ℝ) (hr : R ≤ r) :
    ∃! t : ℝ, f (ϕ t x) = r := by
  obtain ⟨c, hc, hg⟩ := hann (max (f x) r)
  let A : ℝ := (|f x - r| + 1) / c
  have hA : 0 < A := div_pos (by positivity) hc
  have hcA : c * A = |f x - r| + 1 := by dsimp only [A]; field_simp
  have hright : r ≤ f (ϕ A x) := by
    by_contra h
    have hlt : f (ϕ A x) < r := lt_of_not_ge h
    have hh := hg x 0 A hA.le (by
      intro t ht
      have htR : R ≤ f (ϕ t x) := hx.trans (hinc x hx t ht.1).le
      have htA := level_le_shift ϕ f R hinc x t A ht.2 htR
      exact ⟨htR, htA.trans (hlt.le.trans (le_max_right _ _))⟩)
    rw [sub_zero, ϕ.map_zero_apply, hcA] at hh
    have hrightabs := neg_abs_le (f x - r)
    linarith only [hh, hlt, hrightabs]
  have hleft : f (ϕ (-A) x) ≤ r := by
    by_contra h
    have hgt : r < f (ϕ (-A) x) := lt_of_not_ge h
    have hleftR : R ≤ f (ϕ (-A) x) := hr.trans hgt.le
    have hh := hg x (-A) 0 (by linarith) (by
      intro t ht
      have htR : R ≤ f (ϕ t x) := hleftR.trans
        (level_strict_shift ϕ f R hinc x (-A) t ht.1 hleftR).le
      have ht0 := level_le_shift ϕ f R hinc x t 0 ht.2 htR
      rw [ϕ.map_zero_apply] at ht0
      exact ⟨htR, ht0.trans (le_max_left _ _)⟩)
    rw [zero_sub, neg_neg, ϕ.map_zero_apply, hcA] at hh
    have hleftabs := le_abs_self (f x - r)
    linarith only [hh, hgt, hleftabs]
  have hcont : Continuous (fun t : ℝ => f (ϕ t x)) :=
    hf.comp (ϕ.continuous continuous_id continuous_const)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -A ≤ A)
    hcont.continuousOn ⟨hleft, hright⟩
  change f (ϕ t x) = r at ht
  refine ⟨t, ht, ?_⟩
  intro u hu
  rcases lt_trichotomy u t with hut | hut | htu
  · have hh := level_strict_shift ϕ f R hinc x u t hut (hu.symm ▸ hr)
    rw [hu, ht] at hh
    exact (lt_irrefl r hh).elim
  · exact hut
  · have hh := level_strict_shift ϕ f R hinc x t u htu (ht.symm ▸ hr)
    rw [hu, ht] at hh
    exact (lt_irrefl r hh).elim

theorem exists_levelProduct_of_annular_growth
    (ϕ : Flow ℝ X) (f : X → ℝ) (hf : Continuous f) (R : ℝ)
    (hinc : ∀ x : X, R ≤ f x → ∀ t : ℝ, 0 < t → f x < f (ϕ t x))
    (hann : ∀ U : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (x : X) (a z : ℝ), a ≤ z →
      (∀ t ∈ Ioc a z, R ≤ f (ϕ t x) ∧ f (ϕ t x) ≤ U) →
      c * (z - a) ≤ f (ϕ z x) - f (ϕ a x))
    (s : ℝ) (hs : R ≤ s) (T : Set ℝ) (hT : ∀ r ∈ T, R ≤ r) :
    ∃ e : {x : X | f x ∈ T} ≃ₜ {x : X | f x = s} × T,
      (∀ x, (e x).2.1 = f x.1) ∧
      ∀ (x : {x : X | f x = s}) (hsT : s ∈ T), (e.symm (x, ⟨s, hsT⟩)).1 = x.1 := by
  classical
  have hunique (x : X) (r : ℝ) (hr : R ≤ r) (a z : ℝ)
      (ha : f (ϕ a x) = r) (hz : f (ϕ z x) = r) : a = z := by
    rcases lt_trichotomy a z with haz | haz | hza
    · have hh := level_strict_shift ϕ f R hinc x a z haz (ha.symm ▸ hr)
      rw [ha, hz] at hh
      exact (lt_irrefl r hh).elim
    · exact haz
    · have hh := level_strict_shift ϕ f R hinc x z a hza (hz.symm ▸ hr)
      rw [ha, hz] at hh
      exact (lt_irrefl r hh).elim
  have hexists (x : {x : X | R ≤ f x}) (r : {r : ℝ | R ≤ r}) :
      ∃ t : ℝ, f (ϕ t x.1) = r.1 :=
    (existsUnique_levelTime_of_annular_growth ϕ f hf R hinc hann x.1 x.2 r.1 r.2).exists
  choose τ hτ using hexists
  have hbefore (x : {x : X | R ≤ f x}) (r : {r : ℝ | R ≤ r}) (a : ℝ)
      (ha : a < τ x r) : f (ϕ a x.1) < r.1 := by
    by_contra h
    have hge := le_of_not_gt h
    have hh := level_strict_shift ϕ f R hinc x.1 a (τ x r) ha (r.2.trans hge)
    rw [hτ] at hh
    exact (not_lt_of_ge hge) hh
  have hafter (x : {x : X | R ≤ f x}) (r : {r : ℝ | R ≤ r}) (z : ℝ)
      (hz : τ x r < z) : r.1 < f (ϕ z x.1) := by
    have hh := level_strict_shift ϕ f R hinc x.1 (τ x r) z hz ((hτ x r).symm ▸ r.2)
    rwa [hτ] at hh
  have hτc : Continuous (fun z : {x : X | R ≤ f x} × {r : ℝ | R ≤ r} => τ z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hdiff : Continuous (fun w : {x : X | R ≤ f x} × {r : ℝ | R ≤ r} =>
          w.2.1 - f (ϕ a w.1.1)) :=
        (continuous_subtype_val.comp continuous_snd).sub
          (hf.comp (ϕ.continuous continuous_const (continuous_subtype_val.comp continuous_fst)))
      have hpos := hdiff.continuousAt.eventually
        (lt_mem_nhds (sub_pos.mpr (hbefore z.1 z.2 a ha)))
      filter_upwards [hpos] with w hw
      by_contra h
      have hh := level_le_shift ϕ f R hinc w.1.1 (τ w.1 w.2) a (le_of_not_gt h)
        ((hτ w.1 w.2).symm ▸ w.2.2)
      rw [hτ] at hh
      linarith only [hw, hh]
    · intro z' hz'
      have hdiff : Continuous (fun w : {x : X | R ≤ f x} × {r : ℝ | R ≤ r} =>
          f (ϕ z' w.1.1) - w.2.1) :=
        (hf.comp (ϕ.continuous continuous_const (continuous_subtype_val.comp continuous_fst))).sub
          (continuous_subtype_val.comp continuous_snd)
      have hpos := hdiff.continuousAt.eventually
        (lt_mem_nhds (sub_pos.mpr (hafter z.1 z.2 z' hz')))
      filter_upwards [hpos] with w hw
      by_contra h
      have hw' : w.2.1 < f (ϕ z' w.1.1) := by linarith only [hw]
      have hh := level_le_shift ϕ f R hinc w.1.1 z' (τ w.1 w.2) (le_of_not_gt h)
        (w.2.2.trans hw'.le)
      rw [hτ] at hh
      exact (not_lt_of_ge hh) hw'
  let P : {x : X | R ≤ f x} → {r : ℝ | R ≤ r} → {x : X | R ≤ f x} :=
    fun x r => ⟨ϕ (τ x r) x.1, by change R ≤ f (ϕ (τ x r) x.1); rw [hτ]; exact r.2⟩
  have hPc : Continuous (fun z : {x : X | R ≤ f x} × {r : ℝ | R ≤ r} => P z.1 z.2) :=
    (ϕ.continuous hτc (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hPval (x) (r) : f (P x r).1 = r.1 := hτ x r
  have hPself (x : {x : X | R ≤ f x}) : P x ⟨f x.1, x.2⟩ = x := by
    apply Subtype.ext
    have hh := hunique x.1 (f x.1) x.2 (τ x ⟨f x.1, x.2⟩) 0
      (hτ _ _) (by rw [ϕ.map_zero_apply])
    change ϕ (τ x ⟨f x.1, x.2⟩) x.1 = x.1
    rw [hh, ϕ.map_zero_apply]
  have hPcomp (x) (r u) : P (P x r) u = P x u := by
    apply Subtype.ext
    change ϕ (τ (P x r) u) (ϕ (τ x r) x.1) = ϕ (τ x u) x.1
    rw [← ϕ.map_add]
    congr 1
    apply hunique x.1 u.1 u.2
    · rw [ϕ.map_add]
      exact hτ (P x r) u
    · exact hτ x u
  let qs : {r : ℝ | R ≤ r} := ⟨s, hs⟩
  let A : {x : X | f x ∈ T} → {x : X | R ≤ f x} := fun x => ⟨x.1, hT _ x.2⟩
  let B : {x : X | f x = s} → {x : X | R ≤ f x} :=
    fun x => ⟨x.1, by change R ≤ f x.1; rw [x.2]; exact hs⟩
  let C : T → {r : ℝ | R ≤ r} := fun r => ⟨r.1, hT _ r.2⟩
  have hAc : Continuous A := continuous_subtype_val.subtype_mk _
  have hBc : Continuous B := continuous_subtype_val.subtype_mk _
  have hCc : Continuous C := continuous_subtype_val.subtype_mk _
  let e : {x : X | f x ∈ T} ≃ₜ {x : X | f x = s} × T := {
    toFun := fun x => (⟨(P (A x) qs).1, hPval _ _⟩, ⟨f x.1, x.2⟩)
    invFun := fun z => ⟨(P (B z.1) (C z.2)).1, by
      change f (P (B z.1) (C z.2)).1 ∈ T
      rw [hPval]
      exact z.2.2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change (P (P (A x) qs) ⟨f (A x).1, (A x).2⟩).1 = x.1
      rw [hPcomp, hPself]
    right_inv := by
      intro z
      apply Prod.ext
      · apply Subtype.ext
        change (P (P (B z.1) (C z.2)) qs).1 = z.1.1
        rw [hPcomp]
        have hqs : qs = ⟨f (B z.1).1, (B z.1).2⟩ := Subtype.ext z.1.2.symm
        rw [hqs, hPself]
      · apply Subtype.ext
        exact hPval _ _
    continuous_toFun :=
      ((continuous_subtype_val.comp (hPc.comp (hAc.prodMk continuous_const))).subtype_mk _).prodMk
        ((hf.comp continuous_subtype_val).subtype_mk _)
    continuous_invFun :=
      (continuous_subtype_val.comp (hPc.comp
        ((hBc.comp continuous_fst).prodMk (hCc.comp continuous_snd)))).subtype_mk (fun z => by
          change f (P (B z.1) (C z.2)).1 ∈ T
          rw [hPval]
          exact z.2.2) }
  refine ⟨e, fun _ => rfl, ?_⟩
  intro x hsT
  change (P (B x) (C ⟨s, hsT⟩)).1 = x.1
  have hcs : C ⟨s, hsT⟩ = ⟨f (B x).1, (B x).2⟩ := Subtype.ext x.2.symm
  rw [hcs, hPself]

end LevelProduct

section Riemannian

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem infDist_flow_growth_data
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {S : Set M} (hS : IsCompact S) (hSne : S.Nonempty)
    (V : (x : M) → TangentSpace I x)
    (hV : Continuous (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (ϕ : Flow ℝ M) (hϕ : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V)
    {b : ℝ} (hb : 0 < b)
    (hout : ∀ q : M, b ≤ Metric.infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
      intrinsicGeodesic g hEnorm q u (Metric.infDist q S) ∈ S → g.inner q (V q) u < 0) :
    (∀ q : M, b ≤ Metric.infDist q S → ∀ t : ℝ, 0 < t →
      Metric.infDist q S < Metric.infDist (ϕ t q) S) ∧
    (∀ R : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (q : M) (a z : ℝ), a ≤ z →
      (∀ t ∈ Ioc a z, b ≤ Metric.infDist (ϕ t q) S ∧ Metric.infDist (ϕ t q) S ≤ R) →
      c * (z - a) ≤ Metric.infDist (ϕ z q) S - Metric.infDist (ϕ a q) S) := by
  constructor
  · intro q hq t ht
    have hstart : b ≤ Metric.infDist (ϕ 0 q) S := by rwa [ϕ.map_zero_apply]
    have hm := infDist_strictMonoOn_of_outward_integralCurve g hEnorm hS hSne V hV (hϕ q)
      hb hout hstart
    have hh := hm (by change (0 : ℝ) ≤ 0; exact le_rfl) ht.le ht
    simpa only [ϕ.map_zero_apply] using hh
  · intro R
    obtain ⟨c, hc, hg⟩ := exists_infDist_annulus_growth_rate g hEnorm hS hSne V hV hb hout R
    exact ⟨c, hc, fun q a z haz hann => hg (fun t => ϕ t q) (hϕ q) a z haz hann⟩

theorem existsUnique_infDist_levelTime
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {S : Set M} (hS : IsCompact S) (hSne : S.Nonempty)
    (V : (x : M) → TangentSpace I x)
    (hV : Continuous (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (ϕ : Flow ℝ M) (hϕ : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V)
    {b : ℝ} (hb : 0 < b)
    (hout : ∀ q : M, b ≤ Metric.infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
      intrinsicGeodesic g hEnorm q u (Metric.infDist q S) ∈ S → g.inner q (V q) u < 0)
    (q : M) (hq : b ≤ Metric.infDist q S) (r : ℝ) (hr : b ≤ r) :
    ∃! t : ℝ, Metric.infDist (ϕ t q) S = r := by
  obtain ⟨hinc, hann⟩ := infDist_flow_growth_data g hEnorm hS hSne V hV ϕ hϕ hb hout
  exact existsUnique_levelTime_of_annular_growth ϕ (fun q => Metric.infDist q S)
    (Metric.continuous_infDist_pt S) b hinc hann q hq r hr

theorem exists_nonpos_infDist_levelTime
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {S : Set M} (hS : IsCompact S) (hSne : S.Nonempty)
    (V : (x : M) → TangentSpace I x)
    (hV : Continuous (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (ϕ : Flow ℝ M) (hϕ : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V)
    {b : ℝ} (hb : 0 < b)
    (hout : ∀ q : M, b ≤ Metric.infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
      intrinsicGeodesic g hEnorm q u (Metric.infDist q S) ∈ S → g.inner q (V q) u < 0)
    (q : M) (hq : b ≤ Metric.infDist q S) (r : ℝ) (hr : b ≤ r) (hrq : r ≤ Metric.infDist q S) :
    ∃ t : ℝ, t ≤ 0 ∧ Metric.infDist (ϕ t q) S = r ∧
      ∀ z : ℝ, Metric.infDist (ϕ z q) S = r → z = t := by
  obtain ⟨t, ht, hunique⟩ := existsUnique_infDist_levelTime g hEnorm hS hSne V hV ϕ hϕ hb hout q hq r hr
  refine ⟨t, ?_, ht, hunique⟩
  by_contra h
  have hinc := (infDist_flow_growth_data g hEnorm hS hSne V hV ϕ hϕ hb hout).1
  have hh := hinc q hq t (lt_of_not_ge h)
  rw [ht] at hh
  exact (not_lt_of_ge hrq) hh

theorem exists_infDist_levelProduct_of_flow
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {S : Set M} (hS : IsCompact S) (hSne : S.Nonempty)
    (V : (x : M) → TangentSpace I x)
    (hV : Continuous (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (ϕ : Flow ℝ M) (hϕ : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V)
    {b : ℝ} (hb : 0 < b)
    (hout : ∀ q : M, b ≤ Metric.infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
      intrinsicGeodesic g hEnorm q u (Metric.infDist q S) ∈ S → g.inner q (V q) u < 0)
    (s : ℝ) (hs : b ≤ s) (T : Set ℝ) (hT : ∀ r ∈ T, b ≤ r) :
    ∃ e : {q : M | Metric.infDist q S ∈ T} ≃ₜ {q : M | Metric.infDist q S = s} × T,
      (∀ q, (e q).2.1 = Metric.infDist q.1 S) ∧
      ∀ (q : {q : M | Metric.infDist q S = s}) (hsT : s ∈ T),
        (e.symm (q, ⟨s, hsT⟩)).1 = q.1 := by
  obtain ⟨hinc, hann⟩ := infDist_flow_growth_data g hEnorm hS hSne V hV ϕ hϕ hb hout
  exact exists_levelProduct_of_annular_growth ϕ (fun q => Metric.infDist q S)
    (Metric.continuous_infDist_pt S) b hinc hann s hs T hT

theorem exists_infDist_exteriorProduct
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {S : Set M} (hS : IsCompact S) (hSne : S.Nonempty)
    (V : Cₛ^∞⟮I; E, TangentSpace I⟯) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ q, g.inner q (V q) (V q) ≤ C ^ 2) {b : ℝ} (hb : 0 < b)
    (hout : ∀ q : M, b ≤ Metric.infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
      intrinsicGeodesic g hEnorm q u (Metric.infDist q S) ∈ S → g.inner q (V q) u < 0) :
    ∃ e : {q : M | b ≤ Metric.infDist q S} ≃ₜ {q : M | Metric.infDist q S = b} × Ici b,
      (∀ q, (e q).2.1 = Metric.infDist q.1 S) ∧
      ∀ q : {q : M | Metric.infDist q S = b},
        (e.symm (q, ⟨b, by change b ≤ b; exact le_rfl⟩)).1 = q.1 := by
  have hcomplete := exists_globalIntegralCurve_of_bounded g hEnorm V C hC hbound
  let ϕ : Flow ℝ M := completeFieldFlow V hcomplete
  have hϕ : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V := fun q => curveAt_integralCurve V hcomplete q
  obtain ⟨e, hheight, hbase⟩ := exists_infDist_levelProduct_of_flow g hEnorm hS hSne V
    V.contMDiff.continuous ϕ hϕ hb hout b le_rfl (Ici b) (fun _ hr => hr)
  exact ⟨e, hheight, fun q => hbase q (by change b ≤ b; exact le_rfl)⟩

end Riemannian

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/DistanceLevelProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/NearestPointAngles.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem metricDistance (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]

private theorem acute_hinge_distance_lt {d l b c : ℝ} (hd : 0 ≤ d) (hl : 0 < l)
    (hb : 0 < b) (hsmall : b < 2 * l * c)
    (hhinge : d ^ 2 ≤ l ^ 2 + b ^ 2 - 2 * l * b * c) : d < l := by
  have hprod := mul_pos hb (sub_pos.2 hsmall)
  nlinarith only [hhinge, hprod, hd, hl]

omit [T2Space (TangentBundle I M)] in
private theorem nearest_inner_nonpos
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {S : Set M} {p q : M} {u v : TangentSpace I p} {l : ℝ}
    (hl : 0 < l) (hu : g.inner p u u = 1) (hv : g.inner p v v = 1)
    (hend : intrinsicGeodesic g hEnorm p u l = q) (hmin : dist p q = l)
    (hnearest : Metric.infDist q S = l)
    (hvS : ∀ᶠ t in 𝓝[>] (0 : ℝ), intrinsicGeodesic g hEnorm p v t ∈ S) :
    g.inner p u v ≤ 0 := by
  by_contra h
  have hpos : 0 < g.inner p u v := lt_of_not_ge h
  have hthr : 0 < 2 * l * g.inner p u v := by positivity
  obtain ⟨b, hbS, hb⟩ := (hvS.and (Ioo_mem_nhdsGT hthr)).exists
  have hmin' : (riemannianEDist I p (intrinsicGeodesic g hEnorm p u l)).toReal = l := by
    rw [metricDistance, hend, hmin]
  have hh := complete_hinge_sq g hEnorm hsec p u v l b hl hb.1 hu hv hmin'
  rw [metricDistance, hend] at hh
  have hlt := acute_hinge_distance_lt dist_nonneg hl hb.1 hb.2 hh
  have hle : l ≤ dist q (intrinsicGeodesic g hEnorm p v b) := by
    rw [← hnearest]
    exact Metric.infDist_le_dist_of_mem hbS
  exact (not_lt_of_ge hle) hlt

theorem nearest_geodesic_inner_eq_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {S : Set M} (hSconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅)
    {p q : M} (hp : p ∈ S) {u : TangentSpace I p} {l : ℝ} (hl : 0 < l)
    (hu : g.inner p u u = 1) (hend : intrinsicGeodesic g hEnorm p u l = q)
    (hmin : dist p q = l) (hnearest : Metric.infDist q S = l)
    {w : TangentSpace I p} (hw : w ∈ sliceTangent I S p) : g.inner p u w = 0 := by
  by_cases hw0 : w = 0
  · rw [hw0, map_zero]
  let r := Real.sqrt (g.inner p w w)
  have hr : 0 < r := Real.sqrt_pos.2 (g.pos p w hw0)
  let v := r⁻¹ • w
  have hv : g.inner p v v = 1 := by
    rw [gInner_smul_self (I := I) g p r⁻¹ w,
      ← Real.sq_sqrt (gInner_self_nonneg (I := I) g p w), inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  have hvT : v ∈ sliceTangent I S p := (sliceTangent I S p).smul_mem r⁻¹ hw
  have hinner (z : TangentSpace I p) (hz : z ∈ sliceTangent I S p) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), intrinsicGeodesic g hEnorm p z t ∈ S := by
    have hzI := (isInnerDirection_iff_mem_sliceTangent_of_relBoundary_eq_empty
      hEnorm hSconv hB hp).2 hz
    have hzN := isInnerDirection_iff.mp hzI
    exact hzN.mono (fun _ ht => maxSliceLocus_subset ht)
  have hle := nearest_inner_nonpos g hEnorm hsec hl hu hv hend hmin hnearest (hinner v hvT)
  have hvneg : g.inner p (-v) (-v) = 1 := by
    simpa only [map_neg, neg_apply, neg_neg] using hv
  have hneg := nearest_inner_nonpos g hEnorm hsec hl hu hvneg hend hmin hnearest
    (hinner (-v) ((sliceTangent I S p).neg_mem hvT))
  rw [(g.inner p u).map_neg] at hneg
  have heq : g.inner p u v = 0 := le_antisymm hle (neg_nonpos.1 hneg)
  change g.inner p u (r⁻¹ • w) = 0 at heq
  rw [(g.inner p u).map_smul, smul_eq_mul] at heq
  exact (mul_eq_zero.mp heq).resolve_left (inv_ne_zero hr.ne')

theorem exists_minimizing_normal_exp
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {S : Set M} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hSconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅) (q : M) :
    ∃ p ∈ S, ∃ v : TangentSpace I p, expMapIntrinsic g hEnorm p v = q ∧
      g.inner p v v = (Metric.infDist q S) ^ 2 ∧
      ∀ w ∈ sliceTangent I S p, g.inner p v w = 0 := by
  by_cases hq : q ∈ S
  · refine ⟨q, hq, 0, ?_, ?_, ?_⟩
    · exact expMapIntrinsic_zero g hEnorm q
    · simp only [map_zero, Metric.infDist_zero_of_mem hq, zero_pow (by decide : 2 ≠ 0)]
    · intro w _
      rw [map_zero, zero_apply]
  have hd : 0 < Metric.infDist q S := (hScomp.isClosed.notMem_iff_infDist_pos hSne).1 hq
  obtain ⟨p, hp, hdist⟩ := hScomp.exists_infDist_eq_dist hSne q
  have hpq : dist p q = Metric.infDist q S := by rw [dist_comm, hdist]
  obtain ⟨u, hu, hend⟩ := soul_unit_minimizing_initial g hEnorm p q (hpq.symm ▸ hd)
  have hend' : intrinsicGeodesic g hEnorm p u (Metric.infDist q S) = q := by
    rwa [hpq] at hend
  refine ⟨p, hp, Metric.infDist q S • u, ?_, ?_, ?_⟩
  · simpa only [expMapIntrinsic_def, intrinsicGeodesic_smul] using hend'
  · rw [gInner_smul_self (I := I), hu, mul_one]
  · intro w hw
    have hnormal := nearest_geodesic_inner_eq_zero g hEnorm hsec hSconv hB hp hd hu hend' hpq rfl hw
    rw [map_smul, _root_.smul_apply, smul_eq_mul, hnormal, mul_zero]

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/NearestPointAngles.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SmoothFlowCrossing.lean ======
section


set_option autoImplicit false
noncomputable section

open Filter Function Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Topology

section ScalarInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scalar_linear_decompose (D : E × ℝ →L[ℝ] ℝ) (z : E × ℝ) :
    D z = D (z.1, 0) + z.2 * D (0, 1) := by
  have hs : D ((0 : E), z.2) = z.2 * D (0, 1) := by
    simpa using D.map_smul z.2 ((0 : E), (1 : ℝ))
  calc
    D z = D ((z.1, 0) + ((0 : E), z.2)) := by congr 1; ext <;> simp
    _ = D (z.1, 0) + D (0, z.2) := D.map_add _ _
    _ = D (z.1, 0) + z.2 * D (0, 1) := by rw [hs]

private def scalarGraphEquiv (D : E × ℝ →L[ℝ] ℝ) (hD : D (0, 1) ≠ 0) :
    (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun z := (z.1, D z)
  invFun z := (z.1, (z.2 - D (z.1, 0)) / D (0, 1))
  left_inv z := by
    apply Prod.ext
    · rfl
    · change (D z - D (z.1, 0)) / D (0, 1) = z.2
      rw [scalar_linear_decompose D z, add_sub_cancel_left, mul_div_cancel_right₀ _ hD]
  right_inv z := by
    apply Prod.ext
    · rfl
    · change D (z.1, (z.2 - D (z.1, 0)) / D (0, 1)) = z.2
      rw [scalar_linear_decompose]
      dsimp only
      rw [div_mul_cancel₀ _ hD]
      ring
  map_add' z w := Prod.ext rfl (D.map_add z w)
  map_smul' r z := Prod.ext rfl (D.map_smul r z)
  continuous_toFun := continuous_fst.prodMk D.continuous
  continuous_invFun := continuous_fst.prodMk
    ((continuous_snd.sub (D.continuous.comp
      (continuous_fst.prodMk continuous_const))).div_const _)

variable [CompleteSpace E]

private theorem exists_smooth_scalar_root
    {F : E × ℝ → ℝ} {U : Set (E × ℝ)} (hU : IsOpen U) {u : E × ℝ} (hu : u ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) {a : ℝ}
    (htime : HasDerivAt (fun t => F (u.1, t)) a u.2) (ha : a ≠ 0) :
    ∃ ψ : E → ℝ, ∃ W : Set E, IsOpen W ∧ u.1 ∈ W ∧
      ContDiffOn ℝ ∞ ψ W ∧ ψ u.1 = u.2 ∧
      ∀ x ∈ W, (x, ψ x) ∈ U ∧ F (x, ψ x) = F u := by
  have hFd := (hF.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  let D : E × ℝ →L[ℝ] ℝ := fderiv ℝ F u
  have hd : HasFDerivAt F D u := hFd.hasFDerivAt
  have hpartial : HasDerivAt (fun t => F (u.1, t)) (D (0, 1)) u.2 :=
    hd.comp_hasDerivAt u.2 ((hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2))
  have hD : D (0, 1) ≠ 0 := by
    rw [hpartial.unique htime]
    exact ha
  let G : E × ℝ → E × ℝ := fun z => (z.1, F z)
  have hG : ContDiffOn ℝ ∞ G U := contDiffOn_fst.prodMk hF
  have hdG : HasFDerivAt G ((ContinuousLinearMap.fst ℝ E ℝ).prod D) u :=
    (hasFDerivAt_fst (p := u)).prodMk hd
  have hinv : (fderiv ℝ G u).IsInvertible := by
    rw [hdG.fderiv]
    exact ⟨scalarGraphEquiv D hD, rfl⟩
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ G u := by
    apply isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible hU hu hG.contMDiffOn
    simpa only [writtenInExtChartAt_model_space, extChartAt_self_apply,
      modelWithCornersSelf_coe, Function.id_def] using hinv
  let e := hl.localInverse
  let ψ : E → ℝ := fun x => (e (x, F u)).2
  let W : Set E := (fun x => (x, F u)) ⁻¹' (e.source ∩ e ⁻¹' U)
  have hW : IsOpen W :=
    (e.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage e.open_source hU).preimage
      (continuous_id.prodMk continuous_const)
  have heSelf : e (u.1, F u) = u := hl.localInverse_left_inv hl.localInverse_mem_target
  have huW : u.1 ∈ W := by
    refine ⟨hl.localInverse_mem_source, ?_⟩
    change e (u.1, F u) ∈ U
    rwa [heSelf]
  have hψ : ContDiffOn ℝ ∞ ψ W :=
    (e.contMDiffOn_toFun.contDiffOn.comp (s := W)
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => hx.1)).snd
  refine ⟨ψ, W, hW, huW, hψ, congrArg Prod.snd heSelf, ?_⟩
  intro x hx
  have hh : G (e (x, F u)) = (x, F u) := hl.localInverse_right_inv hx.1
  have hfst := congrArg Prod.fst hh
  change (e (x, F u)).1 = x at hfst
  have heq : e (x, F u) = (x, ψ x) := Prod.ext hfst rfl
  refine ⟨heq ▸ hx.2, ?_⟩
  have hheight := congrArg Prod.snd hh
  change F (e (x, F u)) = F u at hheight
  rwa [heq] at hheight

end ScalarInverse

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem exists_smooth_scalar_root_manifold
    {F : M × ℝ → ℝ} {U : Set (M × ℝ)} (hU : IsOpen U)
    (hF : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F U)
    {q : M} {t : ℝ} (hqt : (q, t) ∈ U) {a : ℝ}
    (htime : HasDerivAt (fun s => F (q, s)) a t) (ha : a ≠ 0) :
    ∃ τ : M → ℝ, ∃ W : Set M, IsOpen W ∧ q ∈ W ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ τ W ∧ τ q = t ∧
      ∀ x ∈ W, (x, τ x) ∈ U ∧ F (x, τ x) = F (q, t) := by
  let c : PartialEquiv M E := extChartAt I q
  let C : E × ℝ → M × ℝ := fun z => (c.symm z.1, z.2)
  let A : Set (E × ℝ) := c.target ×ˢ (univ : Set ℝ)
  have hA : IsOpen A := (isOpen_extChartAt_target q).prod isOpen_univ
  have hC : ContMDiffOn 𝓘(ℝ, E × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ C A :=
    ((contMDiffOn_extChartAt_symm q).comp (s := A) contDiffOn_fst.contMDiffOn
      (fun _ hz => hz.1)).prodMk contDiffOn_snd.contMDiffOn
  let D : Set (E × ℝ) := A ∩ C ⁻¹' U
  let K : E × ℝ → ℝ := fun z => F (C z)
  have hD : IsOpen D := hC.continuousOn.isOpen_inter_preimage hA hU
  have hK : ContDiffOn ℝ ∞ K D :=
    (hF.comp (hC.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hcq : c.symm (c q) = q := c.left_inv (mem_extChartAt_source q)
  have hCt (s : ℝ) : C (c q, s) = (q, s) := Prod.ext hcq rfl
  have hqtD : (c q, t) ∈ D := by
    refine ⟨⟨mem_extChartAt_target q, mem_univ t⟩, ?_⟩
    change C (c q, t) ∈ U
    rwa [hCt]
  have htimeK : HasDerivAt (fun s => K (c q, s)) a t := by
    simpa only [K, hCt] using htime
  obtain ⟨ψ, V, hV, hqV, hψ, hψq, hroot⟩ := exists_smooth_scalar_root hD hqtD hK htimeK ha
  have hcs : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := by
    simpa only [c, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := q))
  let W : Set M := c.source ∩ c ⁻¹' V
  have hW : IsOpen W :=
    hcs.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source q) hV
  have hqW : q ∈ W := ⟨mem_extChartAt_source q, hqV⟩
  have hτ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (c x)) W :=
    hψ.contMDiffOn.comp (hcs.mono inter_subset_left) (fun _ hx => hx.2)
  refine ⟨fun x => ψ (c x), W, hW, hqW, hτ, hψq, ?_⟩
  intro x hx
  have hr := hroot (c x) hx.2
  have hCx : C (c x, ψ (c x)) = (x, ψ (c x)) := Prod.ext (c.left_inv hx.1) rfl
  constructor
  · have hh := hr.1.2
    change C (c x, ψ (c x)) ∈ U at hh
    rwa [hCx] at hh
  · have hh := hr.2
    change F (C (c x, ψ (c x))) = F (C (c q, t)) at hh
    rwa [hCx, hCt] at hh

theorem exists_smooth_flow_levelTime
    (ϕ : Flow ℝ M)
    (hϕ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2))
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {q : M} {t : ℝ} (hcross : ϕ t q ∈ U) {a : ℝ}
    (htime : HasDerivAt (fun s => f (ϕ s q)) a t) (ha : a ≠ 0) :
    ∃ τ : M → ℝ, ∃ W : Set M, IsOpen W ∧ q ∈ W ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ τ W ∧ τ q = t ∧
      ∀ x ∈ W, ϕ (τ x) x ∈ U ∧ f (ϕ (τ x) x) = f (ϕ t q) := by
  let P : M × ℝ → M := fun z => ϕ z.2 z.1
  have hP : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ P :=
    hϕ.comp (contMDiff_snd.prodMk contMDiff_fst)
  exact exists_smooth_scalar_root_manifold (hU.preimage hP.continuous)
    (hf.comp hP.contMDiffOn (fun _ hx => hx)) hcross htime ha

theorem exists_smooth_extension_unique_flow_levelTime
    (ϕ : Flow ℝ M)
    (hϕ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2))
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (τ : M → ℝ) (S : Set M) (r : ℝ) {q : M}
    (hcross : ϕ (τ q) q ∈ U) (hlevel : f (ϕ (τ q) q) = r)
    {a : ℝ} (htime : HasDerivAt (fun s => f (ϕ s q)) a (τ q)) (ha : a ≠ 0)
    (hunique : ∀ x ∈ S, ∀ s : ℝ, f (ϕ s x) = r → s = τ x) :
    ∃ σ : M → ℝ, ∃ W : Set M, IsOpen W ∧ q ∈ W ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ σ W ∧ σ q = τ q ∧ EqOn τ σ (W ∩ S) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ τ (W ∩ S) ∧
      ∀ x ∈ W, ϕ (σ x) x ∈ U ∧ f (ϕ (σ x) x) = r := by
  obtain ⟨σ, W, hW, hqW, hσ, hσq, hroot⟩ := exists_smooth_flow_levelTime ϕ hϕ hU hf hcross htime ha
  have heq : EqOn τ σ (W ∩ S) := by
    intro x hx
    exact (hunique x hx.2 (σ x) ((hroot x hx.1).2.trans hlevel)).symm
  refine ⟨σ, W, hW, hqW, hσ, hσq, heq, (hσ.mono inter_subset_left).congr heq, ?_⟩
  intro x hx
  exact ⟨(hroot x hx).1, (hroot x hx).2.trans hlevel⟩

theorem contMDiffWithinAt_unique_flow_levelTime
    (ϕ : Flow ℝ M)
    (hϕ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2))
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (τ : M → ℝ) (S : Set M) (r : ℝ) {q : M}
    (hcross : ϕ (τ q) q ∈ U) (hlevel : f (ϕ (τ q) q) = r)
    {a : ℝ} (htime : HasDerivAt (fun s => f (ϕ s q)) a (τ q)) (ha : a ≠ 0)
    (hunique : ∀ x ∈ S, ∀ s : ℝ, f (ϕ s x) = r → s = τ x) :
    ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ τ S q := by
  obtain ⟨σ, W, hW, hqW, hσ, hσq, heq, _, _⟩ :=
    exists_smooth_extension_unique_flow_levelTime ϕ hϕ hU hf τ S r hcross hlevel htime ha hunique
  have hev : τ =ᶠ[𝓝[S] q] σ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hqW)] with x hxS hxW
    exact heq ⟨hxW, hxS⟩
  exact (hσ.contMDiffAt (hW.mem_nhds hqW)).contMDiffWithinAt.congr_of_eventuallyEq hev hσq.symm

end Manifold

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SmoothFlowCrossing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/NormalTubeInjectivity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
  {S : Set M}

local notation "FB" => (Fin (maxSliceDim I S) → ℝ)
local notation "FN" => (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
local notation "ν" => TotalSpace FN (normalBundleFiber (I := I) g S)

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem dist_normalExp_le_length (z : ν) :
    dist z.proj.1 (normalExp (I := I) g hEnorm S z) ≤
      Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) := by
  have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm z.proj.1 z.snd.1
    (s := (0 : ℝ)) (t := 1) zero_le_one
  rw [intrinsicGeodesic_zero, ← expMapIntrinsic_def,
    ← IsRiemannianManifold.out (I := I), edist_dist] at h
  simp only [sub_zero, mul_one] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp h

theorem exists_normalExp_injOn_disk (hcompact : IsCompact S)
    (hconv : IsTotallyConvex (I := I) g S) (hB : relBoundary I S = ∅) :
    ∃ ε > 0, Set.InjOn (normalExp (I := I) g hEnorm S)
      {z : ν | Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) < ε} := by
  classical
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let f : ν → M := normalExp (I := I) g hEnorm S
  let L : ν → ℝ := fun z => Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1)
  by_contra hnone
  have hbad : ∀ n : ℕ, ∃ z w : ν,
      L z < 1 / ((n : ℝ) + 1) ∧ L w < 1 / ((n : ℝ) + 1) ∧
        f z = f w ∧ z ≠ w := by
    intro n
    have hn : ¬Set.InjOn f {z : ν | L z < 1 / ((n : ℝ) + 1)} := by
      intro hi
      exact hnone ⟨1 / ((n : ℝ) + 1), by positivity, hi⟩
    unfold Set.InjOn at hn
    push Not at hn
    obtain ⟨z, hz, w, hw, heq, hne⟩ := hn
    exact ⟨z, w, hz, hw, heq, hne⟩
  choose z w hz hw heq hne using hbad
  have hzlen : Tendsto (fun n => L (z n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (hz n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hwlen : Tendsto (fun n => L (w n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (hw n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist_bound (n : ℕ) :
      dist (z n).proj.1 (w n).proj.1 ≤ L (z n) + L (w n) := by
    calc
      dist (z n).proj.1 (w n).proj.1 ≤
          dist (z n).proj.1 (f (z n)) + dist (f (z n)) (w n).proj.1 :=
        dist_triangle _ _ _
      _ ≤ L (z n) + L (w n) := by
        apply add_le_add (dist_normalExp_le_length g hEnorm (z n))
        rw [heq n, dist_comm]
        exact dist_normalExp_le_length g hEnorm (w n)
  have hdist : Tendsto (fun n => dist (z n).proj.1 (w n).proj.1) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hdist_bound (by simpa only [zero_add] using hzlen.add hwlen)
  obtain ⟨p, hp, φ, hφ, hzp⟩ :=
    hcompact.tendsto_subseq (fun n => (z n).proj.2)
  let pS : S := ⟨p, hp⟩
  have hwp : Tendsto (fun n => (w (φ n)).proj.1) atTop (𝓝 p) :=
    hzp.congr_dist (hdist.comp hφ.tendsto_atTop)
  have hzlim : Tendsto (z ∘ φ) atTop (𝓝 (⟨pS, 0⟩ : ν)) :=
    tendsto_normal_zero_of_tendsto_length g hEnorm hcompact hconv hB
      (z ∘ φ) pS hzp (hzlen.comp hφ.tendsto_atTop)
  have hwlim : Tendsto (w ∘ φ) atTop (𝓝 (⟨pS, 0⟩ : ν)) :=
    tendsto_normal_zero_of_tendsto_length g hEnorm hcompact hconv hB
      (w ∘ φ) pS hwp (hwlen.comp hφ.tendsto_atTop)
  have hlocal : IsLocalDiffeomorphAt (𝓘(ℝ, FB).prod 𝓘(ℝ, FN)) I ∞ f
      (⟨pS, 0⟩ : ν) :=
    normalExp_isLocalDiffeomorphAt_zero g hEnorm hconv hB pS
  obtain ⟨Φ, hpΦ, hEqΦ⟩ := hlocal
  have hzΦ : ∀ᶠ n in atTop, z (φ n) ∈ Φ.source :=
    hzlim (Φ.open_source.mem_nhds hpΦ)
  have hwΦ : ∀ᶠ n in atTop, w (φ n) ∈ Φ.source :=
    hwlim (Φ.open_source.mem_nhds hpΦ)
  obtain ⟨n, hzn, hwn⟩ := (hzΦ.and hwΦ).exists
  apply hne (φ n)
  apply Φ.toPartialEquiv.injOn hzn hwn
  rw [← hEqΦ hzn, ← hEqΦ hwn]
  exact heq (φ n)

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/NormalTubeInjectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/NormalTube.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section LocalInverseGluing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

private theorem isOpen_localDiffeomorphLocus (f : M → N) :
    IsOpen {x | IsLocalDiffeomorphAt I J ∞ f x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨Φ, hx, hΦ⟩
  exact Filter.mem_of_superset (Φ.open_source.mem_nhds hx)
    (fun y hy => ⟨Φ, hy, hΦ⟩)

private def partialDiffeomorphOfBijOn [Nonempty M]
    {f : M → N} {U : Set M} {V : Set N}
    (hU : IsOpen U) (hV : IsOpen V) (hbij : BijOn f U V)
    (hf : ContMDiffOn I J ∞ f U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt I J ∞ f x) :
    PartialDiffeomorph I J M N ∞ := by
  classical
  let e := hbij.toPartialEquiv f U V
  have hinverse : ContMDiffOn J I ∞ (e.symm : N → M) V := by
    intro y hy
    let x := e.symm y
    have hx : x ∈ U := e.map_target hy
    have hfx : f x = y := e.right_inv hy
    have hl := hloc x hx
    let ψ := hl.localInverse
    have hψy : ContMDiffAt J I ∞ (ψ : N → M) y := by
      rw [← hfx]
      exact hl.contMDiffAt_localInverse
    have hψyx : ψ y = x := by
      rw [← hfx]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have hyψ : y ∈ ψ.source := by
      rw [← hfx]
      exact hl.localInverse_mem_source
    have hψU : ∀ᶠ z in 𝓝 y, ψ z ∈ U :=
      hψy.continuousAt (by simpa only [hψyx] using hU.mem_nhds hx)
    have hagree : (e.symm : N → M) =ᶠ[𝓝 y] (ψ : N → M) := by
      filter_upwards [hV.mem_nhds hy, ψ.open_source.mem_nhds hyψ, hψU] with z hz hzψ hzU
      apply hbij.injOn (e.map_target hz) hzU
      calc
        f (e.symm z) = z := by
          change e (e.symm z) = z
          exact e.right_inv hz
        _ = f (ψ z) := (hl.localInverse_right_inv hzψ).symm
    exact (hψy.congr_of_eventuallyEq hagree).contMDiffWithinAt
  exact
    { toPartialEquiv := e
      open_source := hU
      open_target := hV
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hinverse }

end LocalInverseGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
  {S : Set M}

local notation "FB" => (Fin (maxSliceDim I S) → ℝ)
local notation "FN" => (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
local notation "IN" => ModelWithCorners.prod
  (modelWithCornersSelf ℝ (Fin (maxSliceDim I S) → ℝ))
  (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ))
local notation "NB" => TotalSpace FN (normalBundleFiber (I := I) g S)

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem normalExp_infDist_le (z : NB) :
    Metric.infDist (normalExp (I := I) g hEnorm S z) S ≤
      Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) := by
  exact (Metric.infDist_le_dist_of_mem z.proj.2).trans
    ((dist_comm _ _).le.trans (dist_normalExp_le_length g hEnorm z))

private theorem exists_normal_exp_length_eq_infDist
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hSne : S.Nonempty) (hScomp : IsCompact S) (hconv : IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) (q : M) :
    ∃ z : NB, normalExp (I := I) g hEnorm S z = q ∧
      Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) = Metric.infDist q S := by
  obtain ⟨p, hp, v, hexp, hv, hn⟩ :=
    exists_minimizing_normal_exp g hEnorm hsec hSne hScomp hconv hB q
  let z : NB := ⟨⟨p, hp⟩, ⟨v, (mem_normalSpace_iff g S p v).mpr hn⟩⟩
  refine ⟨z, hexp, ?_⟩
  change Real.sqrt (g.inner p v v) = Metric.infDist q S
  rw [hv, Real.sqrt_sq Metric.infDist_nonneg]

theorem exists_normal_tube
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hSne : S.Nonempty) (hScomp : IsCompact S) (hconv : IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ∃ ε > 0, ∃ Φ : PartialDiffeomorph IN I NB M ∞,
      Φ.source = {z | Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) < ε} ∧
      Φ.target = {q | Metric.infDist q S < ε} ∧
      (Φ : NB → M) = normalExp (I := I) g hEnorm S ∧
      (∀ p : S, (⟨p, 0⟩ : NB) ∈ Φ.source ∧ Φ ⟨p, 0⟩ = p.1) ∧
      ∀ z ∈ Φ.source,
        Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) = Metric.infDist (Φ z) S := by
  classical
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let _ : Nonempty NB := ⟨⟨⟨hSne.choose, hSne.choose_spec⟩, 0⟩⟩
  let f : NB → M := normalExp (I := I) g hEnorm S
  let L : NB → ℝ := fun z => Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1)
  have hf : ContMDiff IN I ∞ f := normalExp_contMDiff g hEnorm hconv hB
  have hL : Continuous L := normalLength_continuous g hEnorm hconv hB
  let U : Set NB := {z | IsLocalDiffeomorphAt IN I ∞ f z}
  have hU : IsOpen U := isOpen_localDiffeomorphLocus f
  have hzero : ∀ p : S, (⟨p, 0⟩ : NB) ∈ U :=
    fun p => normalExp_isLocalDiffeomorphAt_zero g hEnorm hconv hB p
  obtain ⟨r₁, hr₁, hlocal⟩ :=
    exists_normal_radius_subset_of_isOpen g hEnorm hScomp hconv hB U hU hzero
  obtain ⟨r₂, hr₂, hinj⟩ := exists_normalExp_injOn_disk g hEnorm hScomp hconv hB
  let ε := min r₁ r₂
  have hε : 0 < ε := lt_min hr₁ hr₂
  let D : Set NB := {z | L z < ε}
  let V : Set M := {q | Metric.infDist q S < ε}
  have hD : IsOpen D := isOpen_lt hL continuous_const
  have hV : IsOpen V := isOpen_lt (Metric.continuous_infDist_pt S) continuous_const
  have hDlocal : ∀ z ∈ D, IsLocalDiffeomorphAt IN I ∞ f z := by
    intro z hz
    exact hlocal z (lt_of_lt_of_le hz (min_le_left r₁ r₂))
  have hDinj : InjOn f D := hinj.mono (fun z hz =>
    lt_of_lt_of_le hz (min_le_right r₁ r₂))
  have hmaps : MapsTo f D V := by
    intro z hz
    exact lt_of_le_of_lt (normalExp_infDist_le g hEnorm z) hz
  have hsurj : SurjOn f D V := by
    intro q hq
    obtain ⟨z, hz, hlen⟩ :=
      exists_normal_exp_length_eq_infDist g hEnorm hsec hSne hScomp hconv hB q
    refine ⟨z, ?_, hz⟩
    change L z < ε
    exact hlen.trans_lt hq
  have hlength : ∀ z ∈ D, L z = Metric.infDist (f z) S := by
    intro z hz
    obtain ⟨w, hwf, hwlen⟩ :=
      exists_normal_exp_length_eq_infDist g hEnorm hsec hSne hScomp hconv hB (f z)
    have hwD : w ∈ D := hwlen.trans_lt (hmaps hz)
    have hzw : z = w := hDinj hz hwD hwf.symm
    exact (congrArg L hzw).trans hwlen
  have hbij : BijOn f D V := ⟨hmaps, hDinj, hsurj⟩
  let Φ : PartialDiffeomorph IN I NB M ∞ :=
    partialDiffeomorphOfBijOn hD hV hbij hf.contMDiffOn hDlocal
  refine ⟨ε, hε, Φ, rfl, rfl, rfl, ?_, ?_⟩
  · intro p
    constructor
    · change Real.sqrt (g.inner p.1 (0 : TangentSpace I p.1) 0) < ε
      simpa only [map_zero, Real.sqrt_zero] using hε
    · exact normalExp_zero g hEnorm p
  · exact hlength

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/NormalTube.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/NormalFlowGluing.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Function Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

section Gluing

variable {EM EN : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HM HN : Type*} [TopologicalSpace HM] [TopologicalSpace HN]
  {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  {J : ModelWithCorners ℝ EN HN}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace HN N]

private theorem radial_gluing_diffeomorph
    (L : N → ℝ) (hLc : Continuous L)
    (hLs : ∀ z, 0 < L z → ContMDiffAt J 𝓘(ℝ, ℝ) ∞ L z)
    (scale : ℝ → N → N)
    (hscale : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun z : ℝ × N => scale z.1 z.2))
    (hone : ∀ z, scale 1 z = z)
    (hmul : ∀ a b z, scale a (scale b z) = scale (a * b) z)
    (hlength : ∀ a, 0 ≤ a → ∀ z, L (scale a z) = a * L z)
    (d : M → ℝ) (hdc : Continuous d)
    {ε ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (hδℓ : δ < ℓ) (hε : ℓ + δ < ε)
    (Φ : PartialDiffeomorph J I N M ∞)
    (hsource : Φ.source = {z | L z < ε}) (htarget : Φ.target = {q | d q < ε})
    (hradius : ∀ z ∈ Φ.source, L z = d (Φ z))
    (ϕ : Flow ℝ M)
    (hϕ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2))
    (hinc : ∀ q, ℓ ≤ d q → ∀ t : ℝ, 0 < t → d q < d (ϕ t q))
    (hcross : ∀ q, ℓ ≤ d q → ∃! t : ℝ, d (ϕ t q) = ℓ)
    (hrad : ∀ z, ℓ - δ < L z → L z < ℓ + δ →
      ϕ (L z - ℓ) (Φ (scale (ℓ / L z) z)) = Φ z) :
    ∃ e : N ≃ₘ⟮J, I⟯ M, ∀ z,
      e z = if L z ≤ ℓ then Φ z else ϕ (L z - ℓ) (Φ (scale (ℓ / L z) z)) := by
  classical
  have hℓε : ℓ < ε := (lt_add_of_pos_right ℓ hδ).trans hε
  have hΦleft (z : N) (hz : z ∈ Φ.source) : Φ.symm (Φ z) = z :=
    Φ.toPartialEquiv.left_inv hz
  have hΦright (q : M) (hq : q ∈ Φ.target) : Φ (Φ.symm q) = q :=
    Φ.toPartialEquiv.right_inv hq
  let n : N → N := fun z => scale (ℓ / L z) z
  have hnL (z : N) (hz : 0 < L z) : L (n z) = ℓ := by
    change L (scale (ℓ / L z) z) = ℓ
    rw [hlength _ (div_nonneg hℓ.le hz.le), div_mul_cancel₀ _ hz.ne']
  have hnS (z : N) (hz : 0 < L z) : n z ∈ Φ.source := by
    rw [hsource]
    change L (n z) < ε
    rw [hnL z hz]
    exact hℓε
  have hdn (z : N) (hz : 0 < L z) : d (Φ (n z)) = ℓ :=
    (hradius _ (hnS z hz)).symm.trans (hnL z hz)
  have hscale_n (z : N) (hz : 0 < L z) : scale (L z / ℓ) (n z) = z := by
    dsimp only [n]
    rw [hmul]
    have hc : L z / ℓ * (ℓ / L z) = 1 := by
      rw [div_mul_div_cancel₀ hℓ.ne', div_self hz.ne']
    rw [hc, hone]
  have hn_scale (z : N) (hz : L z = ℓ) (r : ℝ) (hr : 0 < r) :
      n (scale (r / ℓ) z) = z := by
    have hlen : L (scale (r / ℓ) z) = r := by
      rw [hlength _ (div_nonneg hr.le hℓ.le), hz, div_mul_cancel₀ _ hℓ.ne']
    dsimp only [n]
    rw [hlen, hmul]
    have hc : ℓ / r * (r / ℓ) = 1 := by
      rw [div_mul_div_cancel₀ hr.ne', div_self hℓ.ne']
    rw [hc, hone]
  have hLinv (q : M) (hq : d q < ε) : L (Φ.symm q) = d q := by
    have hqT : q ∈ Φ.target := by rwa [htarget]
    exact (hradius (Φ.symm q) (Φ.map_target hqT)).trans (congrArg d (hΦright q hqT))
  let τ : M → ℝ := fun q => if hq : ℓ ≤ d q then (hcross q hq).choose else 0
  have hτ (q : M) (hq : ℓ ≤ d q) : d (ϕ (τ q) q) = ℓ := by
    simpa only [τ, dite_eq_left hq] using (hcross q hq).choose_spec.1
  have hτunique (q : M) (hq : ℓ ≤ d q) (t : ℝ) (ht : d (ϕ t q) = ℓ) : t = τ q := by
    simpa only [τ, dite_eq_left hq] using (hcross q hq).choose_spec.2 t ht
  have hτnonpos (q : M) (hq : ℓ ≤ d q) : τ q ≤ 0 := by
    by_contra h
    have hh := hinc q hq (τ q) (lt_of_not_ge h)
    rw [hτ q hq] at hh
    exact (not_lt_of_ge hq) hh
  have hτneg (q : M) (hq : ℓ < d q) : τ q < 0 := by
    have hn := hτnonpos q hq.le
    have hne : τ q ≠ 0 := by
      intro h
      have hh := hτ q hq.le
      rw [h, ϕ.map_zero_apply] at hh
      exact (ne_of_gt hq) hh
    exact lt_of_le_of_ne hn hne
  let F : N → M := fun z => if L z ≤ ℓ then Φ z else ϕ (L z - ℓ) (Φ (n z))
  let G : M → N := fun q => if d q ≤ ℓ then Φ.symm q else
    scale ((ℓ - τ q) / ℓ) (Φ.symm (ϕ (τ q) q))
  have hFinner (z : N) (hz : L z < ℓ + δ) : F z = Φ z := by
    dsimp only [F]
    split_ifs with h
    · rfl
    · exact hrad z (by linarith only [lt_of_not_ge h, hδ]) hz
  have hFouter (z : N) (hz : ℓ < L z) : F z = ϕ (L z - ℓ) (Φ (n z)) :=
    ite_eq_right (not_le_of_gt hz)
  have hFdist (z : N) (hz : ℓ < L z) : ℓ < d (F z) := by
    rw [hFouter z hz]
    have hh := hinc (Φ (n z))
      (by simpa only [hdn z (hℓ.trans hz)] using (le_rfl : ℓ ≤ ℓ))
      (L z - ℓ) (sub_pos.mpr hz)
    rwa [hdn z (hℓ.trans hz)] at hh
  have hGF : LeftInverse G F := by
    intro z
    by_cases hz : L z ≤ ℓ
    · have hzS : z ∈ Φ.source := by rw [hsource]; exact hz.trans_lt hℓε
      have hd : d (Φ z) ≤ ℓ := by rw [← hradius z hzS]; exact hz
      change G (F z) = z
      rw [show F z = Φ z from ite_eq_left hz]
      change (if d (Φ z) ≤ ℓ then Φ.symm (Φ z) else _) = z
      rw [ite_eq_left hd, hΦleft z hzS]
    · have hz' := lt_of_not_ge hz
      have hdz := hFdist z hz'
      have ht : -(L z - ℓ) = τ (F z) := hτunique (F z) hdz.le _ (by
        rw [hFouter z hz', ← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]
        exact hdn z (hℓ.trans hz'))
      change (if d (F z) ≤ ℓ then _ else _) = z
      rw [ite_eq_right (not_le_of_gt hdz), ← ht, hFouter z hz', ← ϕ.map_add,
        neg_add_cancel, ϕ.map_zero_apply, hΦleft _ (hnS z (hℓ.trans hz'))]
      have hc : (ℓ - -(L z - ℓ)) / ℓ = L z / ℓ := by ring
      rw [hc]
      exact hscale_n z (hℓ.trans hz')
  have hFG : RightInverse G F := by
    intro q
    by_cases hq : d q ≤ ℓ
    · have hqT : q ∈ Φ.target := by rw [htarget]; exact hq.trans_lt hℓε
      have hz : L (Φ.symm q) ≤ ℓ := by rw [hLinv q (hq.trans_lt hℓε)]; exact hq
      change F (if d q ≤ ℓ then _ else _) = q
      rw [ite_eq_left hq]
      change (if L (Φ.symm q) ≤ ℓ then _ else _) = q
      rw [ite_eq_left hz, hΦright q hqT]
    · have hq' := lt_of_not_ge hq
      let z := Φ.symm (ϕ (τ q) q)
      have hyT : ϕ (τ q) q ∈ Φ.target := by
        rw [htarget]
        change d (ϕ (τ q) q) < ε
        rw [hτ q hq'.le]
        exact hℓε
      have hzL : L z = ℓ := (hLinv _ (by rw [hτ q hq'.le]; exact hℓε)).trans (hτ q hq'.le)
      have hr : ℓ < ℓ - τ q := by linarith only [hτneg q hq']
      have hGq : G q = scale ((ℓ - τ q) / ℓ) z := ite_eq_right hq
      have hLG : L (G q) = ℓ - τ q := by
        rw [hGq, hlength _ (div_nonneg (hℓ.trans hr).le hℓ.le), hzL,
          div_mul_cancel₀ _ hℓ.ne']
      rw [hFouter (G q) (by rw [hLG]; exact hr), hLG, hGq,
        hn_scale z hzL _ (hℓ.trans hr)]
      have htime : ℓ - τ q - ℓ = -τ q := by ring
      rw [htime, show Φ z = ϕ (τ q) q from hΦright _ hyT,
        ← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]
  have hGinner (q : M) (hq : d q < ℓ + δ) : G q = Φ.symm q := by
    have hqT : q ∈ Φ.target := by rw [htarget]; exact hq.trans hε
    have hz : L (Φ.symm q) < ℓ + δ := (hLinv q (hq.trans hε)).trans_lt hq
    have hh := hGF (Φ.symm q)
    rwa [hFinner _ hz, hΦright q hqT] at hh
  have hnSmooth (z : N) (hz : 0 < L z) : ContMDiffAt J J ∞ n z :=
    hscale.contMDiffAt.comp z
      ((contMDiffAt_const.div₀ (hLs z hz) hz.ne').prodMk contMDiffAt_id)
  have hFsmooth : ContMDiff J I ∞ F := by
    intro z
    by_cases hz : L z < ℓ + δ
    · have hzS : z ∈ Φ.source := by rw [hsource]; exact hz.trans hε
      apply (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hzS)).congr_of_eventuallyEq
      filter_upwards [hLc.continuousAt (Iio_mem_nhds hz)] with w hw
      exact hFinner w hw
    · have hz' : ℓ < L z := by linarith only [le_of_not_gt hz, hδ]
      have hn := hnSmooth z (hℓ.trans hz')
      have hΦn := (Φ.contMDiffOn_toFun.contMDiffAt
        (Φ.open_source.mem_nhds (hnS z (hℓ.trans hz')))).comp z hn
      have hs : ContMDiffAt J I ∞ (fun w => ϕ (L w - ℓ) (Φ (n w))) z :=
        hϕ.contMDiffAt.comp z (((hLs z (hℓ.trans hz')).sub contMDiffAt_const).prodMk hΦn)
      apply hs.congr_of_eventuallyEq
      filter_upwards [hLc.continuousAt (Ioi_mem_nhds hz')] with w hw
      exact hFouter w hw
  have hradDist (z : N) (hz : L z = ℓ) (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
      d (ϕ s (Φ z)) = ℓ + s := by
    have hrs : 0 < ℓ + s := by linarith only [hs.1, hδℓ]
    let w := scale ((ℓ + s) / ℓ) z
    have hwL : L w = ℓ + s := by
      rw [hlength _ (div_nonneg hrs.le hℓ.le), hz, div_mul_cancel₀ _ hℓ.ne']
    have hwS : w ∈ Φ.source := by
      rw [hsource]
      change L w < ε
      rw [hwL]
      linarith only [hs.2, hε]
    have hradw := hrad w (by rw [hwL]; linarith only [hs.1])
      (by rw [hwL]; linarith only [hs.2])
    have hnw : n w = z := hn_scale z hz _ hrs
    change ϕ (L w - ℓ) (Φ (n w)) = Φ w at hradw
    rw [hwL, add_sub_cancel_left, hnw] at hradw
    rw [hradw, ← hradius w hwS, hwL]
  let U : Set M := {q | 0 < d q ∧ d q < ε}
  have hU : IsOpen U := (isOpen_lt (continuous_const (y := (0 : ℝ))) hdc).inter
    (isOpen_lt hdc (continuous_const (y := ε)))
  have hds : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ d U := by
    intro q hq
    have hqT : q ∈ Φ.target := by rw [htarget]; exact hq.2
    have hpos : 0 < L (Φ.symm q) := by rw [hLinv q hq.2]; exact hq.1
    have hh := (hLs (Φ.symm q) hpos).comp q
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hqT))
    apply (hh.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [Φ.open_target.mem_nhds hqT] with x hx
    exact (hLinv x (by rwa [htarget] at hx)).symm
  have htrans (q : M) (t : ℝ) (ht : d (ϕ t q) = ℓ) :
      HasDerivAt (fun s => d (ϕ s q)) 1 t := by
    have hyT : ϕ t q ∈ Φ.target := by
      rw [htarget]
      change d (ϕ t q) < ε
      rw [ht]
      exact hℓε
    let z := Φ.symm (ϕ t q)
    have hz : L z = ℓ := (hLinv _ (by rw [ht]; exact hℓε)).trans ht
    have hzero : HasDerivAt (fun s => d (ϕ s (ϕ t q))) 1 0 := by
      have hlin : HasDerivAt (fun s : ℝ => ℓ + s) 1 0 := by
        convert! (hasDerivAt_id (0 : ℝ)).const_add ℓ
      apply hlin.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hδ) hδ] with s hs
      simpa only [show Φ z = ϕ t q from hΦright _ hyT] using hradDist z hz s hs
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      convert! (hasDerivAt_id t).sub_const t
    have hh : HasDerivAt (fun s => d (ϕ (s - t) (ϕ t q))) (1 * 1) t :=
      hzero.comp_of_eq t hshift (sub_self t).symm
    simpa only [Function.comp_apply, ← ϕ.map_add, sub_add_cancel, one_mul] using hh
  have hGsmooth : ContMDiff I J ∞ G := by
    intro q
    by_cases hq : d q < ℓ + δ
    · have hqT : q ∈ Φ.target := by rw [htarget]; exact hq.trans hε
      apply (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hqT)).congr_of_eventuallyEq
      filter_upwards [hdc.continuousAt (Iio_mem_nhds hq)] with x hx
      exact hGinner x hx
    · have hq' : ℓ < d q := by linarith only [le_of_not_gt hq, hδ]
      have hyU : ϕ (τ q) q ∈ U := by change 0 < d _ ∧ d _ < ε; rw [hτ q hq'.le]; exact ⟨hℓ, hℓε⟩
      obtain ⟨σ, W, hW, hqW, hσ, _, heq, _, _⟩ :=
        exists_smooth_extension_unique_flow_levelTime ϕ hϕ hU hds τ {x | ℓ ≤ d x} ℓ
          hyU (hτ q hq'.le) (htrans q (τ q) (hτ q hq'.le)) one_ne_zero
          (fun x hx t ht => hτunique x hx t ht)
      have hτs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ τ q := by
        apply (hσ.contMDiffAt (hW.mem_nhds hqW)).congr_of_eventuallyEq
        filter_upwards [hW.mem_nhds hqW, hdc.continuousAt (Ioi_mem_nhds hq')] with x hxW hx
        change ℓ < d x at hx
        exact heq ⟨hxW, by change ℓ ≤ d x; exact hx.le⟩
      have hys : ContMDiffAt I I ∞ (fun x => ϕ (τ x) x) q :=
        hϕ.contMDiffAt.comp q (hτs.prodMk contMDiffAt_id)
      have hyT : ϕ (τ q) q ∈ Φ.target := by
        rw [htarget]
        change d (ϕ (τ q) q) < ε
        rw [hτ q hq'.le]
        exact hℓε
      have hzs : ContMDiffAt I J ∞ (fun x => Φ.symm (ϕ (τ x) x)) q :=
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hyT)).comp
          (f := fun x => ϕ (τ x) x) q hys
      have hs : ContMDiffAt I J ∞
          (fun x => scale ((ℓ - τ x) / ℓ) (Φ.symm (ϕ (τ x) x))) q :=
        hscale.contMDiffAt.comp q
          (((contMDiffAt_const.sub hτs).div_const ℓ).prodMk hzs)
      apply hs.congr_of_eventuallyEq
      filter_upwards [hdc.continuousAt (Ioi_mem_nhds hq')] with x hx
      exact ite_eq_right (not_le_of_gt hx)
  let e : N ≃ₘ⟮J, I⟯ M :=
    { toEquiv :=
        { toFun := F
          invFun := G
          left_inv := hGF
          right_inv := hFG }
      contMDiff_toFun := hFsmooth
      contMDiff_invFun := hGsmooth }
  exact ⟨e, fun _ => rfl⟩

end Gluing

section FiberScaling

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private theorem totalSpace_scaling_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × TotalSpace F V => (⟨z.2.proj, z.1 • z.2.snd⟩ : TotalSpace F V)) := by
  intro z
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
      (Prod.snd : ℝ × TotalSpace F V → TotalSpace F V) z := contMDiffAt_snd
  obtain ⟨hb, hv⟩ := Bundle.contMDiffAt_totalSpace.mp hs
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hb, (contMDiffAt_fst.smul hv).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt F V z.2.proj
  have he : ∀ᶠ y : ℝ × TotalSpace F V in 𝓝 z, y.2.proj ∈ e.baseSet :=
    hb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V z.2.proj))
  filter_upwards [he] with y hy
  exact (e.linear ℝ hy).map_smul y.1 y.2.snd

end FiberScaling

section NormalBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
  {S : Set M}

local notation "FN" => (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
local notation "IN" => ModelWithCorners.prod
  (modelWithCornersSelf ℝ (Fin (maxSliceDim I S) → ℝ))
  (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ))
local notation "NB" => TotalSpace FN (normalBundleFiber (I := I) g S)

def normalFlowMap (S : Set M) (ϕ : Flow ℝ M) (ℓ : ℝ) :
    TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
      (normalBundleFiber (I := I) g S) → M := fun z =>
  let r := Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1)
  if r ≤ ℓ then normalExp (I := I) g hEnorm S z else
    ϕ (r - ℓ) (normalExp (I := I) g hEnorm S ⟨z.proj, (ℓ / r) • z.snd⟩)

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
@[simp] theorem normalFlowMap_zero (ϕ : Flow ℝ M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (p : S) :
    normalFlowMap (I := I) g hEnorm S ϕ ℓ ⟨p, 0⟩ = p.1 := by
  simp only [normalFlowMap, Submodule.coe_zero, map_zero, Real.sqrt_zero, ite_eq_left hℓ,
    normalExp_zero]

theorem exists_normalFlow_diffeomorph
    (hSne : S.Nonempty) (hScomp : IsCompact S) (hconv : IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅)
    {ε ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (hδℓ : δ < ℓ) (hε : ℓ + δ < ε)
    (V : (x : M) → TangentSpace I x)
    (hV : Continuous (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (ϕ : Flow ℝ M)
    (hϕ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2))
    (hIntegral : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V)
    (hout : ∀ q : M, ℓ ≤ Metric.infDist q S → ∀ u : TangentSpace I q,
      g.inner q u u = 1 → intrinsicGeodesic g hEnorm q u (Metric.infDist q S) ∈ S →
        g.inner q (V q) u < 0) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ∀ Φ : PartialDiffeomorph IN I NB M ∞,
      Φ.source = {z | Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) < ε} →
      Φ.target = {q | Metric.infDist q S < ε} →
      (Φ : NB → M) = normalExp (I := I) g hEnorm S →
      (∀ z ∈ Φ.source,
        Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) = Metric.infDist (Φ z) S) →
      (∀ z : NB, ℓ - δ < Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) →
        Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) < ℓ + δ →
        ϕ (Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) - ℓ)
          (normalExp (I := I) g hEnorm S
            ⟨z.proj, (ℓ / Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1)) • z.snd⟩) =
          normalExp (I := I) g hEnorm S z) →
      ∃ e : NB ≃ₘ⟮IN, I⟯ M,
        (∀ z, e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z) ∧
        ∀ p : S, e ⟨p, 0⟩ = p.1 := by
  classical
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  dsimp only
  intro Φ hsource htarget hΦ hradius hrad
  let L : NB → ℝ := fun z => Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1)
  let scale : ℝ → NB → NB := fun r z => ⟨z.proj, r • z.snd⟩
  have hLc : Continuous L := normalLength_continuous g hEnorm hconv hB
  have hQ : ContMDiff IN 𝓘(ℝ, ℝ) ∞
      (fun z : NB => g.inner z.proj.1 z.snd.1 z.snd.1) :=
    (tangentSquaredLength_contMDiff g).comp (normalBundleInclusion_contMDiff g hEnorm hconv hB)
  have hLs (z : NB) (hz : 0 < L z) : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞ L z :=
    (Real.contDiffAt_sqrt (Real.sqrt_pos.mp hz).ne').contMDiffAt.comp z (hQ z)
  have hscale : ContMDiff (𝓘(ℝ, ℝ).prod IN) IN ∞ (fun z : ℝ × NB => scale z.1 z.2) :=
    totalSpace_scaling_contMDiff
  have hone (z : NB) : scale 1 z = z := by
    cases z
    simp only [scale, one_smul]
  have hmul (r s : ℝ) (z : NB) : scale r (scale s z) = scale (r * s) z := by
    simp only [scale, smul_smul]
  have hlength (r : ℝ) (hr : 0 ≤ r) (z : NB) : L (scale r z) = r * L z :=
    sqrt_gInner_smul_self (I := I) g z.proj.1 hr z.snd.1
  have hinc (q : M) (hq : ℓ ≤ Metric.infDist q S) (t : ℝ) (ht : 0 < t) :
      Metric.infDist q S < Metric.infDist (ϕ t q) S := by
    have hm := infDist_strictMonoOn_of_outward_integralCurve g hEnorm hScomp hSne V hV
      (hIntegral q) hℓ hout (by simpa only [ϕ.map_zero_apply] using hq)
    simpa only [ϕ.map_zero_apply] using hm
      (by change (0 : ℝ) ≤ 0; exact le_rfl) (by change 0 ≤ t; exact ht.le) ht
  have hcross (q : M) (hq : ℓ ≤ Metric.infDist q S) :
      ∃! t : ℝ, Metric.infDist (ϕ t q) S = ℓ :=
    existsUnique_infDist_levelTime g hEnorm hScomp hSne V hV ϕ hIntegral hℓ hout q hq ℓ le_rfl
  obtain ⟨e, he⟩ := radial_gluing_diffeomorph L hLc hLs scale hscale hone hmul hlength
    (fun q => Metric.infDist q S) (Metric.continuous_infDist_pt S) hℓ hδ hδℓ hε
    Φ hsource htarget hradius ϕ hϕ hinc hcross (by
      intro z hzlo hzhi
      simpa only [hΦ] using hrad z hzlo hzhi)
  have hemap (z : NB) : e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z := by
    simpa only [normalFlowMap, L, scale, hΦ] using he z
  refine ⟨e, hemap, ?_⟩
  intro p
  rw [hemap, normalFlowMap_zero g hEnorm ϕ hℓ.le]

end NormalBundle

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/NormalFlowGluing.lean ======
