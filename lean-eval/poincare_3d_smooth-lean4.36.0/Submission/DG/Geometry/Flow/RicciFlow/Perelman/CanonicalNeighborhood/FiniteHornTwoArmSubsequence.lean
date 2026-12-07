-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRayUniqueness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornSegmentLift.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CompactArmLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornArmSubsequence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornTwoArmSubsequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornRayRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornAnnulusCompactness
import Mathlib.Topology.Order.LiminfLimsup
import Submission.DG.Topology.MetricSpace.GeodesicCompactness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRayUniqueness.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W]

private theorem endRay_cross_distance {E : UniformSpace.Completion W}
    (a b : EndRay E) {t s r : ℝ}
    (ht : t ∈ Ioc 0 a.length) (htb : t ≤ b.length)
    (hcontact : a.point t = b.point t)
    (hs : s ∈ Ioc 0 a.length) (hr : r ∈ Ioc 0 b.length)
    (hrt : r ≤ t) (hts : t ≤ s) : dist (a.point s) (b.point r) = s - r := by
  have hupper := dist_triangle (a.point s) (a.point t) (b.point r)
  rw [a.minimizing s hs t ht, hcontact, b.minimizing t ⟨ht.1, htb⟩ r hr,
    abs_of_nonneg (sub_nonneg.mpr hts), abs_of_nonneg (sub_nonneg.mpr hrt)] at hupper
  have hlower := dist_triangle (a.point s : UniformSpace.Completion W)
    (b.point r : UniformSpace.Completion W) E
  rw [UniformSpace.Completion.dist_eq, a.radial s hs, b.radial r hr] at hlower
  linarith

private def spliceEndRay {E : UniformSpace.Completion W}
    (a b : EndRay E) {t : ℝ} (ht : t ∈ Ioc 0 a.length)
    (htb : t ≤ b.length) (hcontact : a.point t = b.point t) : EndRay E where
  length := a.length
  length_pos := a.length_pos
  point s := if s ≤ t then b.point s else a.point s
  radial := by
    intro s hs
    split_ifs with hst
    · exact b.radial s ⟨hs.1, hst.trans htb⟩
    · exact a.radial s hs
  minimizing := by
    intro s hs r hr
    by_cases hst : s ≤ t
    · by_cases hrt : r ≤ t
      · simp only [ite_eq_left hst, ite_eq_left hrt]
        exact b.minimizing s ⟨hs.1, hst.trans htb⟩ r ⟨hr.1, hrt.trans htb⟩
      · simp only [ite_eq_left hst, ite_eq_right hrt]
        rw [dist_comm, endRay_cross_distance a b ht htb hcontact hr
          ⟨hs.1, hst.trans htb⟩ hst (not_le.mp hrt).le,
          abs_of_nonpos (by linarith : s - r ≤ 0)]
        ring
    · by_cases hrt : r ≤ t
      · simp only [ite_eq_right hst, ite_eq_left hrt]
        rw [endRay_cross_distance a b ht htb hcontact hs
          ⟨hr.1, hrt.trans htb⟩ hrt (not_le.mp hst).le,
          abs_of_nonneg (by linarith : 0 ≤ s - r)]
      · simp only [ite_eq_right hst, ite_eq_right hrt]
        exact a.minimizing s hs r hr

variable [ChartedSpace ThreeSpace W] [IsManifold I3 ∞ W]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem geodesics_eqOn_of_common_germ
    (g : SmoothRiemannianMetric I3 W) {f h : ℝ → W} {L q : ℝ}
    (hq : q ∈ Ioo 0 L)
    (hf : Geodesic.IsGeodesicOn g f (Ioo 0 L))
    (hh : Geodesic.IsGeodesicOn g h (Ioo 0 L))
    (hfc : ContinuousOn f (Ioo 0 L)) (hhc : ContinuousOn h (Ioo 0 L))
    (hgerm : f =ᶠ[𝓝 q] h) : EqOn f h (Ioo 0 L) := by
  let O : Set ℝ := Ioo (-q) (L - q)
  have hmap : MapsTo (fun s : ℝ => s + q) O (Ioo 0 L) := by
    intro s hs
    change -q < s ∧ s < L - q at hs
    constructor <;> linarith [hs.1, hs.2]
  have hshift (c : ℝ → W) (hc : Geodesic.IsGeodesicOn g c (Ioo 0 L)) :
      Geodesic.IsGeodesicOn g (fun s => c (s + q)) O := by
    intro s hs
    have h := Geodesic.hasGeodesicEquationAt_comp_affine (c := (1 : ℝ)) (d := q)
      (t := s) (by simpa only [one_mul] using hc (s + q) (hmap hs))
    simpa only [one_mul] using h
  have hadd : Tendsto (fun s : ℝ => s + q) (𝓝 0) (𝓝 q) := by
    have h : Tendsto (fun s : ℝ => s + q) (𝓝 0) (𝓝 (0 + q)) :=
      (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).add tendsto_const_nhds
    simpa only [zero_add] using h
  have hlocal : (fun s : ℝ => f (s + q)) =ᶠ[𝓝 0] (fun s => h (s + q)) :=
    hadd.eventually hgerm
  have hzero : (0 : ℝ) ∈ O := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have heq : EqOn (fun s : ℝ => f (s + q)) (fun s => h (s + q)) O := by
    apply geo_eqOn_of_initial g isOpen_Ioo isPreconnected_Ioo hzero (hshift f hf) (hshift h hh)
      (hfc.comp (continuous_id.add continuous_const).continuousOn hmap)
      (hhc.comp (continuous_id.add continuous_const).continuousOn hmap) hlocal.eq_of_nhds
    have hmfd : mfderiv 𝓘(ℝ, ℝ) I3 (fun s : ℝ => f (s + q)) 0 =
        mfderiv 𝓘(ℝ, ℝ) I3 (fun s : ℝ => h (s + q)) 0 := hlocal.mfderiv_eq
    exact congrArg (fun A => (A (1 : ℝ) : ThreeSpace)) hmfd
  intro s hs
  have hsq : s - q ∈ O := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simpa only [sub_add_cancel] using heq hsq

variable [SigmaCompactSpace W]

theorem finiteHorn_endRay_unique_inward
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint, ∀ t : ℝ,
      0 < t → t < min a.length d → t ≤ b.length → a.point t = b.point t →
      ∀ s ∈ Ioc 0 t, a.point s = b.point s := by
  obtain ⟨d, hd, hregular⟩ := finiteHorn_endRay_smooth_geodesic g H
  refine ⟨d, hd, ?_⟩
  intro a b t ht htd htb hcontact
  have hta : t < a.length := htd.trans_le (min_le_left _ _)
  let c : EndRay H.endpoint := spliceEndRay a b ⟨ht, hta.le⟩ htb hcontact
  obtain ⟨haSmooth, haGeo⟩ := hregular a
  obtain ⟨hcSmooth, hcGeo⟩ := hregular c
  let L : ℝ := min a.length d
  let q : ℝ := (t + L) / 2
  have htq : t < q := by dsimp only [q]; linarith
  have hqL : q < L := by dsimp only [q]; linarith
  have hq : q ∈ Ioo 0 L := ⟨ht.trans htq, hqL⟩
  have hgerm : c.point =ᶠ[𝓝 q] a.point := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr htq)] with s hs
    change (if s ≤ t then b.point s else a.point s) = a.point s
    exact ite_eq_right (not_le_of_gt hs)
  have heq : EqOn c.point a.point (Ioo 0 L) :=
    geodesics_eqOn_of_common_germ g hq hcGeo haGeo hcSmooth.continuousOn haSmooth.continuousOn hgerm
  intro s hs
  have hsL : s ∈ Ioo 0 L := ⟨hs.1, hs.2.trans_lt htd⟩
  have h := heq hsL
  change (if s ≤ t then b.point s else a.point s) = a.point s at h
  simpa only [ite_eq_left hs.2] using h.symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRayUniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornSegmentLift.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

theorem finiteHorn_lift_completion_segment
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) (i : ℕ)
    {r : ℝ} (hr : 0 < r) (x : W)
    (f : Icc (0 : ℝ) 1 → UniformSpace.Completion W)
    (hf0 : f ⟨0, by norm_num⟩ = H.endpoint) (hf1 : f ⟨1, by norm_num⟩ = x)
    (hfK : ∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i))
    (hfDist : ∀ s t, dist (f s) (f t) = r * dist s t) :
    ∃ a : EndRay H.endpoint, a.length = r ∧ a.point r = x ∧
      ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) →
        (a.point (r * s) : UniformSpace.Completion W) = f s := by
  classical
  let tau (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) : Icc (0 : ℝ) 1 :=
    ⟨s / r, ⟨div_nonneg hs.1.le hr.le, (div_le_one hr).mpr hs.2⟩⟩
  have htau (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      dist (f (tau s hs)) H.endpoint = s := by
    have h := hfDist (tau s hs) ⟨0, by norm_num⟩
    rw [hf0] at h
    change dist (f (tau s hs)) H.endpoint = r * |s / r - 0| at h
    rw [sub_zero, abs_of_nonneg (div_nonneg hs.1.le hr.le)] at h
    simpa only [mul_div_cancel₀ _ hr.ne'] using h
  have hrealized (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      ∃ z : W, (z : UniformSpace.Completion W) = f (tau s hs) := by
    apply finiteHorn_mem_range_of_mem_closure_subend g H i (hfK (tau s hs))
    intro heq
    have h := htau s hs
    rw [heq, dist_self] at h
    exact hs.1.ne' h.symm
  let point (s : ℝ) : W := if hs : s ∈ Ioc (0 : ℝ) r then
      Classical.choose (hrealized s hs) else x
  have hpoint (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      (point s : UniformSpace.Completion W) = f (tau s hs) := by
    dsimp only [point]
    rw [dite_eq_left hs]
    exact Classical.choose_spec (hrealized s hs)
  let a : EndRay H.endpoint := {
    length := r
    length_pos := hr
    point := point
    radial := by
      intro s hs
      rw [hpoint s hs]
      exact htau s hs
    minimizing := by
      intro s hs t ht
      calc
        dist (point s) (point t) =
            dist (point s : UniformSpace.Completion W) (point t : UniformSpace.Completion W) := by
              rw [UniformSpace.Completion.dist_eq]
        _ = dist (f (tau s hs)) (f (tau t ht)) := by rw [hpoint s hs, hpoint t ht]
        _ = r * |s / r - t / r| := hfDist _ _
        _ = |s - t| := by
          rw [← sub_div, abs_div, abs_of_pos hr]
          exact mul_div_cancel₀ _ hr.ne'
  }
  have hparam (s : Icc (0 : ℝ) 1) (hs : 0 < (s : ℝ)) : r * s ∈ Ioc (0 : ℝ) r :=
    ⟨mul_pos hr hs, by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 hr.le⟩
  have hall (s : Icc (0 : ℝ) 1) (hs : 0 < (s : ℝ)) :
      (a.point (r * s) : UniformSpace.Completion W) = f s := by
    have htau_eq : tau (r * s) (hparam s hs) = s := by
      apply Subtype.ext
      exact mul_div_cancel_left₀ (s : ℝ) hr.ne'
    exact (hpoint (r * s) (hparam s hs)).trans (congrArg f htau_eq)
  refine ⟨a, rfl, ?_, hall⟩
  apply UniformSpace.Completion.coe_injective W
  have h := hall ⟨1, by norm_num⟩ (by norm_num)
  simpa only [mul_one, hf1] using h

variable [SigmaCompactSpace W]

theorem finiteHorn_completion_segment_eq_endRay
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : EndRay H.endpoint, ∀ r : ℝ,
      0 < r → r < min a.length d → ∀ i : ℕ,
      ∀ f : Icc (0 : ℝ) 1 → UniformSpace.Completion W,
        f ⟨0, by norm_num⟩ = H.endpoint → f ⟨1, by norm_num⟩ = a.point r →
        (∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i)) →
        (∀ s t, dist (f s) (f t) = r * dist s t) →
        ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) → f s = (a.point (r * s) : UniformSpace.Completion W) := by
  obtain ⟨d, hd, hunique⟩ := finiteHorn_endRay_unique_inward g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i f hf0 hf1 hfK hfDist
  obtain ⟨b, hbLength, hbEnd, hbPoint⟩ :=
    finiteHorn_lift_completion_segment g H i hr (a.point r) f hf0 hf1 hfK hfDist
  have hagree := hunique a b r hr hrd (by rw [hbLength]) hbEnd.symm
  intro s hs
  have hparam : r * s ∈ Ioc (0 : ℝ) r :=
    ⟨mul_pos hr hs, by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 hr.le⟩
  exact (hbPoint s hs).symm.trans (congrArg
    (fun x : W => (x : UniformSpace.Completion W)) (hagree (r * s) hparam).symm)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornSegmentLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CompactArmLimit.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set BoundedContinuousFunction
open scoped Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

variable {X : Type*} [MetricSpace X]

theorem exists_uniform_limit_of_compact_metric_segments
    {K : Set X} (hK : IsCompact K) {length : ℕ → ℝ} {r : ℝ}
    (hlength : ∀ n, 0 ≤ length n) (hlengthT : Tendsto length atTop (𝓝 r))
    (c : ℕ → Icc (0 : ℝ) 1 → X)
    (hmem : ∀ n s, c n s ∈ K)
    (hdist : ∀ n s t, dist (c n s) (c n t) = length n * dist s t)
    {p q : X}
    (hp : Tendsto (fun n => c n ⟨0, by norm_num⟩) atTop (𝓝 p))
    (hq : Tendsto (fun n => c n ⟨1, by norm_num⟩) atTop (𝓝 q)) :
    ∃ (f : Icc (0 : ℝ) 1 → X) (phi : ℕ → ℕ),
      StrictMono phi ∧ Continuous f ∧ TendstoUniformly (fun n => c (phi n)) f atTop ∧
      f ⟨0, by norm_num⟩ = p ∧ f ⟨1, by norm_num⟩ = q ∧
      (∀ s, f s ∈ K) ∧ ∀ s t, dist (f s) (f t) = r * dist s t := by
  obtain ⟨B, hB⟩ := hlengthT.bddAbove_range
  have hBnonneg : 0 ≤ B := (hlength 0).trans (hB (mem_range_self 0))
  let L : ℝ≥0 := ⟨B, hBnonneg⟩
  have hLip (n : ℕ) : LipschitzWith L (c n) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hdist n s t]
    exact mul_le_mul_of_nonneg_right (hB (mem_range_self n)) dist_nonneg
  let T := Icc (0 : ℝ) 1
  let F (n : ℕ) : T →ᵇ X :=
    BoundedContinuousFunction.mkOfCompact ⟨c n, (hLip n).continuous⟩
  let A := range F
  have hEA : Equicontinuous (fun f : A => ((f : T →ᵇ X) : T → X)) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ L
    intro f
    obtain ⟨n, hn⟩ := f.property
    rw [← hn]
    exact hLip n
  have hAcpt : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli K hK A
    · intro f s hf
      obtain ⟨n, rfl⟩ := hf
      exact hmem n s
    · exact hEA
  obtain ⟨f, _hf, phi, hphi, hlim⟩ :=
    hAcpt.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have heval (s : T) : Tendsto (fun n => c (phi n) s) atTop (𝓝 (f s)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const s).continuous.tendsto f).comp hlim
  have huniform : TendstoUniformly (fun n => c (phi n)) f atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hzero : f ⟨0, by norm_num [T]⟩ = p :=
    tendsto_nhds_unique (heval ⟨0, by norm_num [T]⟩) (hp.comp hphi.tendsto_atTop)
  have hone : f ⟨1, by norm_num [T]⟩ = q :=
    tendsto_nhds_unique (heval ⟨1, by norm_num [T]⟩) (hq.comp hphi.tendsto_atTop)
  refine ⟨f, phi, hphi, f.continuous, huniform, hzero, hone, ?_, ?_⟩
  · intro s
    exact hK.isClosed.mem_of_tendsto (heval s)
      (Eventually.of_forall (fun n => hmem (phi n) s))
  · intro s t
    have hpair := (heval s).dist (heval t)
    have hscale := (hlengthT.comp hphi.tendsto_atTop).mul_const (dist s t)
    exact tendsto_nhds_unique hpair
      (hscale.congr (fun n => (hdist (phi n) s t).symm))

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CompactArmLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornArmSubsequence.lean ======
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

theorem finiteHorn_arm_subsequence_eq_endRay
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : EndRay H.endpoint, ∀ r : ℝ,
      0 < r → r < min a.length d → ∀ i : ℕ,
      ∀ (length : ℕ → ℝ) (c : ℕ → Icc (0 : ℝ) 1 → W),
        (∀ n, 0 ≤ length n) → Tendsto length atTop (𝓝 r) →
        (∀ n s, c n s ∈ H.subend i) →
        (∀ n s t, dist (c n s) (c n t) = length n * dist s t) →
        Tendsto (fun n => (c n ⟨0, by norm_num⟩ : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) →
        (∀ n, c n ⟨1, by norm_num⟩ = a.point r) →
        ∃ phi : ℕ → ℕ, StrictMono phi ∧
          TendstoUniformly (fun n s => (c (phi n) s : UniformSpace.Completion W))
            (fun s : Icc (0 : ℝ) 1 => if (s : ℝ) = 0 then H.endpoint
              else (a.point (r * s) : UniformSpace.Completion W)) atTop := by
  obtain ⟨d, hd, hidentify⟩ := finiteHorn_completion_segment_eq_endRay g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i length c hlength hlengthT hmem hdist hbase hend
  let C (n : ℕ) (s : Icc (0 : ℝ) 1) : UniformSpace.Completion W := c n s
  have hK := finiteHorn_isCompact_closure_subend g H i
  have hCK (n : ℕ) (s : Icc (0 : ℝ) 1) :
      C n s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) :=
    subset_closure ⟨c n s, hmem n s, rfl⟩
  have hCDist (n : ℕ) (s t : Icc (0 : ℝ) 1) :
      dist (C n s) (C n t) = length n * dist s t := by
    simpa only [C, UniformSpace.Completion.dist_eq] using hdist n s t
  have hCend : Tendsto (fun n => C n ⟨1, by norm_num⟩) atTop
      (𝓝 (a.point r : UniformSpace.Completion W)) := by
    simpa only [C, hend] using
      (tendsto_const_nhds (x := (a.point r : UniformSpace.Completion W)))
  obtain ⟨f, phi, hphi, _hfcont, huniform, hf0, hf1, hfK, hfDist⟩ :=
    exists_uniform_limit_of_compact_metric_segments hK hlength hlengthT C hCK hCDist hbase hCend
  have hfRay := hidentify a r hr hrd i f hf0 hf1 hfK hfDist
  have heq : f = fun s : Icc (0 : ℝ) 1 => if (s : ℝ) = 0 then H.endpoint
      else (a.point (r * s) : UniformSpace.Completion W) := by
    funext s
    by_cases hs : (s : ℝ) = 0
    · have hsz : s = ⟨0, by norm_num⟩ := Subtype.ext hs
      rw [ite_eq_left hs]
      exact (congrArg f hsz).trans hf0
    · rw [ite_eq_right hs]
      exact hfRay s (lt_of_le_of_ne s.property.1 (Ne.symm hs))
  rw [heq] at huniform
  exact ⟨phi, hphi, huniform⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornArmSubsequence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornTwoArmSubsequence.lean ======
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

theorem finiteHorn_two_arm_subsequence_eq_endRay
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ (a : Fin 2 → EndRay H.endpoint) (r : Fin 2 → ℝ),
      (∀ k, 0 < r k) → (∀ k, r k < min (a k).length d) → ∀ i : ℕ,
      ∀ (length : Fin 2 → ℕ → ℝ) (c : Fin 2 → ℕ → Icc (0 : ℝ) 1 → W),
        (∀ k n, 0 ≤ length k n) → (∀ k, Tendsto (length k) atTop (𝓝 (r k))) →
        (∀ k n s, c k n s ∈ H.subend i) →
        (∀ k n s t, dist (c k n s) (c k n t) = length k n * dist s t) →
        (∀ k, Tendsto (fun n => (c k n ⟨0, by norm_num⟩ : UniformSpace.Completion W))
          atTop (𝓝 H.endpoint)) →
        (∀ k n, c k n ⟨1, by norm_num⟩ = (a k).point (r k)) →
        ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∀ k,
          TendstoUniformly (fun n s => (c k (phi n) s : UniformSpace.Completion W))
            (fun s : Icc (0 : ℝ) 1 => if (s : ℝ) = 0 then H.endpoint
              else ((a k).point (r k * s) : UniformSpace.Completion W)) atTop := by
  obtain ⟨d, hd, hsub⟩ := finiteHorn_arm_subsequence_eq_endRay g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i length c hlength hlengthT hmem hdist hbase hend
  obtain ⟨phi, hphi, hfirst⟩ := hsub (a 0) (r 0) (hr 0) (hrd 0) i
    (length 0) (c 0) (hlength 0) (hlengthT 0) (hmem 0) (hdist 0) (hbase 0) (hend 0)
  obtain ⟨psi, hpsi, hsecond⟩ := hsub (a 1) (r 1) (hr 1) (hrd 1) i
    (fun n => length 1 (phi n)) (fun n s => c 1 (phi n) s)
    (fun n => hlength 1 (phi n)) ((hlengthT 1).comp hphi.tendsto_atTop)
    (fun n s => hmem 1 (phi n) s) (fun n s t => hdist 1 (phi n) s t)
    ((hbase 1).comp hphi.tendsto_atTop) (fun n => hend 1 (phi n))
  refine ⟨phi ∘ psi, hphi.comp hpsi, ?_⟩
  intro k
  fin_cases k
  · exact (tendstoUniformly_iff_seq_tendstoUniformly.mp hfirst) psi hpsi.tendsto_atTop
  · exact hsecond

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornTwoArmSubsequence.lean ======
