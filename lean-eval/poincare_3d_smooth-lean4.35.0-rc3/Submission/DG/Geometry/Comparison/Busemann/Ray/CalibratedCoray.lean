-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Splitting/MetricLineLimit.lean, DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannBasic.lean, DifferentialGeometry/Geometry/Comparison/Busemann/Ray/CalibratedCoray.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Comparison.Toponogov.MinimizingRay

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Splitting/MetricLineLimit.lean ======
section


set_option autoImplicit false

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Geometry.Topology

variable {X : Type*} [MetricSpace X]

theorem dist_eq_sub_of_lipschitzWith_one_of_endpoints {f : ℝ → X}
    (hf : LipschitzWith 1 f) {a s t b : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hend : dist (f a) (f b) = b - a) : dist (f s) (f t) = t - s := by
  have hbound (u v : ℝ) (huv : u ≤ v) : dist (f u) (f v) ≤ v - u := by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv),
      neg_sub] using hf.dist_le_mul u v
  have htri := (dist_triangle (f a) (f s) (f b)).trans
    (add_le_add (le_refl (dist (f a) (f s))) (dist_triangle (f s) (f t) (f b)))
  have hleft := hbound a s has
  have hright := hbound t b htb
  have hmiddle := hbound s t hst
  rw [hend] at htri
  linarith

theorem exists_isometry_of_two_sided_minimizing_segments [ProperSpace X]
    (f : ℕ → ℝ → X) (hLip : ∀ n, LipschitzWith 1 (f n))
    {K : Set X} (hK : IsCompact K) (hcenter : ∀ n, f n 0 ∈ K)
    (a b : ℕ → ℝ) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hend : ∀ n, dist (f n (-a n)) (f n (b n)) = a n + b n) :
    ∃ gamma : ℝ → X, Isometry gamma ∧ gamma 0 ∈ K := by
  let p : X := f 0 0
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall p
  let B : ℝ → Set X := fun t => closedBall p (|t| + R)
  have hbound (n : ℕ) : f n ∈ Set.pi univ B := by
    intro t _
    have hzero : dist (f n 0) p ≤ R := hR (hcenter n)
    have hnear : dist (f n t) (f n 0) ≤ |t| := by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, sub_zero] using (hLip n).dist_le_mul t 0
    exact (dist_triangle (f n t) (f n 0) p).trans (add_le_add hnear hzero)
  have hcompact : IsCompact (Set.pi univ B) :=
    isCompact_univ_pi fun t => isCompact_closedBall p (|t| + R)
  obtain ⟨gamma, _, hcluster⟩ := hcompact.exists_mapClusterPt (f := atTop) (u := f) (by
    apply Filter.le_principal_iff.mpr
    change ∀ᶠ n in atTop, f n ∈ Set.pi univ B
    exact Filter.Eventually.of_forall hbound)
  have hgamma0 : gamma 0 ∈ K := by
    have h := hcluster.continuousAt_comp (continuous_apply 0).continuousAt
    exact hK.isClosed.mem_of_mapClusterPt h (Filter.Eventually.of_forall hcenter)
  have hdist (s t : ℝ) (hst : s ≤ t) : dist (gamma s) (gamma t) = t - s := by
    have hevent : ∀ᶠ n in atTop, dist (f n s) (f n t) = t - s := by
      filter_upwards [ha (eventually_ge_atTop (-s)), hb (eventually_ge_atTop t)] with n hna hnb
      change -s ≤ a n at hna
      change t ≤ b n at hnb
      apply dist_eq_sub_of_lipschitzWith_one_of_endpoints (hLip n)
        (a := -a n) (b := b n) (by linarith) hst hnb
      simpa only [sub_neg_eq_add, add_comm] using hend n
    have h := hcluster.continuousAt_comp
      ((continuous_apply s).dist (continuous_apply t)).continuousAt
    exact isClosed_singleton.mem_of_mapClusterPt h hevent
  refine ⟨gamma, ?_, hgamma0⟩
  apply Isometry.of_dist_eq
  intro s t
  rcases le_total s t with hst | hts
  · rw [hdist s t hst, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  · rw [dist_comm (gamma s) (gamma t), hdist t s hts, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hts)]

end DifferentialGeometry.Geometry.Topology
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Splitting/MetricLineLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannBasic.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Geometry.Topology

variable {X : Type*} [MetricSpace X]


def busemannApprox (c : ℝ≥0 → X) (t : ℝ≥0) (x : X) : ℝ :=
  (t : ℝ) - dist x (c t)

def busemann (c : ℝ≥0 → X) (x : X) : ℝ :=
  ⨆ t : ℝ≥0, busemannApprox c t x

private theorem ray_dist_of_le {c : ℝ≥0 → X} (hc : Isometry c)
    {s t : ℝ≥0} (hst : s ≤ t) : dist (c s) (c t) = (t : ℝ) - s := by
  rw [hc.dist_eq]
  change |(s : ℝ) - t| = (t : ℝ) - s
  change (s : ℝ) ≤ t at hst
  rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]


theorem busemannApprox_monotone {c : ℝ≥0 → X} (hc : Isometry c) (x : X) :
    Monotone (fun t => busemannApprox c t x) := by
  intro s t hst
  have h := dist_triangle x (c s) (c t)
  rw [ray_dist_of_le hc hst] at h
  dsimp only [busemannApprox]
  linarith


theorem abs_busemannApprox_le {c : ℝ≥0 → X} (hc : Isometry c) (t : ℝ≥0) (x : X) :
    |busemannApprox c t x| ≤ dist x (c 0) := by
  have hrad : dist (c 0) (c t) = (t : ℝ) := by
    simpa only [NNReal.coe_zero, sub_zero] using
      ray_dist_of_le hc (s := 0) (t := t) zero_le
  have hleft := dist_triangle x (c 0) (c t)
  have hright := dist_triangle (c 0) x (c t)
  rw [hrad] at hleft hright
  rw [dist_comm (c 0) x] at hright
  rw [abs_le]
  dsimp only [busemannApprox]
  constructor <;> linarith

private theorem busemannApprox_bddAbove {c : ℝ≥0 → X} (hc : Isometry c) (x : X) :
    BddAbove (range (fun t => busemannApprox c t x)) := by
  refine ⟨dist x (c 0), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (abs_busemannApprox_le hc t x)).2


theorem busemannApprox_le_busemann {c : ℝ≥0 → X} (hc : Isometry c) (t : ℝ≥0) (x : X) :
    busemannApprox c t x ≤ busemann c x :=
  le_ciSup (busemannApprox_bddAbove hc x) t


theorem tendsto_busemannApprox {c : ℝ≥0 → X} (hc : Isometry c) (x : X) :
    Tendsto (fun t => busemannApprox c t x) atTop (𝓝 (busemann c x)) :=
  tendsto_atTop_ciSup (busemannApprox_monotone hc x) (busemannApprox_bddAbove hc x)

theorem lipschitzWith_busemannApprox (c : ℝ≥0 → X) (t : ℝ≥0) :
    LipschitzWith 1 (busemannApprox c t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have heq : busemannApprox c t x - busemannApprox c t y =
      dist y (c t) - dist x (c t) := by
    dsimp only [busemannApprox]
    ring
  rw [heq]
  exact (abs_dist_sub_le y x (c t)).trans_eq (dist_comm y x)


theorem lipschitzWith_busemann {c : ℝ≥0 → X} (hc : Isometry c) :
    LipschitzWith 1 (busemann c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply le_of_tendsto ((tendsto_busemannApprox hc x).dist (tendsto_busemannApprox hc y))
  exact Filter.Eventually.of_forall fun t => (lipschitzWith_busemannApprox c t).dist_le_mul x y

theorem tendsto_busemannApprox_of_tendsto {c : ℝ≥0 → X} (hc : Isometry c)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ≥0} {x : ι → X} {p : X}
    (ht : Tendsto t l atTop) (hx : Tendsto x l (𝓝 p)) :
    Tendsto (fun i => busemannApprox c (t i) (x i)) l (𝓝 (busemann c p)) := by
  apply ((tendsto_busemannApprox hc p).comp ht).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun i => by simpa only [Function.comp_def, NNReal.coe_one, one_mul] using
      (lipschitzWith_busemannApprox c (t i)).dist_le_mul p (x i))
  simpa only [dist_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => p) l (𝓝 p)).dist hx

theorem abs_busemann_le {c : ℝ≥0 → X} (hc : Isometry c) (x : X) :
    |busemann c x| ≤ dist x (c 0) :=
  le_of_tendsto (tendsto_busemannApprox hc x).abs
    (Filter.Eventually.of_forall fun t => abs_busemannApprox_le hc t x)


theorem busemann_ray {c : ℝ≥0 → X} (hc : Isometry c) (s : ℝ≥0) :
    busemann c (c s) = (s : ℝ) := by
  have hevent : ∀ᶠ t in atTop, busemannApprox c t (c s) = (s : ℝ) := by
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [busemannApprox, ray_dist_of_le hc ht]
    ring
  exact tendsto_nhds_unique (tendsto_busemannApprox hc (c s))
    (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hevent))

theorem tendstoUniformlyOn_busemannApprox {c : ℝ≥0 → X} (hc : Isometry c)
    {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (busemannApprox c) (busemann c) atTop K :=
  Monotone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun t => (lipschitzWith_busemannApprox c t).continuous.continuousOn)
    (fun x _ => busemannApprox_monotone hc x)
    (lipschitzWith_busemann hc).continuous.continuousOn
    (fun x _ => tendsto_busemannApprox hc x)

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannBasic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Ray/CalibratedCoray.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Topology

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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem riemannian_toReal_eq_dist (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

theorem lipschitzWith_one_intrinsicGeodesic
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1) :
    LipschitzWith 1 (intrinsicGeodesic (I := I) g hEnorm p u) := by
  have hbound (s t : ℝ) (hst : s ≤ t) :
      dist (intrinsicGeodesic (I := I) g hEnorm p u s)
        (intrinsicGeodesic (I := I) g hEnorm p u t) ≤ t - s := by
    have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p u hst
    rw [hu, Real.sqrt_one, one_mul] at h
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hst),
      riemannian_toReal_eq_dist (I := I)] at hr
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total s t with hst | hts
  · simpa only [NNReal.coe_one, one_mul, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hbound s t hst
  · simpa only [NNReal.coe_one, one_mul, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hts), dist_comm] using hbound t s hts

private theorem unit_minimizing_initial
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p q : M) (hd : 0 < dist p q) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      intrinsicGeodesic (I := I) g hEnorm p u (dist p q) = q := by
  have hfin : riemannianEDist I p q ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top p q
  obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm p q hfin
  rw [riemannian_toReal_eq_dist (I := I)] at hlen
  let d : ℝ := dist p q
  let u : TangentSpace I p := d⁻¹ • v
  have hsq : g.inner p v v = d ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) g p v), hlen]
  have hu : g.inner p u u = 1 := by
    dsimp only [u]
    rw [gInner_smul_self (I := I) g p d⁻¹ v, hsq, ← mul_pow,
      inv_mul_cancel₀ hd.ne', one_pow]
  have hsmul : d • u = v := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  refine ⟨u, hu, ?_⟩
  calc
    _ = expMapIntrinsic (I := I) g hEnorm p (d • u) := by
      rw [expMapIntrinsic_def]
      exact (intrinsicGeodesic_smul (I := I) g hEnorm p u d).symm
    _ = q := by rw [hsmul, hv]

theorem exists_calibrated_intrinsic_ray
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (c : ℝ≥0 → M) (hc : Isometry c) (p : M) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun s : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u (s : ℝ)) ∧
      ∀ s : ℝ, 0 ≤ s → busemann c (intrinsicGeodesic (I := I) g hEnorm p u s) =
        busemann c p + s := by
  classical
  let t : ℕ → ℝ≥0 := fun n =>
    ⟨(n : ℝ) + dist p (c 0) + 1, by positivity⟩
  let d : ℕ → ℝ := fun n => dist p (c (t n))
  have hd_lower (n : ℕ) : (n : ℝ) + 1 ≤ d n := by
    have hrad : dist (c 0) (c (t n)) = (t n : ℝ) := by
      rw [hc.dist_eq]
      simp only [NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg,
        abs_of_nonneg (t n).coe_nonneg]
    have htri := dist_triangle (c 0) p (c (t n))
    rw [hrad, dist_comm (c 0) p] at htri
    change (n : ℝ) + dist p (c 0) + 1 ≤ dist p (c 0) + d n at htri
    linarith
  have hdpos (n : ℕ) : 0 < d n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hd_lower n]
  have hd : Tendsto d atTop atTop := Filter.tendsto_atTop.2 fun B => by
    obtain ⟨N, hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith [hd_lower n]
  have ht : Tendsto t atTop atTop := Filter.tendsto_atTop.2 fun B => by
    obtain ⟨N, hN⟩ := exists_nat_gt (B : ℝ)
    filter_upwards [eventually_ge_atTop N] with n hn
    change (B : ℝ) ≤ (n : ℝ) + dist p (c 0) + 1
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith [dist_nonneg (x := p) (y := c 0)]
  choose v hunit hend using fun n =>
    unit_minimizing_initial (I := I) g hEnorm p (c (t n)) (hdpos n)
  have hmin (n : ℕ) : (riemannianEDist I p
      (intrinsicGeodesic (I := I) g hEnorm p (v n) (d n))).toReal = d n := by
    rw [hend n, riemannian_toReal_eq_dist (I := I)]
  obtain ⟨u, hu, phi, hphi, hlim, hray⟩ :=
    exists_minimizing_ray_subsequence (I := I) g hEnorm p v d hunit hdpos hmin hd
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p u
  have hgamma0 : gamma 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p u
  have hgammaLip : LipschitzWith 1 gamma :=
    lipschitzWith_one_intrinsicGeodesic (I := I) g hEnorm p u hu
  have hradial (s : ℝ) (hs : 0 ≤ s) : dist (gamma 0) (gamma s) = s := by
    rw [hgamma0, ← riemannian_toReal_eq_dist (I := I), hray s hs,
      ENNReal.toReal_ofReal hs]
  have hiso : Isometry (fun s : ℝ≥0 => gamma (s : ℝ)) := by
    apply Isometry.of_dist_eq
    intro s r
    have hordered (a b : ℝ≥0) (hab : a ≤ b) :
        dist (gamma (a : ℝ)) (gamma (b : ℝ)) = (b : ℝ) - a :=
      dist_eq_sub_of_lipschitzWith_one_of_endpoints hgammaLip
        (a := 0) a.coe_nonneg hab le_rfl (by simpa only [sub_zero] using hradial b b.coe_nonneg)
    rcases le_total s r with hsr | hrs
    · have hsr' : (s : ℝ) ≤ r := hsr
      rw [hordered s r hsr, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsr'), neg_sub]
    · have hrs' : (r : ℝ) ≤ s := hrs
      rw [dist_comm (gamma (s : ℝ)) (gamma (r : ℝ)), hordered r s hrs,
        NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs')]
  refine ⟨u, hu, hiso, fun s hs => ?_⟩
  have hpoint : Tendsto (fun n =>
      intrinsicGeodesic (I := I) g hEnorm p (v (phi n)) s) atTop (𝓝 (gamma s)) := by
    have hcpt := (expMapIntrinsic_continuous (I := I) g hEnorm p).comp
      (continuous_const_smul s : Continuous (fun w : TangentSpace I p => s • w))
    have h := (hcpt.tendsto u).comp hlim
    simpa only [Function.comp_def, expMapIntrinsic_def, intrinsicGeodesic_smul] using h
  have happrox := tendsto_busemannApprox_of_tendsto hc (ht.comp hphi.tendsto_atTop) hpoint
  have hevent : ∀ᶠ n in atTop,
      busemannApprox c (t (phi n))
        (intrinsicGeodesic (I := I) g hEnorm p (v (phi n)) s) =
          busemannApprox c (t (phi n)) p + s := by
    filter_upwards [(hd.comp hphi.tendsto_atTop) (eventually_ge_atTop s)] with n hn
    change s ≤ d (phi n) at hn
    let f : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p (v (phi n))
    have hf0 : f 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p (v (phi n))
    have hfend : f (d (phi n)) = c (t (phi n)) := hend (phi n)
    have hfLip : LipschitzWith 1 f :=
      lipschitzWith_one_intrinsicGeodesic (I := I) g hEnorm p (v (phi n)) (hunit (phi n))
    have hlength : dist (f 0) (f (d (phi n))) = d (phi n) - 0 := by
      rw [hf0, hfend, sub_zero]
    have htail := dist_eq_sub_of_lipschitzWith_one_of_endpoints hfLip
      hs hn le_rfl hlength
    rw [hfend] at htail
    change dist (f s) (c (t (phi n))) = d (phi n) - s at htail
    change (t (phi n) : ℝ) - dist (f s) (c (t (phi n))) =
      (t (phi n) : ℝ) - d (phi n) + s
    rw [htail]
    ring
  have hright := ((tendsto_busemannApprox hc p).comp (ht.comp hphi.tendsto_atTop)).add_const s
  exact tendsto_nhds_unique happrox (hright.congr' (Filter.EventuallyEq.symm hevent))

theorem exists_intrinsic_coray_distance_support
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (c : ℝ≥0 → M) (hc : Isometry c) (p : M) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun s : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u (s : ℝ)) ∧
      ∀ s : ℝ, 0 ≤ s →
        (∀ x : M, busemann c p + s -
          dist x (intrinsicGeodesic (I := I) g hEnorm p u s) ≤ busemann c x) ∧
        busemann c p + s - dist p (intrinsicGeodesic (I := I) g hEnorm p u s) =
          busemann c p := by
  obtain ⟨u, hu, hiso, hcal⟩ := exists_calibrated_intrinsic_ray (I := I) g hEnorm c hc p
  refine ⟨u, hu, hiso, fun s hs => ⟨fun x => ?_, ?_⟩⟩
  · have h := (lipschitzWith_busemann hc).dist_le_mul
      (intrinsicGeodesic (I := I) g hEnorm p u s) x
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hcal s hs, dist_comm] at h
    have hle := (abs_le.mp h).2
    linarith
  · have h := hiso.dist_eq 0 ⟨s, hs⟩
    change dist (intrinsicGeodesic (I := I) g hEnorm p u 0)
      (intrinsicGeodesic (I := I) g hEnorm p u s) = |(0 : ℝ) - s| at h
    rw [intrinsicGeodesic_zero (I := I) g hEnorm p u,
      zero_sub, abs_neg, abs_of_nonneg hs] at h
    rw [h]
    ring

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Ray/CalibratedCoray.lean ======
