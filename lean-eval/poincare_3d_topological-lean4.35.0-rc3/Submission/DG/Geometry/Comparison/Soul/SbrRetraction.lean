-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Soul/SbrMaxLevelLimit.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrFlowUniqueness.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrLocalStep.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrEulerSpeed.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrGradientSpeed.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrFiniteFlow.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrMaximalFlow.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrRetraction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.Basic
import Submission.DG.Geometry.Comparison.Soul.SbrGradient
import Submission.DG.Geometry.Comparison.Soul.SbrGradientContraction
import Submission.DG.Geometry.Comparison.Soul.SbrDirectional
import Submission.DG.Geometry.Comparison.Soul.NormalBundleCompactness
import Mathlib.Algebra.Order.Floor.Semiring
import Submission.DG.Geometry.Comparison.Soul.SbrEulerLimit
import Submission.DG.Geometry.Comparison.Soul.SbrMetricVelocity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrMaxLevelLimit.lean ======
section


set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Topology

variable {M : Type*} [MetricSpace M]

theorem exists_level_left_limit_of_dist_antitone
    {C : Set M} (hC : IsCompact C) (F : M → ℝ) (hF : ContinuousOn F C)
    (eta : ℝ → M) {a m : ℝ} (ham : a < m)
    (hetaC : ∀ s ∈ Ico a m, eta s ∈ C)
    (hlevel : ∀ s ∈ Ico a m, F (eta s) = s)
    (hdist : ∀ q ∈ C, F q = m → AntitoneOn (fun s => dist (eta s) q) (Ico a m)) :
    ∃ q ∈ C, F q = m ∧ Tendsto eta (𝓝[<] m) (𝓝 q) := by
  obtain ⟨u, _hmono, hu, hulim⟩ := exists_seq_strictMono_tendsto' ham
  have huIco (n : ℕ) : u n ∈ Ico a m := ⟨(hu n).1.le, (hu n).2⟩
  obtain ⟨q, hqC, phi, hphi, hq⟩ :=
    hC.tendsto_subseq (fun n => hetaC (u n) (huIco n))
  have hqWithin : Tendsto (fun n => eta (u (phi n))) atTop (𝓝[C] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq,
      Eventually.of_forall (fun n => hetaC (u (phi n)) (huIco (phi n)))⟩
  have hFq : Tendsto (fun n => F (eta (u (phi n)))) atTop (𝓝 (F q)) :=
    Filter.Tendsto.comp (hF q hqC) hqWithin
  have hFq' : Tendsto (u ∘ phi) atTop (𝓝 (F q)) := by
    have heq : (fun n => F (eta (u (phi n)))) = u ∘ phi := by
      funext n
      exact hlevel (u (phi n)) (huIco (phi n))
    rwa [heq] at hFq
  have hqm : F q = m := tendsto_nhds_unique hFq' (hulim.comp hphi.tendsto_atTop)
  refine ⟨q, hqC, hqm, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  have hnear : ∀ᶠ n in atTop, dist (eta (u (phi n))) q < eps :=
    Metric.tendsto_nhds.mp hq eps heps
  obtain ⟨n, hn⟩ := hnear.exists
  filter_upwards [Ioo_mem_nhdsLT (hu (phi n)).2] with s hs
  have hsIco : s ∈ Ico a m :=
    ⟨(hu (phi n)).1.le.trans hs.1.le, hs.2⟩
  exact ((hdist q hqC hqm) (huIco (phi n)) hsIco hs.1.le).trans_lt hn

theorem exists_continuous_level_extension_of_dist_antitone
    {C : Set M} (hC : IsCompact C) (F : M → ℝ) (hF : ContinuousOn F C)
    (eta : ℝ → M) {a m : ℝ} (ham : a < m)
    (heta : ContinuousOn eta (Ico a m))
    (hetaC : ∀ s ∈ Ico a m, eta s ∈ C)
    (hlevel : ∀ s ∈ Ico a m, F (eta s) = s)
    (hdist : ∀ q ∈ C, F q = m → AntitoneOn (fun s => dist (eta s) q) (Ico a m)) :
    ∃ q ∈ C, F q = m ∧
      let etaBar := Function.update eta m q
      ContinuousOn etaBar (Icc a m) ∧
      EqOn etaBar eta (Ico a m) ∧ etaBar m = q ∧
      ∀ s ∈ Icc a m, etaBar s ∈ C ∧ F (etaBar s) = s := by
  obtain ⟨q, hqC, hqm, hlim⟩ :=
    exists_level_left_limit_of_dist_antitone hC F hF eta ham hetaC hlevel hdist
  have hcont : ContinuousOn (Function.update eta m q) (Icc a m) := by
    apply continuousOn_update_iff.mpr
    constructor
    · simpa only [Icc_sdiff_right] using heta
    · intro _hm
      rw [Icc_sdiff_right]
      exact hlim.mono_left (nhdsWithin_mono m Ico_subset_Iio_self)
  refine ⟨q, hqC, hqm, hcont, ?_, Function.update_self m q eta, ?_⟩
  · intro s hs
    exact Function.update_of_ne hs.2.ne q eta
  · intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hsm
    · simpa only [Function.update_self] using And.intro hqC hqm
    · rw [Function.update_of_ne hsm.ne]
      exact ⟨hetaC s ⟨hs.1, hsm⟩, hlevel s ⟨hs.1, hsm⟩⟩

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrMaxLevelLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrFlowUniqueness.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
  (hconc : ∀ (p : M) (v : TangentSpace I p),
    ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))

theorem antitoneOn_dist_normalized_intrinsicGeneralizedGradient
    (xi zeta : ℝ → M) {a b : ℝ}
    (hxi : ContinuousOn xi (Icc a b)) (hzeta : ContinuousOn zeta (Icc a b))
    (hX : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (hY : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (zeta t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (zeta t) G G)⁻¹ • G)))
    (hlevel : ∀ t ∈ Ico a b, F (xi t) = F (zeta t)) :
    AntitoneOn (fun t => dist (xi t) (zeta t)) (Icc a b) := by
  apply antitoneOn_dist_of_normalized_gradient_right_derivatives g hEnorm F hconc
    (intrinsicGeneralizedGradient g hEnorm hF hconc)
    (fun p => (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).1)
    xi zeta hxi hzeta ?_ ?_ hlevel
  · intro t ht
    exact (hX t ht).congr_mfderiv
      (ContinuousLinearMap.smulRight_one_eq_toSpanSingleton ℝ _).symm
  · intro t ht
    exact (hY t ht).congr_mfderiv
      (ContinuousLinearMap.smulRight_one_eq_toSpanSingleton ℝ _).symm

theorem antitoneOn_dist_fixed_normalized_intrinsicGeneralizedGradient
    (xi : ℝ → M) {a b : ℝ} (hxi : ContinuousOn xi (Icc a b))
    (hX : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (q : M) (hlevel : ∀ t ∈ Ico a b, F (xi t) ≤ F q) :
    AntitoneOn (fun t => dist (xi t) q) (Icc a b) := by
  apply antitoneOn_dist_fixed_of_normalized_gradient_right_derivative g hEnorm F hconc
    (intrinsicGeneralizedGradient g hEnorm hF hconc)
    (fun p => (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).1)
    xi hxi ?_ q hlevel
  intro t ht
  exact (hX t ht).congr_mfderiv
    (ContinuousLinearMap.smulRight_one_eq_toSpanSingleton ℝ _).symm

theorem eqOn_normalized_intrinsicGeneralizedGradient_curves
    (xi zeta : ℝ → M) {a b : ℝ}
    (hxi : ContinuousOn xi (Icc a b)) (hzeta : ContinuousOn zeta (Icc a b))
    (hX : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (hY : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (zeta t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (zeta t) G G)⁻¹ • G)))
    (hlevel : ∀ t ∈ Ico a b, F (xi t) = F (zeta t))
    (hinitial : xi a = zeta a) : EqOn xi zeta (Icc a b) := by
  have hdist := antitoneOn_dist_normalized_intrinsicGeneralizedGradient g hEnorm hF hconc
    xi zeta hxi hzeta hX hY hlevel
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hd := hdist ha ht ht.1
  change dist (xi t) (zeta t) ≤ dist (xi a) (zeta a) at hd
  rw [hinitial, dist_self] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

theorem eqOn_normalized_intrinsicGeneralizedGradient_overlap
    (xi zeta : ℝ → M) {a b₁ b₂ : ℝ}
    (hxi : ContinuousOn xi (Icc a b₁)) (hzeta : ContinuousOn zeta (Icc a b₂))
    (hX : ∀ t ∈ Ico a b₁,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (hY : ∀ t ∈ Ico a b₂,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (zeta t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (zeta t) G G)⁻¹ • G)))
    (hxiLevel : ∀ t ∈ Ico a b₁, F (xi t) = t)
    (hzetaLevel : ∀ t ∈ Ico a b₂, F (zeta t) = t)
    (hinitial : xi a = zeta a) : EqOn xi zeta (Icc a (min b₁ b₂)) := by
  apply eqOn_normalized_intrinsicGeneralizedGradient_curves g hEnorm hF hconc xi zeta
    (hxi.mono (fun _ ht => ⟨ht.1, ht.2.trans (min_le_left b₁ b₂)⟩))
    (hzeta.mono (fun _ ht => ⟨ht.1, ht.2.trans (min_le_right b₁ b₂)⟩))
    (fun t ht => hX t ⟨ht.1, ht.2.trans_le (min_le_left b₁ b₂)⟩)
    (fun t ht => hY t ⟨ht.1, ht.2.trans_le (min_le_right b₁ b₂)⟩)
    ?_ hinitial
  intro t ht
  exact (hxiLevel t ⟨ht.1, ht.2.trans_le (min_le_left b₁ b₂)⟩).trans
    (hzetaLevel t ⟨ht.1, ht.2.trans_le (min_le_right b₁ b₂)⟩).symm

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrFlowUniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrLocalStep.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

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

theorem exists_local_superlevel_step_of_positive_direction
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} (hF : Continuous F)
    (hconc : ∀ (q : M) (w : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q w t)))
    (p : M) (v : TangentSpace I p) (hunit : g.inner p v v = 1)
    {a : ℝ} (ha : 0 < a) (hder : a < intrinsicRightDerivative g hEnorm F p v) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ U, ∀ τ : ℝ, 0 < τ → τ < δ →
        ∃ y : M, F q + τ ≤ F y ∧ dist q y ≤ τ / a := by
  obtain ⟨b, hab, hbD⟩ := exists_between hder
  have hb : 0 < b := ha.trans hab
  have hlim := tendsto_intrinsicRightDerivative g hEnorm F p v (hconc p v)
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧
      b < (F (intrinsicGeodesic g hEnorm p v t) - F p) / t := by
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (lt_mem_nhds hbD)] with t ht hbt
    exact ⟨ht, hbt⟩
  obtain ⟨t₀, ht₀, hsecant⟩ := hboth.exists
  let J : TangentBundle I M → ℝ := fun z =>
    (F (intrinsicGeodesic g hEnorm z.proj z.snd t₀) - F z.proj) / t₀
  let speed : TangentBundle I M → ℝ := fun z => Real.sqrt (g.inner z.proj z.snd z.snd)
  have hJ : Continuous J :=
    ((hF.comp (continuous_intrinsicGeodesic_fixed_time g hEnorm t₀)).sub
      (hF.comp (FiberBundle.continuous_proj E (TangentSpace I)))).div_const t₀
  have hspeed : Continuous speed :=
    Real.continuous_sqrt.comp (tangentSquaredLength_contMDiff g).continuous
  let W : Set (TangentBundle I M) := {z | b < J z ∧ speed z < b / a}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const hJ).inter (isOpen_lt hspeed continuous_const)
  have hvW : (⟨p, v⟩ : TangentBundle I M) ∈ W := by
    refine ⟨hsecant, ?_⟩
    change Real.sqrt (g.inner p v v) < b / a
    rw [hunit, Real.sqrt_one, lt_div_iff₀ ha, one_mul]
    exact hab
  let U : Set M := (fun z : TangentBundle I M => z.proj) '' W
  have hU : IsOpen U := (FiberBundle.isOpenMap_proj E (TangentSpace I)) W hW
  refine ⟨U, hU, ⟨⟨p, v⟩, hvW, rfl⟩, b * t₀, mul_pos hb ht₀, ?_⟩
  rintro q ⟨⟨y, w⟩, hw, rfl⟩ τ hτ hτδ
  let s : ℝ := τ / b
  have hs : 0 < s := div_pos hτ hb
  have hst : s < t₀ := by
    apply (div_lt_iff₀ hb).2
    simpa only [mul_comm] using hτδ
  have hmono := ((hconc y w).neg.monotoneOn_slope_gt (mem_univ (0 : ℝ)))
    ⟨mem_univ s, hs⟩ ⟨mem_univ t₀, ht₀⟩ hst.le
  have hslope : (F (intrinsicGeodesic g hEnorm y w t₀) - F y) / t₀ ≤
      (F (intrinsicGeodesic g hEnorm y w s) - F y) / s := by
    simp only [Pi.neg_apply, slope_def_field, intrinsicGeodesic_zero, sub_zero] at hmono
    convert! neg_le_neg hmono using 1 <;> ring
  have hgain : F y + τ ≤ F (intrinsicGeodesic g hEnorm y w s) := by
    have hquot : b < (F (intrinsicGeodesic g hEnorm y w s) - F y) / s :=
      hw.1.trans_le hslope
    have hnum := (lt_div_iff₀ hs).mp hquot
    have heq : b * s = τ := by dsimp only [s]; field_simp [hb.ne']
    linarith
  refine ⟨intrinsicGeodesic g hEnorm y w s, hgain, ?_⟩
  have hed := intrinsicGeodesic_riemannianEDist_le g hEnorm y w hs.le
  have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.le)),
    intrinsicGeodesic_zero, sub_zero] at hd
  have hspeedBound : Real.sqrt (g.inner y w w) < b / a := hw.2
  calc
    dist y (intrinsicGeodesic g hEnorm y w s) ≤ Real.sqrt (g.inner y w w) * s := hd
    _ ≤ (b / a) * s := mul_le_mul_of_nonneg_right hspeedBound.le hs.le
    _ = τ / a := by dsimp only [s]; field_simp [ha.ne', hb.ne']

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrLocalStep.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrEulerSpeed.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal BigOperators
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

private theorem floor_mesh_index
    (a t mesh : ℝ) (hmesh : 0 < mesh) (N : ℕ)
    (hat : a ≤ t) (htN : t ≤ a + (N : ℝ) * mesh) :
    let i : ℕ := ⌊(t - a) / mesh⌋₊
    i ≤ N ∧ a + (i : ℝ) * mesh ≤ t ∧ t < a + (i : ℝ) * mesh + mesh := by
  dsimp only
  refine ⟨Nat.floor_le_of_le ((div_le_iff₀ hmesh).mpr (by linarith)), ?_, ?_⟩
  · have h := (le_div_iff₀ hmesh).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hat) hmesh.le))
    linarith
  · have h := (div_lt_iff₀ hmesh).mp (Nat.lt_floor_add_one ((t - a) / mesh))
    nlinarith

section Metric

variable {X : Type*} [MetricSpace X]

private theorem local_speed_of_nearest_mesh_limit
    (F : X → ℝ) {a T : ℝ} (haT : a < T)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (K : ℝ≥0)
    (node : ℕ → ℕ → X) (polygon : ℕ → ℝ → X) (eta : ℝ → X)
    (hmesh : Tendsto (fun n => (T - a) / (N n : ℝ)) atTop (𝓝 0))
    (hlevel : ∀ n i, i ≤ N n → F (node n i) = a + (i : ℝ) * ((T - a) / (N n : ℝ)))
    (hnearest : ∀ n i, i < N n →
      IsMinOn (dist (node n i))
        {z : X | a + ((i + 1 : ℕ) : ℝ) * ((T - a) / (N n : ℝ)) ≤ F z}
        (node n (i + 1)))
    (hpolyLip : ∀ n, LipschitzWith K (polygon n))
    (hpolyNode : ∀ n i, i ≤ N n →
      polygon n (a + (i : ℝ) * ((T - a) / (N n : ℝ))) = node n i)
    (hconv : TendstoUniformlyOn polygon eta atTop (Icc a T))
    {s : ℝ} (hs : s ∈ Icc a T) {a0 : ℝ} (ha0 : 0 < a0)
    (U : Set X) (hU : IsOpen U) (hp : eta s ∈ U)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hlocal : ∀ q ∈ U, ∀ tau : ℝ, 0 < tau → tau < epsilon →
      ∃ y : X, F q + tau ≤ F y ∧ dist q y ≤ tau / a0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ h : ℝ, 0 < h → h < delta → s + h ≤ T →
      dist (eta (s + h)) (eta s) ≤ h / a0 := by
  let mesh : ℕ → ℝ := fun n => (T - a) / (N n : ℝ)
  let time : ℕ → ℕ → ℝ := fun n i => a + (i : ℝ) * mesh n
  have hmeshpos (n : ℕ) : 0 < mesh n :=
    div_pos (sub_pos.mpr haT) (Nat.cast_pos.mpr (hN n))
  have htimeN (n : ℕ) : time n (N n) = T := by
    dsimp only [time, mesh]
    have hn : (N n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN n) : (0 : ℝ) < N n).ne'
    field_simp [hn]
    ring
  have htimeMono (n : ℕ) : Monotone (time n) := by
    intro i j hij
    simpa only [time, add_comm] using add_le_add_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (hmeshpos n).le) a
  have htimeStep (n i : ℕ) : time n (i + 1) = time n i + mesh n := by
    simp only [time, Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨rho, hrho, hball⟩ := Metric.isOpen_iff.mp hU (eta s) hp
  let delta : ℝ := rho / (4 * (K : ℝ) + 4)
  have hdenom : 0 < 4 * (K : ℝ) + 4 := by positivity
  have hdelta : 0 < delta := div_pos hrho hdenom
  have hdeltaeq : delta * (4 * (K : ℝ) + 4) = rho := div_mul_cancel₀ _ hdenom.ne'
  refine ⟨delta, hdelta, ?_⟩
  intro h hh hhdelta hshT
  have hsh : s + h ∈ Icc a T := ⟨hs.1.trans (by linarith), hshT⟩
  have hsmallmesh : ∀ᶠ n in atTop, mesh n < delta :=
    hmesh.eventually (gt_mem_nhds hdelta)
  have hlocalmesh : ∀ᶠ n in atTop, mesh n < epsilon :=
    hmesh.eventually (gt_mem_nhds hepsilon)
  have hclose : ∀ᶠ n in atTop, dist (polygon n s) (eta s) < rho / 2 :=
    (hconv.tendsto_at hs).eventually (Metric.ball_mem_nhds (eta s) (half_pos hrho))
  have hbound : ∀ᶠ n in atTop,
      dist (polygon n (s + h)) (polygon n s) ≤
        h / a0 + (2 * (K : ℝ) + 1 / a0) * mesh n := by
    filter_upwards [hsmallmesh, hlocalmesh, hclose] with n hnDelta hnEpsilon hnClose
    let i : ℕ := ⌊(s - a) / mesh n⌋₊
    let j : ℕ := ⌊(s + h - a) / mesh n⌋₊
    have hi : i ≤ N n ∧ time n i ≤ s ∧ s < time n i + mesh n :=
      floor_mesh_index a s (mesh n) (hmeshpos n) (N n) hs.1 (by
        change s ≤ time n (N n)
        rw [htimeN]
        exact hs.2)
    have hj : j ≤ N n ∧ time n j ≤ s + h ∧ s + h < time n j + mesh n :=
      floor_mesh_index a (s + h) (mesh n) (hmeshpos n) (N n) hsh.1 (by
        change s + h ≤ time n (N n)
        rw [htimeN]
        exact hsh.2)
    have hij : i ≤ j := Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith : s - a ≤ s + h - a) (hmeshpos n).le)
    have hnodeU : ∀ k, i ≤ k → k < j → node n k ∈ U := by
      intro k hik hkj
      have hkN : k ≤ N n := hkj.le.trans hj.1
      have hlow := htimeMono n hik
      have hupp := htimeMono n hkj.le
      have htdist : dist (time n k) s < delta := by
        rw [Real.dist_eq]
        apply abs_lt.mpr
        constructor <;> linarith [hi.2.2, hj.2.1]
      apply hball
      change dist (node n k) (eta s) < rho
      rw [← hpolyNode n k hkN]
      change dist (polygon n (time n k)) (eta s) < rho
      calc
        dist (polygon n (time n k)) (eta s) ≤
            dist (polygon n (time n k)) (polygon n s) + dist (polygon n s) (eta s) :=
          dist_triangle _ _ _
        _ ≤ K * dist (time n k) s + dist (polygon n s) (eta s) :=
          add_le_add ((hpolyLip n).dist_le_mul _ _) le_rfl
        _ < K * delta + rho / 2 :=
          add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_left htdist.le K.coe_nonneg) hnClose
        _ < rho := by nlinarith [mul_nonneg K.coe_nonneg hdelta.le]
    have hedge : ∀ k, i ≤ k → k < j →
        dist (node n k) (node n (k + 1)) ≤ mesh n / a0 := by
      intro k hik hkj
      have hkN : k < N n := hkj.trans_le hj.1
      obtain ⟨y, hy, hdist⟩ := hlocal (node n k) (hnodeU k hik hkj)
        (mesh n) (hmeshpos n) hnEpsilon
      have hyLevel : time n (k + 1) ≤ F y := by
        rw [htimeStep]
        change a + (k : ℝ) * ((T - a) / (N n : ℝ)) + mesh n ≤ F y
        rwa [hlevel n k hkN.le] at hy
      exact ((isMinOn_iff.mp (hnearest n k hkN)) y hyLevel).trans hdist
    have hnodesDist : dist (node n i) (node n j) ≤ (time n j - time n i) / a0 := by
      calc
        dist (node n i) (node n j) ≤
            ∑ k ∈ Finset.Ico i j, mesh n / a0 :=
          dist_le_Ico_sum_of_dist_le hij (fun {k} hik hkj => hedge k hik hkj)
        _ = ((j - i : ℕ) : ℝ) * (mesh n / a0) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = (time n j - time n i) / a0 := by
          rw [Nat.cast_sub hij]
          dsimp only [time]
          ring
    have hstartDist : dist (node n i) (polygon n s) ≤ K * mesh n := by
      rw [← hpolyNode n i hi.1]
      have hd := (hpolyLip n).dist_le_mul (time n i) s
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.2.1), neg_sub] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (by linarith [hi.2.2]) K.coe_nonneg)
    have hendDist : dist (polygon n (s + h)) (node n j) ≤ K * mesh n := by
      rw [← hpolyNode n j hj.1]
      have hd := (hpolyLip n).dist_le_mul (s + h) (time n j)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.2.1)] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (by linarith [hj.2.2]) K.coe_nonneg)
    have hspan : time n j - time n i ≤ h + mesh n := by linarith [hi.2.2, hj.2.1]
    calc
      dist (polygon n (s + h)) (polygon n s) ≤
          dist (polygon n (s + h)) (node n j) + dist (node n j) (polygon n s) :=
        dist_triangle _ _ _
      _ ≤ dist (polygon n (s + h)) (node n j) +
          (dist (node n j) (node n i) + dist (node n i) (polygon n s)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
      _ ≤ K * mesh n + ((time n j - time n i) / a0 + K * mesh n) :=
        add_le_add hendDist (add_le_add (by simpa only [dist_comm] using hnodesDist) hstartDist)
      _ ≤ K * mesh n + ((h + mesh n) / a0 + K * mesh n) :=
        add_le_add le_rfl
          (add_le_add (div_le_div_of_nonneg_right hspan ha0.le) le_rfl)
      _ = h / a0 + (2 * (K : ℝ) + 1 / a0) * mesh n := by ring
  have herror : Tendsto (fun n => (2 * (K : ℝ) + 1 / a0) * mesh n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmesh.const_mul (2 * (K : ℝ) + 1 / a0)
  have hupper : Tendsto (fun n => h / a0 + (2 * (K : ℝ) + 1 / a0) * mesh n)
      atTop (𝓝 (h / a0)) := by
    simpa only [add_zero] using herror.const_add (h / a0)
  exact le_of_tendsto_of_tendsto
    ((hconv.tendsto_at hsh).dist (hconv.tendsto_at hs)) hupper hbound

end Metric

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_nearest_superlevel_limit_with_local_speed
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      LipschitzWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta ∧
      eta a = x ∧ MapsTo eta (Icc a T) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a T, F (eta t) = t) ∧
      ∀ s ∈ Ico a T, ∀ v : TangentSpace I (eta s), g.inner (eta s) v v = 1 →
        ∀ a0 : ℝ, 0 < a0 → a0 < intrinsicRightDerivative g hEnorm F (eta s) v →
          ∃ delta : ℝ, 0 < delta ∧ ∀ h : ℝ, 0 < h → h < delta → s + h ≤ T →
            dist (eta (s + h)) (eta s) ≤ h / a0 := by
  obtain ⟨node, _v, polygon, phi, eta, hpolygons, _hphi, hmesh, hconv,
    hetaLip, hetaStart, hetaMaps, hetaLevel⟩ :=
    exists_nearest_superlevel_euler_limit g hEnorm F L hF hconc hC ha haT hTm hmax x hx
  refine ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, ?_⟩
  intro s hs w hw a0 ha0 hder
  obtain ⟨U, hU, hp, epsilon, hepsilon, hlocal⟩ :=
    exists_local_superlevel_step_of_positive_direction g hEnorm hF.continuous hconc
      (eta s) w hw ha0 hder
  apply local_speed_of_nearest_mesh_limit F haT (fun n => phi n + 1)
    (fun n => Nat.succ_pos (phi n))
    (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T)))
    (fun n => node (phi n)) (fun n => polygon (phi n)) eta hmesh
    ?_ ?_ ?_ ?_ hconv ⟨hs.1, hs.2.le⟩ ha0 U hU hp epsilon hepsilon hlocal
  · intro n i hi
    obtain ⟨_h0, hlevels, _hC, _hsteps, _hmin, _hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hlevels i hi
  · intro n i hi
    obtain ⟨_h0, _hlevels, _hC, hsteps, _hmin, _hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact (hsteps i hi).1
  · intro n
    obtain ⟨_h0, _hlevels, _hC, _hsteps, _hmin, hLip, _hstart, _hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hLip
  · intro n i hi
    obtain ⟨_h0, _hlevels, _hC, _hsteps, _hmin, _hLip, _hstart, hnodes, _hpieces,
      _hmaps, _hvalues⟩ := hpolygons (phi n)
    exact hnodes i hi

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrEulerSpeed.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrGradientSpeed.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

private theorem exists_positive_rate_inv_lt
    {r epsilon : ℝ} (hr : 0 < r) (hepsilon : 0 < epsilon) :
    ∃ a0 : ℝ, 0 < a0 ∧ a0 < r ∧ a0⁻¹ < r⁻¹ + epsilon := by
  let b : ℝ := r⁻¹ + epsilon / 2
  have hb : 0 < b := add_pos (inv_pos.mpr hr) (half_pos hepsilon)
  have hrb : r⁻¹ < b := by dsimp only [b]; linarith
  refine ⟨b⁻¹, inv_pos.mpr hb, ?_, ?_⟩
  · simpa only [one_div, inv_inv] using one_div_lt_one_div_of_lt (inv_pos.mpr hr) hrb
  · rw [inv_inv]
    dsimp only [b]
    linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_nearest_superlevel_limit_with_gradient_speed
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      LipschitzWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta ∧
      eta a = x ∧ MapsTo eta (Icc a T) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a T, F (eta t) = t) ∧
      ∀ s ∈ Ico a T,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
        G ≠ 0 ∧ 0 < Real.sqrt (g.inner (eta s) G G) ∧
          ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ h in 𝓝[>] (0 : ℝ),
            dist (eta (s + h)) (eta s) / h ≤
              (Real.sqrt (g.inner (eta s) G G))⁻¹ + epsilon := by
  obtain ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, hetaSpeed⟩ :=
    exists_nearest_superlevel_limit_with_local_speed
      g hEnorm F L hF hconc hC ha haT hTm hmax x hx
  obtain ⟨q, hq, _hqmax⟩ := hmax
  refine ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, ?_⟩
  intro s hs
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
  let r : ℝ := Real.sqrt (g.inner (eta s) G G)
  have hlt : F (eta s) < F q := by
    rw [hetaLevel s ⟨hs.1, hs.2.le⟩, hq]
    exact hs.2.trans hTm
  have hG : G ≠ 0 := intrinsicGeneralizedGradient_ne_zero_of_lt g hEnorm hF hconc hlt
  have hr : 0 < r :=
    (intrinsicGeneralizedGradient_norm_pos_le_of_lt g hEnorm hF hconc hlt).1
  refine ⟨hG, hr, ?_⟩
  intro epsilon hepsilon
  let U : TangentSpace I (eta s) := r⁻¹ • G
  obtain ⟨hUnorm, hUvalue, _hUmax, _hUunique⟩ :=
    intrinsicGeneralizedGradient_unit_maximizer g hEnorm hF hconc (eta s) hG
  have hunit : g.inner (eta s) U U = 1 := by
    have hsq := Real.sq_sqrt (gInner_self_nonneg g (eta s) U)
    rw [hUnorm, one_pow] at hsq
    exact hsq.symm
  have hvalue : intrinsicRightDerivative g hEnorm F (eta s) U = r := hUvalue
  obtain ⟨a0, ha0, ha0r, ha0inv⟩ := exists_positive_rate_inv_lt hr hepsilon
  obtain ⟨delta, hdelta, hlocal⟩ := hetaSpeed s hs U hunit a0 ha0 (by
    rw [hvalue]
    exact ha0r)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hdelta (sub_pos.mpr hs.2))] with h hh
  have hhdelta : h < delta := hh.2.trans_le (min_le_left _ _)
  have hhT : h < T - s := hh.2.trans_le (min_le_right _ _)
  have hdist := hlocal h hh.1 hhdelta (by linarith)
  have hquot : dist (eta (s + h)) (eta s) / h ≤ a0⁻¹ := by
    apply (div_le_iff₀ hh.1).mpr
    simpa only [div_eq_mul_inv, mul_comm] using hdist
  exact hquot.trans ha0inv.le

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrGradientSpeed.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrFiniteFlow.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
set_option backward.isDefEq.respectTransparency false in
private theorem hasMFDerivWithinAt_of_time_shift
    (eta : ℝ → M) (s : ℝ) (V : TangentSpace I (eta s))
    (hshift : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun h => eta (s + h)) (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ V)) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
      (ContinuousLinearMap.toSpanSingleton ℝ V) := by
  have htime : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t : ℝ => t - s) (Ici s) s (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id s).sub_const s).hasMFDerivAt.hasMFDerivWithinAt
  have houter : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
      (fun h => eta (s + h)) (Ici 0) (s - s)
      (ContinuousLinearMap.toSpanSingleton ℝ V) := by
    convert! hshift using 1
    simp only [sub_self]
  have hcomp := houter.comp (f := fun t : ℝ => t - s) s htime (by
    intro t ht
    change s ≤ t at ht
    change 0 ≤ t - s
    exact sub_nonneg.mpr ht)
  have hfun : (fun h => eta (s + h)) ∘ (fun t : ℝ => t - s) = eta := by
    funext t
    change eta (s + (t - s)) = eta t
    congr 1
    ring
  rw [hfun] at hcomp
  convert! hcomp using 1

set_option backward.isDefEq.respectTransparency false in
theorem exists_finite_normalized_ascent_curve
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a T m : ℝ} (ha : 0 ≤ a) (haT : a < T) (hTm : T < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      LipschitzWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta ∧
      eta a = x ∧ MapsTo eta (Icc a T) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a T, F (eta t) = t) ∧
      ∀ s ∈ Ico a T,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
        G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
          (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta s) G G)⁻¹ • G)) := by
  obtain ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, hetaSpeed⟩ :=
    exists_nearest_superlevel_limit_with_gradient_speed
      g hEnorm F L hF hconc hC ha haT hTm hmax x hx
  refine ⟨eta, hetaLip, hetaStart, hetaMaps, hetaLevel, ?_⟩
  intro s hs
  obtain ⟨hG, _hGnorm, hspeed⟩ := hetaSpeed s hs
  refine ⟨hG, ?_⟩
  have hlevel : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      F ((fun r => eta (s + r)) h) = F ((fun r => eta (s + r)) 0) + h := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with h hh
    simp only [add_zero]
    rw [hetaLevel (s + h) ⟨by linarith [hs.1, hh.1], by linarith [hh.2]⟩,
      hetaLevel s ⟨hs.1, hs.2.le⟩]
  have hzero := hasMFDerivWithinAt_normalized_intrinsicGeneralizedGradient
    g hEnorm hF hconc (fun h => eta (s + h))
    (by rw [add_zero]; exact hG) hlevel
    (by rw [add_zero]; simpa only [dist_comm] using hspeed)
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
  have hzero' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
      (fun h => eta (s + h)) (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta s) G G)⁻¹ • G)) := by
    rw [add_zero] at hzero
    exact hzero
  exact hasMFDerivWithinAt_of_time_shift eta s ((g.inner (eta s) G G)⁻¹ • G) hzero'

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrFiniteFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrMaximalFlow.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_maximal_normalized_ascent_curve
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z})
    {a m : ℝ} (ha : 0 ≤ a) (ham : a < m)
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (x : M) (hx : F x = a) :
    ∃ eta : ℝ → M,
      ContinuousOn eta (Icc a m) ∧ eta a = x ∧
      MapsTo eta (Icc a m) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc a m, F (eta t) = t) ∧
      (∀ s ∈ Ico a m,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
        G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
          (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta s) G G)⁻¹ • G))) ∧
      ∀ T ∈ Ioo a m,
        LipschitzOnWith
          (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T))) eta (Icc a T) := by
  classical
  let J := {T : ℝ // T ∈ Ioo a m}
  have hfinite (T : J) := exists_finite_normalized_ascent_curve
    g hEnorm F L hF hconc hC ha T.2.1 T.2.2 hmax x hx
  choose c hcLip hcStart hcMaps hcLevel hcDer using hfinite
  have hcAgree (T U : J) : EqOn (c T) (c U) (Icc a (min T.1 U.1)) := by
    apply eqOn_normalized_intrinsicGeneralizedGradient_overlap g hEnorm hF hconc
      (c T) (c U) (hcLip T).continuous.continuousOn (hcLip U).continuous.continuousOn
      (fun s hs => (hcDer T s hs).2) (fun s hs => (hcDer U s hs).2)
      (fun s hs => hcLevel T s ⟨hs.1, hs.2.le⟩)
      (fun s hs => hcLevel U s ⟨hs.1, hs.2.le⟩)
    exact (hcStart T).trans (hcStart U).symm
  let middle (s : ℝ) (hs : s ∈ Ico a m) : J :=
    ⟨(s + m) / 2, by constructor <;> linarith [hs.1, hs.2]⟩
  have hmiddle (s : ℝ) (hs : s ∈ Ico a m) : s < (middle s hs).1 := by
    dsimp only [middle]
    linarith [hs.2]
  let eta : ℝ → M := fun s => if hs : s ∈ Ico a m then c (middle s hs) s else x
  have hpatch (T : J) (s : ℝ) (hs : s ∈ Icc a T.1) : eta s = c T s := by
    have hsm : s ∈ Ico a m := ⟨hs.1, hs.2.trans_lt T.2.2⟩
    simp only [eta, dite_eq_left hsm]
    exact hcAgree (middle s hsm) T ⟨hs.1, le_min (hmiddle s hsm).le hs.2⟩
  have hetaData (s : ℝ) (hs : s ∈ Ico a m) :
      eta s ∈ {z : M | 0 ≤ F z} ∧ F (eta s) = s := by
    have hsT : s ∈ Icc a (middle s hs).1 := ⟨hs.1, (hmiddle s hs).le⟩
    rw [hpatch (middle s hs) s hsT]
    exact ⟨hcMaps (middle s hs) hsT, hcLevel (middle s hs) s hsT⟩
  have hetaStart : eta a = x := by
    have ha' : a ∈ Ico a m := ⟨le_rfl, ham⟩
    rw [hpatch (middle a ha') a ⟨le_rfl, (hmiddle a ha').le⟩]
    exact hcStart _
  have hetaCont : ContinuousOn eta (Ico a m) := by
    intro s hs
    let T := middle s hs
    have hsT : s < T.1 := hmiddle s hs
    apply (hcLip T).continuous.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      ?_ (hpatch T s ⟨hs.1, hsT.le⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsT)] with t ht htT
    exact hpatch T t ⟨ht.1, htT.le⟩
  have hetaDer (s : ℝ) (hs : s ∈ Ico a m) :
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta s)
      G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta s) G G)⁻¹ • G)) := by
    let T := middle s hs
    have hsT : s < T.1 := hmiddle s hs
    have hbase : eta s = c T s := hpatch T s ⟨hs.1, hsT.le⟩
    have hevent : eta =ᶠ[𝓝[Ici s] s] c T := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsT)] with t ht htT
      exact hpatch T t ⟨hs.1.trans ht, htT.le⟩
    have hdata := hcDer T s ⟨hs.1, hsT⟩
    refine ⟨?_, ?_⟩
    · rw [hbase]
      exact hdata.1
    · have hder := hdata.2.congr_of_eventuallyEq hevent hbase
      rw [← hbase] at hder
      exact hder
  have hetaDist (q : M) (_hqC : q ∈ {z : M | 0 ≤ F z}) (hqm : F q = m) :
      AntitoneOn (fun s => dist (eta s) q) (Ico a m) := by
    intro s hs t ht hst
    let T := middle t ht
    have htT : t < T.1 := hmiddle t ht
    have hsT : s ∈ Icc a T.1 := ⟨hs.1, hst.trans htT.le⟩
    have htT' : t ∈ Icc a T.1 := ⟨ht.1, htT.le⟩
    have hdist := antitoneOn_dist_fixed_normalized_intrinsicGeneralizedGradient
      g hEnorm hF hconc (c T) (hcLip T).continuous.continuousOn
      (fun r hr => (hcDer T r hr).2) q (by
        intro r hr
        rw [hcLevel T r ⟨hr.1, hr.2.le⟩, hqm]
        exact hr.2.le.trans T.2.2.le)
    change dist (eta t) q ≤ dist (eta s) q
    rw [hpatch T t htT', hpatch T s hsT]
    exact hdist hsT htT' hst
  obtain ⟨q, _hqC, _hqm, hbarCont, hbarEq, _hbarEnd, hbarData⟩ :=
    exists_continuous_level_extension_of_dist_antitone hC F hF.continuous.continuousOn
      eta ham hetaCont (fun s hs => (hetaData s hs).1)
      (fun s hs => (hetaData s hs).2) hetaDist
  let etaBar := Function.update eta m q
  have hbarPatch (T : J) (s : ℝ) (hs : s ∈ Icc a T.1) : etaBar s = c T s :=
    (hbarEq ⟨hs.1, hs.2.trans_lt T.2.2⟩).trans (hpatch T s hs)
  refine ⟨etaBar, hbarCont, ?_, (fun s hs => (hbarData s hs).1),
    (fun s hs => (hbarData s hs).2), ?_, ?_⟩
  · exact (hbarEq ⟨le_rfl, ham⟩).trans hetaStart
  · intro s hs
    have hbase : etaBar s = eta s := hbarEq hs
    have hevent : etaBar =ᶠ[𝓝[Ici s] s] eta := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2)] with t ht
      exact Function.update_of_ne ht.ne q eta
    have hdata := hetaDer s hs
    refine ⟨?_, ?_⟩
    · rw [hbase]
      exact hdata.1
    · have hder := hdata.2.congr_of_eventuallyEq hevent hbase
      rw [← hbase] at hder
      exact hder
  · intro T hT
    let U : J := ⟨T, hT⟩
    intro s hs t ht
    rw [hbarPatch U s hs, hbarPatch U t ht]
    exact hcLip U s t

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrMaximalFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrRetraction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
  (hconc : ∀ (p : M) (v : TangentSpace I p),
    ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
  (hC : IsCompact {z : M | 0 ≤ F z}) {m : ℝ}
  (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)

def selectedMaximalAscent (x : M) : ℝ → M :=
  if hx : 0 ≤ F x ∧ F x < m then
    (exists_maximal_normalized_ascent_curve g hEnorm F L hF hconc hC
      hx.1 hx.2 hmax x rfl).choose
  else fun _ => x

local notation "c" => selectedMaximalAscent g hEnorm F L hF hconc hC hmax


theorem selectedMaximalAscent_spec (x : M) (hx : 0 ≤ F x ∧ F x < m) :
    ContinuousOn (c x) (Icc (F x) m) ∧ c x (F x) = x ∧
      MapsTo (c x) (Icc (F x) m) {z : M | 0 ≤ F z} ∧
      (∀ t ∈ Icc (F x) m, F (c x t) = t) ∧
      (∀ t ∈ Ico (F x) m,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (c x t)
        G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (c x) (Ici t) t
          (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (c x t) G G)⁻¹ • G))) ∧
      ∀ T ∈ Ioo (F x) m,
        LipschitzOnWith (Real.toNNReal (Metric.diam {z : M | 0 ≤ F z} / (m - T)))
          (c x) (Icc (F x) T) := by
  unfold selectedMaximalAscent
  rw [dite_eq_left hx]
  exact (exists_maximal_normalized_ascent_curve g hEnorm F L hF hconc hC
    hx.1 hx.2 hmax x rfl).choose_spec

def sharafutdinovLevelMap (s : ℝ) (x : M) : M :=
  if s ≤ F x then x else c x s

local notation "R" => sharafutdinovLevelMap g hEnorm F L hF hconc hC hmax

theorem sharafutdinovLevelMap_of_le (s : ℝ) (x : M) (hs : s ≤ F x) : R s x = x := by
  simp only [sharafutdinovLevelMap, ite_eq_left hs]

theorem sharafutdinovLevelMap_eq_ascent (x : M) (hx : 0 ≤ F x ∧ F x < m)
    {s : ℝ} (hs : F x ≤ s) : R s x = c x s := by
  by_cases h : s ≤ F x
  · have heq : s = F x := le_antisymm h hs
    subst s
    rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax _ _ le_rfl]
    exact (selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx).2.1.symm
  · simp only [sharafutdinovLevelMap, ite_eq_right h]

theorem sharafutdinovLevelMap_level {s : ℝ} (hs : s ∈ Icc 0 m)
    {x : M} (hx : 0 ≤ F x) : F (R s x) = max (F x) s := by
  by_cases h : s ≤ F x
  · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x h,
      max_eq_left h]
  · have hxs : F x < s := lt_of_not_ge h
    have hx' : 0 ≤ F x ∧ F x < m := ⟨hx, hxs.trans_le hs.2⟩
    rw [sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx' hxs.le,
      (selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx').2.2.2.1
        s ⟨hxs.le, hs.2⟩, max_eq_right hxs.le]

theorem sharafutdinovLevelMap_image {s : ℝ} (hs : s ∈ Icc 0 m) :
    R s '' {z : M | 0 ≤ F z} = {z : M | s ≤ F z} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change s ≤ F (R s x)
    rw [sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax hs hx]
    exact le_max_right _ _
  · intro hy
    exact ⟨y, hs.1.trans hy,
      sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s y hy⟩


theorem sharafutdinovLevelMap_mapsTo {s : ℝ} (hs : s ∈ Icc 0 m) :
    MapsTo (R s) {z : M | 0 ≤ F z} {z : M | 0 ≤ F z} := by
  intro x hx
  change 0 ≤ F (R s x)
  rw [sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax hs hx]
  exact hx.trans (le_max_left _ _)

private theorem selectedMaximalAscent_dist_fixed
    (x y : M) (hx : 0 ≤ F x ∧ F x < m) {t : ℝ}
    (ht : t ∈ Icc (F x) m) (hty : t ≤ F y) : dist (c x t) y ≤ dist x y := by
  obtain ⟨hcont, hstart, _hmaps, hlevel, hder, _hlip⟩ :=
    selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx
  have hanti := antitoneOn_dist_fixed_normalized_intrinsicGeneralizedGradient
    g hEnorm hF hconc (c x) (a := F x) (b := t)
    (hcont.mono (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩))
    (fun u hu => (hder u ⟨hu.1, hu.2.trans_le ht.2⟩).2) y (by
      intro u hu
      rw [hlevel u ⟨hu.1, hu.2.le.trans ht.2⟩]
      exact hu.2.le.trans hty)
  have hd := hanti (show F x ∈ Icc (F x) t from ⟨le_rfl, ht.1⟩)
    (show t ∈ Icc (F x) t from ⟨ht.1, le_rfl⟩) ht.1
  simpa only [hstart] using hd

private theorem sharafutdinovLevelMap_dist_le_of_level_le
    {s : ℝ} (hs : s ∈ Icc 0 m) (x y : M)
    (hx : 0 ≤ F x) (hy : 0 ≤ F y) (hxy : F x ≤ F y) :
    dist (R s x) (R s y) ≤ dist x y := by
  by_cases hsx : s ≤ F x
  · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x hsx,
      sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s y (hsx.trans hxy)]
  · have hxs : F x < s := lt_of_not_ge hsx
    have hx' : 0 ≤ F x ∧ F x < m := ⟨hx, hxs.trans_le hs.2⟩
    rw [sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx' hxs.le]
    by_cases hsy : s ≤ F y
    · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s y hsy]
      exact selectedMaximalAscent_dist_fixed g hEnorm F L hF hconc hC hmax
        x y hx' ⟨hxs.le, hs.2⟩ hsy
    · have hys : F y < s := lt_of_not_ge hsy
      have hy' : 0 ≤ F y ∧ F y < m := ⟨hy, hys.trans_le hs.2⟩
      rw [sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax y hy' hys.le]
      obtain ⟨hxcont, _hxstart, _hxmaps, hxlevel, hxder, _hxlip⟩ :=
        selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx'
      obtain ⟨hycont, hystart, _hymaps, hylevel, hyder, _hylip⟩ :=
        selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax y hy'
      have hanti := antitoneOn_dist_normalized_intrinsicGeneralizedGradient
        g hEnorm hF hconc (c x) (c y) (a := F y) (b := s)
        (hxcont.mono (fun u hu => ⟨hxy.trans hu.1, hu.2.trans hs.2⟩))
        (hycont.mono (fun u hu => ⟨hu.1, hu.2.trans hs.2⟩))
        (fun u hu => (hxder u ⟨hxy.trans hu.1, hu.2.trans_le hs.2⟩).2)
        (fun u hu => (hyder u ⟨hu.1, hu.2.trans_le hs.2⟩).2) (by
          intro u hu
          rw [hxlevel u ⟨hxy.trans hu.1, hu.2.le.trans hs.2⟩,
            hylevel u ⟨hu.1, hu.2.le.trans hs.2⟩])
      have hd := hanti (show F y ∈ Icc (F y) s from ⟨le_rfl, hys.le⟩)
        (show s ∈ Icc (F y) s from ⟨hys.le, le_rfl⟩) hys.le
      change dist (c x s) (c y s) ≤ dist (c x (F y)) (c y (F y)) at hd
      rw [hystart] at hd
      exact hd.trans (selectedMaximalAscent_dist_fixed g hEnorm F L hF hconc hC hmax
        x y hx' ⟨hxy, hy'.2.le⟩ le_rfl)

theorem sharafutdinovLevelMap_lipschitzOnWith {s : ℝ} (hs : s ∈ Icc 0 m) :
    LipschitzOnWith 1 (R s) {z : M | 0 ≤ F z} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul]
  rcases le_total (F x) (F y) with hxy | hyx
  · exact sharafutdinovLevelMap_dist_le_of_level_le g hEnorm F L hF hconc hC hmax
      hs x y hx hy hxy
  · simpa only [dist_comm] using
      sharafutdinovLevelMap_dist_le_of_level_le g hEnorm F L hF hconc hC hmax
        hs y x hy hx hyx

theorem sharafutdinovLevelMap_continuousOn_orbit {x : M} (hx : 0 ≤ F x) :
    ContinuousOn (fun s => R s x) (Icc 0 m) := by
  have hxm : F x ≤ m := hmax.choose_spec.2 x
  by_cases hlt : F x < m
  · have hx' : 0 ≤ F x ∧ F x < m := ⟨hx, hlt⟩
    obtain ⟨hcont, hstart, _hmaps, _hlevel, _hder, _hlip⟩ :=
      selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx'
    have hmaxcont : Continuous (fun s : ℝ => max (F x) s) := continuous_const.max continuous_id
    have hc : ContinuousOn (fun s => c x (max (F x) s)) (Icc 0 m) :=
      hcont.comp hmaxcont.continuousOn (fun s hs =>
        ⟨le_max_left _ _, max_le hxm hs.2⟩)
    apply hc.congr
    intro s _hs
    change R s x = c x (max (F x) s)
    by_cases h : s ≤ F x
    · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x h,
        max_eq_left h, hstart]
    · rw [max_eq_right (le_of_not_ge h)]
      exact sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx'
        (le_of_not_ge h)
  · have heq : F x = m := le_antisymm hxm (le_of_not_gt hlt)
    apply (continuousOn_const : ContinuousOn (fun _ : ℝ => x) (Icc (0 : ℝ) m)).congr
    intro s hs
    exact sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x (by
      simpa only [heq] using hs.2)

theorem sharafutdinovLevelMap_hasMFDerivWithinAt_orbit {x : M} (hx : 0 ≤ F x)
    {t : ℝ} (hxt : F x ≤ t) (htm : t < m) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc (R t x)
    G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => R s x) (Ici t) t
      (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (R t x) G G)⁻¹ • G)) := by
  have hx' : 0 ≤ F x ∧ F x < m := ⟨hx, hxt.trans_lt htm⟩
  have hdata := (selectedMaximalAscent_spec g hEnorm F L hF hconc hC hmax x hx').2.2.2.2.1
    t ⟨hxt, htm⟩
  have hbase : R t x = c x t :=
    sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx' hxt
  have hevent : (fun s => R s x) =ᶠ[𝓝[Ici t] t] c x := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sharafutdinovLevelMap_eq_ascent g hEnorm F L hF hconc hC hmax x hx' (hxt.trans hs)
  refine ⟨?_, ?_⟩
  · rw [hbase]
    exact hdata.1
  · have hder := hdata.2.congr_of_eventuallyEq hevent hbase
    rw [← hbase] at hder
    exact hder

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrRetraction.lean ======
