-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CanonicalWitnessComparisonTransport.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapComparisonTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckScaleStability
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonParabolicScaling
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonScalarCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBoundary
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapTransport
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalToleranceMonotone
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CrossModelDistanceTransfer

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CanonicalWitnessComparisonTransport.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold I3 ∞ P]
  [T2Space P] [SigmaCompactSpace P]

private local instance canonicalWitnessComparisonTransportC1 : IsManifold I3 1 P :=
  IsManifold.of_le (n := ∞) (by decide)

private theorem StrongNeck.comparison_jet_differentiableWithinAt_of_buffer
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := P) D} (hS : IsSolutionOn S)
    {eps a t : ℝ} {x : P} (nk : StrongNeck S eps x t)
    (hbuffer : a < t - (S.scalar t x)⁻¹) (hslab : Icc a t ⊆ D.carrier)
    (hreg : Ioo a t ⊆ D.regular)
    (q : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0)
    (y : Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    (v : Fin 2 → TangentSpace IC y) :
    DifferentiableWithinAt ℝ (fun r => nk.comparison.jet q r y v) (Icc (-1 : ℝ) 0) s := by
  let Q : ℝ := S.scalar t x
  have hQ : 0 < Q := nk.Q_pos
  have hstart : parabolicTime t Q (-1) = t - Q⁻¹ := by
    simp only [parabolicTime, neg_div, one_div, sub_eq_add_neg]
  have hat : a < parabolicTime t Q (-1) := by rw [hstart]; exact hbuffer
  have hct : parabolicTime t Q (-1) < t := by
    rw [hstart]
    exact sub_lt_self _ (inv_pos.mpr hQ)
  let w : Fin 2 → TangentSpace I3 (nk.map y) := fun j => mfderiv IC I3 nk.map y (v j)
  have hsource0 := (tensor0SEvalCLM (I := I3) (x := nk.map y) w).contDiff.comp_contDiffOn
    (metricTensor_contDiffOn_time S hS hat hct hslab hreg (nk.map y))
  have htime : ContDiff ℝ ∞ (parabolicTime t Q) :=
    contDiff_const.add (contDiff_id.div_const Q)
  have hmap : MapsTo (parabolicTime t Q) (Icc (-1) 0)
      (Icc (parabolicTime t Q (-1)) t) := by
    intro r hr
    constructor
    · dsimp only [parabolicTime]
      linarith [div_le_div_of_nonneg_right hr.1 hQ.le]
    · change t + r / Q ≤ t
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hr.2 hQ.le)
  have hsource : ContDiffOn ℝ ∞
      (fun r => (S.base.metric (parabolicTime t Q r)).inner (nk.map y) (w 0) (w 1))
      (Icc (-1) 0) := by
    have hh := hsource0.comp htime.contDiffOn hmap
    change ContDiffOn ℝ ∞
      (fun r => metricTensorField (S.base.metric (parabolicTime t Q r)) (nk.map y) w)
      (Icc (-1) 0) at hh
    simpa only [metricTensorField_apply] using hh
  have hscaled : ContDiffOn ℝ ∞
      (fun r => (rescaledMetric S t (S.scalar t x) nk.Q_pos r).inner
        (nk.map y) (w 0) (w 1)) (Icc (-1) 0) := by
    simpa only [rescaledMetric, scaleMetric_inner, SolutionOn.family,
      Function.comp_def, smul_eq_mul, Q] using hsource.const_smul Q
  have hpull : ContDiffOn ℝ ∞ (fun r => nk.comparison.pullback r y v) (Icc (-1) 0) :=
    hscaled.congr (fun r _ => nk.comparison.pullback_eq r y hy v)
  have hcylinder : ContDiffOn ℝ ∞
      (fun r => (nk.cylinder.metric r).inner y (v 0) (v 1)) (Icc (-1) 0) := by
    have hh : ContDiff ℝ ∞ (fun r : ℝ =>
        2 * (1 - r) * inner ℝ
          (show ThreeSpace from mfderiv I2 I3 (fun z : Sphere 2 => (z : ThreeSpace)) y.1 (v 0).1)
          (show ThreeSpace from mfderiv I2 I3 (fun z : Sphere 2 => (z : ThreeSpace)) y.1 (v 1).1) +
            (v 0).2 * (v 1).2) := by fun_prop
    exact hh.contDiffOn.congr (fun r hr => nk.cylinder.inner_eq r hr.2 y (v 0) (v 1))
  have hzero : ContDiffOn ℝ ∞ (fun r => nk.comparison.jet 0 r y v) (Icc (-1) 0) :=
    (hpull.sub hcylinder).congr (fun r _ => nk.comparison.jet_zero r y v)
  exact (DifferentialGeometry.Analysis.contDiffWithinAt_derivWithin_tower
    (f := fun b r => nk.comparison.jet b r y v)
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0)) hs (hzero s hs)
    (fun b r hr => nk.comparison.jet_succ b r hr y hy v) q).differentiableWithinAt (by simp)

theorem StrongNeck.exists_rescaled_transport_tolerances
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := P) D} (hS : IsSolutionOn S)
    {alpha a t : ℝ} {p : P} (nk : StrongNeck S (neckModelTolerance alpha) p t)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (hbuffer : a < t - (S.scalar t p)⁻¹) (hslab : Icc a t ⊆ D.carrier)
    (hreg : Ioo a t ⊆ D.regular)
    (U : TopologicalSpace.Opens P) (hUcompact : IsCompact (closure (U : Set P)))
    {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U)
    (houter : ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map y ∈ K) :
    ∃ eta beta : ℝ, 0 < eta ∧ 0 < beta ∧
      ∀ c : ℝ, ∀ hc : 0 < c, |c - S.scalar t p| < eta →
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N],
      ∀ {D' : RealTimeInterval} (S' : SolutionOn (I := I3) (M := N) D'), IsSolutionOn S' →
      ∀ {x : N} {t' : ℝ} (hQ : 0 < S'.scalar t' x) {b : ℝ}, b < -1 →
      MapsTo (parabolicTime t' (S'.scalar t' x)) (Icc b 0) D'.carrier →
      MapsTo (parabolicTime t' (S'.scalar t' x)) (Ioo b 0) D'.regular →
      ∀ F : PartialDiffeomorph I3 I3 P N ∞, (U : Set P) ⊆ F.source → F p = x →
      MetricComparisonOn (rescaledMetric S t c hc) (rescaledMetric S' t' (S'.scalar t' x) hQ)
        F U (Icc (-1 : ℝ) 0) ⌈(2 * alpha)⁻¹⌉₊ beta →
      ∃ nk' : StrongNeck S' (2 * alpha) x t',
        nk'.map = partialDiffeomorphTransMixed nk.map F := by
  have htarget : 0 < neckSourceTolerance alpha := neckSourceTolerance_pos ha
  have hQ₀ : 0 < S.scalar t p := nk.Q_pos
  obtain ⟨eta, beta, heta, hbeta, htransfer⟩ :=
    exists_rescaledMetric_comparison_tolerance_on_compact S hS (a := a) (t := t) (depth := 1)
      (Q := S.scalar t p) zero_lt_one hQ₀ (by rwa [one_div]) hslab hreg U hUcompact hK hKU
      ⌈(2 * alpha)⁻¹⌉₊ htarget
  refine ⟨eta, beta, heta, hbeta, ?_⟩
  intro c hc hnear N _ _ _ _ _ D' S' hS' x t' hQ b hb hdomain hregular F hF hbase C
  have ht' : t' ∈ D'.carrier := by
    have hh := hdomain (show (0 : ℝ) ∈ Icc b 0 from ⟨by linarith, le_rfl⟩)
    simpa only [parabolicTime_zero] using hh
  let T := parabolicSolution S' t' (S'.scalar t' x) hQ ht'
  have hT : IsSolutionOn T := parabolicSolution_isSolutionOn S' hS' t' (S'.scalar t' x) hQ ht'
  obtain ⟨cmp⟩ := htransfer c hc hnear N T hT hb hdomain hregular F hF C
  have htime : Icc (t' - (S'.scalar t' x)⁻¹) t' ⊆ D'.carrier := by
    intro r hr
    let s := (r - t') * S'.scalar t' x
    have hs : s ∈ Icc b 0 := by
      have hlo := mul_le_mul_of_nonneg_right hr.1 hQ.le
      have hi : (S'.scalar t' x)⁻¹ * S'.scalar t' x = 1 := inv_mul_cancel₀ hQ.ne'
      dsimp only [s]
      constructor
      · nlinarith
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hQ.le
    have hh := hdomain hs
    have heq : parabolicTime t' (S'.scalar t' x) s = r := by
      dsimp only [parabolicTime, s]
      rw [mul_div_cancel_right₀ _ hQ.ne']
      ring
    rwa [heq] at hh
  have hat : a < t := hbuffer.trans (sub_lt_self _ (inv_pos.mpr hQ₀))
  have ht : t ∈ D.carrier := hslab ⟨hat.le, le_rfl⟩
  let R := parabolicSolution S t (S.scalar t p) hQ₀ ht
  have hR : IsSolutionOn R := parabolicSolution_isSolutionOn S hS t (S.scalar t p) hQ₀ ht
  have ha₁ : (a - t) * S.scalar t p < -1 := by
    have hh := mul_lt_mul_of_pos_right hbuffer hQ₀
    rw [sub_mul, inv_mul_cancel₀ hQ₀.ne'] at hh
    nlinarith
  have hRmem : ∀ r, (a - t) * S.scalar t p ≤ r → r ≤ 0 →
      a ≤ parabolicTime t (S.scalar t p) r ∧ parabolicTime t (S.scalar t p) r ≤ t := by
    intro r hr₁ hr₂
    have hlo : a - t ≤ r / S.scalar t p := (le_div_iff₀ hQ₀).mpr hr₁
    have hhi : r / S.scalar t p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr₂ hQ₀.le
    change a ≤ t + r / S.scalar t p ∧ t + r / S.scalar t p ≤ t
    constructor <;> linarith
  have hRdomain : Icc ((a - t) * S.scalar t p) 0 ⊆
      (parabolicInterval D t (S.scalar t p) ht).carrier := fun r hr =>
    hslab (hRmem r hr.1 hr.2)
  have hRregular : Ioo ((a - t) * S.scalar t p) 0 ⊆
      (parabolicInterval D t (S.scalar t p) ht).regular := by
    intro r hr
    have hlo : a - t < r / S.scalar t p := (lt_div_iff₀ hQ₀).mpr hr.1
    have hhi : r / S.scalar t p < 0 := div_neg_of_neg_of_pos hr.2 hQ₀
    apply hreg
    change a < t + r / S.scalar t p ∧ t + r / S.scalar t p < t
    constructor <;> linarith
  apply nk.exists_transport_of_local_comparisons hQ F cmp ha hsmall htarget.le le_rfl
    le_rfl hbase houter (hKU.trans hF) htime
  · intro q s hs z hz v
    obtain ⟨y, hy, rfl⟩ := hz
    exact (cmp.jet_contDiffOn_of_solutions R hR T hT ha₁ hb (by norm_num : (-1 : ℝ) < 0)
      hRdomain hRregular hdomain hregular q (nk.map y) (houter y hy) v s hs
      ).differentiableWithinAt (by simp)
  · intro q s hs _hu y hy v
    have hsub := neck_window_subset_of_le (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    exact nk.comparison_jet_differentiableWithinAt_of_buffer hS hbuffer hslab hreg q hs y
      (hsub hy) v

theorem exists_tolerance_abs_metricScalarAt_sub_lt (h : ℝ → SmoothRiemannianMetric I3 P)
    (s : ℝ) (y : P) {eta : ℝ} (heta : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N]
        {g : ℝ → SmoothRiemannianMetric I3 N} {F : PartialDiffeomorph I3 I3 P N ∞}
        {A : Set P} {times : Set ℝ} {order : ℕ},
        MetricComparisonOn h g F A times order delta →
        ∀ U : TopologicalSpace.Opens P, (U : Set P) ⊆ F.source → (U : Set P) ⊆ A →
        s ∈ times → 2 ≤ order → y ∈ U →
        |metricScalarAt (g s) (F y) - metricScalarAt (h s) y| < eta := by
  let B := normSq0S (h s) y 4 (metricRm04At (h s) y)
  let Kb := (Module.finrank ℝ ThreeSpace : ℝ) * Real.sqrt B
  have hRic : ∀ v w : TangentSpace I3 y, |ricciTensor (h s) y v w| ≤
      Kb * Real.sqrt ((h s).inner y v v) * Real.sqrt ((h s).inner y w w) := by
    apply abs_ricciTensor_le_of_riemannOp_le (h s)
    intro a b c
    have hh := riemannOp_normSq_le_of_rmNormSq_le (h s) y (le_refl B) a b c
    refine (Real.sqrt_le_sqrt hh).trans (le_of_eq ?_)
    rw [Real.sqrt_mul' _ (inner_self_nonneg (h s) y c),
      Real.sqrt_mul' _ (inner_self_nonneg (h s) y b),
      Real.sqrt_mul' _ (inner_self_nonneg (h s) y a)]
  have hlim := scalarComparisonC_tendsto 3 Kb
  have h0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), scalarComparisonC 3 e Kb < eta := hlim (Iio_mem_nhds heta)
  obtain ⟨delta, hpos, hone, hsmall⟩ := (h0.and (h1.and h2)).exists
  refine ⟨delta, hpos, ?_⟩
  intro N _ _ _ _ _ g F A times order C U hU hUA hs horder hy
  exact (C.scalar_sub_le_of_ricci_bound U hU hUA hs hpos.le hone horder hy hRic).trans_lt hsmall

theorem StrongNeck.exists_transport_tolerance_of_metricComparisonOn
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := P) D} (hS : IsSolutionOn S)
    {alpha a t : ℝ} {p : P} (nk : StrongNeck S (neckModelTolerance alpha) p t)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (hbuffer : a < t - 2 * (S.scalar t p)⁻¹) (hslab : Icc a t ⊆ D.carrier)
    (hreg : Ioo a t ⊆ D.regular)
    (U : TopologicalSpace.Opens P) (hUcompact : IsCompact (closure (U : Set P)))
    {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U)
    (houter : ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map y ∈ K) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N],
      ∀ {D' : RealTimeInterval} (S' : SolutionOn (I := I3) (M := N) D'), IsSolutionOn S' →
      Icc a t ⊆ D'.carrier → Ioo a t ⊆ D'.regular →
      ∀ F : PartialDiffeomorph I3 I3 P N ∞, (U : Set P) ⊆ F.source →
      MetricComparisonOn S.base.metric S'.base.metric F U
        (Icc (t - 2 * (S.scalar t p)⁻¹) t) ⌈(2 * alpha)⁻¹⌉₊ delta →
      ∃ nk' : StrongNeck S' (2 * alpha) (F p) t,
        nk'.map = partialDiffeomorphTransMixed nk.map F := by
  set Q := S.scalar t p
  have hQ : 0 < Q := nk.Q_pos
  have hQinv : 0 < Q⁻¹ := inv_pos.mpr hQ
  have hbuffer' : a < t - Q⁻¹ := by linarith
  obtain ⟨eta, beta, heta, hbeta, htransfer⟩ := nk.exists_rescaled_transport_tolerances hS ha
    hsmall hbuffer' hslab hreg U hUcompact hK hKU houter
  obtain ⟨delta₁, hdelta₁, hscalar⟩ :=
    exists_tolerance_abs_metricScalarAt_sub_lt S.base.metric t p (lt_min heta (half_pos hQ))
  set order := ⌈(2 * alpha)⁻¹⌉₊
  set L := (max 1 (Real.sqrt (Q / 2))⁻¹) ^ order
  have hL1 : 1 ≤ L := one_le_pow₀ (le_max_left _ _)
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  refine ⟨min delta₁ (beta / L), lt_min hdelta₁ (div_pos hbeta hLpos), ?_⟩
  intro N _ _ _ _ _ D' S' hS' hslab' hreg' F hF C
  have ht : t ∈ Icc (t - 2 * Q⁻¹) t := ⟨by linarith, le_rfl⟩
  have horder2 : 2 ≤ order := by
    have h1 : (1 : ℝ) < (2 * alpha)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
    have h2 : 1 < order := Nat.lt_ceil.mpr (by exact_mod_cast h1)
    omega
  have hcenter : (nk.center, (0 : ℝ)) ∈ (univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹ : Set Cylinder) :=
    ⟨trivial, neg_neg_of_pos (inv_pos.mpr ha), inv_pos.mpr ha⟩
  have hpU : p ∈ (U : Set P) := by
    have hh := hKU (houter _ hcenter)
    rwa [nk.center_eq] at hh
  have hclose := hscalar N (C.mono (subset_refl _) le_rfl (min_le_left _ _)) U hF
    (subset_refl _) ht horder2 hpU
  change |S'.scalar t (F p) - Q| < min eta (Q / 2) at hclose
  set c := S'.scalar t (F p)
  have hceta : |c - Q| < eta := hclose.trans_le (min_le_left _ _)
  have hcQ : Q / 2 < c := by
    have hh := (abs_lt.mp (hclose.trans_le (min_le_right _ _))).1
    linarith
  have hc : 0 < c := (half_pos hQ).trans hcQ
  have hcinv : c⁻¹ ≤ 2 * Q⁻¹ := by
    have hh := inv_anti₀ (half_pos hQ) hcQ.le
    rw [inv_div, div_eq_mul_inv] at hh
    exact hh
  have hmap : MapsTo (parabolicTime t c) (Icc (-1) 0) (Icc (t - 2 * Q⁻¹) t) := by
    intro s hs
    have hlo : -1 / c ≤ s / c := div_le_div_of_nonneg_right hs.1 hc.le
    rw [neg_div, one_div] at hlo
    have hhi : s / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hc.le
    change t - 2 * Q⁻¹ ≤ t + s / c ∧ t + s / c ≤ t
    constructor <;> linarith
  have hat : a < t - 2 * Q⁻¹ := hbuffer
  have hwin : t - 2 * Q⁻¹ < t := by linarith
  have hdiff : ∀ b s, s ∈ Icc (-1 : ℝ) 0 → ∀ y ∈ (U : Set P),
      ∀ v : Fin 2 → TangentSpace I3 y,
        DifferentiableWithinAt ℝ (fun r => C.jet b r y v) (Icc (t - 2 * Q⁻¹) t)
          (parabolicTime t c s) := by
    intro b s hs y hy v
    exact (C.jet_contDiffOn_of_solutions S hS S' hS' hat hat hwin hslab hreg hslab' hreg'
      b y hy v (parabolicTime t c s) (hmap hs)).differentiableWithinAt (by simp)
  have hscaled := C.parabolicRescale t c hc order le_rfl (Icc (-1) 0)
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0)) hmap hdiff
  have hroot : Real.sqrt (Q / 2) ≤ Real.sqrt c := Real.sqrt_le_sqrt hcQ.le
  have hfactor : (max 1 (Real.sqrt c)⁻¹) ^ order ≤ L := by
    apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    exact max_le_max le_rfl (inv_anti₀ (Real.sqrt_pos.mpr (half_pos hQ)) hroot)
  have hdelta : (max 1 (Real.sqrt c)⁻¹) ^ order * min delta₁ (beta / L) ≤ beta := by
    have hm : min delta₁ (beta / L) ≤ beta / L := min_le_right _ _
    have hm0 : 0 ≤ min delta₁ (beta / L) := (lt_min hdelta₁ (div_pos hbeta hLpos)).le
    calc (max 1 (Real.sqrt c)⁻¹) ^ order * min delta₁ (beta / L)
        ≤ L * (beta / L) := mul_le_mul hfactor hm hm0 hLpos.le
      _ = beta := mul_div_cancel₀ _ hLpos.ne'
  have hb : (a - t) * c < -1 := by
    have h1 : a - t < -c⁻¹ := by linarith
    have hh := mul_lt_mul_of_pos_right h1 hc
    rwa [neg_mul, inv_mul_cancel₀ hc.ne'] at hh
  have hmem : ∀ r, (a - t) * c ≤ r → r ≤ 0 →
      a ≤ parabolicTime t c r ∧ parabolicTime t c r ≤ t := by
    intro r hr₁ hr₂
    have hlo : a - t ≤ r / c := (le_div_iff₀ hc).mpr hr₁
    have hhi : r / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr₂ hc.le
    change a ≤ t + r / c ∧ t + r / c ≤ t
    constructor <;> linarith
  have hdomain : MapsTo (parabolicTime t c) (Icc ((a - t) * c) 0) D'.carrier :=
    fun r hr => hslab' (hmem r hr.1 hr.2)
  have hregular : MapsTo (parabolicTime t c) (Ioo ((a - t) * c) 0) D'.regular := by
    intro r hr
    have hlo : a - t < r / c := (lt_div_iff₀ hc).mpr hr.1
    have hhi : r / c < 0 := div_neg_of_neg_of_pos hr.2 hc
    apply hreg'
    change a < t + r / c ∧ t + r / c < t
    constructor <;> linarith
  exact htransfer c hc hceta N S' hS' hc hb hdomain hregular F hF rfl
    (hscaled.mono (subset_refl _) le_rfl hdelta)

theorem LocalNeck.exists_transport_tolerance_of_metricComparisonOn
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := P) D} (hS : IsSolutionOn S)
    {alpha a t : ℝ} {p : P} {V : Set P} (L : LocalNeck S (neckModelTolerance alpha) p t V)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (hbuffer : a < t - 2 * (S.scalar t p)⁻¹) (hslab : Icc a t ⊆ D.carrier)
    (hreg : Ioo a t ⊆ D.regular)
    (U : TopologicalSpace.Opens P) (hUcompact : IsCompact (closure (U : Set P)))
    {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U)
    (houter : ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, L.strong.map y ∈ K) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N],
      ∀ {D' : RealTimeInterval} (S' : SolutionOn (I := I3) (M := N) D'), IsSolutionOn S' →
      Icc a t ⊆ D'.carrier → Ioo a t ⊆ D'.regular →
      ∀ F : PartialDiffeomorph I3 I3 P N ∞, (U : Set P) ⊆ F.source →
      MetricComparisonOn S.base.metric S'.base.metric F U
        (Icc (t - 2 * (S.scalar t p)⁻¹) t) ⌈(2 * alpha)⁻¹⌉₊ delta →
      ∃ L' : LocalNeck S' (2 * alpha) (F p) t (F '' V),
        L'.strong.map = partialDiffeomorphTransMixed L.strong.map F := by
  obtain ⟨delta, hdelta, htransport⟩ := L.strong.exists_transport_tolerance_of_metricComparisonOn
    hS ha hsmall hbuffer hslab hreg U hUcompact hK hKU houter
  refine ⟨delta, hdelta, ?_⟩
  intro N _ _ _ _ _ D' S' hS' hslab' hreg' F hF C
  obtain ⟨nk', hmap⟩ := htransport N S' hS' hslab' hreg' F hF C
  have hregion : nk'.region = F '' V := by
    change nk'.map '' (univ ×ˢ Icc (-10 : ℝ) 10) = F '' V
    rw [hmap]
    exact (Set.image_image (fun y : P => F y) L.strong.map (univ ×ˢ Icc (-10 : ℝ) 10)).symm.trans
      (congrArg (fun W : Set P => F '' W) L.region_eq.symm)
  have hout : ∃ out : LocalNeck S' (2 * alpha) (F p) t nk'.region,
      out.strong.map = partialDiffeomorphTransMixed L.strong.map F :=
    ⟨nk'.toLocalNeck, hmap⟩
  rwa [hregion] at hout

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CanonicalWitnessComparisonTransport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapComparisonTransport.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

section Restriction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]

def MetricComparisonOn.restrictTimes {h : ℝ → SmoothRiemannianMetric J N}
    {g : ℝ → SmoothRiemannianMetric I3 M} {F : N → M} {U : Set N} {times times' : Set ℝ}
    {order : ℕ} {eps : ℝ} (C : MetricComparisonOn h g F U times order eps)
    (hsub : times' ⊆ times) (huniq : UniqueDiffOn ℝ times')
    (hdiff : ∀ b, ∀ s ∈ times', ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace J y,
      DifferentiableWithinAt ℝ (fun a => C.jet b a y v) times s) :
    MetricComparisonOn h g F U times' order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ b s hs y hy v := (C.jet_succ b s (hsub hs) y hy v).trans
    (derivWithin_subset hsub (huniq s hs) (hdiff b s hs y hy v)).symm
  equivalence s hs := C.equivalence s (hsub hs)
  close a b hab s hs := C.close a b hab s (hsub hs)

end Restriction

variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold I3 ∞ P]
  [T2Space P] [SigmaCompactSpace P]

theorem LocalCap.exists_transport_tolerance_of_metricComparisonOn
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := P) D} (hS : IsSolutionOn S)
    {alpha eps a b t : ℝ} {x : P} {W : Set P} (L : LocalCap S eps x t W)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) (heps : eps ≤ neckModelTolerance alpha)
    (hab : a < b) (hwindow : ∀ i, b ≤ t - 2 * (S.scalar t (L.chain.centers i))⁻¹)
    (hslab : Icc a t ⊆ D.carrier) (hreg : Ioo a t ⊆ D.regular)
    (V : TopologicalSpace.Opens P) (hVcompact : IsCompact (closure (V : Set P)))
    {K : Set P} (hK : IsCompact K) (hKV : K ⊆ V) (hWK : W ⊆ K)
    (houter : ∀ i, ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, (L.chain.necks i).map y ∈ K) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N],
      ∀ {D' : RealTimeInterval} (S' : SolutionOn (I := I3) (M := N) D'), IsSolutionOn S' →
      Icc a t ⊆ D'.carrier → Ioo a t ⊆ D'.regular →
      ∀ F : PartialDiffeomorph I3 I3 P N ∞, (V : Set P) ⊆ F.source →
      MetricComparisonOn S.base.metric S'.base.metric F V (Icc b t) ⌈(2 * alpha)⁻¹⌉₊ delta →
      ∃ L' : LocalCap S' (2 * alpha) (F x) t (F '' W),
        L'.tubeMap = L.tubeMap.trans F ∧ L'.tube = F '' L.tube ∧
          L'.core.carrier = F '' L.core.carrier := by
  have hmodel : neckModelTolerance alpha < 1 / 11 :=
    (neckModelTolerance_le alpha).trans_lt (by linarith)
  have heps2 : eps ≤ 2 * alpha := heps.trans ((neckModelTolerance_le alpha).trans (by linarith))
  let L₁ := L.monoEps heps hmodel
  let L₂ := L.monoEps heps2 hsmall
  have hbuffer : ∀ i, a < t - 2 * (S.scalar t (L.chain.centers i))⁻¹ :=
    fun i => hab.trans_le (hwindow i)
  have htransport := fun i : Fin L.chain.count =>
    (L₁.chain.necks i).exists_transport_tolerance_of_metricComparisonOn hS ha hsmall
      (hbuffer i) hslab hreg V hVcompact hK hKV (houter i)
  choose delta hdelta htr using htransport
  have hne : (Finset.univ : Finset (Fin L.chain.count)).Nonempty :=
    ⟨⟨0, L.chain.count_pos⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne delta, (Finset.lt_inf'_iff hne).mpr fun i _ => hdelta i, ?_⟩
  intro N _ _ _ _ _ D' S' hS' hslab' hreg' F hF C
  have hbt : b < t := by
    have hQ := (L.chain.necks ⟨0, L.chain.count_pos⟩).Q_pos
    have h0 := hwindow ⟨0, L.chain.count_pos⟩
    have := inv_pos.mpr hQ
    linarith
  have hjet : ∀ q, ∀ y ∈ (V : Set P), ∀ v : Fin 2 → TangentSpace I3 y,
      ContDiffOn ℝ ∞ (fun s => C.jet q s y v) (Icc b t) := fun q y hy v =>
    C.jet_contDiffOn_of_solutions S hS S' hS' hab hab hbt hslab hreg hslab' hreg' q y hy v
  have hneck : ∀ i, ∃ nk' : StrongNeck S' (2 * alpha) (F (L.chain.centers i)) t,
      nk'.map = partialDiffeomorphTransMixed (L₁.chain.necks i).map F := by
    intro i
    have hQ := (L.chain.necks i).Q_pos
    have hlt : t - 2 * (S.scalar t (L.chain.centers i))⁻¹ < t := by
      have := inv_pos.mpr hQ
      linarith
    have hsub : Icc (t - 2 * (S.scalar t (L.chain.centers i))⁻¹) t ⊆ Icc b t :=
      Icc_subset_Icc_left (hwindow i)
    exact htr i N S' hS' hslab' hreg' F hF
      ((C.restrictTimes hsub (uniqueDiffOn_Icc hlt) fun q s hs y hy v =>
        ((hjet q y hy v).differentiableOn (by simp) s (hsub hs))).mono (subset_refl _) le_rfl
        (Finset.inf'_le _ (Finset.mem_univ i)))
  choose necks hmap using hneck
  have hW : W ⊆ F.source := hWK.trans (hKV.trans hF)
  have htube : L₂.tube ⊆ F.source :=
    subset_union_right.trans (L₂.union_eq.ge.trans hW)
  exact ⟨LocalCap.map L₂ F hW (orderedNeckChainTransport L₂.chain F htube necks hmap),
    rfl, rfl, rfl⟩

theorem exists_tolerance_depth_image_of_metricComparisonOn
    (h : ℝ → SmoothRiemannianMetric I3 P) (s : ℝ) (x : P) {A : Set P}
    {rho R margin : ℝ} (hmargin : 0 < margin) (hQ : 0 < metricScalarAt (h s) x)
    (hrho : 0 ≤ rho) (hroom : 3 * rho < R)
    (hcpt : IsCompact (riemannianClosedBallOf (I := I3) (h s) x R))
    (hA : A ⊆ riemannianClosedBallOf (I := I3) (h s) x rho)
    (hdeep : ∀ y ∈ A,
      10000 / Real.sqrt (metricScalarAt (h s) x) + margin ≤ metricDistance (h s) x y) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N]
        {g : ℝ → SmoothRiemannianMetric I3 N} {F : PartialDiffeomorph I3 I3 P N ∞}
        {U : TopologicalSpace.Opens P} {times : Set ℝ} {order : ℕ},
        MetricComparisonOn h g F U times order delta →
        riemannianClosedBallOf (I := I3) (h s) x R ⊆ U → (U : Set P) ⊆ F.source →
        s ∈ times → 2 ≤ order →
        ∀ y ∈ F '' A,
          10000 / Real.sqrt (metricScalarAt (g s) (F x)) ≤ metricDistance (g s) (F x) y := by
  set Q := metricScalarAt (h s) x
  set A₀ := 10000 / Real.sqrt Q
  set X := A₀ + margin / 2
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hA₀ : 0 < A₀ := div_pos (by norm_num) hsQ
  have hX : 0 < X := by positivity
  have hAX : A₀ < X := by
    change A₀ < A₀ + margin / 2
    linarith
  have hRpos : 0 < R := by linarith
  set Rlow := (10000 / X) ^ 2
  have hsqrtQ : Real.sqrt Q = 10000 / A₀ := by
    rw [div_div_cancel₀ (by norm_num : (10000 : ℝ) ≠ 0)]
  have hXl : 10000 / X < Real.sqrt Q := by
    rw [hsqrtQ]
    exact div_lt_div_of_pos_left (by norm_num) hA₀ hAX
  have hlowQ : Rlow < Q := by
    have h0 : 0 ≤ 10000 / X := by positivity
    calc Rlow = (10000 / X) ^ 2 := rfl
      _ < Real.sqrt Q ^ 2 := pow_lt_pow_left₀ hXl h0 (by norm_num)
      _ = Q := Real.sq_sqrt hQ.le
  obtain ⟨delta₁, hdelta₁, hscalar⟩ :=
    exists_tolerance_abs_metricScalarAt_sub_lt h s x (sub_pos.mpr hlowQ)
  have hc₁ : Continuous fun e : ℝ =>
      Real.sqrt (1 - e) * R - Real.sqrt (1 + e) * (3 * rho) := by fun_prop
  have hc₂ : Continuous fun e : ℝ => Real.sqrt (1 - e) * (A₀ + margin) - X := by fun_prop
  have h₁ : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < Real.sqrt (1 - e) * R - Real.sqrt (1 + e) * (3 * rho) := by
    apply (hc₁.tendsto 0).eventually (lt_mem_nhds _)
    simp only [sub_zero, add_zero, Real.sqrt_one, one_mul]
    linarith
  have h₂ : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < Real.sqrt (1 - e) * (A₀ + margin) - X := by
    apply (hc₂.tendsto 0).eventually (lt_mem_nhds _)
    simp only [sub_zero, Real.sqrt_one, one_mul, X]
    linarith
  have h0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have h3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h₁' : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      0 < Real.sqrt (1 - e) * R - Real.sqrt (1 + e) * (3 * rho) := nhdsWithin_le_nhds h₁
  have h₂' : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < Real.sqrt (1 - e) * (A₀ + margin) - X :=
    nhdsWithin_le_nhds h₂
  obtain ⟨e, hepos, hone, he₁, he₂⟩ := (h0.and (h3.and (h₁'.and h₂'))).exists
  refine ⟨min delta₁ e, lt_min hdelta₁ hepos, ?_⟩
  intro N _ _ _ _ _ g F U times order C hball hsource hs horder y hy
  obtain ⟨z, hz, rfl⟩ := hy
  set d := min delta₁ e
  have hd0 : 0 ≤ d := (lt_min hdelta₁ hepos).le
  have hde : d ≤ e := min_le_right _ _
  have hd1 : d < 1 := hde.trans_lt hone
  have hxball : x ∈ riemannianClosedBallOf (I := I3) (h s) x R := by
    change riemannianEDistOf (I := I3) (h s) x x ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact zero_le
  have hclose := hscalar N (C.mono (subset_refl _) le_rfl (min_le_left _ _)) U hsource
    (subset_refl _) hs horder (hball hxball)
  have hRlow : Rlow < metricScalarAt (g s) (F x) := by
    have := (abs_lt.mp hclose).1
    linarith
  have hRlow0 : 0 < Rlow := by positivity
  have hsqrt : 10000 / X < Real.sqrt (metricScalarAt (g s) (F x)) := by
    have hh := Real.sqrt_lt_sqrt hRlow0.le hRlow
    rwa [Real.sqrt_sq (by positivity)] at hh
  have hleft : 10000 / Real.sqrt (metricScalarAt (g s) (F x)) < X := by
    have hh := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 10000) (by positivity) hsqrt
    rwa [div_div_cancel₀ (by norm_num : (10000 : ℝ) ≠ 0)] at hh
  have hsqrt_le : Real.sqrt (1 - e) ≤ Real.sqrt (1 - d) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le' : Real.sqrt (1 + d) ≤ Real.sqrt (1 + e) := Real.sqrt_le_sqrt (by linarith)
  have hroom' : Real.sqrt (1 + d) * (3 * rho) < Real.sqrt (1 - d) * R := by
    have h3r : 0 ≤ 3 * rho := by linarith
    calc Real.sqrt (1 + d) * (3 * rho) ≤ Real.sqrt (1 + e) * (3 * rho) :=
          mul_le_mul_of_nonneg_right hsqrt_le' h3r
      _ < Real.sqrt (1 - e) * R := by linarith
      _ ≤ Real.sqrt (1 - d) * R := mul_le_mul_of_nonneg_right hsqrt_le hRpos.le
  have hequiv : ∀ w ∈ riemannianClosedBallOf (I := I3) (h s) x R, ∀ v : TangentSpace I3 w,
      (1 - d) * (h s).inner w v v ≤
          (g s).inner (F w) (mfderiv I3 I3 (F : P → N) w v) (mfderiv I3 I3 (F : P → N) w v) ∧
        (g s).inner (F w) (mfderiv I3 I3 (F : P → N) w v) (mfderiv I3 I3 (F : P → N) w v) ≤
          (1 + d) * (h s).inner w v v := by
    intro w hw v
    have hmem := hball hw
    have hh := C.equivalence s hs w hmem v
    rwa [C.pullback_eq s w hmem (fun _ => v)] at hh
  have hxrho : x ∈ riemannianClosedBallOf (I := I3) (h s) x rho := by
    change riemannianEDistOf (I := I3) (h s) x x ≤ ENNReal.ofReal rho
    rw [riemannianEDistOf_self]
    exact zero_le
  have htransfer := (crossModel_metricDistance_transfer (h s) (g s) F x hRpos hd0 hd1 hrho hcpt
    (hball.trans hsource) hequiv hroom' x hxrho z (hA hz)).1
  have hmid : X ≤ Real.sqrt (1 - d) * (A₀ + margin) := by
    have hh : X ≤ Real.sqrt (1 - e) * (A₀ + margin) := by linarith
    exact hh.trans (mul_le_mul_of_nonneg_right hsqrt_le (by linarith))
  have hdz := hdeep z hz
  have hfin : Real.sqrt (1 - d) * (A₀ + margin) ≤ Real.sqrt (1 - d) * metricDistance (h s) x z :=
    mul_le_mul_of_nonneg_left hdz (Real.sqrt_nonneg _)
  linarith

theorem LocalCap.exists_deep_transport_tolerance_of_metricComparisonOn
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := P) D} (hS : IsSolutionOn S)
    {alpha eps a b t rho R margin : ℝ} {x : P} {W : Set P} (L : LocalCap S eps x t W)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) (heps : eps ≤ neckModelTolerance alpha)
    (hab : a < b) (hwindow : ∀ i, b ≤ t - 2 * (S.scalar t (L.chain.centers i))⁻¹)
    (hslab : Icc a t ⊆ D.carrier) (hreg : Ioo a t ⊆ D.regular)
    (V : TopologicalSpace.Opens P) (hVcompact : IsCompact (closure (V : Set P)))
    {K : Set P} (hK : IsCompact K) (hKV : K ⊆ V) (hWK : W ⊆ K)
    (houter : ∀ i, ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, (L.chain.necks i).map y ∈ K)
    (hQ : 0 < S.scalar t x) (hmargin : 0 < margin) (hrho : 0 ≤ rho) (hroom : 3 * rho < R)
    (hball : riemannianClosedBallOf (I := I3) (S.base.metric t) x R ⊆ K)
    (htube : L.tube ⊆ riemannianClosedBallOf (I := I3) (S.base.metric t) x rho)
    (hdeep : ∀ y ∈ L.tube,
      10000 / Real.sqrt (S.scalar t x) + margin ≤ metricDistance (S.base.metric t) x y) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N],
      ∀ {D' : RealTimeInterval} (S' : SolutionOn (I := I3) (M := N) D'), IsSolutionOn S' →
      Icc a t ⊆ D'.carrier → Ioo a t ⊆ D'.regular →
      ∀ F : PartialDiffeomorph I3 I3 P N ∞, (V : Set P) ⊆ F.source →
      MetricComparisonOn S.base.metric S'.base.metric F V (Icc b t) ⌈(2 * alpha)⁻¹⌉₊ delta →
      ∃ L' : LocalCap S' (2 * alpha) (F x) t (F '' W),
        L'.tubeMap = L.tubeMap.trans F ∧ L'.tube = F '' L.tube ∧
          L'.core.carrier = F '' L.core.carrier ∧
          ∀ y ∈ L'.tube,
            10000 / Real.sqrt (S'.scalar t (F x)) ≤ metricDistance (S'.base.metric t) (F x) y := by
  obtain ⟨delta₁, hdelta₁, hcap⟩ := L.exists_transport_tolerance_of_metricComparisonOn hS ha
    hsmall heps hab hwindow hslab hreg V hVcompact hK hKV hWK houter
  have hcpt : IsCompact (riemannianClosedBallOf (I := I3) (S.base.metric t) x R) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hball
  obtain ⟨delta₂, hdelta₂, hdepth⟩ := exists_tolerance_depth_image_of_metricComparisonOn
    S.base.metric t x hmargin hQ hrho hroom hcpt htube hdeep
  refine ⟨min delta₁ delta₂, lt_min hdelta₁ hdelta₂, ?_⟩
  intro N _ _ _ _ _ D' S' hS' hslab' hreg' F hF C
  obtain ⟨L', htm, ht, hc⟩ := hcap N S' hS' hslab' hreg' F hF
    (C.mono (subset_refl _) le_rfl (min_le_left _ _))
  have hbt : b < t := by
    have hQi := (L.chain.necks ⟨0, L.chain.count_pos⟩).Q_pos
    have h0 := hwindow ⟨0, L.chain.count_pos⟩
    have := inv_pos.mpr hQi
    linarith
  have horder2 : 2 ≤ ⌈(2 * alpha)⁻¹⌉₊ := by
    have h1 : (1 : ℝ) < (2 * alpha)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
    have h2 : 1 < ⌈(2 * alpha)⁻¹⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
    omega
  refine ⟨L', htm, ht, hc, ?_⟩
  rw [ht]
  exact hdepth N (C.mono (subset_refl _) le_rfl (min_le_right _ _)) (hball.trans hKV)
    hF ⟨hbt.le, le_rfl⟩ horder2

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapComparisonTransport.lean ======
