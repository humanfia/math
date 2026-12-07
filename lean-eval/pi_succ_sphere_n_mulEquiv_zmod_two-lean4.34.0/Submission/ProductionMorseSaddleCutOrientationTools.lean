import Submission.ProductionMorseSaddleCriticalArcCutOrder
import Submission.ProductionMorseSaddleAutomaticOrientedAdapter
import Submission.ProductionMorseSaddleCyclicCutTools

/-!
# Analytic tools for the oriented cut parity

Metric, differential and chart-parameter lemmas feeding the orientation
argument of the saddle cut parity:

* same-time slices of the ambient cobordism are isometric to space;
* the intrinsic tamed flow moves points at speed at most one;
* uniform injectivity gaps and center gaps for an embedded Morse chart;
* the ambient spatial kernel field `spatialKerCross`, its smoothness, and
  its identification with the slice kernel fields;
* the chart diagonal tangent `saddleChartTangent`, whose parameter image is
  tangent to every quadratic level, spatially kernel-valued, and nonzero;
* the boundary-circle corner parametrization `saddleCornerParam` joining the
  two hyperbola ends over a marked critical end;
* one-variable sign propagation lemmas.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function Metric Filter
open scoped RealInnerProductSpace ContDiff Topology unitInterval

namespace Submission

variable {n : ℕ}

/-! ## Same-time isometry and spatial inner products -/

theorem dist_cobSpaceTime_same (x y : EuclideanSpace ℝ (Fin (n + 1)))
    (τ : ℝ) : dist (cobSpaceTime x τ) (cobSpaceTime y τ) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : cobSpaceTime x τ - cobSpaceTime y τ = spaceInclL (x - y) := by
    rw [spaceTime_eq x τ, spaceTime_eq y τ, map_sub]
    abel
  rw [h, norm_spaceInclL]

theorem inner_spaceInclL_left (a : EuclideanSpace ℝ (Fin (n + 1)))
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪spaceInclL a, w⟫ = ⟪a, spacePart w⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  have hlast : (spaceInclL a) (Fin.last (n + 1)) = 0 := by
    rw [spaceInclL_apply]
    exact spaceTime_apply_last a 0
  rw [hlast, inner_zero_left, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : (spaceInclL a) (Fin.castSucc i) = a i := by
    rw [spaceInclL_apply]
    exact spaceTime_apply_castSucc a 0 i
  rw [h1]
  rfl

/-- Vanishing spatial part and time coordinate force the zero vector. -/
theorem eq_zero_of_spacePart_tcoord_eq_zero
    {w : EuclideanSpace ℝ (Fin (n + 2))}
    (hs : spacePart w = 0) (htc : tcoord w = 0) : w = 0 := by
  have h := spaceTime_spacePart w
  rw [hs, htc] at h
  have h0 : cobSpaceTime (0 : EuclideanSpace ℝ (Fin (n + 1))) (0 : ℝ) =
      (0 : EuclideanSpace ℝ (Fin (n + 2))) := by
    rw [spaceTime_eq, map_zero, zero_smul, add_zero]
  rw [← h, h0]

/-! ## Unit speed bound for the intrinsic tamed flow -/

namespace TamedField

variable {X : FramedLevelSet n} (V : TamedField X)

theorem dist_flow_le (p : EuclideanSpace ℝ (Fin (n + 1))) (d : ℝ) :
    dist (V.flow p d) p ≤ |d| := by
  have key : ∀ u u' : ℝ, u' ≤ u →
      ‖V.flow p u - V.flow p u'‖ ≤ 1 * (u - u') := by
    intro u u' huu
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (f := V.flow p) (f' := fun z => V.v (V.flow p z)) (a := u') (b := u)
      (C := 1)
      (fun z _ => (V.hasDerivAt_flow p z).hasDerivWithinAt)
      (fun z _ => V.norm_le _)
      u ⟨huu, le_refl u⟩
  rcases le_total 0 d with h | h
  · rw [dist_eq_norm, abs_of_nonneg h]
    have h1 := key d 0 h
    rw [V.flow_zero] at h1
    linarith [h1]
  · rw [dist_comm, dist_eq_norm, abs_of_nonpos h]
    have h1 := key 0 d h
    rw [V.flow_zero] at h1
    linarith [h1]

end TamedField

/-! ## Uniform gaps for an embedded chart -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

theorem continuousOn_param (T : M.EmbeddedShrink) {r : ℝ}
    (hr : r < T.radius) :
    ContinuousOn M.param (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  intro u hu
  have hu' : ‖u‖ < T.radius := by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact lt_of_le_of_lt hu hr
  exact (T.param_differentiableAt u hu').continuousAt.continuousWithinAt

/-- A uniform injectivity gap: chart points staying `ε`-separated in
parameters remain uniformly separated in the ambient space. -/
theorem exists_param_separation_gap (T : M.EmbeddedShrink)
    {rmax : ℝ} (hrT : rmax < T.radius) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ rmax → ‖v‖ ≤ rmax →
      ε ≤ dist u v → δ ≤ dist (M.param u) (M.param v) := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {p | ‖p.1‖ ≤ rmax ∧ ‖p.2‖ ≤ rmax ∧ ε ≤ dist p.1 p.2} with hKdef
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, ?_⟩
    intro u v hu hv huv
    exact absurd (show (u, v) ∈ K from ⟨hu, hv, huv⟩) (by
      rw [hKe]; exact Set.notMem_empty _)
  · obtain ⟨p₁, hp₁⟩ := hKne
    have hrmax0 : 0 ≤ rmax := le_trans (norm_nonneg _) hp₁.1
    have hKclosed : IsClosed K := by
      have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) | ‖p.1‖ ≤ rmax} :=
        isClosed_le continuous_fst.norm continuous_const
      have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) | ‖p.2‖ ≤ rmax} :=
        isClosed_le continuous_snd.norm continuous_const
      have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) | ε ≤ dist p.1 p.2} :=
        isClosed_le continuous_const (continuous_fst.dist continuous_snd)
      have heq : K = {p : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) | ‖p.1‖ ≤ rmax} ∩
          ({p | ‖p.2‖ ≤ rmax} ∩ {p | ε ≤ dist p.1 p.2}) := rfl
      rw [heq]
      exact h1.inter (h2.inter h3)
    have hKbounded : Bornology.IsBounded K := by
      apply Bornology.IsBounded.subset
        (Metric.isBounded_closedBall (x := ((0, 0) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
          (r := rmax + rmax))
      intro p hp
      rw [Metric.mem_closedBall]
      have h1 : dist p.1 (0 : EuclideanSpace ℝ (Fin 2)) ≤ rmax := by
        rw [dist_zero_right]; exact hp.1
      have h2 : dist p.2 (0 : EuclideanSpace ℝ (Fin 2)) ≤ rmax := by
        rw [dist_zero_right]; exact hp.2.1
      calc
        dist p ((0, 0) : EuclideanSpace ℝ (Fin 2) ×
            EuclideanSpace ℝ (Fin 2)) =
            max (dist p.1 0) (dist p.2 0) := Prod.dist_eq
        _ ≤ rmax + rmax :=
          max_le (h1.trans (le_add_of_nonneg_right hrmax0))
            (h2.trans (le_add_of_nonneg_left hrmax0))
    have hKcompact : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded hKclosed hKbounded
    have hf : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
          dist (M.param p.1) (M.param p.2)) K := by
      have h1 : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
            M.param p.1) K := by
        apply (T.continuousOn_param hrT).comp continuousOn_fst
        intro p hp
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hp.1
      have h2 : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
            M.param p.2) K := by
        apply (T.continuousOn_param hrT).comp continuousOn_snd
        intro p hp
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hp.2.1
      exact continuous_dist.comp_continuousOn (h1.prodMk h2)
    obtain ⟨p₀, hp₀K, hp₀min⟩ := hKcompact.exists_isMinOn ⟨p₁, hp₁⟩ hf
    have hp₀pos : 0 < dist (M.param p₀.1) (M.param p₀.2) := by
      rw [dist_pos]
      intro heq
      have hne : p₀.1 ≠ p₀.2 := by
        intro h
        have := hp₀K.2.2
        rw [h, dist_self] at this
        linarith
      apply hne
      apply T.param_injOn _ _ heq
      · rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hp₀K.1 hrT
      · rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hp₀K.2.1 hrT
    refine ⟨dist (M.param p₀.1) (M.param p₀.2), hp₀pos, ?_⟩
    intro u v hu hv huv
    exact isMinOn_iff.mp hp₀min (u, v) ⟨hu, hv, huv⟩

/-- A uniform gap between the chart center and every chart point in a
compact shell of positive inner radius. -/
theorem exists_shell_center_gap (T : M.EmbeddedShrink)
    {r₁ rmax : ℝ} (h1 : 0 < r₁) (hrT : rmax < T.radius) :
    ∃ δ > 0, ∀ u : EuclideanSpace ℝ (Fin 2), r₁ ≤ ‖u‖ → ‖u‖ ≤ rmax →
      δ ≤ dist (M.param u) center := by
  obtain ⟨δ, hδ, hgap⟩ := T.exists_param_separation_gap hrT h1
  refine ⟨δ, hδ, ?_⟩
  intro u hu1 humax
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ rmax := by
    simp only [norm_zero]
    exact le_trans h1.le (le_trans hu1 humax)
  have h := hgap u 0 humax h0 (by rw [dist_zero_right]; exact hu1)
  rwa [M.param_zero] at h

end StandardMorseEventAt.EmbeddedShrink

/-! ## The slice kernel field against kernel vectors -/

/-- Nonvanishing inner product of the slice kernel field against a nonzero
spatial kernel vector. -/
theorem inner_sliceKerCross_ne_zero
    {G : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiff ℝ ∞ G) {τ : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hreg : Surjective (spatialDeriv G (cobSpaceTime x τ)))
    {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : spatialDeriv G (cobSpaceTime x τ) v = 0) (hv0 : v ≠ 0) :
    ⟪kerCross (sliceMap G τ) x, v⟫ ≠ 0 := by
  have hfd : fderiv ℝ (sliceMap G τ) x = spatialDeriv G (cobSpaceTime x τ) :=
    fderiv_sliceMap hG τ x
  have hregSet : x ∈ regularSet (sliceMap G τ) := by
    show Surjective (fderiv ℝ (sliceMap G τ) x)
    rw [hfd]
    exact hreg
  have hvker : fderiv ℝ (sliceMap G τ) x v = 0 := by
    rw [hfd]
    exact hv
  have hvspan : v ∈ Submodule.span ℝ {tauField (sliceMap G τ) x} :=
    (fderiv_eq_zero_iff_mem_span_tauField hregSet v).mp hvker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvspan
  have hkc : kerCross (sliceMap G τ) x ≠ 0 :=
    (kerCross_ne_zero_iff _ _).mpr hregSet
  have hcne : c ≠ 0 := by
    intro h0
    apply hv0
    rw [← hc, h0, zero_smul]
  have hinner : ⟪kerCross (sliceMap G τ) x, v⟫ =
      c * (‖kerCross (sliceMap G τ) x‖⁻¹ *
        ‖kerCross (sliceMap G τ) x‖ ^ 2) := by
    rw [← hc, tauField, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    try ring
  rw [hinner]
  apply mul_ne_zero hcne
  apply mul_ne_zero
  · exact inv_ne_zero (norm_ne_zero_iff.mpr hkc)
  · have : 0 < ‖kerCross (sliceMap G τ) x‖ := norm_pos_iff.mpr hkc
    positivity

/-- The inner product against the normalized slice kernel field has the sign
of the inner product against the unnormalized one. -/
theorem inner_tauField_eq_smul_inner_kerCross
    {G : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin n)}
    (τ : ℝ) (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪tauField (sliceMap G τ) x, v⟫ =
      ‖kerCross (sliceMap G τ) x‖⁻¹ * ⟪kerCross (sliceMap G τ) x, v⟫ := by
  rw [tauField, real_inner_smul_left]

/-! ## The chart diagonal tangent -/

/-- Two-coordinate extensionality for the Morse chart plane. -/
theorem euclideanFinTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  apply (WithLp.equiv 2 _).injective
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The coordinate-swap tangent vector: tangent to every level of the saddle
quadratic. -/
def saddleChartTangent (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pairToMorseParam (u 1, u 0)

@[simp] theorem saddleChartTangent_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    saddleChartTangent u 0 = u 1 := by
  rw [saddleChartTangent, pairToMorseParam_apply_zero]

@[simp] theorem saddleChartTangent_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    saddleChartTangent u 1 = u 0 := by
  rw [saddleChartTangent, pairToMorseParam_apply_one]

theorem saddleChartTangent_ne_zero {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) : saddleChartTangent u ≠ 0 := by
  intro h
  apply hu
  have h0 : u 1 = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simpa using this
  have h1 : u 0 = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simpa using this
  apply euclideanFinTwo_ext
  · simpa using h1
  · simpa using h0

/-- The saddle quadratic, as a function on the chart. -/
theorem hasFDerivAt_saddleQuadratic (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) =>
      morseQuadratic .saddle (w 0, w 1))
      ((2 * u 0) • (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
        (2 * u 1) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) u := by
  have hfun0 : (fun w : EuclideanSpace ℝ (Fin 2) => w 0) =
      ⇑(EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)) := rfl
  have hfun1 : (fun w : EuclideanSpace ℝ (Fin 2) => w 1) =
      ⇑(EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)) := rfl
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w 0)
      (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u := by
    rw [hfun0]
    exact (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w 1)
      (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u := by
    rw [hfun1]
    exact (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt
  have hsq0 := h0.mul h0
  have hsq1 := h1.mul h1
  have hdiff := hsq0.sub hsq1
  have heq : ((fun w : EuclideanSpace ℝ (Fin 2) => w 0) *
      (fun w : EuclideanSpace ℝ (Fin 2) => w 0) -
      (fun w : EuclideanSpace ℝ (Fin 2) => w 1) *
      fun w : EuclideanSpace ℝ (Fin 2) => w 1) =
      fun w : EuclideanSpace ℝ (Fin 2) =>
        morseQuadratic .saddle (w 0, w 1) := by
    funext w
    simp only [Pi.sub_apply, Pi.mul_apply, morseQuadratic]
    ring
  rw [heq] at hdiff
  have hDeq : ((2 * u 0) • (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
      (2 * u 1) • (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) =
      (u 0 • (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        u 0 • (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
        (u 1 • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          u 1 • (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) := by
    ext w
    show (2 * u 0) * w 0 - (2 * u 1) * w 1 =
      (u 0 * w 0 + u 0 * w 0) - (u 1 * w 1 + u 1 * w 1)
    ring
  rw [hDeq]
  exact hdiff

/-- The chart diagonal tangent annihilates the saddle quadratic
derivative. -/
theorem saddleQuadratic_fderiv_saddleChartTangent
    (u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
      morseQuadratic .saddle (w 0, w 1)) u (saddleChartTangent u) = 0 := by
  rw [(hasFDerivAt_saddleQuadratic u).fderiv]
  show (2 * u 0) * saddleChartTangent u 0 -
    (2 * u 1) * saddleChartTangent u 1 = 0
  rw [saddleChartTangent_apply_zero, saddleChartTangent_apply_one]
  ring

/-! ## One-variable sign propagation -/

/-- Near a zero with nonvanishing derivative, the product of the function
value, the displacement and the derivative is positive. -/
theorem hasDerivAt_sign_prod {ψ : ℝ → ℝ} {y₀ dψ : ℝ}
    (hψ : HasDerivAt ψ dψ y₀) (hψ0 : ψ y₀ = 0) (hd : dψ ≠ 0) :
    ∃ δ > 0, ∀ y : ℝ, |y - y₀| < δ → y ≠ y₀ →
      0 < ψ y * (y - y₀) * dψ := by
  have hlim := hasDerivAt_iff_tendsto_slope.mp hψ
  have habs : 0 < |dψ| / 2 := by positivity
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hlim (|dψ| / 2) habs
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyne
  have hymem : y ∈ ({y₀}ᶜ : Set ℝ) := hyne
  have hdist : dist y y₀ < δ := by rwa [Real.dist_eq]
  have h := hclose hymem hdist
  rw [Real.dist_eq] at h
  have hyne' : y - y₀ ≠ 0 := sub_ne_zero.mpr hyne
  have hslope : slope ψ y₀ y = ψ y / (y - y₀) := by
    rw [slope_def_field, hψ0, sub_zero]
  have hkey : |ψ y / (y - y₀) - dψ| < |dψ| / 2 := by
    rw [← hslope]
    exact h
  have hratio : 0 < ψ y / (y - y₀) * dψ := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have h1 : ψ y / (y - y₀) < dψ / 2 := by
        have h2 := abs_lt.mp hkey
        rw [abs_of_neg hneg] at h2
        linarith [h2.2]
      have h2 : ψ y / (y - y₀) < 0 := by linarith
      exact mul_pos_of_neg_of_neg h2 hneg
    · have h1 : dψ / 2 < ψ y / (y - y₀) := by
        have h2 := abs_lt.mp hkey
        rw [abs_of_pos hpos] at h2
        linarith [h2.1]
      have h2 : 0 < ψ y / (y - y₀) := by linarith
      exact mul_pos h2 hpos
  have hsq : 0 < (y - y₀) ^ 2 := by
    have := abs_pos.mpr hyne'
    nlinarith [abs_nonneg (y - y₀), sq_abs (y - y₀)]
  have hexp : ψ y / (y - y₀) * dψ * (y - y₀) ^ 2 =
      ψ y * (y - y₀) * dψ := by
    field_simp
    try ring
  nlinarith [mul_pos hratio hsq]

/-- Sign propagation along an interval for a nonvanishing continuous
function. -/
theorem pos_of_continuousOn_Icc_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b))
    (hne : ∀ y ∈ Set.Icc a b, g y ≠ 0) (ha : 0 < g a) : 0 < g b := by
  rcases lt_or_gt_of_ne (hne b ⟨hab, le_rfl⟩) with hneg | hpos
  · exfalso
    have hmem : (0 : ℝ) ∈ Set.Icc (g b) (g a) := ⟨hneg.le, ha.le⟩
    have hIV := intermediate_value_Icc' hab hg hmem
    obtain ⟨y, hy, hy0⟩ := hIV
    exact hne y hy hy0
  · exact hpos

end Submission
