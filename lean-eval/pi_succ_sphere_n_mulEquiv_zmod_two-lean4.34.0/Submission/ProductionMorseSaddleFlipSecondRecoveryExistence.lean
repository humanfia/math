import Submission.ProductionMorseSaddleCutParityDescent
import Submission.ProductionMorseSaddleCutParityWitness
import Submission.ProductionMorseSaddleOrientedCutParityMain
import Submission.ProductionMorseSaddleFlowCompatibilityExistence
import Submission.ProductionMorseSaddleSignedFlowbox

/-!
# Existence of the flip-second recovery: the oriented cut parity closes

Under a negative-side merge, the four marked chart ends lie on one
before-slice orbit at the small cover radius.  Its uniform cyclic cut
structure singles out two exterior cuts avoiding the whole open chart.
Flowing forward from a cut's source mark stays inside the cut, so the
signed local flow box, the explicit lower-branch derivative, and the chart
kernel pairing determine on which side of its mark each exterior cut leaves
the chart.  The chart kernel pairing has constant sign along the connected
corner-and-segment graph joining the boundary ends, so the two ends of an
exterior cut carry opposite checkerboard signs; endpoint-pair injectivity
excludes the flip-first matching, forcing every exterior cut to join the two
ends of one positive branch — a flip-second pair.  Safe flow onto the
critical slice produces the center-avoiding flip-second arc consumed by the
trap, and the oriented cut parity follows unconditionally.

Main results:

* `exists_flipSecondArcWitness_of_negativeMerge`;
* `chronologicalSaddleFlipSecondRecovery`;
* `chronologicalSaddleOrientedCutParity` — the unconditional parity.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function Metric Filter
open scoped RealInnerProductSpace ContDiff Topology unitInterval

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}

/-- **Recovery of the flip-second arc.**  A negative-side merge produces a
center-avoiding punctured critical arc joining the two ends of one positive
local branch. -/
theorem exists_flipSecondArcWitness_of_negativeMerge
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hneg : D.chronologicalSaddleNegativeOrbit t ht hindex .negative =
      D.chronologicalSaddleNegativeOrbit t ht hindex .positive)
    (Cov : ChronologicalSaddleSmallEndCover D t ht) :
    Nonempty (ChronologicalSaddleFlipSecondArcWitness D t ht Cov) := by
  classical
  -- ## Phase 1: data fixed before the scale
  have hσ_pos := Cov.sigma_pos
  have hσ_T := Cov.sigma_lt_embedded
  have hσ_M : Cov.sigma < (D.position.eventModel t ht).radius :=
    hσ_T.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hepr_pos := D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hepr_T := D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  have hCD := D.eventModel_param_contDiffAt_one t ht
  obtain ⟨εc, hεc, hcenterCov⟩ :=
    D.eventModel_covers_fiber_within_morseRadius t ht hσ_pos
  have hcritnorm : ∀ pl : SaddleBranch × SaddleBranch,
      ‖saddleCriticalBoundaryEndParam pl Cov.sigma‖ = Cov.sigma := by
    intro pl
    exact norm_saddlePositiveBoundaryEndParam pl.1 pl.2 hσ_pos
      (by nlinarith only [hσ_pos])
  have hBEcrit : ∀ pl : SaddleBranch × SaddleBranch,
      (D.position.eventModel t ht).saddleCriticalBoundaryEnd pl Cov.sigma =
        (D.position.eventModel t ht).param
          (saddleCriticalBoundaryEndParam pl Cov.sigma) := by
    intro pl
    simp [StandardMorseEventAt.saddleCriticalBoundaryEnd,
      saddleCriticalBoundaryEndParam,
      StandardMorseEventAt.saddlePositiveBoundaryEnd,
      StandardMorseEventAt.localPoint]
  have hcritmem : ∀ pl : SaddleBranch × SaddleBranch,
      (D.position.eventModel t ht).saddleCriticalBoundaryEnd pl Cov.sigma ∈
        StandardMorseEventAt.puncturedCriticalSlice
          D.signedOutput.cobordism (D.position.eventCenter t ht) :=
    fun pl =>
      (D.chronologicalEventEmbeddedShrink t ht).saddleCriticalBoundaryEnd_mem_puncturedCriticalSlice
        hindex pl hσ_pos hσ_T
  have hgEnd_pos : ∀ pl : SaddleBranch × SaddleBranch,
      0 < dist ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
        Cov.sigma) (D.position.eventCenter t ht) := by
    intro pl
    rw [dist_pos]
    exact (hcritmem pl).2.2
  set gmin : ℝ := saddleFourEndMin (fun pl =>
    dist ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
      Cov.sigma) (D.position.eventCenter t ht)) with hgmindef
  have hgmin_pos : 0 < gmin := saddleFourEndMin_pos hgEnd_pos
  have hgmin_le : ∀ pl, gmin ≤
      dist ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
        Cov.sigma) (D.position.eventCenter t ht) :=
    fun pl => saddleFourEndMin_le _ pl
  -- coordinate sign neighborhoods at the four critical ends
  have hsigns : ∀ pl : SaddleBranch × SaddleBranch, ∃ ε > 0,
      ∀ u : EuclideanSpace ℝ (Fin 2),
        ‖u‖ < D.chronologicalSaddleEndpointParamRadius t ht →
        dist ((D.position.eventModel t ht).param u)
          ((D.position.eventModel t ht).param
            (saddleCriticalBoundaryEndParam pl Cov.sigma)) < ε →
        0 < signedBranch pl.1 (u 0) ∧ 0 < signedBranch pl.2 (u 1) := by
    intro pl
    obtain ⟨ε₁, hε₁, h₁⟩ :=
      (D.chronologicalEventEmbeddedShrink t ht).exists_param_signedBranch_neighborhood
        (D.chronologicalEventFullRadiusSmooth t ht) pl.1 0
        (saddleCriticalBoundaryEndParam pl Cov.sigma)
        hepr_pos hepr_T (le_refl _)
        (by rw [hcritnorm pl]; exact hσ_T)
        (StandardMorseEventAt.EmbeddedShrink.saddleCriticalBoundaryEndParam_first_sign
          pl hσ_pos)
    obtain ⟨ε₂, hε₂, h₂⟩ :=
      (D.chronologicalEventEmbeddedShrink t ht).exists_param_signedBranch_neighborhood
        (D.chronologicalEventFullRadiusSmooth t ht) pl.2 1
        (saddleCriticalBoundaryEndParam pl Cov.sigma)
        hepr_pos hepr_T (le_refl _)
        (by rw [hcritnorm pl]; exact hσ_T)
        (StandardMorseEventAt.EmbeddedShrink.saddleCriticalBoundaryEndParam_second_sign
          pl hσ_pos)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    intro u hu hd
    exact ⟨h₁ u hu (hd.trans_le (min_le_left _ _)),
      h₂ u hu (hd.trans_le (min_le_right _ _))⟩
  set εsg : ℝ := saddleFourEndMin (fun pl => (hsigns pl).choose)
    with hεsgdef
  have hεsg_pos : 0 < εsg :=
    saddleFourEndMin_pos (fun pl => (hsigns pl).choose_spec.1)
  have hεsg_le : ∀ pl, εsg ≤ (hsigns pl).choose :=
    fun pl => saddleFourEndMin_le _ pl
  set mMar : ℝ := min (Cov.delta / 2) (min (εsg / 2) (gmin / 4))
    with hmMardef
  have hmMar_pos : 0 < mMar :=
    lt_min (by linarith only [Cov.delta_pos])
      (lt_min (by linarith only [hεsg_pos]) (by linarith only [hgmin_pos]))
  have hmMar_delta : mMar ≤ Cov.delta / 2 := min_le_left _ _
  have hmMar_sg : mMar ≤ εsg / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hmMar_g : mMar ≤ gmin / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  -- corner continuity margins at the four ends
  have hcornerCont : ∀ pl : SaddleBranch × SaddleBranch, ∃ η > 0,
      ∀ ξ : ℝ, |ξ| < η →
        dist ((D.position.eventModel t ht).param
          (saddleCornerParam pl Cov.sigma ξ))
          ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
            Cov.sigma) < mMar := by
    intro pl
    have hφcont : ContinuousAt (fun ξ : ℝ =>
        (D.position.eventModel t ht).param
          (saddleCornerParam pl Cov.sigma ξ)) 0 := by
      apply ContinuousAt.comp
      · apply ((D.chronologicalEventEmbeddedShrink t ht).param_differentiableAt
          _ ?_).continuousAt
        rw [saddleCornerParam_zero_eq, hcritnorm pl]
        exact hσ_T
      · exact (continuous_saddleCornerParam pl Cov.sigma).continuousAt
    obtain ⟨η, hη, hball⟩ :=
      Metric.continuousAt_iff.mp hφcont mMar hmMar_pos
    refine ⟨η, hη, ?_⟩
    intro ξ hξ
    have hd : dist ξ (0 : ℝ) < η := by rwa [Real.dist_eq, sub_zero]
    have h := hball hd
    rwa [saddleCornerParam_zero_eq, ← hBEcrit pl] at h
  set ηc : ℝ := saddleFourEndMin (fun pl => (hcornerCont pl).choose)
    with hηcdef
  have hηc_pos : 0 < ηc :=
    saddleFourEndMin_pos (fun pl => (hcornerCont pl).choose_spec.1)
  have hηc_le : ∀ pl, ηc ≤ (hcornerCont pl).choose :=
    fun pl => saddleFourEndMin_le _ pl
  -- inner radius floor
  have hcont0 : ContinuousAt (D.position.eventModel t ht).param 0 :=
    ((D.chronologicalEventEmbeddedShrink t ht).param_differentiableAt 0
      (by simpa using
        (D.chronologicalEventEmbeddedShrink t ht).radius_pos)).continuousAt
  obtain ⟨η₀, hη₀, hball₀⟩ :=
    Metric.continuousAt_iff.mp hcont0 (gmin / 4) (by linarith only [hgmin_pos])
  set r₁ : ℝ := min (η₀ / 2) (Cov.sigma / 2) with hr₁def
  have hr₁_pos : 0 < r₁ :=
    lt_min (by linarith only [hη₀]) (by linarith only [hσ_pos])
  have hr₁_σ : r₁ < Cov.sigma :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith only [hσ_pos])
  have hr₁ball : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ r₁ →
      dist ((D.position.eventModel t ht).param u)
        (D.position.eventCenter t ht) < gmin / 4 := by
    intro u hu
    have hd : dist u 0 < η₀ := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt hu (lt_of_le_of_lt (min_le_left _ _)
        (by linarith only [hη₀]))
    have h := hball₀ hd
    rwa [(D.position.eventModel t ht).param_zero] at h
  -- shell gap
  set rmaxS : ℝ := max Cov.sigma
    (D.chronologicalSaddleEndpointParamRadius t ht) with hrmaxSdef
  have hrmaxS_T : rmaxS < (D.chronologicalEventEmbeddedShrink t ht).radius :=
    max_lt hσ_T hepr_T
  obtain ⟨gapS, hgapS, hshell⟩ :=
    (D.chronologicalEventEmbeddedShrink t ht).exists_shell_center_gap
      hr₁_pos hrmaxS_T
  -- the exterior slab core and its compact time field
  set KE : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
    slabFiber D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventBracket t ht).before
        (D.position.eventBracket t ht).after ∩
      {z | εc ≤ dist z (D.position.eventCenter t ht)} with hKEdef
  have hKEcompact : IsCompact KE := by
    apply (isCompact_slabFiber
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after).inter_right
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hKEreg : KE ⊆ slabRegularSet D.signedOutput.cobordism.G := by
    intro z hz
    have hspatial : Surjective
        (spatialDeriv D.signedOutput.cobordism.G z) := by
      by_contra hnot
      have hcritical : z ∈ timeCritical D.signedOutput.cobordism.G :=
        ⟨hz.1.1, hnot⟩
      have hzc : z = D.position.eventCenter t ht :=
        (D.position.eventBracket t ht).isolates z hcritical hz.1.2
      have hdist := hz.2
      change εc ≤ dist z (D.position.eventCenter t ht) at hdist
      rw [hzc, dist_self] at hdist
      exact (not_lt_of_ge hdist) hεc
    exact mem_slabRegularSet_of_spatial_surjective
      (D.signedOutput.cobordism.regular z hz.1.1) hspatial
  set RE : CompactTimeTamedField
      D.signedOutput.cobordism.toLevelCobordismData KE :=
    (exists_compactTimeTamedField
      D.signedOutput.cobordism.toLevelCobordismData
      hKEcompact hKEreg).some with hREdef
  set BdE : ℝ := (RE.base.bound : ℝ) with hBdEdef
  have hBdE : 0 ≤ BdE := RE.base.bound.coe_nonneg
  -- ## Phase 2: the automatically small scale
  set mSmall : ℝ := min (εc / 4) mMar with hmSmalldef
  have hmSmall_pos : 0 < mSmall := lt_min (by linarith only [hεc]) hmMar_pos
  have hthr_pos : 0 < min Cov.sigma (min 1 (min ηc (min RE.safeTime
      (min (D.position.eventBracket t ht).modelRadius
        (mSmall / (BdE + 1)))))) := by
    apply lt_min hσ_pos
    apply lt_min one_pos
    apply lt_min hηc_pos
    apply lt_min RE.safeTime_pos
    apply lt_min (D.position.eventBracket t ht).modelRadius_pos
    positivity
  obtain ⟨S, hSthr⟩ := exists_saddleArcCutScale_scale_lt Cov
    (constantSaddleArcCut Cov hindex (SaddleBranch.negative,
      SaddleBranch.negative)) hthr_pos
  have hs_pos := S.scale_pos
  have hsσ : S.scale < Cov.sigma :=
    lt_of_lt_of_le hSthr (min_le_left _ _)
  have hs1 : S.scale < 1 := lt_of_lt_of_le hSthr
    ((min_le_right _ _).trans (min_le_left _ _))
  have hsηc : S.scale < ηc := lt_of_lt_of_le hSthr
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_safe : S.scale < RE.safeTime := lt_of_lt_of_le hSthr
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hs_model : S.scale < (D.position.eventBracket t ht).modelRadius :=
    lt_of_lt_of_le hSthr
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))))
  have hs_msm : S.scale < mSmall / (BdE + 1) := lt_of_lt_of_le hSthr
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))))
  have hsqm : S.scale ^ 2 < Cov.sigma ^ 2 := by
    nlinarith only [hsσ, hs_pos, hσ_pos]
  have hsq_lt_s : S.scale ^ 2 < S.scale := by nlinarith only [hs1, hs_pos]
  have hsq_safe : S.scale ^ 2 ≤ RE.safeTime := by
    linarith only [hsq_lt_s, hs_safe]
  have hBdE1 : (0 : ℝ) < BdE + 1 := by linarith only [hBdE]
  have hBds : BdE * S.scale ^ 2 < mSmall := by
    have h3 : (BdE + 1) * S.scale < (BdE + 1) * (mSmall / (BdE + 1)) :=
      mul_lt_mul_of_pos_left hs_msm hBdE1
    have h4 : (BdE + 1) * (mSmall / (BdE + 1)) = mSmall := by
      field_simp
    rw [h4] at h3
    linarith only [h3, hs_pos, mul_nonneg hBdE (sub_nonneg.mpr hsq_lt_s.le)]
  have hBds_mMar : BdE * S.scale ^ 2 < mMar :=
    lt_of_lt_of_le hBds (min_le_right _ _)
  have hBds_εc : BdE * S.scale ^ 2 < εc / 4 :=
    lt_of_lt_of_le hBds (min_le_left _ _)
  have hsq_ηc : S.scale ^ 2 < ηc := by linarith only [hsq_lt_s, hsηc]
  have hsq_model : S.scale ^ 2 ≤
      (D.position.eventBracket t ht).modelRadius ^ 2 := by
    nlinarith only [hs_model, hs_pos,
      (D.position.eventBracket t ht).modelRadius_pos]
  have hsafe_abs : |S.scale ^ 2| ≤ RE.safeTime := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq_safe
  have hflowdistE : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      dist (RE.base.flow x (S.scale ^ 2)) x ≤ BdE * S.scale ^ 2 := by
    intro x
    have h := RE.base.dist_flow_self_le x (S.scale ^ 2) 0
    simpa [abs_of_nonneg (sq_nonneg S.scale)] using h
  -- ## Phase 3: the before-slice marking and its exterior cut
  have horbB := negativeBranchOrbitIndex_eq_of_window_merge hindex hneg Cov
    S hsσ
  set Pb := (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitParam
    hindex SaddleBranch.negative Cov.sigma S.scale Cov.sigma_pos
    hsqm Cov.sigma_lt_embedded
    (saddleArcCutBeforeTime_regular S) (saddleArcCutBeforeField S)
    with hPbdef
  set A := (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeCommonOrbitCyclicMarking
    hindex Cov.sigma S.scale Cov.sigma_pos
    hsqm Cov.sigma_lt_embedded
    (saddleArcCutBeforeTime_regular S) (saddleArcCutBeforeField S) horbB
    with hAdef
  have hUC := (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeCommonOrbit_exists_uniformExteriorCuts
    hindex Cov.sigma S.scale Cov.sigma_pos hs_pos
    hsqm Cov.sigma_lt_embedded
    (saddleArcCutBeforeTime_regular S) (saddleArcCutBeforeField S) horbB
  obtain ⟨ci, cj, hij, hci, hcj, hother⟩ := hUC
  rw [← hAdef] at hci hcj hother
  obtain ⟨r₀, hr₀i, hr₀j⟩ := exists_fin_four_ne_ne ci cj
  -- mark identities
  have hApoint : ∀ pl : SaddleBranch × SaddleBranch,
      A.point (finFourOfSaddleBranchPair pl) =
        spacePart ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
          pl.2 pl.1 Cov.sigma S.scale) := by
    intro pl
    rw [hAdef]
    show spacePart ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
      (saddleBranchPairOfFinFour (finFourOfSaddleBranchPair pl)).2
      (saddleBranchPairOfFinFour (finFourOfSaddleBranchPair pl)).1
      Cov.sigma S.scale) = _
    rw [saddleBranchPairOfFinFour_finFourOfSaddleBranchPair]
  have hApoint' : ∀ l : Fin 4,
      A.point l = spacePart
        ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
          (saddleBranchPairOfFinFour l).2 (saddleBranchPairOfFinFour l).1
          Cov.sigma S.scale) := by
    intro l
    have h := hApoint (saddleBranchPairOfFinFour l)
    rwa [finFourOfSaddleBranchPair_saddleBranchPairOfFinFour] at h
  have hBEneg : ∀ pl : SaddleBranch × SaddleBranch,
      (D.position.eventModel t ht).saddleNegativeBoundaryEnd pl.2 pl.1
        Cov.sigma S.scale =
      (D.position.eventModel t ht).param
        (saddleNegativeBoundaryEndParam pl.2 pl.1 Cov.sigma S.scale) := by
    intro pl
    simp [saddleNegativeBoundaryEndParam,
      StandardMorseEventAt.saddleNegativeBoundaryEnd,
      StandardMorseEventAt.localPoint]
  have hmarkAmb_time : ∀ pl : SaddleBranch × SaddleBranch,
      tcoord ((D.position.eventModel t ht).saddleNegativeBoundaryEnd pl.2
        pl.1 Cov.sigma S.scale) =
      tcoord (D.position.eventCenter t ht) - S.scale ^ 2 :=
    fun pl => (D.position.eventModel t ht).saddleNegativeBoundaryEnd_time
      hindex pl.2 pl.1 hσ_pos hsqm hσ_M
  have hmark_close : ∀ pl : SaddleBranch × SaddleBranch,
      dist ((D.position.eventModel t ht).saddleNegativeBoundaryEnd pl.2 pl.1
        Cov.sigma S.scale)
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
          Cov.sigma) < mMar := by
    intro pl
    have h := (hcornerCont pl).choose_spec.2 (-(S.scale ^ 2))
      (by
        rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
        exact lt_of_lt_of_le hsq_ηc (hηc_le pl))
    rwa [saddleCornerParam_neg_eq pl hsqm.le, ← hBEneg pl] at h
  -- spatial regularity of nonzero small chart parameters
  have hregAt : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ < (D.chronologicalEventEmbeddedShrink t ht).radius → u ≠ 0 →
      |morseQuadratic .saddle (u 0, u 1)| ≤ S.scale ^ 2 →
      Surjective (spatialDeriv D.signedOutput.cobordism.G
        ((D.position.eventModel t ht).param u)) := by
    intro u huT hu0 hq
    have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
      huT.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
    have hufib := (D.position.eventModel t ht).param_fiber u huM
    have hutime := (D.position.eventModel t ht).time_model u huM
    rw [hindex] at hutime
    by_cases h0 : morseQuadratic .saddle (u 0, u 1) = 0
    · -- critical slice: punctured regularity
      apply StandardMorseEventAt.puncturedCriticalSlice_spatialDeriv_surjective
        (P := D.position) (t := t) (ht := ht)
      refine ⟨hufib, ?_, ?_⟩
      · rw [hutime, h0, add_zero]
      · intro hcen
        apply hu0
        have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
              (D.chronologicalEventEmbeddedShrink t ht).radius := by
          simpa using (D.chronologicalEventEmbeddedShrink t ht).radius_pos
        have humem : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
            (D.chronologicalEventEmbeddedShrink t ht).radius := by
          rwa [Metric.mem_ball, dist_zero_right]
        apply (D.chronologicalEventEmbeddedShrink t ht).param_injOn
          humem h0mem
        rw [(D.position.eventModel t ht).param_zero, hcen]
    · set a : ℝ := Real.sqrt |morseQuadratic .saddle (u 0, u 1)|
        with hadef
      have hq_ne : |morseQuadratic .saddle (u 0, u 1)| > 0 :=
        abs_pos.mpr h0
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hq_ne
      have hasq : a ^ 2 = |morseQuadratic .saddle (u 0, u 1)| :=
        Real.sq_sqrt hq_ne.le
      have ha_model : a < (D.position.eventBracket t ht).modelRadius := by
        have h1 : a ^ 2 < (D.position.eventBracket t ht).modelRadius ^ 2 := by
          rw [hasq]
          calc
            |morseQuadratic .saddle (u 0, u 1)| ≤ S.scale ^ 2 := hq
            _ < (D.position.eventBracket t ht).modelRadius ^ 2 := by
              nlinarith only [hs_model, hs_pos,
                (D.position.eventBracket t ht).modelRadius_pos]
        nlinarith only [h1, ha_pos,
          (D.position.eventBracket t ht).modelRadius_pos]
      rcases abs_cases (morseQuadratic .saddle (u 0, u 1)) with
        ⟨habs, _⟩ | ⟨habs, _⟩
      · have hreg := D.position.sliceRegular_eventCenter_add_sq t ht
          ha_pos ha_model
        apply hreg ((D.position.eventModel t ht).param u) hufib
        rw [hutime, hasq, habs]
      · have hreg := D.position.sliceRegular_eventCenter_sub_sq t ht
          ha_pos ha_model
        apply hreg ((D.position.eventModel t ht).param u) hufib
        rw [hutime, hasq, habs]
        ring
  -- ## Phase 4: sign constancy of the chart kernel pairing
  set Θ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    StandardMorseEventAt.EmbeddedShrink.chartKernelPairing
      (D.position.eventModel t ht) with hΘdef
  set Uset : Set (EuclideanSpace ℝ (Fin 2)) :=
    (saddleCornerParam (SaddleBranch.negative, SaddleBranch.negative)
        Cov.sigma '' Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2)) ∪
    (Set.range (saddlePositiveSegmentParam SaddleBranch.negative Cov.sigma
        S.scale) ∪
    ((saddleCornerParam (SaddleBranch.negative, SaddleBranch.positive)
        Cov.sigma '' Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2)) ∪
    (Set.range (saddleNegativeSegmentParam SaddleBranch.positive Cov.sigma
        S.scale) ∪
    ((saddleCornerParam (SaddleBranch.positive, SaddleBranch.positive)
        Cov.sigma '' Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2)) ∪
    (Set.range (saddlePositiveSegmentParam SaddleBranch.positive Cov.sigma
        S.scale) ∪
    (saddleCornerParam (SaddleBranch.positive, SaddleBranch.negative)
        Cov.sigma '' Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2)))))))
    with hUsetdef
  have hIccmem : ∀ ξ : ℝ, ξ = S.scale ^ 2 ∨ ξ = -(S.scale ^ 2) →
      ξ ∈ Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2) := by
    rintro ξ (rfl | rfl)
    · exact ⟨by linarith only [sq_nonneg S.scale], le_rfl⟩
    · exact ⟨le_rfl, by linarith only [sq_nonneg S.scale]⟩
  -- membership of the four lower marks in the corner pieces
  have hcornerMem : ∀ pl : SaddleBranch × SaddleBranch,
      saddleNegativeBoundaryEndParam pl.2 pl.1 Cov.sigma S.scale ∈
        saddleCornerParam pl Cov.sigma ''
          Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2) :=
    fun pl => ⟨-(S.scale ^ 2), hIccmem _ (Or.inr rfl),
      saddleCornerParam_neg_eq pl hsqm.le⟩
  have hposEndMem : ∀ pl : SaddleBranch × SaddleBranch,
      saddlePositiveBoundaryEndParam pl.1 pl.2 Cov.sigma S.scale ∈
        saddleCornerParam pl Cov.sigma ''
          Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2) :=
    fun pl => ⟨S.scale ^ 2, hIccmem _ (Or.inl rfl),
      saddleCornerParam_pos_eq pl hsqm.le⟩
  -- quadratic and norm bounds on the pieces
  have hquadCorner : ∀ (pl : SaddleBranch × SaddleBranch) (ξ : ℝ),
      ξ ∈ Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2) →
      |morseQuadratic .saddle (saddleCornerParam pl Cov.sigma ξ 0,
        saddleCornerParam pl Cov.sigma ξ 1)| ≤ S.scale ^ 2 := by
    intro pl ξ hξ
    rw [saddleCornerParam_quad pl (by linarith only [hξ.1, hsqm]) (by
      linarith only [hξ.2, hsqm])]
    rw [abs_le]
    exact ⟨hξ.1, hξ.2⟩
  have hUnormT : ∀ u ∈ Uset,
      ‖u‖ < (D.chronologicalEventEmbeddedShrink t ht).radius := by
    intro u hu
    have hσle : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ Cov.sigma →
        ‖v‖ < (D.chronologicalEventEmbeddedShrink t ht).radius :=
      fun v hv => lt_of_le_of_lt hv hσ_T
    rcases hu with ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ | ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ |
      ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ | ⟨ξ, hξ, rfl⟩
    · exact hσle _ (le_of_eq (saddleCornerParam_norm _ hσ_pos.le
        (by linarith only [hξ.1, hsqm]) (by linarith only [hξ.2, hsqm])))
    · exact hσle _ (norm_saddlePositiveSegmentParam_le _ hσ_pos hsqm w)
    · exact hσle _ (le_of_eq (saddleCornerParam_norm _ hσ_pos.le
        (by linarith only [hξ.1, hsqm]) (by linarith only [hξ.2, hsqm])))
    · exact hσle _ (norm_saddleNegativeSegmentParam_le _ hσ_pos hsqm w)
    · exact hσle _ (le_of_eq (saddleCornerParam_norm _ hσ_pos.le
        (by linarith only [hξ.1, hsqm]) (by linarith only [hξ.2, hsqm])))
    · exact hσle _ (norm_saddlePositiveSegmentParam_le _ hσ_pos hsqm w)
    · exact hσle _ (le_of_eq (saddleCornerParam_norm _ hσ_pos.le
        (by linarith only [hξ.1, hsqm]) (by linarith only [hξ.2, hsqm])))
  have hUne : ∀ u ∈ Uset, u ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
    have hcornerNe : ∀ (pl : SaddleBranch × SaddleBranch) (ξ : ℝ),
        ξ ∈ Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2) →
        saddleCornerParam pl Cov.sigma ξ ≠ 0 :=
      fun pl ξ hξ => saddleCornerParam_ne_zero pl hσ_pos
        (by linarith only [hξ.1, hsqm]) (by linarith only [hξ.2, hsqm])
    have hsegPNe : ∀ (b : SaddleBranch) (w : I),
        saddlePositiveSegmentParam b Cov.sigma S.scale w ≠ 0 := by
      intro b w h0
      have hq := morseQuadratic_pairToMorseParam_saddlePositiveArc b
        S.scale (saddleSegmentCoordinate Cov.sigma S.scale w)
      have hq' : morseQuadratic .saddle
          ((saddlePositiveSegmentParam b Cov.sigma S.scale w) 0,
            (saddlePositiveSegmentParam b Cov.sigma S.scale w) 1) =
          S.scale ^ 2 := hq
      rw [h0] at hq'
      simp [morseQuadratic] at hq'
      nlinarith only [hq', hs_pos]
    have hsegNNe : ∀ (b : SaddleBranch) (w : I),
        saddleNegativeSegmentParam b Cov.sigma S.scale w ≠ 0 := by
      intro b w h0
      have hq := morseQuadratic_pairToMorseParam_saddleNegativeArc b
        S.scale (saddleSegmentCoordinate Cov.sigma S.scale w)
      have hq' : morseQuadratic .saddle
          ((saddleNegativeSegmentParam b Cov.sigma S.scale w) 0,
            (saddleNegativeSegmentParam b Cov.sigma S.scale w) 1) =
          -(S.scale ^ 2) := hq
      rw [h0] at hq'
      simp [morseQuadratic] at hq'
      nlinarith only [hq', hs_pos]
    intro u hu
    rcases hu with ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ | ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ |
      ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ | ⟨ξ, hξ, rfl⟩
    · exact hcornerNe _ _ hξ
    · exact hsegPNe _ w
    · exact hcornerNe _ _ hξ
    · exact hsegNNe _ w
    · exact hcornerNe _ _ hξ
    · exact hsegPNe _ w
    · exact hcornerNe _ _ hξ
  have hUquad : ∀ u ∈ Uset,
      |morseQuadratic .saddle (u 0, u 1)| ≤ S.scale ^ 2 := by
    intro u hu
    rcases hu with ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ | ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ |
      ⟨ξ, hξ, rfl⟩ | ⟨w, rfl⟩ | ⟨ξ, hξ, rfl⟩
    · exact hquadCorner _ _ hξ
    · rw [show morseQuadratic .saddle
        ((saddlePositiveSegmentParam _ Cov.sigma S.scale w) 0,
          (saddlePositiveSegmentParam _ Cov.sigma S.scale w) 1) =
          S.scale ^ 2 from
        morseQuadratic_pairToMorseParam_saddlePositiveArc _ S.scale _]
      rw [abs_of_nonneg (sq_nonneg _)]
    · exact hquadCorner _ _ hξ
    · rw [show morseQuadratic .saddle
        ((saddleNegativeSegmentParam _ Cov.sigma S.scale w) 0,
          (saddleNegativeSegmentParam _ Cov.sigma S.scale w) 1) =
          -(S.scale ^ 2) from
        morseQuadratic_pairToMorseParam_saddleNegativeArc _ S.scale _]
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    · exact hquadCorner _ _ hξ
    · rw [show morseQuadratic .saddle
        ((saddlePositiveSegmentParam _ Cov.sigma S.scale w) 0,
          (saddlePositiveSegmentParam _ Cov.sigma S.scale w) 1) =
          S.scale ^ 2 from
        morseQuadratic_pairToMorseParam_saddlePositiveArc _ S.scale _]
      rw [abs_of_nonneg (sq_nonneg _)]
    · exact hquadCorner _ _ hξ
  have hΘcont : ContinuousOn Θ Uset := by
    rw [hΘdef]
    exact (D.chronologicalEventEmbeddedShrink t ht).continuousOn_chartKernelPairing
      hCD hUnormT
  have hΘne : ∀ u ∈ Uset, Θ u ≠ 0 := by
    intro u hu
    rw [hΘdef]
    exact (D.chronologicalEventEmbeddedShrink t ht).chartKernelPairing_ne_zero
      hindex (hUnormT u hu) (hUne u hu)
      (hCD u ((hUnormT u hu).trans_le
        (D.chronologicalEventEmbeddedShrink t ht).radius_le))
      (hregAt u (hUnormT u hu) (hUne u hu) (hUquad u hu))
  -- preconnectivity of the corner-and-segment graph
  have hcornerPre : ∀ pl : SaddleBranch × SaddleBranch,
      IsPreconnected (saddleCornerParam pl Cov.sigma ''
        Set.Icc (-(S.scale ^ 2)) (S.scale ^ 2)) :=
    fun pl => (isPreconnected_Icc).image _
      (continuous_saddleCornerParam pl Cov.sigma).continuousOn
  have hsegPre : ∀ (f : C(I, EuclideanSpace ℝ (Fin 2))),
      IsPreconnected (Set.range f) := by
    intro f
    rw [← Set.image_univ]
    exact isPreconnected_univ.image f f.continuous.continuousOn
  have hsegPmem : ∀ (b e : SaddleBranch),
      saddlePositiveBoundaryEndParam b e Cov.sigma S.scale ∈
        Set.range (saddlePositiveSegmentParam b Cov.sigma S.scale) := by
    intro b e
    cases e
    · exact ⟨1, saddlePositiveSegmentParam_one b Cov.sigma S.scale⟩
    · exact ⟨0, saddlePositiveSegmentParam_zero b Cov.sigma S.scale⟩
  have hsegNmem : ∀ (b e : SaddleBranch),
      saddleNegativeBoundaryEndParam b e Cov.sigma S.scale ∈
        Set.range (saddleNegativeSegmentParam b Cov.sigma S.scale) := by
    intro b e
    cases e
    · exact ⟨1, saddleNegativeSegmentParam_one b Cov.sigma S.scale⟩
    · exact ⟨0, saddleNegativeSegmentParam_zero b Cov.sigma S.scale⟩
  have hUpre : IsPreconnected Uset := by
    rw [hUsetdef]
    apply IsPreconnected.union
      (saddlePositiveBoundaryEndParam SaddleBranch.negative
        SaddleBranch.negative Cov.sigma S.scale)
      (hposEndMem (SaddleBranch.negative, SaddleBranch.negative))
      (Or.inl (hsegPmem SaddleBranch.negative SaddleBranch.negative))
      (hcornerPre _)
    apply IsPreconnected.union
      (saddlePositiveBoundaryEndParam SaddleBranch.negative
        SaddleBranch.positive Cov.sigma S.scale)
      (hsegPmem SaddleBranch.negative SaddleBranch.positive)
      (Or.inl (hposEndMem (SaddleBranch.negative, SaddleBranch.positive)))
      (hsegPre _)
    apply IsPreconnected.union
      (saddleNegativeBoundaryEndParam SaddleBranch.positive
        SaddleBranch.negative Cov.sigma S.scale)
      (hcornerMem (SaddleBranch.negative, SaddleBranch.positive))
      (Or.inl (hsegNmem SaddleBranch.positive SaddleBranch.negative))
      (hcornerPre _)
    apply IsPreconnected.union
      (saddleNegativeBoundaryEndParam SaddleBranch.positive
        SaddleBranch.positive Cov.sigma S.scale)
      (hsegNmem SaddleBranch.positive SaddleBranch.positive)
      (Or.inl (hcornerMem (SaddleBranch.positive, SaddleBranch.positive)))
      (hsegPre _)
    apply IsPreconnected.union
      (saddlePositiveBoundaryEndParam SaddleBranch.positive
        SaddleBranch.positive Cov.sigma S.scale)
      (hposEndMem (SaddleBranch.positive, SaddleBranch.positive))
      (Or.inl (hsegPmem SaddleBranch.positive SaddleBranch.positive))
      (hcornerPre _)
    apply IsPreconnected.union
      (saddlePositiveBoundaryEndParam SaddleBranch.positive
        SaddleBranch.negative Cov.sigma S.scale)
      (hsegPmem SaddleBranch.positive SaddleBranch.negative)
      (hposEndMem (SaddleBranch.positive, SaddleBranch.negative))
      (hsegPre _)
    exact hcornerPre _
  have hUmem : ∀ pl : SaddleBranch × SaddleBranch,
      saddleNegativeBoundaryEndParam pl.2 pl.1 Cov.sigma S.scale ∈
        Uset := by
    intro pl
    rw [hUsetdef]
    rcases pl with ⟨p1, p2⟩
    cases p1 <;> cases p2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hcornerMem (SaddleBranch.positive, SaddleBranch.positive))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hcornerMem (SaddleBranch.positive, SaddleBranch.negative)))))))
    · exact Or.inr (Or.inr (Or.inl
        (hcornerMem (SaddleBranch.negative, SaddleBranch.positive))))
    · exact Or.inl (hcornerMem (SaddleBranch.negative, SaddleBranch.negative))
  -- ## Phase 5: the per-mark side classification
  obtain ⟨δflow, hδflow, hflowboth⟩ := A.exists_flow_mem_cyclicCutRange r₀
  have hclass : ∀ (l : Fin 4) (dir : ℝ), dir = 1 ∨ dir = -1 →
      (∀ d : ℝ, 0 < d → d < δflow →
        (saddleArcCutBeforeField S).flow (A.point l)
          (Pb.flowSign * (dir * d)) ∈ A.cyclicCutRange r₀) →
      0 < dir * Pb.flowSign *
        signedBranch (saddleBranchPairOfFinFour l).1 1 *
        signedBranch (saddleBranchPairOfFinFour l).2 1 *
        Θ (saddleNegativeBoundaryEndParam (saddleBranchPairOfFinFour l).2
          (saddleBranchPairOfFinFour l).1 Cov.sigma S.scale) := by
    intro l dir hdir hflowmem
    set pl := saddleBranchPairOfFinFour l with hpldef
    set u_m := saddleNegativeBoundaryEndParam pl.2 pl.1 Cov.sigma S.scale
      with humdef
    have hAl : A.point l = spacePart
        ((D.position.eventModel t ht).param u_m) := by
      rw [hApoint' l, hBEneg pl]
    have humnorm : ‖u_m‖ = Cov.sigma :=
      norm_saddleNegativeBoundaryEndParam pl.2 pl.1 hσ_pos hsqm
    have humT : ‖u_m‖ < (D.chronologicalEventEmbeddedShrink t ht).radius := by
      rw [humnorm]; exact hσ_T
    have humM : ‖u_m‖ < (D.position.eventModel t ht).radius := by
      rw [humnorm]; exact hσ_M
    have hum0 : u_m ≠ 0 := by
      intro h
      rw [h, norm_zero] at humnorm
      linarith only [humnorm, hσ_pos]
    have humquad : morseQuadratic .saddle (u_m 0, u_m 1) = -(S.scale ^ 2) :=
      morseQuadratic_saddleNegativeBoundaryEndParam pl.2 pl.1 Cov.sigma
        S.scale
    have htumb : tcoord ((D.position.eventModel t ht).param u_m) =
        tcoord (D.position.eventCenter t ht) - S.scale ^ 2 := by
      have h := (D.position.eventModel t ht).time_model u_m humM
      rw [hindex] at h
      rw [h, humquad]
      ring
    have hlift : cobSpaceTime (A.point l)
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2) =
        (D.position.eventModel t ht).param u_m := by
      rw [hAl, ← htumb, spaceTime_spacePart]
    -- fiber membership of the mark
    have hmB_orbit : A.point l ∈ (saddleArcCutBeforeField S).orbit Pb.p :=
      A.point_mem_orbit l
    have hmB_fib : A.point l ∈
        ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
          S.scale (saddleArcCutBeforeTime_regular S)).fiber :=
      (saddleArcCutBeforeField S).orbit_subset_fiber Pb.hp hmB_orbit
    -- spatial regularity at the mark
    have hsurj_m : Surjective (spatialDeriv D.signedOutput.cobordism.G
        ((D.position.eventModel t ht).param u_m)) :=
      hregAt u_m humT hum0 (by
        rw [humquad, abs_neg, abs_of_nonneg (sq_nonneg _)])
    -- the ψ machinery
    set tau := tauField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        S.scale (saddleArcCutBeforeTime_regular S)).g (A.point l)
      with htaudef
    set y_m : ℝ := signedBranch pl.1 (saddleBoundaryParameter Cov.sigma
      S.scale) with hymdef
    have hum_curve : u_m = pairToMorseParam
        (saddleNegativeArc pl.2 S.scale y_m) := rfl
    have hparamD' : HasFDerivAt (D.position.eventModel t ht).param
        (fderiv ℝ (D.position.eventModel t ht).param u_m)
        (pairToMorseParam (saddleNegativeArc pl.2 S.scale y_m)) :=
      ((hCD u_m humM).differentiableAt (by simp)).hasFDerivAt
    have hamb := hparamD'.comp_hasDerivAt y_m
      (hasDerivAt_saddleNegativeCurve pl.2 hs_pos y_m)
    set c_m : ℝ := signedBranch pl.2
      ((Real.sqrt (S.scale ^ 2 + y_m ^ 2))⁻¹) with hcmdef
    have hsqrt_pos : 0 < Real.sqrt (S.scale ^ 2 + y_m ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    set ψ : ℝ → ℝ := fun y =>
      ⟪spaceInclL tau, (D.position.eventModel t ht).param
        (pairToMorseParam (saddleNegativeArc pl.2 S.scale y))⟫ -
      ⟪spaceInclL tau, (D.position.eventModel t ht).param u_m⟫ with hψdef
    have hψm : ψ y_m = 0 := by
      rw [hψdef]
      show ⟪spaceInclL tau, (D.position.eventModel t ht).param
        (pairToMorseParam (saddleNegativeArc pl.2 S.scale y_m))⟫ -
        ⟪spaceInclL tau, (D.position.eventModel t ht).param u_m⟫ = 0
      rw [← hum_curve, sub_self]
    have hψder : HasDerivAt ψ
        (⟪spaceInclL tau, fderiv ℝ (D.position.eventModel t ht).param u_m
          (signedBranch pl.2 ((Real.sqrt (S.scale ^ 2 + y_m ^ 2))⁻¹) •
            saddleChartTangent (pairToMorseParam
              (saddleNegativeArc pl.2 S.scale y_m)))⟫) y_m := by
      have h₁ : HasDerivAt (fun _ : ℝ =>
          (spaceInclL tau : EuclideanSpace ℝ (Fin (n + 2)))) 0 y_m :=
        hasDerivAt_const _ _
      have h₂ := (h₁.inner ℝ hamb)
      rw [hψdef]
      have h₃ := h₂.sub_const
        ⟪spaceInclL tau, (D.position.eventModel t ht).param u_m⟫
      simpa using h₃
    -- the derivative and its relation to the chart kernel pairing
    set W := fderiv ℝ (D.position.eventModel t ht).param u_m
      (saddleChartTangent u_m) with hWdef
    have hdψ_eq : ⟪spaceInclL tau,
        fderiv ℝ (D.position.eventModel t ht).param u_m
          (signedBranch pl.2 ((Real.sqrt (S.scale ^ 2 + y_m ^ 2))⁻¹) •
            saddleChartTangent (pairToMorseParam
              (saddleNegativeArc pl.2 S.scale y_m)))⟫ =
        c_m * ⟪tau, spacePart W⟫ := by
      rw [show saddleChartTangent (pairToMorseParam
          (saddleNegativeArc pl.2 S.scale y_m)) =
          saddleChartTangent u_m from by rw [← hum_curve]]
      rw [map_smul, real_inner_smul_right, inner_spaceInclL_left]
    have hkCne : kerCross (sliceMap D.signedOutput.cobordism.G
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
        (A.point l) ≠ 0 := by
      apply (kerCross_ne_zero_iff _ _).mpr
      show Surjective (fderiv ℝ (sliceMap D.signedOutput.cobordism.G
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) (A.point l))
      rw [fderiv_sliceMap D.signedOutput.cobordism.smooth, hlift]
      exact hsurj_m
    have htau_eq : tau = tauField (sliceMap D.signedOutput.cobordism.G
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
        (A.point l) := rfl
    have hΘm_eq : ⟪kerCross (sliceMap D.signedOutput.cobordism.G
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) (A.point l),
        spacePart W⟫ = Θ u_m := by
      rw [hΘdef]
      show _ = StandardMorseEventAt.EmbeddedShrink.chartKernelPairing
        (D.position.eventModel t ht) u_m
      rw [StandardMorseEventAt.EmbeddedShrink.chartKernelPairing,
        htumb, ← hAl]
    have hWpair : ⟪tau, spacePart W⟫ =
        ‖kerCross (sliceMap D.signedOutput.cobordism.G
          (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
          (A.point l)‖⁻¹ * Θ u_m := by
      rw [htau_eq, inner_tauField_eq_smul_inner_kerCross, hΘm_eq]
    have hΘmne : Θ u_m ≠ 0 := by
      rw [hΘdef]
      exact (D.chronologicalEventEmbeddedShrink t ht).chartKernelPairing_ne_zero
        hindex humT hum0 (hCD u_m humM) hsurj_m
    have hninv_pos : 0 < ‖kerCross (sliceMap D.signedOutput.cobordism.G
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
        (A.point l)‖⁻¹ := by
      rw [inv_pos]
      exact norm_pos_iff.mpr hkCne
    have hcm_ne : c_m ≠ 0 := by
      rw [hcmdef]
      cases hp2 : pl.2 <;> simp [signedBranch] <;> positivity
    have hdψne : c_m * ⟪tau, spacePart W⟫ ≠ 0 := by
      apply mul_ne_zero hcm_ne
      rw [hWpair]
      exact mul_ne_zero (ne_of_gt hninv_pos) hΘmne
    have hψder' : HasDerivAt ψ (c_m * ⟪tau, spacePart W⟫) y_m := by
      rw [← hdψ_eq]
      exact hψder
    obtain ⟨δψ, hδψ, hsignprod⟩ := hasDerivAt_sign_prod hψder' hψm hdψne
    -- separation gap and flow box
    obtain ⟨δgap, hδgap, hgapfn⟩ :=
      (D.chronologicalEventEmbeddedShrink t ht).exists_param_separation_gap
        hrmaxS_T hδψ
    have hper_pos := (saddleArcCutBeforeField S).fundamentalPeriod_pos
      hmB_fib
    obtain ⟨r_fb, hr_fb, hbox⟩ :=
      (saddleArcCutBeforeField S).exists_signed_flowbox hmB_fib
        (c := (saddleArcCutBeforeField S).fundamentalPeriod hmB_fib / 2)
        (by linarith only [hper_pos])
    -- one small flow displacement
    set dd : ℝ := min (δflow / 2) (min (r_fb / 2)
      (min ((saddleArcCutBeforeField S).fundamentalPeriod hmB_fib / 4)
        (min (δgap / 2) mMar))) with hdddef
    have hdd_pos : 0 < dd := by
      apply lt_min (by linarith only [hδflow])
      apply lt_min (by linarith only [hr_fb])
      apply lt_min (by linarith only [hper_pos])
      exact lt_min (by linarith only [hδgap]) hmMar_pos
    have hdd_δflow : dd < δflow :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδflow])
    have hdd_rfb : dd < r_fb := lt_of_le_of_lt
      ((min_le_right _ _).trans (min_le_left _ _)) (by linarith only [hr_fb])
    have hdd_per : dd < (saddleArcCutBeforeField S).fundamentalPeriod
        hmB_fib / 2 := lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))) (by linarith only [hper_pos])
    have hdd_δgap : dd < δgap := lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))) (by linarith only [hδgap])
    have hdd_mMar : dd ≤ mMar :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    -- the flow point and its chart representation
    have hx_mem := hflowmem dd hdd_pos hdd_δflow
    set x_d := (saddleArcCutBeforeField S).flow (A.point l)
      (Pb.flowSign * (dir * dd)) with hxddef
    have habs_arg : |Pb.flowSign * (dir * dd)| = dd := by
      rcases Pb.flowSign_eq_one_or_neg_one with hsg | hsg <;>
        rcases hdir with hd1 | hd1 <;>
        rw [hsg, hd1] <;>
        simp [abs_of_pos hdd_pos, abs_of_nonneg hdd_pos.le]
    have hx_orbit : x_d ∈ (saddleArcCutBeforeField S).orbit Pb.p := by
      have hx' := hx_mem
      rw [← A.range_cyclicCutPath r₀] at hx'
      obtain ⟨w, hw⟩ := hx'
      rw [← hw]
      exact A.cyclicCutPath_mem_orbit r₀ w
    have hx_fib : x_d ∈
        ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
          S.scale (saddleArcCutBeforeTime_regular S)).fiber :=
      (saddleArcCutBeforeField S).orbit_subset_fiber Pb.hp hx_orbit
    have hx_dist : dist x_d (A.point l) ≤ dd := by
      have h := (saddleArcCutBeforeField S).dist_flow_le (A.point l)
        (Pb.flowSign * (dir * dd))
      rwa [habs_arg] at h
    -- ambient lift and cover
    have hzG : D.signedOutput.cobordism.G (cobSpaceTime x_d
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) = 0 := by
      have h := hx_fib
      change D.signedOutput.cobordism.G
        (cobSpaceTime x_d
          (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) = 0 at h
      exact h
    have hz_close : dist (cobSpaceTime x_d
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
          Cov.sigma) < dd + mMar := by
      have h1 : dist (cobSpaceTime x_d
          (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
          ((D.position.eventModel t ht).param u_m) ≤ dd := by
        rw [← hlift, dist_cobSpaceTime_same]
        exact hx_dist
      have h2 := hmark_close pl
      rw [hBEneg pl] at h2
      calc
        dist (cobSpaceTime x_d
            (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
            ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
              Cov.sigma) ≤
            dist (cobSpaceTime x_d
              (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
              ((D.position.eventModel t ht).param u_m) +
            dist ((D.position.eventModel t ht).param u_m)
              ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
                Cov.sigma) := dist_triangle _ _ _
        _ < dd + mMar := by
          have h2' : dist ((D.position.eventModel t ht).param u_m)
              ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
                Cov.sigma) < mMar := by
            rwa [← humdef] at h2
          linarith only [h1, h2']
    obtain ⟨u_d, hud_norm, hud_eq⟩ := Cov.cover pl _
      (by
        calc
          dist (cobSpaceTime x_d
              (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
              ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
                Cov.sigma) < dd + mMar := hz_close
          _ ≤ 2 * mMar := by linarith only [hdd_mMar]
          _ ≤ Cov.delta := by linarith only [hmMar_delta])
      hzG
    have hud_dist : dist ((D.position.eventModel t ht).param u_d)
        ((D.position.eventModel t ht).param
          (saddleCriticalBoundaryEndParam pl Cov.sigma)) < εsg := by
      rw [hud_eq, ← hBEcrit pl]
      calc
        dist (cobSpaceTime x_d
            (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
            ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
              Cov.sigma) < dd + mMar := hz_close
        _ ≤ 2 * mMar := by linarith only [hdd_mMar]
        _ ≤ εsg := by linarith only [hmMar_sg]
    have hud_signs := (hsigns pl).choose_spec.2 u_d hud_norm
      (lt_of_lt_of_le hud_dist (hεsg_le pl))
    obtain ⟨hud0, hud1⟩ := hud_signs
    have hudM : ‖u_d‖ < (D.position.eventModel t ht).radius :=
      hud_norm.trans_le (D.chronologicalSaddleEndpointParamRadius_le_eventRadius t ht)
    have hud_quad : morseQuadratic .saddle (u_d 0, u_d 1) =
        -(S.scale ^ 2) := by
      have h := (D.position.eventModel t ht).time_model u_d hudM
      rw [hindex] at h
      have h2 : tcoord ((D.position.eventModel t ht).param u_d) =
          tcoord (D.position.eventCenter t ht) - S.scale ^ 2 := by
        rw [hud_eq, tcoord_spaceTime]
      rw [h] at h2
      linarith only [h2]
    have hud_curve := eq_pairToMorseParam_saddleNegativeArc_of_signedBranch
      pl.2 S.scale u_d hud_quad hud1
    set y_d : ℝ := u_d 0 with hyddef
    have hx_spacePart : x_d = spacePart
        ((D.position.eventModel t ht).param u_d) := by
      rw [hud_eq, spacePart_spaceTime]
    -- avoidance forces the outer side
    have hnorm_ge : Cov.sigma ≤ ‖u_d‖ := by
      by_contra h
      push_neg at h
      exact (hother r₀ hr₀i hr₀j u_d hud_quad h)
        (hx_spacePart ▸ hx_mem)
    have hud_normsq : ‖u_d‖ ^ 2 = S.scale ^ 2 + 2 * y_d ^ 2 := by
      calc
        ‖u_d‖ ^ 2 = ‖pairToMorseParam
            (saddleNegativeArc pl.2 S.scale y_d)‖ ^ 2 :=
          congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2) hud_curve
        _ = S.scale ^ 2 + 2 * y_d ^ 2 :=
          norm_pairToMorseParam_saddleNegativeArc_sq pl.2 S.scale y_d
    have hym_sq : y_m ^ 2 = (Cov.sigma ^ 2 - S.scale ^ 2) / 2 := by
      rw [hymdef, signedBranch_sq]
      exact saddleBoundaryParameter_sq hsqm.le
    have hy_ge : y_m ^ 2 ≤ y_d ^ 2 := by
      have h1 : Cov.sigma ^ 2 ≤ ‖u_d‖ ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_self_le_mul_self hσ_pos.le hnorm_ge
      linarith only [h1, hud_normsq, hym_sq, hsqm]
    have hym_sign : 0 < signedBranch pl.1 y_m := by
      rw [hymdef]
      have hbp : 0 < saddleBoundaryParameter Cov.sigma S.scale := by
        apply Real.sqrt_pos.mpr
        apply div_pos _ (by norm_num)
        linarith only [hsqm]
      cases hp1 : pl.1 <;> simpa [signedBranch] using hbp
    have hy_ne : y_d ≠ y_m := by
      intro hyeq
      have hueq : u_d = u_m := by
        rw [hud_curve, hum_curve, hyeq]
      have hxeq : x_d = A.point l := by
        rw [hx_spacePart, hueq, ← hAl]
      have htime_eq := (saddleArcCutBeforeField S).flow_time_eq_of_small
        hmB_fib
        (τ := Pb.flowSign * (dir * dd)) (d := 0)
        (by rw [habs_arg]; linarith only [hdd_per])
        (by simpa using hper_pos)
        (by rw [(saddleArcCutBeforeField S).flow_zero, ← hxddef, hxeq])
      rcases Pb.flowSign_eq_one_or_neg_one with hsg | hsg <;>
        rcases hdir with hd1 | hd1 <;>
        rw [hsg, hd1] at htime_eq <;>
        linarith only [htime_eq, hdd_pos]
    have hside : 0 < signedBranch pl.1 1 * (y_d - y_m) := by
      have hyd_sign : 0 < signedBranch pl.1 y_d := hud0
      cases hp1 : pl.1
      · rw [hp1] at hyd_sign hym_sign
        simp only [signedBranch] at hyd_sign hym_sign ⊢
        have h1 : y_m < y_d := by
          rcases lt_or_gt_of_ne hy_ne with h | h
          · exfalso; nlinarith only [h, hyd_sign, hym_sign, hy_ge]
          · exact h
        linarith only [h1]
      · rw [hp1] at hyd_sign hym_sign
        simp only [signedBranch] at hyd_sign hym_sign ⊢
        have h1 : y_d < y_m := by
          rcases lt_or_gt_of_ne hy_ne with h | h
          · exact h
          · exfalso; nlinarith only [h, hyd_sign, hym_sign, hy_ge]
        linarith only [h1]
    -- flow box sign
    have hx_ball : x_d ∈
        ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
          S.scale (saddleArcCutBeforeTime_regular S)).fiber ∩
        Metric.ball (A.point l) r_fb :=
      ⟨hx_fib, by
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt hx_dist hdd_rfb⟩
    obtain ⟨τx, hτx_abs, hτx_flow, hτx_pos, hτx_neg⟩ := hbox x_d hx_ball
    have hτx_eq : τx = Pb.flowSign * (dir * dd) := by
      apply (saddleArcCutBeforeField S).flow_time_eq_of_small hmB_fib
        (by linarith only [hτx_abs])
        (by rw [habs_arg]; linarith only [hdd_per])
      rw [hτx_flow]
    -- the ψ value at the flow point
    have hψyd : ψ y_d = ⟪tau, x_d - A.point l⟫ := by
      rw [hψdef]
      show ⟪spaceInclL tau, (D.position.eventModel t ht).param
        (pairToMorseParam (saddleNegativeArc pl.2 S.scale y_d))⟫ -
        ⟪spaceInclL tau, (D.position.eventModel t ht).param u_m⟫ = _
      rw [← hud_curve, inner_spaceInclL_left, inner_spaceInclL_left,
        ← hx_spacePart, ← hAl, inner_sub_right]
    have hsign_flow : 0 < (Pb.flowSign * dir) * ψ y_d := by
      rw [hψyd]
      have htauX : tauField (saddleArcCutBeforeSlice S).g (A.point l) =
          tau := rfl
      rcases Pb.flowSign_eq_one_or_neg_one with hsg | hsg <;>
        rcases hdir with hd1 | hd1
      · have hτpos : 0 < τx := by rw [hτx_eq, hsg, hd1]; simpa using hdd_pos
        have h := hτx_pos.mp hτpos
        rw [htauX] at h
        rw [hsg, hd1]
        simpa using h
      · have hτneg : τx < 0 := by
          rw [hτx_eq, hsg, hd1]
          simpa using hdd_pos
        have h := hτx_neg.mp hτneg
        rw [htauX] at h
        rw [hsg, hd1]
        simpa using h
      · have hτneg : τx < 0 := by
          rw [hτx_eq, hsg, hd1]
          simpa using hdd_pos
        have h := hτx_neg.mp hτneg
        rw [htauX] at h
        rw [hsg, hd1]
        simpa using h
      · have hτpos : 0 < τx := by
          rw [hτx_eq, hsg, hd1]
          simpa using hdd_pos
        have h := hτx_pos.mp hτpos
        rw [htauX] at h
        rw [hsg, hd1]
        simpa using h
    -- proximity in the branch coordinate
    have hy_close : |y_d - y_m| < δψ := by
      have h1 : dist ((D.position.eventModel t ht).param u_d)
          ((D.position.eventModel t ht).param u_m) ≤ dd := by
        rw [hud_eq, ← hlift, dist_cobSpaceTime_same]
        exact hx_dist
      by_contra hcon
      push_neg at hcon
      have h2 := hgapfn u_d u_m
        (le_of_lt (lt_of_lt_of_le hud_norm (le_max_right _ _)))
        (by rw [humnorm]; exact le_max_left _ _)
        (by
          calc
            δψ ≤ |y_d - y_m| := hcon
            _ = |(u_d - u_m) 0| := by
              rw [hyddef]
              congr 1
              have : (u_d - u_m) 0 = u_d 0 - u_m 0 := rfl
              rw [this]
              congr 1
              rw [hum_curve, pairToMorseParam_apply_zero]
              rfl
            _ ≤ ‖u_d - u_m‖ := abs_coord_le_norm _ _
            _ = dist u_d u_m := (dist_eq_norm u_d u_m).symm)
      linarith only [h2, lt_of_le_of_lt h1 hdd_δgap]
    have hprod := hsignprod y_d hy_close hy_ne
    -- assemble the sign conclusion
    have hbR2 : signedBranch pl.2 1 * signedBranch pl.2 1 = 1 := by
      cases hp2 : pl.2 <;> norm_num [signedBranch]
    have hcm_split : c_m = signedBranch pl.2 1 *
        (Real.sqrt (S.scale ^ 2 + y_m ^ 2))⁻¹ := by
      rw [hcmdef]
      cases hp2 : pl.2 <;> simp [signedBranch]
    have hC : 0 < (c_m * ⟪tau, spacePart W⟫) *
        (signedBranch pl.2 1 * Θ u_m) := by
      rw [hWpair, hcm_split]
      have hΘsq : 0 < Θ u_m * Θ u_m := mul_self_pos.mpr hΘmne
      have hinv2 : 0 < (Real.sqrt (S.scale ^ 2 + y_m ^ 2))⁻¹ :=
        inv_pos.mpr hsqrt_pos
      have hexpand : (signedBranch pl.2 1 *
          (Real.sqrt (S.scale ^ 2 + y_m ^ 2))⁻¹ *
          (‖kerCross (sliceMap D.signedOutput.cobordism.G
            (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
            (A.point l)‖⁻¹ * Θ u_m)) *
          (signedBranch pl.2 1 * Θ u_m) =
          (signedBranch pl.2 1 * signedBranch pl.2 1) *
            ((Real.sqrt (S.scale ^ 2 + y_m ^ 2))⁻¹ *
              (‖kerCross (sliceMap D.signedOutput.cobordism.G
                (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
                (A.point l)‖⁻¹ * (Θ u_m * Θ u_m))) := by ring
      rw [hexpand, hbR2, one_mul]
      exact mul_pos hinv2 (mul_pos hninv_pos hΘsq)
    -- final combination
    have hident : ψ y_d * (y_d - y_m) * (c_m * ⟪tau, spacePart W⟫) *
        (dir * Pb.flowSign * signedBranch pl.1 1 * signedBranch pl.2 1 *
          Θ u_m) =
        ((Pb.flowSign * dir) * ψ y_d) *
          (signedBranch pl.1 1 * (y_d - y_m)) *
          ((c_m * ⟪tau, spacePart W⟫) *
            (signedBranch pl.2 1 * Θ u_m)) := by ring
    have hPT : 0 < ψ y_d * (y_d - y_m) * (c_m * ⟪tau, spacePart W⟫) *
        (dir * Pb.flowSign * signedBranch pl.1 1 * signedBranch pl.2 1 *
          Θ u_m) := by
      rw [hident]
      exact mul_pos (mul_pos hsign_flow hside) hC
    by_contra hcon
    push_neg at hcon
    linarith only [hPT, mul_nonneg hprod.le (neg_nonneg.mpr hcon)]
  -- ## Phase 6: classify the chosen exterior cut's two ends
  set pls := saddleBranchPairOfFinFour (A.cyclicCutSourceLabel r₀)
    with hplsdef
  set plt := saddleBranchPairOfFinFour (A.cyclicCutTargetLabel r₀)
    with hpltdef
  have hsrc_class := hclass (A.cyclicCutSourceLabel r₀) 1 (Or.inl rfl)
    (fun d hd hlt => by
      have h := (hflowboth d hd hlt).1
      rwa [show Pb.flowSign * (1 * d) = Pb.flowSign * d by ring])
  have htgt_class := hclass (A.cyclicCutTargetLabel r₀) (-1) (Or.inr rfl)
    (fun d hd hlt => by
      have h := (hflowboth d hd hlt).2
      rwa [show Pb.flowSign * (-1 * d) = -(Pb.flowSign * d) by ring])
  have hΘconst : 0 <
      Θ (saddleNegativeBoundaryEndParam pls.2 pls.1 Cov.sigma S.scale) *
      Θ (saddleNegativeBoundaryEndParam plt.2 plt.1 Cov.sigma S.scale) :=
    mul_pos_of_preconnected_ne_zero hUpre hΘcont hΘne (hUmem pls)
      (hUmem plt)
  have hlab_ne : A.cyclicCutSourceLabel r₀ ≠ A.cyclicCutTargetLabel r₀ :=
    A.cyclicCutSourceLabel_ne_targetLabel_four r₀
  have hpl_ne : pls ≠ plt := by
    intro h
    apply hlab_ne
    have h1 := congrArg finFourOfSaddleBranchPair h
    rwa [hplsdef, hpltdef,
      finFourOfSaddleBranchPair_saddleBranchPairOfFinFour,
      finFourOfSaddleBranchPair_saddleBranchPairOfFinFour] at h1
  have hchk : signedBranch pls.1 1 * signedBranch pls.2 1 *
      (signedBranch plt.1 1 * signedBranch plt.2 1) < 0 := by
    have h12 := mul_pos hsrc_class htgt_class
    have hexp : (1 * Pb.flowSign * signedBranch pls.1 1 *
        signedBranch pls.2 1 *
        Θ (saddleNegativeBoundaryEndParam pls.2 pls.1 Cov.sigma S.scale)) *
        ((-1) * Pb.flowSign * signedBranch plt.1 1 * signedBranch plt.2 1 *
        Θ (saddleNegativeBoundaryEndParam plt.2 plt.1 Cov.sigma S.scale)) =
        -(Pb.flowSign * Pb.flowSign) *
          (signedBranch pls.1 1 * signedBranch pls.2 1 *
            (signedBranch plt.1 1 * signedBranch plt.2 1)) *
          (Θ (saddleNegativeBoundaryEndParam pls.2 pls.1 Cov.sigma
              S.scale) *
            Θ (saddleNegativeBoundaryEndParam plt.2 plt.1 Cov.sigma
              S.scale)) := by ring
    rw [hexp, Pb.flowSign_mul_self] at h12
    by_contra hcon
    push_neg at hcon
    linarith only [h12, mul_nonneg hcon hΘconst.le]
  -- ## Phase 7: the flip-first matching is excluded
  have hnotFF : ¬ (pls.1 ≠ plt.1 ∧ pls.2 = plt.2) := by
    rintro ⟨hne1, heq2⟩
    have hsegcut : ∃ cb : Fin 4, cb ≠ r₀ ∧
        Set.range ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSpatialSegment
          pls.2 Cov.sigma S.scale Cov.sigma_pos
          hsqm
          Cov.sigma_lt_embedded) = A.cyclicCutRange cb := by
      cases hβ : pls.2
      · exact ⟨cj, Ne.symm hr₀j, hcj⟩
      · exact ⟨ci, Ne.symm hr₀i, hci⟩
    obtain ⟨cb, hcbne, hcb⟩ := hsegcut
    have hApS : A.point (A.cyclicCutSourceLabel r₀) = spacePart
        ((D.position.eventModel t ht).saddleNegativeBoundaryEnd pls.2 pls.1
          Cov.sigma S.scale) := hApoint' _
    have hApT : A.point (A.cyclicCutTargetLabel r₀) = spacePart
        ((D.position.eventModel t ht).saddleNegativeBoundaryEnd plt.2 plt.1
          Cov.sigma S.scale) := hApoint' _
    have hmark_mem : ∀ (l : Fin 4) (ee : SaddleBranch),
        A.point l = spacePart
          ((D.position.eventModel t ht).saddleNegativeBoundaryEnd pls.2 ee
            Cov.sigma S.scale) →
        A.point l ∈ A.cyclicCutRange cb := by
      intro l ee hl
      rw [← hcb]
      cases hee : ee
      · refine ⟨1, ?_⟩
        show spacePart
          ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSegment
            pls.2 Cov.sigma S.scale Cov.sigma_pos
            hsqm
            Cov.sigma_lt_embedded 1) = _
        rw [(D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSegment_one,
          hl, hee]
      · refine ⟨0, ?_⟩
        show spacePart
          ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSegment
            pls.2 Cov.sigma S.scale Cov.sigma_pos
            hsqm
            Cov.sigma_lt_embedded 0) = _
        rw [(D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSegment_zero,
          hl, hee]
    have hmemS : A.point (A.cyclicCutSourceLabel r₀) ∈
        A.cyclicCutRange cb := hmark_mem _ pls.1 hApS
    have hmemT : A.point (A.cyclicCutTargetLabel r₀) ∈
        A.cyclicCutRange cb := by
      apply hmark_mem _ plt.1
      rw [hApT, heq2]
    have hcasesS := A.point_mem_cyclicCutRange_cases
      (l := A.cyclicCutSourceLabel r₀) (i := cb) hmemS
    have hcasesT := A.point_mem_cyclicCutRange_cases
      (l := A.cyclicCutTargetLabel r₀) (i := cb) hmemT
    apply hcbne
    symm
    apply A.cyclicCut_eq_of_endpointPair_eq
    rcases hcasesS with h1 | h1 <;> rcases hcasesT with h2 | h2
    · exact absurd (h1.trans h2.symm) hlab_ne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hlab_ne
  -- ## Phase 8: flip-second typing and the center-avoiding arc
  have hsignPairNe : ∀ a b : SaddleBranch, a ≠ b →
      signedBranch a 1 * signedBranch b 1 = -1 := by
    intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · norm_num [signedBranch]
    · norm_num [signedBranch]
    · exact absurd rfl hab
  have hflip : pls.1 = plt.1 ∧ pls.2 ≠ plt.2 := by
    by_cases h1 : pls.1 = plt.1
    · refine ⟨h1, ?_⟩
      intro h2
      apply hpl_ne
      have hpair : (pls.1, pls.2) = (plt.1, plt.2) := by rw [h1, h2]
      rwa [Prod.mk.eta, Prod.mk.eta] at hpair
    · exfalso
      by_cases h2 : pls.2 = plt.2
      · exact hnotFF ⟨h1, h2⟩
      · have e1 := hsignPairNe pls.1 plt.1 h1
        have e2 := hsignPairNe pls.2 plt.2 h2
        have hre : signedBranch pls.1 1 * signedBranch pls.2 1 *
            (signedBranch plt.1 1 * signedBranch plt.2 1) =
            (signedBranch pls.1 1 * signedBranch plt.1 1) *
              (signedBranch pls.2 1 * signedBranch plt.2 1) := by ring
        rw [hre, e1, e2] at hchk
        norm_num at hchk
  -- the exterior cut as a spatially regular zero path in the exterior core
  have hγK : ∀ w : I, (A.cyclicCutRegularZeroPath r₀).toPath w ∈ KE := by
    intro w
    have hcut_mem : A.cyclicCutPath r₀ w ∈ A.cyclicCutRange r₀ := by
      rw [← A.range_cyclicCutPath r₀]
      exact ⟨w, rfl⟩
    rw [hKEdef]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show D.signedOutput.cobordism.G _ = 0
      exact A.cyclicCutAmbientPath_fiber r₀ w
    · show tcoord (cobSpaceTime (A.cyclicCutPath r₀ w)
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) ∈
        Set.Icc (D.position.eventBracket t ht).before
          (D.position.eventBracket t ht).after
      rw [tcoord_spaceTime]
      constructor
      · rw [(D.position.eventBracket t ht).before_eq_center_sub_modelRadius_sq]
        linarith [hsq_model]
      · have h1 := (D.position.eventBracket t ht).lt_after
        have h2 : 0 ≤ S.scale ^ 2 := sq_nonneg _
        linarith
    · show εc ≤ dist (cobSpaceTime (A.cyclicCutPath r₀ w)
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
        (D.position.eventCenter t ht)
      by_contra hcon
      push_neg at hcon
      obtain ⟨u', hu'σ, hu'eq⟩ := hcenterCov _ hcon
        (A.cyclicCutAmbientPath_fiber r₀ w)
      have hu'M : ‖u'‖ < (D.position.eventModel t ht).radius :=
        hu'σ.trans hσ_M
      have hu'quad : morseQuadratic .saddle (u' 0, u' 1) =
          -(S.scale ^ 2) := by
        have h := (D.position.eventModel t ht).time_model u' hu'M
        rw [hindex] at h
        have h2 : tcoord ((D.position.eventModel t ht).param u') =
            tcoord (D.position.eventCenter t ht) - S.scale ^ 2 := by
          rw [hu'eq, tcoord_spaceTime]
        rw [h] at h2
        linarith
      have hsp : spacePart ((D.position.eventModel t ht).param u') =
          A.cyclicCutPath r₀ w := by
        rw [hu'eq, spacePart_spaceTime]
      exact (hother r₀ hr₀i hr₀j u' hu'quad hu'σ) (hsp ▸ hcut_mem)
  -- endpoint captures for the flowed cut
  have hsafe_lt : |S.scale ^ 2| < 2 * RE.safeTime := by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith [RE.safeTime_pos]
  have hcap : ∀ (l : Fin 4) (pl : SaddleBranch × SaddleBranch),
      A.point l = spacePart
        ((D.position.eventModel t ht).saddleNegativeBoundaryEnd pl.2 pl.1
          Cov.sigma S.scale) →
      cobSpaceTime (A.point l)
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2) ∈ KE →
      ∃ u : EuclideanSpace ℝ (Fin 2),
        ‖u‖ < D.chronologicalSaddleEndpointParamRadius t ht ∧
        RE.base.flow (cobSpaceTime (A.point l)
          (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
          (S.scale ^ 2) = (D.position.eventModel t ht).param u ∧
        morseQuadratic .saddle (u 0, u 1) = (0 : ℝ) ^ 2 ∧
        0 < signedBranch pl.1 (u 0) ∧ 0 < signedBranch pl.2 (u 1) ∧
        r₁ < ‖u‖ := by
    intro l pl hApl hxKE
    have htimeNeg : tcoord ((D.position.eventModel t ht).param
        (saddleNegativeBoundaryEndParam pl.2 pl.1 Cov.sigma S.scale)) =
        tcoord (D.position.eventCenter t ht) - S.scale ^ 2 := by
      have h := (D.position.eventModel t ht).time_model
        (saddleNegativeBoundaryEndParam pl.2 pl.1 Cov.sigma S.scale)
        (by
          rw [norm_saddleNegativeBoundaryEndParam pl.2 pl.1 hσ_pos hsqm]
          exact hσ_M)
      rw [hindex] at h
      rw [h, morseQuadratic_saddleNegativeBoundaryEndParam pl.2 pl.1]
      ring
    have hlift : cobSpaceTime (A.point l)
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2) =
        (D.position.eventModel t ht).param
          (saddleNegativeBoundaryEndParam pl.2 pl.1 Cov.sigma S.scale) := by
      rw [hApl, hBEneg pl, ← htimeNeg, spaceTime_spacePart]
    have hvG : D.signedOutput.cobordism.G
        (RE.base.flow (cobSpaceTime (A.point l)
          (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
          (S.scale ^ 2)) = 0 := by
      apply RE.flow_mem_fiber
      rw [hlift]
      apply (D.position.eventModel t ht).param_fiber
      rw [norm_saddleNegativeBoundaryEndParam pl.2 pl.1 hσ_pos hsqm]
      exact hσ_M
    have hvclose : dist (RE.base.flow (cobSpaceTime (A.point l)
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
        (S.scale ^ 2))
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
          Cov.sigma) < BdE * S.scale ^ 2 + mMar := by
      have h1 := hflowdistE (cobSpaceTime (A.point l)
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
      have h2 : dist (cobSpaceTime (A.point l)
          (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
          ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
            Cov.sigma) < mMar := by
        rw [hlift, ← hBEneg pl]
        exact hmark_close pl
      calc
        dist (RE.base.flow _ (S.scale ^ 2))
            ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
              Cov.sigma) ≤ _ + _ := dist_triangle _
          (cobSpaceTime (A.point l)
            (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) _
        _ < BdE * S.scale ^ 2 + mMar := by
          exact add_lt_add_of_le_of_lt h1 h2
    obtain ⟨u, hu_norm, hu_eq⟩ := Cov.cover pl _
      (by
        calc
          dist _ _ < BdE * S.scale ^ 2 + mMar := hvclose
          _ ≤ 2 * mMar := by
            linarith [lt_of_lt_of_le hBds (min_le_right (εc / 4) mMar)]
          _ ≤ Cov.delta := by linarith [hmMar_delta])
      hvG
    have hu_quad : morseQuadratic .saddle (u 0, u 1) = (0 : ℝ) ^ 2 := by
      have h := (D.position.eventModel t ht).time_model u
        (hu_norm.trans_le
          (D.chronologicalSaddleEndpointParamRadius_le_eventRadius t ht))
      rw [hindex] at h
      have h2 : tcoord ((D.position.eventModel t ht).param u) =
          tcoord (D.position.eventCenter t ht) := by
        rw [hu_eq, RE.tcoord_flow hxKE hsafe_abs, tcoord_spaceTime]
        ring
      rw [h] at h2
      have h3 : morseQuadratic .saddle (u 0, u 1) = 0 := by linarith
      rw [h3]
      norm_num
    have hu_dist : dist ((D.position.eventModel t ht).param u)
        ((D.position.eventModel t ht).param
          (saddleCriticalBoundaryEndParam pl Cov.sigma)) < εsg := by
      rw [hu_eq, ← hBEcrit pl]
      calc
        dist _ _ < BdE * S.scale ^ 2 + mMar := hvclose
        _ ≤ 2 * mMar := by linarith only [hBds_mMar]
        _ ≤ εsg := by linarith only [hmMar_sg]
    have hu_signs := (hsigns pl).choose_spec.2 u hu_norm
      (lt_of_lt_of_le hu_dist (hεsg_le pl))
    have hu_floor : r₁ < ‖u‖ := by
      by_contra hcon
      push_neg at hcon
      have h1 := hr₁ball u hcon
      have h2 : gmin / 2 ≤ dist ((D.position.eventModel t ht).param u)
          (D.position.eventCenter t ht) := by
        rw [hu_eq]
        have h3 := hflowdistE (cobSpaceTime (A.point l)
          (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
        have h4 : dist (cobSpaceTime (A.point l)
            (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
            (D.position.eventCenter t ht) ≥ gmin - mMar := by
          have h5 := hgmin_le pl
          have h6 : dist (cobSpaceTime (A.point l)
              (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
              ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
                Cov.sigma) < mMar := by
            rw [hlift, ← hBEneg pl]
            exact hmark_close pl
          have h7 := dist_triangle
            ((D.position.eventModel t ht).saddleCriticalBoundaryEnd pl
              Cov.sigma)
            (cobSpaceTime (A.point l)
              (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
            (D.position.eventCenter t ht)
          have h6' : dist ((D.position.eventModel t ht).saddleCriticalBoundaryEnd
              pl Cov.sigma)
              (cobSpaceTime (A.point l)
                (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) < mMar := by
            rw [dist_comm]
            exact h6
          linarith only [h5, h6', h7]
        have h8 : BdE * S.scale ^ 2 ≤ gmin / 4 := by
          have := lt_of_lt_of_le hBds (min_le_right (εc / 4) mMar)
          linarith [hmMar_g]
        have h9 := dist_triangle
          (RE.base.flow (cobSpaceTime (A.point l)
            (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
            (S.scale ^ 2))
          (cobSpaceTime (A.point l)
            (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
          (D.position.eventCenter t ht)
        rw [dist_comm (RE.base.flow _ _)] at h3
        have h10 : mMar ≤ gmin / 4 := hmMar_g
        linarith [dist_triangle (cobSpaceTime (A.point l)
          (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
          (RE.base.flow (cobSpaceTime (A.point l)
            (tcoord (D.position.eventCenter t ht) - S.scale ^ 2))
            (S.scale ^ 2))
          (D.position.eventCenter t ht), h3]
      linarith
    exact ⟨u, hu_norm, hu_eq.symm, hu_quad, hu_signs.1, hu_signs.2,
      hu_floor⟩
  -- source and target captures
  have hApS' : A.point (A.cyclicCutSourceLabel r₀) = spacePart
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd pls.2 pls.1
        Cov.sigma S.scale) := hApoint' _
  have hApT' : A.point (A.cyclicCutTargetLabel r₀) = spacePart
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd plt.2 plt.1
        Cov.sigma S.scale) := hApoint' _
  have hsrc0 : (A.cyclicCutRegularZeroPath r₀).toPath 0 =
      cobSpaceTime (A.point (A.cyclicCutSourceLabel r₀))
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2) :=
    (A.cyclicCutRegularZeroPath r₀).toPath.source
  have htgt0 : (A.cyclicCutRegularZeroPath r₀).toPath 1 =
      cobSpaceTime (A.point (A.cyclicCutTargetLabel r₀))
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2) :=
    (A.cyclicCutRegularZeroPath r₀).toPath.target
  have hsrcKE : cobSpaceTime (A.point (A.cyclicCutSourceLabel r₀))
      (tcoord (D.position.eventCenter t ht) - S.scale ^ 2) ∈ KE := by
    have h := hγK 0
    rwa [hsrc0] at h
  have htgtKE : cobSpaceTime (A.point (A.cyclicCutTargetLabel r₀))
      (tcoord (D.position.eventCenter t ht) - S.scale ^ 2) ∈ KE := by
    have h := hγK 1
    rwa [htgt0] at h
  obtain ⟨u_p, hup_norm, hup_eq, hup_quad, hup_s1, hup_s2, hup_floor⟩ :=
    hcap (A.cyclicCutSourceLabel r₀) pls hApS' hsrcKE
  obtain ⟨u_q, huq_norm, huq_eq, huq_quad, huq_s1, huq_s2, huq_floor⟩ :=
    hcap (A.cyclicCutTargetLabel r₀) plt hApT' htgtKE
  have hupT' : ‖u_p‖ < (D.chronologicalEventEmbeddedShrink t ht).radius :=
    hup_norm.trans hepr_T
  have huqT' : ‖u_q‖ < (D.chronologicalEventEmbeddedShrink t ht).radius :=
    huq_norm.trans hepr_T
  -- the punctured critical arc with its avoidance
  set eps : ℝ := min (εc / 2) gapS with hepsdef
  have heps_pos : 0 < eps := lt_min (by linarith) hgapS
  have harc : ∃ arc : SaddleArcCutArc Cov pls plt,
      ∀ w : I, eps ≤ dist (arc.toPath w)
        (D.position.eventCenter t ht) := by
    -- the three explicit pieces
    set leftRay := (D.chronologicalEventEmbeddedShrink t ht).saddleCriticalRayToBoundaryPath
      (D.chronologicalEventFullRadiusSmooth t ht) pls.1 pls.2 Cov.sigma
      u_p hup_quad hup_s1 hσ_pos hupT' hσ_T with hleftdef
    set rightRay := (D.chronologicalEventEmbeddedShrink t ht).saddleCriticalRayToBoundaryPath
      (D.chronologicalEventFullRadiusSmooth t ht) plt.1 plt.2 Cov.sigma
      u_q huq_quad huq_s1 hσ_pos huqT' hσ_T with hrightdef
    have hmid_src : RE.base.flow ((A.cyclicCutRegularZeroPath r₀).toPath 0)
        (S.scale ^ 2) = (D.position.eventModel t ht).param u_p := by
      rw [hsrc0]
      exact hup_eq
    have hmid_tgt : RE.base.flow ((A.cyclicCutRegularZeroPath r₀).toPath 1)
        (S.scale ^ 2) = (D.position.eventModel t ht).param u_q := by
      rw [htgt0]
      exact huq_eq
    set midPath : Path ((D.position.eventModel t ht).param u_p)
        ((D.position.eventModel t ht).param u_q) :=
      { toFun := fun z => RE.base.flow
          ((A.cyclicCutRegularZeroPath r₀).toPath z) (S.scale ^ 2)
        continuous_toFun := RE.base.continuous_flow_uncurry.comp
          ((A.cyclicCutRegularZeroPath r₀).toPath.continuous.prodMk
            continuous_const)
        source' := hmid_src
        target' := hmid_tgt } with hmiddef
    have htime : ∀ z : I,
        tcoord ((A.cyclicCutRegularZeroPath r₀).toPath z) +
          S.scale ^ 2 = tcoord (D.position.eventCenter t ht) := by
      intro z
      show tcoord (cobSpaceTime (A.cyclicCutPath r₀ z)
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) +
        S.scale ^ 2 = tcoord (D.position.eventCenter t ht)
      rw [tcoord_spaceTime]
      ring
    have hmid_mem : ∀ z : I, midPath z ∈
        StandardMorseEventAt.puncturedCriticalSlice
          D.signedOutput.cobordism (D.position.eventCenter t ht) := by
      intro z
      change D.signedOutput.cobordism.G (RE.base.flow
          ((A.cyclicCutRegularZeroPath r₀).toPath z) (S.scale ^ 2)) = 0 ∧
        tcoord (RE.base.flow ((A.cyclicCutRegularZeroPath r₀).toPath z)
          (S.scale ^ 2)) = tcoord (D.position.eventCenter t ht) ∧
        RE.base.flow ((A.cyclicCutRegularZeroPath r₀).toPath z)
          (S.scale ^ 2) ≠ D.position.eventCenter t ht
      refine ⟨RE.flow_mem_fiber
        ((A.cyclicCutRegularZeroPath r₀).fiber z) (S.scale ^ 2),
        (RE.tcoord_flow (hγK z) hsafe_abs).trans (htime z), ?_⟩
      intro hcenter
      have hsurj := RE.flow_spatialDeriv_surjective (hγK z) hsafe_lt
      rw [hcenter] at hsurj
      exact (D.position.eventModel t ht).center_mem_timeCritical.2 hsurj
    -- decomposition of the composite path
    have hdecomp : ∀ w : I,
        (∃ z : I, leftRay z =
          (leftRay.symm.trans (midPath.trans rightRay)) w) ∨
        (∃ z : I, midPath z =
          (leftRay.symm.trans (midPath.trans rightRay)) w) ∨
        (∃ z : I, rightRay z =
          (leftRay.symm.trans (midPath.trans rightRay)) w) := by
      intro w
      have hw : (leftRay.symm.trans (midPath.trans rightRay)) w ∈
          Set.range (leftRay.symm.trans (midPath.trans rightRay)) :=
        ⟨w, rfl⟩
      rw [Path.trans_range, Path.symm_range, Path.trans_range] at hw
      rcases hw with ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩
      · exact Or.inl ⟨z, hz⟩
      · exact Or.inr (Or.inl ⟨z, hz⟩)
      · exact Or.inr (Or.inr ⟨z, hz⟩)
    -- membership of the composite in the punctured critical slice
    have hmemext : ∀ w : I,
        (leftRay.symm.trans (midPath.trans rightRay)) w ∈
          StandardMorseEventAt.puncturedCriticalSlice
            D.signedOutput.cobordism (D.position.eventCenter t ht) := by
      intro w
      rcases hdecomp w with ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩ <;> rw [← hz]
      · exact (D.chronologicalEventEmbeddedShrink t ht).saddleCriticalRayToBoundaryPath_mem_puncturedCriticalSlice
          (D.chronologicalEventFullRadiusSmooth t ht) hindex pls.1 pls.2
          Cov.sigma u_p hup_quad hup_s1 hup_s2 hσ_pos hupT' hσ_T z
      · exact hmid_mem z
      · exact (D.chronologicalEventEmbeddedShrink t ht).saddleCriticalRayToBoundaryPath_mem_puncturedCriticalSlice
          (D.chronologicalEventFullRadiusSmooth t ht) hindex plt.1 plt.2
          Cov.sigma u_q huq_quad huq_s1 huq_s2 hσ_pos huqT' hσ_T z
    -- the ray bound at the shell
    have hray_bound : ∀ (pp : SaddleBranch × SaddleBranch)
        (uu : EuclideanSpace ℝ (Fin 2)),
        morseQuadratic .saddle (uu 0, uu 1) = (0 : ℝ) ^ 2 →
        0 < signedBranch pp.1 (uu 0) → 0 < signedBranch pp.2 (uu 1) →
        r₁ < ‖uu‖ → ‖uu‖ < D.chronologicalSaddleEndpointParamRadius t ht →
        ∀ z' : I, eps ≤ dist ((D.position.eventModel t ht).param
          (saddlePositiveArcToBoundaryParam pp.1 pp.2 Cov.sigma 0 uu z'))
          (D.position.eventCenter t ht) := by
      intro pp uu hqq hs1' hs2' hfloor hnE z'
      have hzero_sq : (0 : ℝ) ^ 2 < Cov.sigma ^ 2 := by
        nlinarith only [hσ_pos]
      have hlo := norm_saddlePositiveArcToBoundaryParam_ge_min pp.1 pp.2
        uu hqq hs1' hs2' hσ_pos hzero_sq z'
      have hhi := norm_saddlePositiveArcToBoundaryParam_le_max pp.1 pp.2
        uu hqq hs1' hσ_pos hzero_sq z'
      have hlo' : r₁ ≤ ‖saddlePositiveArcToBoundaryParam pp.1 pp.2
          Cov.sigma 0 uu z'‖ :=
        le_trans (le_min (le_of_lt hr₁_σ) (le_of_lt hfloor)) hlo
      have hhi' : ‖saddlePositiveArcToBoundaryParam pp.1 pp.2 Cov.sigma 0
          uu z'‖ ≤ rmaxS :=
        le_trans hhi (max_le (le_max_left _ _)
          (le_of_lt (lt_of_lt_of_le hnE (le_max_right _ _))))
      exact le_trans (min_le_right _ _) (hshell _ hlo' hhi')
    -- avoidance of the event center along the composite
    have havoidP : ∀ w : I, eps ≤
        dist ((leftRay.symm.trans (midPath.trans rightRay)) w)
          (D.position.eventCenter t ht) := by
      intro w
      rcases hdecomp w with ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩ <;> rw [← hz]
      · show eps ≤ dist ((D.position.eventModel t ht).param
          (saddlePositiveArcToBoundaryParam pls.1 pls.2 Cov.sigma 0 u_p z))
          (D.position.eventCenter t ht)
        exact hray_bound pls u_p hup_quad hup_s1 hup_s2 hup_floor
          hup_norm z
      · show eps ≤ dist (RE.base.flow
          ((A.cyclicCutRegularZeroPath r₀).toPath z) (S.scale ^ 2))
          (D.position.eventCenter t ht)
        have h1 : εc ≤ dist ((A.cyclicCutRegularZeroPath r₀).toPath z)
            (D.position.eventCenter t ht) := (hγK z).2
        have h2 := hflowdistE ((A.cyclicCutRegularZeroPath r₀).toPath z)
        have h3 := dist_triangle
          ((A.cyclicCutRegularZeroPath r₀).toPath z)
          (RE.base.flow ((A.cyclicCutRegularZeroPath r₀).toPath z)
            (S.scale ^ 2))
          (D.position.eventCenter t ht)
        have h2' : dist ((A.cyclicCutRegularZeroPath r₀).toPath z)
            (RE.base.flow ((A.cyclicCutRegularZeroPath r₀).toPath z)
              (S.scale ^ 2)) ≤ BdE * S.scale ^ 2 := by
          rw [dist_comm]
          exact h2
        have h4 : BdE * S.scale ^ 2 ≤ εc / 4 := hBds_εc.le
        have h6 : eps ≤ εc / 2 := min_le_left _ _
        linarith
      · show eps ≤ dist ((D.position.eventModel t ht).param
          (saddlePositiveArcToBoundaryParam plt.1 plt.2 Cov.sigma 0 u_q z))
          (D.position.eventCenter t ht)
        exact hray_bound plt u_q huq_quad huq_s1 huq_s2 huq_floor
          huq_norm z
    exact ⟨⟨leftRay.symm.trans (midPath.trans rightRay), hmemext⟩, havoidP⟩
  -- assemble the witness
  obtain ⟨hflip1, hflip2⟩ := hflip
  obtain ⟨b, hb⟩ : ∃ b, b = pls.1 := ⟨pls.1, rfl⟩
  cases he : pls.2
  · -- `pls.2 = positive`: reverse the arc
    have hq2 : plt.2 = SaddleBranch.negative := by
      cases h : plt.2
      · exact absurd (he.trans h.symm) hflip2
      · rfl
    have hpe : pls = (b, SaddleBranch.positive) := by
      rw [hb, ← he]
    have hqe : plt = (b, SaddleBranch.negative) := by
      rw [hb, hflip1, ← hq2]
    rw [hpe, hqe] at harc
    obtain ⟨arc, havoid⟩ := harc
    exact ⟨⟨b, eps, heps_pos, arc.symm, fun w => havoid (σ w)⟩⟩
  · -- `pls.2 = negative`: the arc is already oriented
    have hq2 : plt.2 = SaddleBranch.positive := by
      cases h : plt.2
      · rfl
      · exact absurd (he.trans h.symm) hflip2
    have hpe : pls = (b, SaddleBranch.negative) := by
      rw [hb, ← he]
    have hqe : plt = (b, SaddleBranch.positive) := by
      rw [hb, hflip1, ← hq2]
    rw [hpe, hqe] at harc
    obtain ⟨arc, havoid⟩ := harc
    exact ⟨⟨b, eps, heps_pos, arc, havoid⟩⟩

/-- The flip-second recovery holds unconditionally. -/
theorem chronologicalSaddleFlipSecondRecovery
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :
    ChronologicalSaddleFlipSecondRecovery D t ht hindex where
  recover := fun hneg Cov =>
    exists_flipSecondArcWitness_of_negativeMerge D t ht hindex hneg Cov

/-- **The chronological saddle oriented cut parity, unconditionally**: a
production saddle cannot merge above and below simultaneously. -/
theorem chronologicalSaddleOrientedCutParity
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :
    ChronologicalSaddleOrientedCutParity D t ht hindex :=
  chronologicalSaddleOrientedCutParity_of_flipSecondRecovery D t ht hindex
    (chronologicalSaddleFlipSecondRecovery D t ht hindex)

end ValueSeparatedSignedMorsePackage

end Submission
