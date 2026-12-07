import Submission.ProductionMorseSaddleCutOrientationCorner
import Submission.ProductionMorseSaddleCutParityTrap

/-!
# Negative-side descent for the oriented cut parity

Mirrors of the positive-side chart-parameter facts, the constant punctured
critical arc used to access the per-scale slice machinery without a chosen
mate arc, and the descent of a negative-side window merge to the small-scale
before slice at the small cover radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function Metric Filter
open scoped RealInnerProductSpace ContDiff Topology unitInterval

namespace Submission

variable {n : ℕ}

/-! ## Negative-side chart parameter facts -/

theorem morseQuadratic_pairToMorseParam_saddleNegativeArc
    (b : SaddleBranch) (a c : ℝ) :
    morseQuadratic .saddle
      (pairToMorseParam (saddleNegativeArc b a c) 0,
        pairToMorseParam (saddleNegativeArc b a c) 1) = -(a ^ 2) := by
  rw [pairToMorseParam_apply_zero, pairToMorseParam_apply_one]
  exact morseQuadratic_saddleNegativeArc b a c

theorem morseQuadratic_saddleNegativeBoundaryEndParam
    (b e : SaddleBranch) (ρ a : ℝ) :
    morseQuadratic .saddle
      (saddleNegativeBoundaryEndParam b e ρ a 0,
        saddleNegativeBoundaryEndParam b e ρ a 1) = -(a ^ 2) :=
  morseQuadratic_pairToMorseParam_saddleNegativeArc b a _

theorem saddleNegativeBoundaryEndParam_second_sign'
    (b e : SaddleBranch) {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) :
    0 < signedBranch b (saddleNegativeBoundaryEndParam b e ρ a 1) := by
  have hbp := saddleBoundaryParameter_sq (le_of_lt ha)
  have hkey : 0 < a ^ 2 +
      signedBranch e (saddleBoundaryParameter ρ a) ^ 2 := by
    rw [signedBranch_sq, hbp]
    nlinarith
  rw [saddleNegativeBoundaryEndParam, pairToMorseParam_apply_one]
  cases b
  · simpa [saddleNegativeArc, signedBranch] using Real.sqrt_pos.mpr hkey
  · simpa [saddleNegativeArc, signedBranch] using Real.sqrt_pos.mpr hkey

theorem saddleNegativeBoundaryEndParam_first_sign'
    (b e : SaddleBranch) {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) :
    0 < signedBranch e (saddleNegativeBoundaryEndParam b e ρ a 0) := by
  rw [saddleNegativeBoundaryEndParam, pairToMorseParam_apply_zero]
  have hbp_pos : 0 < saddleBoundaryParameter ρ a := by
    apply Real.sqrt_pos.mpr
    apply div_pos _ (by norm_num)
    linarith
  cases e
  · simpa [saddleNegativeArc, signedBranch] using hbp_pos
  · simpa [saddleNegativeArc, signedBranch] using hbp_pos

/-- Lower radius bound along a branch-to-boundary arc. -/
theorem norm_saddlePositiveArcToBoundaryParam_ge_min
    (b e : SaddleBranch) {ρ a : ℝ} (u : EuclideanSpace ℝ (Fin 2))
    (hquad : morseQuadratic .saddle (u 0, u 1) = a ^ 2)
    (hsign : 0 < signedBranch b (u 0))
    (hsigne : 0 < signedBranch e (u 1))
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (q : I) :
    min ρ ‖u‖ ≤ ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ := by
  have hclass :=
    eq_pairToMorseParam_saddlePositiveArc_of_signedBranch b a u hquad hsign
  have hstart : ‖u‖ ^ 2 = a ^ 2 + 2 * (u 1) ^ 2 := by
    calc
      ‖u‖ ^ 2 = ‖pairToMorseParam (saddlePositiveArc b a (u 1))‖ ^ 2 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2) hclass
      _ = a ^ 2 + 2 * (u 1) ^ 2 :=
        norm_pairToMorseParam_saddlePositiveArc_sq b a (u 1)
  have hend : a ^ 2 +
      2 * signedBranch e (saddleBoundaryParameter ρ a) ^ 2 = ρ ^ 2 := by
    rw [signedBranch_sq, saddleBoundaryParameter_sq (le_of_lt ha)]
    ring
  have hq0 : 0 ≤ (q : ℝ) := q.property.1
  have hq1 : (q : ℝ) ≤ 1 := q.property.2
  have hcsq : min (signedBranch e (saddleBoundaryParameter ρ a) ^ 2)
      ((u 1) ^ 2) ≤ saddleAffineCoordinate (u 1)
        (signedBranch e (saddleBoundaryParameter ρ a)) q ^ 2 := by
    have hbp_pos : 0 < saddleBoundaryParameter ρ a := by
      apply Real.sqrt_pos.mpr
      apply div_pos _ (by norm_num)
      linarith
    cases e
    · have hu1 : 0 < u 1 := by simpa [signedBranch] using hsigne
      have hs₁ : signedBranch SaddleBranch.positive
          (saddleBoundaryParameter ρ a) = saddleBoundaryParameter ρ a := rfl
      rw [hs₁]
      rw [saddleAffineCoordinate]
      rcases le_total (u 1) (saddleBoundaryParameter ρ a) with hle | hle
      · have hlow : u 1 ≤ (1 - (q : ℝ)) * u 1 +
            (q : ℝ) * saddleBoundaryParameter ρ a := by nlinarith
        have hmin : min (saddleBoundaryParameter ρ a ^ 2) ((u 1) ^ 2) ≤
            (u 1) ^ 2 := min_le_right _ _
        nlinarith
      · have hlow : saddleBoundaryParameter ρ a ≤ (1 - (q : ℝ)) * u 1 +
            (q : ℝ) * saddleBoundaryParameter ρ a := by nlinarith
        have hmin : min (saddleBoundaryParameter ρ a ^ 2) ((u 1) ^ 2) ≤
            saddleBoundaryParameter ρ a ^ 2 := min_le_left _ _
        nlinarith
    · have hu1 : u 1 < 0 := by
        have h := hsigne
        simp only [signedBranch] at h
        linarith
      have hs₁ : signedBranch SaddleBranch.negative
          (saddleBoundaryParameter ρ a) = -saddleBoundaryParameter ρ a := rfl
      rw [hs₁]
      rw [saddleAffineCoordinate]
      rcases le_total (u 1) (-saddleBoundaryParameter ρ a) with hle | hle
      · have hhigh : (1 - (q : ℝ)) * u 1 +
            (q : ℝ) * -saddleBoundaryParameter ρ a ≤
            -saddleBoundaryParameter ρ a := by nlinarith
        have hmin : min ((-saddleBoundaryParameter ρ a) ^ 2) ((u 1) ^ 2) ≤
            (-saddleBoundaryParameter ρ a) ^ 2 := min_le_left _ _
        nlinarith
      · have hhigh : (1 - (q : ℝ)) * u 1 +
            (q : ℝ) * -saddleBoundaryParameter ρ a ≤ u 1 := by nlinarith
        have hmin : min ((-saddleBoundaryParameter ρ a) ^ 2) ((u 1) ^ 2) ≤
            (u 1) ^ 2 := min_le_right _ _
        nlinarith
  have hnormSq : ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ ^ 2 =
      a ^ 2 + 2 * saddleAffineCoordinate (u 1)
        (signedBranch e (saddleBoundaryParameter ρ a)) q ^ 2 := by
    change ‖pairToMorseParam (saddlePositiveArc b a
      (saddleAffineCoordinate (u 1)
        (signedBranch e (saddleBoundaryParameter ρ a)) q))‖ ^ 2 = _
    exact norm_pairToMorseParam_saddlePositiveArc_sq b a _
  have hminsq : min ρ ‖u‖ ^ 2 ≤
      ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ ^ 2 := by
    rcases le_total ρ ‖u‖ with hle | hle
    · rw [min_eq_left hle]
      have hsq : ρ ^ 2 ≤ ‖u‖ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle)
          (add_nonneg (norm_nonneg u) hρ.le)]
      have hs₁u : signedBranch e (saddleBoundaryParameter ρ a) ^ 2 ≤
          (u 1) ^ 2 := by nlinarith
      rw [min_eq_left hs₁u] at hcsq
      nlinarith
    · rw [min_eq_right hle]
      have hsq : ‖u‖ ^ 2 ≤ ρ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle)
          (add_nonneg hρ.le (norm_nonneg u))]
      have hs₁u : (u 1) ^ 2 ≤
          signedBranch e (saddleBoundaryParameter ρ a) ^ 2 := by nlinarith
      rw [min_eq_right hs₁u] at hcsq
      nlinarith
  have hminpos : 0 ≤ min ρ ‖u‖ := le_min hρ.le (norm_nonneg u)
  nlinarith [norm_nonneg (saddlePositiveArcToBoundaryParam b e ρ a u q)]

/-- Upper radius bound along a branch-to-boundary arc. -/
theorem norm_saddlePositiveArcToBoundaryParam_le_max
    (b e : SaddleBranch) {ρ a : ℝ} (u : EuclideanSpace ℝ (Fin 2))
    (hquad : morseQuadratic .saddle (u 0, u 1) = a ^ 2)
    (hsign : 0 < signedBranch b (u 0))
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (q : I) :
    ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ ≤ max ρ ‖u‖ := by
  have hclass :=
    eq_pairToMorseParam_saddlePositiveArc_of_signedBranch b a u hquad hsign
  have hstart : ‖u‖ ^ 2 = a ^ 2 + 2 * (u 1) ^ 2 := by
    calc
      ‖u‖ ^ 2 = ‖pairToMorseParam (saddlePositiveArc b a (u 1))‖ ^ 2 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2) hclass
      _ = a ^ 2 + 2 * (u 1) ^ 2 :=
        norm_pairToMorseParam_saddlePositiveArc_sq b a (u 1)
  have hend : a ^ 2 +
      2 * signedBranch e (saddleBoundaryParameter ρ a) ^ 2 = ρ ^ 2 := by
    rw [signedBranch_sq, saddleBoundaryParameter_sq (le_of_lt ha)]
    ring
  have hcoord := saddleAffineCoordinate_sq_le (u 1)
    (signedBranch e (saddleBoundaryParameter ρ a)) q
  have hq0 : 0 ≤ (q : ℝ) := q.property.1
  have hq1 : (q : ℝ) ≤ 1 := q.property.2
  have hnormSq : ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ ^ 2 =
      a ^ 2 + 2 * saddleAffineCoordinate (u 1)
        (signedBranch e (saddleBoundaryParameter ρ a)) q ^ 2 := by
    change ‖pairToMorseParam (saddlePositiveArc b a
      (saddleAffineCoordinate (u 1)
        (signedBranch e (saddleBoundaryParameter ρ a)) q))‖ ^ 2 = _
    exact norm_pairToMorseParam_saddlePositiveArc_sq b a _
  have hmaxsq : ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ ^ 2 ≤
      max ρ ‖u‖ ^ 2 := by
    rcases le_total ρ ‖u‖ with hle | hle
    · rw [max_eq_right hle]
      have hsq : ρ ^ 2 ≤ ‖u‖ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle)
          (add_nonneg (norm_nonneg u) hρ.le)]
      nlinarith
    · rw [max_eq_left hle]
      have hsq : ‖u‖ ^ 2 ≤ ρ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle)
          (add_nonneg hρ.le (norm_nonneg u))]
      nlinarith
  have hmaxpos : 0 ≤ max ρ ‖u‖ := le_max_of_le_left hρ.le
  nlinarith [norm_nonneg (saddlePositiveArcToBoundaryParam b e ρ a u q)]

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}

/-! ## The constant punctured critical arc -/

/-- The constant arc at a labelled critical end, giving access to the
per-arc slice machinery without any chosen mate arc. -/
def constantSaddleArcCut (Cov : ChronologicalSaddleSmallEndCover D t ht)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (p : SaddleBranch × SaddleBranch) : SaddleArcCutArc Cov p p where
  toPath := Path.refl _
  mem_exterior := fun _ =>
    (D.chronologicalEventEmbeddedShrink t ht).saddleCriticalBoundaryEnd_mem_puncturedCriticalSlice
      hindex p Cov.sigma_pos Cov.sigma_lt_embedded

/-! ## Descent of the negative-side window merge -/

/-- A negative-side window merge descends to equality of the two branch
orbit indices on the per-scale before slice at the small cover radius. -/
theorem negativeBranchOrbitIndex_eq_of_window_merge
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hneg : D.chronologicalSaddleNegativeOrbit t ht hindex .negative =
      D.chronologicalSaddleNegativeOrbit t ht hindex .positive)
    (Cov : ChronologicalSaddleSmallEndCover D t ht)
    {p₀ q₀ : SaddleBranch × SaddleBranch} {B : SaddleArcCutArc Cov p₀ q₀}
    (S : SaddleArcCutScale Cov B)
    (hsσ : S.scale < Cov.sigma) :
    (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
        hindex SaddleBranch.negative Cov.sigma S.scale Cov.sigma_pos
        (by nlinarith [S.scale_pos, Cov.sigma_pos])
        Cov.sigma_lt_embedded (saddleArcCutBeforeTime_regular S)
        (saddleArcCutBeforeField S) =
      (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
        hindex SaddleBranch.positive Cov.sigma S.scale Cov.sigma_pos
        (by nlinarith [S.scale_pos, Cov.sigma_pos])
        Cov.sigma_lt_embedded (saddleArcCutBeforeTime_regular S)
        (saddleArcCutBeforeField S) := by
  have hsq_σ : S.scale ^ 2 < Cov.sigma ^ 2 := by
    nlinarith [S.scale_pos, Cov.sigma_pos]
  have hslab := regularSlab_window_to_saddleArcCutBefore S
  have hsrcI : saddleArcCutBeforeTime S ∈
      Set.Icc (D.chronologicalBeforeTime t ht) (saddleArcCutBeforeTime S) :=
    ⟨window_le_saddleArcCutBeforeTime S, le_rfl⟩
  have htgtI : D.chronologicalBeforeTime t ht ∈
      Set.Icc (D.chronologicalBeforeTime t ht) (saddleArcCutBeforeTime S) :=
    ⟨le_rfl, window_le_saddleArcCutBeforeTime S⟩
  have hrhoC_pos := D.chronologicalSaddleBoundaryRadius_pos t ht
  have hrhoC_T := D.chronologicalSaddleBoundaryRadius_lt_embedded t ht
  have hrhoC_M : D.chronologicalSaddleBoundaryRadius t ht <
      (D.position.eventModel t ht).radius :=
    hrhoC_T.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hs_rhoC : S.scale ^ 2 <
      D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
    saddleArcCutScale_sq_lt_saddleBoundaryRadius_sq S
  have hfib_s : ∀ bb : SaddleBranch,
      spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
        bb (D.chronologicalSaddleBoundaryRadius t ht) S.scale) ∈
        SlabTamedField.sliceFiber
          D.signedOutput.cobordism.toLevelCobordismData
          (saddleArcCutBeforeTime S) := by
    intro bb
    have h := (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase_mem_fiber
      hindex bb hrhoC_pos hs_rhoC hrhoC_T (saddleArcCutBeforeTime_regular S)
    change D.signedOutput.cobordism.G
      (cobSpaceTime
        (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
          bb (D.chronologicalSaddleBoundaryRadius t ht) S.scale))
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) = 0 at h
    change D.signedOutput.cobordism.G
      (cobSpaceTime
        (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
          bb (D.chronologicalSaddleBoundaryRadius t ht) S.scale))
        (tcoord (D.position.eventCenter t ht) - S.scale ^ 2)) = 0
    exact h
  have hnegSet : (D.chronologicalBeforeField t ht).orbit
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
        SaddleBranch.negative (D.chronologicalSaddleBoundaryRadius t ht)
        (D.chronologicalWindowRadius t ht))) =
      (D.chronologicalBeforeField t ht).orbit
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
        SaddleBranch.positive (D.chronologicalSaddleBoundaryRadius t ht)
        (D.chronologicalWindowRadius t ht))) :=
    congrArg Subtype.val hneg
  have hwn := saddleArcCut_negativeBase_window_orbit hindex S
    SaddleBranch.negative
  have hwp := saddleArcCut_negativeBase_window_orbit hindex S
    SaddleBranch.positive
  have h1 := (D.chronologicalBeforeField t ht).orbit_eq_of_mem hwn
  have h2 := (D.chronologicalBeforeField t ht).orbit_eq_of_mem hwp
  have htransMem : (saddleArcCutBeforeSlabField S).sliceTransport
      (saddleArcCutBeforeTime S) (D.chronologicalBeforeTime t ht)
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
        SaddleBranch.positive (D.chronologicalSaddleBoundaryRadius t ht)
        S.scale)) ∈
      (D.chronologicalBeforeField t ht).orbit
        ((saddleArcCutBeforeSlabField S).sliceTransport
          (saddleArcCutBeforeTime S) (D.chronologicalBeforeTime t ht)
          (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
            SaddleBranch.negative (D.chronologicalSaddleBoundaryRadius t ht)
            S.scale))) := by
    rw [← h1, hnegSet, h2]
    exact (D.chronologicalBeforeField t ht).mem_orbit_self _
  have hback := (saddleArcCutBeforeSlabField S).sliceTransport_mapsTo_orbit
    hslab htgtI hsrcI (D.chronologicalBeforeField t ht)
    (saddleArcCutBeforeField S)
    (p := (saddleArcCutBeforeSlabField S).sliceTransport
      (saddleArcCutBeforeTime S) (D.chronologicalBeforeTime t ht)
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
        SaddleBranch.negative (D.chronologicalSaddleBoundaryRadius t ht)
        S.scale)))
    (by
      rw [SlabTamedField.sliceFLSAt_fiber]
      exact (saddleArcCutBeforeSlabField S).sliceTransport_mapsTo hslab
        hsrcI htgtI (hfib_s SaddleBranch.negative))
    htransMem
  rw [(saddleArcCutBeforeSlabField S).sliceTransport_leftInverse hslab
      hsrcI htgtI (hfib_s SaddleBranch.positive),
    (saddleArcCutBeforeSlabField S).sliceTransport_leftInverse hslab
      hsrcI htgtI (hfib_s SaddleBranch.negative)] at hback
  -- radius change from the chronological boundary radius to the cover radius
  have hbase_mem : ∀ bb : SaddleBranch,
      spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
        bb Cov.sigma S.scale) ∈
        (saddleArcCutBeforeField S).orbit
          (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
            bb (D.chronologicalSaddleBoundaryRadius t ht) S.scale)) := by
    intro bb
    have h := (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeParam_mem_branch_orbit_full
      (D.chronologicalEventFullRadiusSmooth t ht) hindex bb
      (D.chronologicalSaddleBoundaryRadius t ht) S.scale
      (saddleNegativeBoundaryEndParam bb SaddleBranch.negative Cov.sigma
        S.scale)
      (morseQuadratic_saddleNegativeBoundaryEndParam bb
        SaddleBranch.negative Cov.sigma S.scale)
      (saddleNegativeBoundaryEndParam_second_sign' bb SaddleBranch.negative
        Cov.sigma_pos hsq_σ)
      hrhoC_pos hs_rhoC
      (by
        rw [norm_saddleNegativeBoundaryEndParam bb SaddleBranch.negative
          Cov.sigma_pos hsq_σ]
        exact Cov.sigma_lt_embedded.trans_le
          (D.chronologicalEventEmbeddedShrink t ht).radius_le)
      hrhoC_M (saddleArcCutBeforeTime_regular S)
      (saddleArcCutBeforeField S)
    have hb : (D.position.eventModel t ht).param
        (saddleNegativeBoundaryEndParam bb SaddleBranch.negative Cov.sigma
          S.scale) =
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
          bb Cov.sigma S.scale := by
      simp [StandardMorseEventAt.EmbeddedShrink.saddleNegativeBranchBase,
        StandardMorseEventAt.saddleNegativeBoundaryEnd,
        StandardMorseEventAt.localPoint]
    rwa [hb] at h
  apply Subtype.ext
  show (saddleArcCutBeforeField S).orbit
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
        SaddleBranch.negative Cov.sigma S.scale)) =
    (saddleArcCutBeforeField S).orbit
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
        SaddleBranch.positive Cov.sigma S.scale))
  calc
    (saddleArcCutBeforeField S).orbit
        (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
          SaddleBranch.negative Cov.sigma S.scale)) =
        (saddleArcCutBeforeField S).orbit
          (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
            SaddleBranch.negative
            (D.chronologicalSaddleBoundaryRadius t ht) S.scale)) :=
      (saddleArcCutBeforeField S).orbit_eq_of_mem
        (hbase_mem SaddleBranch.negative)
    _ = (saddleArcCutBeforeField S).orbit
          (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
            SaddleBranch.positive
            (D.chronologicalSaddleBoundaryRadius t ht) S.scale)) :=
      ((saddleArcCutBeforeField S).orbit_eq_of_mem hback).symm
    _ = (saddleArcCutBeforeField S).orbit
          (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchBase
            SaddleBranch.positive Cov.sigma S.scale)) :=
      ((saddleArcCutBeforeField S).orbit_eq_of_mem
        (hbase_mem SaddleBranch.positive)).symm

end ValueSeparatedSignedMorsePackage

end Submission
