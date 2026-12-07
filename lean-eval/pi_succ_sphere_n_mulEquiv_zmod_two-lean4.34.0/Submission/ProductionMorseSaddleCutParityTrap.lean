import Submission.ProductionMorseSaddleCriticalArcCutOrder
import Submission.ProductionMorseSaddleAutomaticOrientedAdapter
import Submission.ProductionMorseSaddleCyclicCutTools

/-!
# The cut-order trap: no flip-second arc under a positive-side merge

If the two positive local branches of a production saddle lie on one common
after-slice orbit, then the four-mark cyclic cut structure of that orbit at
an arbitrarily small chart radius assigns each local hyperbola segment its
own cyclic cut.  A punctured critical arc joining the two ends of *one*
positive branch (a `flipSecond` pair) which stays a positive distance away
from the saddle center can be flowed safely onto that after slice.  The
flowed arc avoids the small chart entirely, so it is trapped inside a single
cyclic cut whose endpoint marks are exactly the two ends of that local
segment — duplicating the endpoint pair of the segment's own cut.  Distinct
cuts of a four-marked circle have distinct endpoint pairs, a contradiction.

Main result: `false_of_positiveMerge_of_flipSecondArcWitness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function Metric Filter
open scoped RealInnerProductSpace Topology unitInterval

namespace Submission

variable {n : ℕ}

/-! ## Elementary chart-boundary parameter facts -/

theorem morseQuadratic_pairToMorseParam_saddlePositiveArc
    (b : SaddleBranch) (a c : ℝ) :
    morseQuadratic .saddle
      (pairToMorseParam (saddlePositiveArc b a c) 0,
        pairToMorseParam (saddlePositiveArc b a c) 1) = a ^ 2 := by
  rw [pairToMorseParam_apply_zero, pairToMorseParam_apply_one]
  exact morseQuadratic_saddlePositiveArc b a c

theorem morseQuadratic_saddlePositiveBoundaryEndParam
    (b e : SaddleBranch) (ρ a : ℝ) :
    morseQuadratic .saddle
      (saddlePositiveBoundaryEndParam b e ρ a 0,
        saddlePositiveBoundaryEndParam b e ρ a 1) = a ^ 2 :=
  morseQuadratic_pairToMorseParam_saddlePositiveArc b a _

theorem saddlePositiveBoundaryEndParam_first_sign'
    (b e : SaddleBranch) {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) :
    0 < signedBranch b (saddlePositiveBoundaryEndParam b e ρ a 0) := by
  have hbp := saddleBoundaryParameter_sq (le_of_lt ha)
  have hkey : 0 < a ^ 2 +
      signedBranch e (saddleBoundaryParameter ρ a) ^ 2 := by
    rw [signedBranch_sq, hbp]
    nlinarith
  rw [saddlePositiveBoundaryEndParam, pairToMorseParam_apply_zero]
  cases b
  · simpa [saddlePositiveArc, signedBranch] using Real.sqrt_pos.mpr hkey
  · simpa [saddlePositiveArc, signedBranch] using Real.sqrt_pos.mpr hkey

/-- Strict outer-radius bound for the branch arc joining an exterior chart
point to a smaller boundary circle: away from its far endpoint, the arc stays
strictly outside that circle. -/
theorem norm_saddlePositiveArcToBoundaryParam_gt
    (b e : SaddleBranch) {ρ a : ℝ} (u : EuclideanSpace ℝ (Fin 2))
    (hquad : morseQuadratic .saddle (u 0, u 1) = a ^ 2)
    (hsign : 0 < signedBranch b (u 0))
    (hsigne : 0 < signedBranch e (u 1))
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (hu : ρ < ‖u‖)
    {q : I} (hq : (q : ℝ) < 1) :
    ρ < ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ := by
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
  have huSq : ρ ^ 2 < ‖u‖ ^ 2 :=
    (sq_lt_sq₀ hρ.le (norm_nonneg u)).2 hu
  have hu1sq : signedBranch e (saddleBoundaryParameter ρ a) ^ 2 <
      (u 1) ^ 2 := by nlinarith
  have hbp_pos : 0 < saddleBoundaryParameter ρ a := by
    apply Real.sqrt_pos.mpr
    apply div_pos _ (by norm_num)
    linarith
  have hq0 : 0 ≤ (q : ℝ) := q.property.1
  have hcsq : signedBranch e (saddleBoundaryParameter ρ a) ^ 2 <
      saddleAffineCoordinate (u 1)
        (signedBranch e (saddleBoundaryParameter ρ a)) q ^ 2 := by
    cases e
    · -- positive end: both coordinates positive
      have hu1 : 0 < u 1 := by simpa [signedBranch] using hsigne
      have hs₁ : signedBranch SaddleBranch.positive
          (saddleBoundaryParameter ρ a) = saddleBoundaryParameter ρ a := rfl
      rw [hs₁] at hu1sq ⊢
      have hgt : saddleBoundaryParameter ρ a < u 1 := by nlinarith
      have hcgt : saddleBoundaryParameter ρ a <
          saddleAffineCoordinate (u 1) (saddleBoundaryParameter ρ a) q := by
        rw [saddleAffineCoordinate]
        nlinarith
      nlinarith
    · -- negative end: both coordinates negative
      have hu1 : u 1 < 0 := by
        have h := hsigne
        simp only [signedBranch] at h
        linarith
      have hs₁ : signedBranch SaddleBranch.negative
          (saddleBoundaryParameter ρ a) = -saddleBoundaryParameter ρ a := rfl
      rw [hs₁] at hu1sq ⊢
      have hgt : u 1 < -saddleBoundaryParameter ρ a := by nlinarith
      have hclt : saddleAffineCoordinate (u 1)
          (-saddleBoundaryParameter ρ a) q < -saddleBoundaryParameter ρ a := by
        rw [saddleAffineCoordinate]
        nlinarith
      nlinarith
  have hnormSq : ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ ^ 2 =
      a ^ 2 + 2 * saddleAffineCoordinate (u 1)
        (signedBranch e (saddleBoundaryParameter ρ a)) q ^ 2 := by
    change ‖pairToMorseParam (saddlePositiveArc b a
      (saddleAffineCoordinate (u 1)
        (signedBranch e (saddleBoundaryParameter ρ a)) q))‖ ^ 2 = _
    exact norm_pairToMorseParam_saddlePositiveArc_sq b a _
  have hfinal : ρ ^ 2 <
      ‖saddlePositiveArcToBoundaryParam b e ρ a u q‖ ^ 2 := by
    rw [hnormSq]
    nlinarith
  exact (sq_lt_sq₀ hρ.le (norm_nonneg _)).1 hfinal

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}

/-! ## Shrinking a per-arc scale below a prescribed threshold -/

theorem exists_saddleArcCutScale_scale_lt
    (Cov : ChronologicalSaddleSmallEndCover D t ht)
    {p q : SaddleBranch × SaddleBranch} (B : SaddleArcCutArc Cov p q)
    {c : ℝ} (hc : 0 < c) :
    ∃ S : SaddleArcCutScale Cov B, S.scale < c := by
  obtain ⟨S⟩ := nonempty_saddleArcCutScale Cov B
  have hmin_pos : 0 < min S.scale (c / 2) :=
    lt_min S.scale_pos (by linarith)
  have hminle : min S.scale (c / 2) ≤ S.scale := min_le_left _ _
  have hsq' : min S.scale (c / 2) ^ 2 ≤ S.scale ^ 2 := by
    nlinarith [hmin_pos.le]
  have hbd : (0 : ℝ) ≤ ((saddleArcCutTimeField Cov B).base.bound : ℝ) :=
    (saddleArcCutTimeField Cov B).base.bound.coe_nonneg
  refine ⟨{
    scale := min S.scale (c / 2)
    scale_pos := hmin_pos
    scale_lt_window := lt_of_le_of_lt hminle S.scale_lt_window
    safe := le_trans hsq' S.safe
    cover_close :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq' hbd) S.cover_close
    positive_branch_close := fun r =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq' hbd)
        (S.positive_branch_close r)
    negative_branch_close := fun r =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq' hbd)
        (S.negative_branch_close r) }, ?_⟩
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-! ## The flip-second arc witness -/

/-- A punctured critical arc joining the two ends of one positive local
branch (a `flipSecond` pair of critical labels), staying a fixed positive
distance from the saddle center. -/
structure ChronologicalSaddleFlipSecondArcWitness
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (Cov : ChronologicalSaddleSmallEndCover D t ht) : Type where
  branch : SaddleBranch
  eps : ℝ
  eps_pos : 0 < eps
  arc : SaddleArcCutArc Cov (branch, SaddleBranch.negative)
    (branch, SaddleBranch.positive)
  avoid : ∀ w : I, eps ≤ dist (arc.toPath w) (D.position.eventCenter t ht)

/-! ## The trap -/

/-- **The cut-order trap.**  A positive-side merge together with a
center-avoiding flip-second punctured critical arc is impossible. -/
theorem false_of_positiveMerge_of_flipSecondArcWitness
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hpos : D.chronologicalSaddlePositiveOrbit t ht hindex .negative =
      D.chronologicalSaddlePositiveOrbit t ht hindex .positive)
    (Cov : ChronologicalSaddleSmallEndCover D t ht)
    (W : ChronologicalSaddleFlipSecondArcWitness D t ht Cov) : False := by
  classical
  obtain ⟨b, eps, heps_pos, B, havoidW⟩ := W
  -- ambient abbreviations (definitional)
  let R := saddleArcCutTimeField Cov B
  let Bd : ℝ := (R.base.bound : ℝ)
  have hBd : 0 ≤ Bd := R.base.bound.coe_nonneg
  -- a small chart radius with an `eps / 4` ambient bound
  have hcont : ContinuousAt (D.position.eventModel t ht).param 0 :=
    ((D.chronologicalEventEmbeddedShrink t ht).param_differentiableAt 0 (by simpa using (D.chronologicalEventEmbeddedShrink t ht).radius_pos)).continuousAt
  obtain ⟨η, hη, hηball⟩ :=
    (Metric.continuousAt_iff.mp hcont) (eps / 4) (by positivity)
  have hsg_pos : 0 < min (η / 2) (Cov.sigma / 2) :=
    lt_min (by linarith) (by linarith [Cov.sigma_pos])
  set sg : ℝ := min (η / 2) (Cov.sigma / 2) with hsgdef
  have hsgη : sg < η :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsg_lt_Cov : sg < Cov.sigma :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Cov.sigma_pos])
  have hsg_rad : sg < (D.chronologicalEventEmbeddedShrink t ht).radius := hsg_lt_Cov.trans Cov.sigma_lt_embedded
  have hsgM : sg < (D.position.eventModel t ht).radius := hsg_rad.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hsg_chart : ∀ u' : EuclideanSpace ℝ (Fin 2), ‖u'‖ ≤ sg →
      dist ((D.position.eventModel t ht).param u') (D.position.eventCenter t ht) < eps / 4 := by
    intro u' hu'
    have hd : dist u' 0 < η := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt hu' hsgη
    have h := hηball hd
    rwa [(D.position.eventModel t ht).param_zero] at h
  -- the automatically small safe scale
  have hc_pos : 0 < min sg (min 1 (eps / (4 * (Bd + 1)))) := by
    apply lt_min hsg_pos
    apply lt_min one_pos
    positivity
  obtain ⟨S, hS_small⟩ := exists_saddleArcCutScale_scale_lt Cov B hc_pos
  have hssg : S.scale < sg := lt_of_lt_of_le hS_small (min_le_left _ _)
  have hs1 : S.scale < 1 :=
    lt_of_lt_of_le hS_small ((min_le_right _ _).trans (min_le_left _ _))
  have hsEps : S.scale < eps / (4 * (Bd + 1)) :=
    lt_of_lt_of_le hS_small ((min_le_right _ _).trans (min_le_right _ _))
  have hs_pos := S.scale_pos
  have hsq_sg : S.scale ^ 2 < sg ^ 2 := by nlinarith
  have hBd1 : (0 : ℝ) < Bd + 1 := by linarith
  have hscale_key : (Bd + 1) * S.scale < eps / 4 := by
    have h3 : (Bd + 1) * S.scale < (Bd + 1) * (eps / (4 * (Bd + 1))) :=
      mul_lt_mul_of_pos_left hsEps hBd1
    have h4 : (Bd + 1) * (eps / (4 * (Bd + 1))) = eps / 4 := by
      field_simp
    linarith [h4 ▸ h3]
  have hsq_lt_scale : S.scale ^ 2 < S.scale := by nlinarith
  have hsBd : Bd * S.scale ^ 2 < eps / 4 := by
    nlinarith [mul_nonneg hBd (sub_nonneg.mpr hsq_lt_scale.le)]
  have hsq_eps : S.scale ^ 2 < eps / 4 := by
    nlinarith [mul_nonneg hBd hs_pos.le]
  -- basic radii
  have hupR := D.chronologicalSaddleEndpointParamRadius_le_eventRadius t ht
  have hupT := D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  -- the flowed arc
  have hsafe_abs : |S.scale ^ 2| ≤ R.safeTime := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact S.safe
  have hcore : ∀ w : I, B.toPath w ∈
      SaddleCriticalExteriorArc.recoveryCore (n := n) B := fun w => ⟨w, rfl⟩
  have hflowdist : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      dist (R.base.flow x (S.scale ^ 2)) x ≤ Bd * S.scale ^ 2 := by
    intro x
    have h := R.base.dist_flow_self_le x (S.scale ^ 2) 0
    simpa [abs_of_nonneg (sq_nonneg S.scale)] using h
  have harc_time : ∀ w : I,
      tcoord (B.toPath w) = tcoord (D.position.eventCenter t ht) :=
    fun w => (B.mem_exterior w).2.1
  have harc_fiber : ∀ w : I,
      D.signedOutput.cobordism.G (B.toPath w) = 0 :=
    fun w => (B.mem_exterior w).1
  have hflowed_time : ∀ w : I,
      tcoord (R.base.flow (B.toPath w) (S.scale ^ 2)) =
        tcoord (D.position.eventCenter t ht) + S.scale ^ 2 := by
    intro w
    have h := R.tcoord_flow (hcore w) hsafe_abs
    rw [h, harc_time w]
  have hflowed_fiber : ∀ w : I,
      D.signedOutput.cobordism.G
        (R.base.flow (B.toPath w) (S.scale ^ 2)) = 0 :=
    fun w => R.flow_mem_fiber (harc_fiber w) _
  have hflowed_dist : ∀ w : I, eps / 2 ≤
      dist (R.base.flow (B.toPath w) (S.scale ^ 2))
        (D.position.eventCenter t ht) := by
    intro w
    have h1 := havoidW w
    have h2 := hflowdist (B.toPath w)
    have h3 := dist_triangle (B.toPath w)
      (R.base.flow (B.toPath w) (S.scale ^ 2))
      (D.position.eventCenter t ht)
    rw [dist_comm (B.toPath w)
      (R.base.flow (B.toPath w) (S.scale ^ 2))] at h3
    linarith
  -- endpoint captures with both coordinate signs
  obtain ⟨up, hup_norm, hup_end, hup_sign0, hup_quad⟩ :=
    exists_saddleArcCutPositiveCapture hindex S (b, SaddleBranch.negative)
      (saddleArcCut_source_mem_core Cov B)
  obtain ⟨uq, huq_norm, huq_end, huq_sign0, huq_quad⟩ :=
    exists_saddleArcCutPositiveCapture hindex S (b, SaddleBranch.positive)
      (saddleArcCut_target_mem_core Cov B)
  have hBEcrit : ∀ r : SaddleBranch × SaddleBranch,
      (D.position.eventModel t ht).saddleCriticalBoundaryEnd r Cov.sigma =
        (D.position.eventModel t ht).param (saddleCriticalBoundaryEndParam r Cov.sigma) := by
    intro r
    simp [StandardMorseEventAt.saddleCriticalBoundaryEnd,
      saddleCriticalBoundaryEndParam,
      StandardMorseEventAt.saddlePositiveBoundaryEnd,
      StandardMorseEventAt.localPoint]
  have hup_close : dist ((D.position.eventModel t ht).param up)
      ((D.position.eventModel t ht).param (saddleCriticalBoundaryEndParam
        (b, SaddleBranch.negative) Cov.sigma)) <
      saddleArcCutNegativeBranchRadius Cov (b, SaddleBranch.negative) := by
    rw [hup_end, ← hBEcrit (b, SaddleBranch.negative)]
    exact lt_of_le_of_lt (hflowdist _)
      (S.negative_branch_close (b, SaddleBranch.negative))
  have huq_close : dist ((D.position.eventModel t ht).param uq)
      ((D.position.eventModel t ht).param (saddleCriticalBoundaryEndParam
        (b, SaddleBranch.positive) Cov.sigma)) <
      saddleArcCutNegativeBranchRadius Cov (b, SaddleBranch.positive) := by
    rw [huq_end, ← hBEcrit (b, SaddleBranch.positive)]
    exact lt_of_le_of_lt (hflowdist _)
      (S.negative_branch_close (b, SaddleBranch.positive))
  have hup_sign1 : 0 < signedBranch SaddleBranch.negative (up 1) :=
    saddleArcCutNegativeBranchRadius_spec Cov (b, SaddleBranch.negative)
      up hup_norm hup_close
  have huq_sign1 : 0 < signedBranch SaddleBranch.positive (uq 1) :=
    saddleArcCutNegativeBranchRadius_spec Cov (b, SaddleBranch.positive)
      uq huq_norm huq_close
  have hupM : ‖up‖ < (D.position.eventModel t ht).radius := hup_norm.trans_le hupR
  have huqM : ‖uq‖ < (D.position.eventModel t ht).radius := huq_norm.trans_le hupR
  have hupT' : ‖up‖ < (D.chronologicalEventEmbeddedShrink t ht).radius := hup_norm.trans hupT
  have huqT' : ‖uq‖ < (D.chronologicalEventEmbeddedShrink t ht).radius := huq_norm.trans hupT
  -- flowed endpoints
  have hflowed_zero : R.base.flow (B.toPath 0) (S.scale ^ 2) = (D.position.eventModel t ht).param up := by
    rw [B.toPath.source]
    exact hup_end.symm
  have hflowed_one : R.base.flow (B.toPath 1) (S.scale ^ 2) = (D.position.eventModel t ht).param uq := by
    rw [B.toPath.target]
    exact huq_end.symm
  have hup_far : eps / 2 ≤
      dist ((D.position.eventModel t ht).param up) (D.position.eventCenter t ht) := by
    rw [← hflowed_zero]
    exact hflowed_dist 0
  have huq_far : eps / 2 ≤
      dist ((D.position.eventModel t ht).param uq) (D.position.eventCenter t ht) := by
    rw [← hflowed_one]
    exact hflowed_dist 1
  have hup_gt : sg < ‖up‖ := by
    by_contra hle
    push_neg at hle
    have h := hsg_chart up hle
    linarith
  have huq_gt : sg < ‖uq‖ := by
    by_contra hle
    push_neg at hle
    have h := hsg_chart uq hle
    linarith
  -- the after slice at the automatically small scale
  have hreg_s : sliceRegular D.signedOutput.cobordism.G
      (tcoord (D.position.eventCenter t ht) + S.scale ^ 2) :=
    saddleArcCutAfterTime_regular S
  let Vs : TamedField ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice S.scale hreg_s) :=
    saddleArcCutAfterField S
  -- descent of the window merge to the small-scale slice at radius `sg`
  have hslab := regularSlab_saddleArcCutAfter_to_window S
  have hsrcI : saddleArcCutAfterTime S ∈
      Set.Icc (saddleArcCutAfterTime S) (D.chronologicalAfterTime t ht) :=
    ⟨le_rfl, saddleArcCutAfterTime_le_window S⟩
  have htgtI : D.chronologicalAfterTime t ht ∈
      Set.Icc (saddleArcCutAfterTime S) (D.chronologicalAfterTime t ht) :=
    ⟨saddleArcCutAfterTime_le_window S, le_rfl⟩
  have hrhoC_pos := D.chronologicalSaddleBoundaryRadius_pos t ht
  have hrhoC_T := D.chronologicalSaddleBoundaryRadius_lt_embedded t ht
  have hrhoC_M : D.chronologicalSaddleBoundaryRadius t ht < (D.position.eventModel t ht).radius :=
    hrhoC_T.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hs_rhoC : S.scale ^ 2 <
      D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
    saddleArcCutScale_sq_lt_saddleBoundaryRadius_sq S
  have hfib_s : ∀ bb : SaddleBranch,
      spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase bb
        (D.chronologicalSaddleBoundaryRadius t ht) S.scale) ∈
        ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice S.scale hreg_s).fiber :=
    fun bb => (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase_mem_fiber hindex bb
      hrhoC_pos hs_rhoC hrhoC_T hreg_s
  have hfib_s' : ∀ bb : SaddleBranch,
      spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase bb
        (D.chronologicalSaddleBoundaryRadius t ht) S.scale) ∈
        SlabTamedField.sliceFiber
          D.signedOutput.cobordism.toLevelCobordismData
          (saddleArcCutAfterTime S) := by
    intro bb
    have h := hfib_s bb
    change D.signedOutput.cobordism.G
      (cobSpaceTime
        (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase bb
          (D.chronologicalSaddleBoundaryRadius t ht) S.scale))
        (tcoord (D.position.eventCenter t ht) + S.scale ^ 2)) = 0 at h
    change D.signedOutput.cobordism.G
      (cobSpaceTime
        (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase bb
          (D.chronologicalSaddleBoundaryRadius t ht) S.scale))
        (tcoord (D.position.eventCenter t ht) + S.scale ^ 2)) = 0
    exact h
  have hposSet : (D.chronologicalAfterField t ht).orbit
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase SaddleBranch.negative
        (D.chronologicalSaddleBoundaryRadius t ht)
        (D.chronologicalWindowRadius t ht))) =
      (D.chronologicalAfterField t ht).orbit
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase SaddleBranch.positive
        (D.chronologicalSaddleBoundaryRadius t ht)
        (D.chronologicalWindowRadius t ht))) := by
    exact congrArg Subtype.val hpos
  have hwn := saddleArcCut_positiveBase_window_orbit hindex S
    SaddleBranch.negative
  have hwp := saddleArcCut_positiveBase_window_orbit hindex S
    SaddleBranch.positive
  have h1 := (D.chronologicalAfterField t ht).orbit_eq_of_mem hwn
  have h2 := (D.chronologicalAfterField t ht).orbit_eq_of_mem hwp
  have htransMem : (saddleArcCutAfterSlabField S).sliceTransport
      (saddleArcCutAfterTime S) (D.chronologicalAfterTime t ht)
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase SaddleBranch.positive
        (D.chronologicalSaddleBoundaryRadius t ht) S.scale)) ∈
      (D.chronologicalAfterField t ht).orbit
        ((saddleArcCutAfterSlabField S).sliceTransport
          (saddleArcCutAfterTime S) (D.chronologicalAfterTime t ht)
          (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase SaddleBranch.negative
            (D.chronologicalSaddleBoundaryRadius t ht) S.scale))) := by
    rw [← h1, hposSet, h2]
    exact (D.chronologicalAfterField t ht).mem_orbit_self _
  have hback := (saddleArcCutAfterSlabField S).sliceTransport_mapsTo_orbit
    hslab htgtI hsrcI (D.chronologicalAfterField t ht) Vs
    (p := (saddleArcCutAfterSlabField S).sliceTransport
      (saddleArcCutAfterTime S) (D.chronologicalAfterTime t ht)
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase SaddleBranch.negative
        (D.chronologicalSaddleBoundaryRadius t ht) S.scale)))
    (by
      rw [SlabTamedField.sliceFLSAt_fiber]
      exact (saddleArcCutAfterSlabField S).sliceTransport_mapsTo hslab
        hsrcI htgtI (hfib_s' SaddleBranch.negative))
    htransMem
  rw [(saddleArcCutAfterSlabField S).sliceTransport_leftInverse hslab
      hsrcI htgtI (hfib_s' SaddleBranch.positive),
    (saddleArcCutAfterSlabField S).sliceTransport_leftInverse hslab
      hsrcI htgtI (hfib_s' SaddleBranch.negative)] at hback
  -- radius change from the chronological boundary radius down to `sg`
  have hbase_mem : ∀ bb : SaddleBranch,
      spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase bb sg S.scale) ∈
        Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase bb
          (D.chronologicalSaddleBoundaryRadius t ht) S.scale)) := by
    intro bb
    have h := (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveParam_mem_branch_orbit_full (D.chronologicalEventFullRadiusSmooth t ht) hindex bb
      (D.chronologicalSaddleBoundaryRadius t ht) S.scale
      (saddlePositiveBoundaryEndParam bb SaddleBranch.negative sg S.scale)
      (morseQuadratic_saddlePositiveBoundaryEndParam bb
        SaddleBranch.negative sg S.scale)
      (saddlePositiveBoundaryEndParam_first_sign' bb SaddleBranch.negative
        hsg_pos hsq_sg)
      hrhoC_pos hs_rhoC
      (by
        rw [norm_saddlePositiveBoundaryEndParam bb SaddleBranch.negative
          hsg_pos hsq_sg]
        exact hsgM)
      hrhoC_M hreg_s Vs
    have hb : (D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam bb
        SaddleBranch.negative sg S.scale) =
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase bb sg S.scale := by
      simp [StandardMorseEventAt.EmbeddedShrink.saddlePositiveBranchBase,
        StandardMorseEventAt.saddlePositiveBoundaryEnd,
        StandardMorseEventAt.localPoint]
    rwa [hb] at h
  have horbitIdx : (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex hindex
      SaddleBranch.negative sg S.scale hsg_pos hsq_sg hsg_rad hreg_s Vs =
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex hindex
        SaddleBranch.positive sg S.scale hsg_pos hsq_sg hsg_rad hreg_s Vs := by
    apply Subtype.ext
    show Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
        SaddleBranch.negative sg S.scale)) =
      Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
        SaddleBranch.positive sg S.scale))
    calc
      Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
          SaddleBranch.negative sg S.scale)) =
          Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
            SaddleBranch.negative
            (D.chronologicalSaddleBoundaryRadius t ht) S.scale)) :=
        Vs.orbit_eq_of_mem (hbase_mem SaddleBranch.negative)
      _ = Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
            SaddleBranch.positive
            (D.chronologicalSaddleBoundaryRadius t ht) S.scale)) :=
        (Vs.orbit_eq_of_mem hback).symm
      _ = Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
            SaddleBranch.positive sg S.scale)) :=
        (Vs.orbit_eq_of_mem (hbase_mem SaddleBranch.positive)).symm
  -- the four-marked common-orbit marking at radius `sg`
  set A := (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveCommonOrbitCyclicMarking hindex sg S.scale
    hsg_pos hsq_sg hsg_rad hreg_s Vs horbitIdx with hAdef
  have hUC := (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveCommonOrbit_exists_uniformExteriorCuts hindex
    sg S.scale hsg_pos hs_pos hsq_sg hsg_rad hreg_s Vs horbitIdx
  obtain ⟨ci, cj, hij, hci, hcj, _⟩ := hUC
  rw [← hAdef] at hci hcj
  -- marking points
  have hApoint : ∀ pl : SaddleBranch × SaddleBranch,
      A.point (finFourOfSaddleBranchPair pl) =
        spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd pl.1 pl.2 sg S.scale) := by
    intro pl
    rw [hAdef]
    show spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd
      (saddleBranchPairOfFinFour (finFourOfSaddleBranchPair pl)).1
      (saddleBranchPairOfFinFour (finFourOfSaddleBranchPair pl)).2
      sg S.scale) = _
    rw [saddleBranchPairOfFinFour_finFourOfSaddleBranchPair]
  have hBEsg : ∀ bb ee : SaddleBranch,
      (D.position.eventModel t ht).saddlePositiveBoundaryEnd bb ee sg S.scale =
        (D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam bb ee sg S.scale) := by
    intro bb ee
    simp [saddlePositiveBoundaryEndParam,
      StandardMorseEventAt.saddlePositiveBoundaryEnd,
      StandardMorseEventAt.localPoint]
  -- generic time computations
  have htime_param : ∀ u' : EuclideanSpace ℝ (Fin 2), ‖u'‖ < (D.position.eventModel t ht).radius →
      morseQuadratic .saddle (u' 0, u' 1) = S.scale ^ 2 →
      tcoord ((D.position.eventModel t ht).param u') =
        tcoord (D.position.eventCenter t ht) + S.scale ^ 2 := by
    intro u' hu' hq'
    have h := (D.position.eventModel t ht).time_model u' hu'
    rw [hindex] at h
    rw [h, hq']
  have hmark_time : ∀ bb ee : SaddleBranch,
      tcoord ((D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam bb ee sg S.scale)) =
        tcoord (D.position.eventCenter t ht) + S.scale ^ 2 := by
    intro bb ee
    apply htime_param
    · rw [norm_saddlePositiveBoundaryEndParam bb ee hsg_pos hsq_sg]
      exact hsgM
    · exact morseQuadratic_saddlePositiveBoundaryEndParam bb ee sg S.scale
  -- the three pieces of the trapped set
  let pieceP := (D.position.eventModel t ht).saddlePositiveSpatialArcToBoundaryFull (D.chronologicalEventFullRadiusSmooth t ht) b
    SaddleBranch.negative sg S.scale up hup_quad hup_sign0 hsg_pos hsq_sg
    hupM hsgM
  let pieceQ := (D.position.eventModel t ht).saddlePositiveSpatialArcToBoundaryFull (D.chronologicalEventFullRadiusSmooth t ht) b
    SaddleBranch.positive sg S.scale uq huq_quad huq_sign0 hsg_pos hsq_sg
    huqM hsgM
  let gammaUp : C(I, EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨fun w => spacePart (R.base.flow (B.toPath w) (S.scale ^ 2)),
      continuous_spacePart.comp (R.base.continuous_flow_uncurry.comp
        (B.toPath.continuous.prodMk continuous_const))⟩
  have hpieceP_zero : pieceP 0 = spacePart ((D.position.eventModel t ht).param up) := by
    show spacePart ((D.position.eventModel t ht).saddlePositiveArcToBoundaryFull (D.chronologicalEventFullRadiusSmooth t ht) b
      SaddleBranch.negative sg S.scale up hup_quad hup_sign0 hsg_pos hsq_sg
      hupM hsgM 0) = _
    rw [(D.position.eventModel t ht).saddlePositiveArcToBoundaryFull_zero]
  have hpieceQ_zero : pieceQ 0 = spacePart ((D.position.eventModel t ht).param uq) := by
    show spacePart ((D.position.eventModel t ht).saddlePositiveArcToBoundaryFull (D.chronologicalEventFullRadiusSmooth t ht) b
      SaddleBranch.positive sg S.scale uq huq_quad huq_sign0 hsg_pos hsq_sg
      huqM hsgM 0) = _
    rw [(D.position.eventModel t ht).saddlePositiveArcToBoundaryFull_zero]
  have hpieceP_one : pieceP 1 =
      spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b SaddleBranch.negative
        sg S.scale) := by
    show spacePart ((D.position.eventModel t ht).saddlePositiveArcToBoundaryFull (D.chronologicalEventFullRadiusSmooth t ht) b
      SaddleBranch.negative sg S.scale up hup_quad hup_sign0 hsg_pos hsq_sg
      hupM hsgM 1) = _
    rw [(D.position.eventModel t ht).saddlePositiveArcToBoundaryFull_one]
  have hpieceQ_one : pieceQ 1 =
      spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b SaddleBranch.positive
        sg S.scale) := by
    show spacePart ((D.position.eventModel t ht).saddlePositiveArcToBoundaryFull (D.chronologicalEventFullRadiusSmooth t ht) b
      SaddleBranch.positive sg S.scale uq huq_quad huq_sign0 hsg_pos hsq_sg
      huqM hsgM 1) = _
    rw [(D.position.eventModel t ht).saddlePositiveArcToBoundaryFull_one]
  have hgamma_zero : gammaUp 0 = spacePart ((D.position.eventModel t ht).param up) := by
    show spacePart (R.base.flow (B.toPath 0) (S.scale ^ 2)) = _
    rw [hflowed_zero]
  have hgamma_one : gammaUp 1 = spacePart ((D.position.eventModel t ht).param uq) := by
    show spacePart (R.base.flow (B.toPath 1) (S.scale ^ 2)) = _
    rw [hflowed_one]
  -- no point of the trapped set is a marked point
  have hpiece_notmark : ∀ (ee : SaddleBranch)
      (u' : EuclideanSpace ℝ (Fin 2)),
      ‖u'‖ < (D.position.eventModel t ht).radius → ‖u'‖ < (D.chronologicalEventEmbeddedShrink t ht).radius →
      morseQuadratic .saddle (u' 0, u' 1) = S.scale ^ 2 →
      0 < signedBranch b (u' 0) → 0 < signedBranch ee (u' 1) → sg < ‖u'‖ →
      ∀ q : I, (q : ℝ) < 1 → ∀ l : Fin 4,
      spacePart ((D.position.eventModel t ht).param (saddlePositiveArcToBoundaryParam b ee sg S.scale
        u' q)) ≠ A.point l := by
    intro ee u' hu'M hu'T hu'quad hu'sign hu'signe hu'sg q hq l
    intro heq
    have hlpair : A.point l = spacePart ((D.position.eventModel t ht).param
        (saddlePositiveBoundaryEndParam (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 sg S.scale)) := by
      have h := hApoint (saddleBranchPairOfFinFour l)
      rw [finFourOfSaddleBranchPair_saddleBranchPairOfFinFour] at h
      rw [h, hBEsg]
    rw [hlpair] at heq
    -- both points lie on the same slice, hence are ambiently equal
    have hnormArc : ‖saddlePositiveArcToBoundaryParam b ee sg S.scale u' q‖ <
        (D.chronologicalEventEmbeddedShrink t ht).radius :=
      norm_saddlePositiveArcToBoundaryParam_lt b ee u' hu'quad hu'sign
        hsg_pos hsq_sg hu'T hsg_rad q
    have hnormArcM : ‖saddlePositiveArcToBoundaryParam b ee sg S.scale u' q‖ <
        (D.position.eventModel t ht).radius := hnormArc.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
    have hquadArc : morseQuadratic .saddle
        (saddlePositiveArcToBoundaryParam b ee sg S.scale u' q 0,
          saddlePositiveArcToBoundaryParam b ee sg S.scale u' q 1) =
        S.scale ^ 2 := by
      exact morseQuadratic_pairToMorseParam_saddlePositiveArc b S.scale _
    have hta : tcoord ((D.position.eventModel t ht).param (saddlePositiveArcToBoundaryParam b ee sg
        S.scale u' q)) =
        tcoord (D.position.eventCenter t ht) + S.scale ^ 2 :=
      htime_param _ hnormArcM hquadArc
    have htb := hmark_time (saddleBranchPairOfFinFour l).1
      (saddleBranchPairOfFinFour l).2
    have hamb : (D.position.eventModel t ht).param (saddlePositiveArcToBoundaryParam b ee sg S.scale
        u' q) = (D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam
          (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 sg S.scale) := by
      calc
        (D.position.eventModel t ht).param (saddlePositiveArcToBoundaryParam b ee sg S.scale u' q) =
            cobSpaceTime (spacePart ((D.position.eventModel t ht).param
              (saddlePositiveArcToBoundaryParam b ee sg S.scale u' q)))
              (tcoord ((D.position.eventModel t ht).param (saddlePositiveArcToBoundaryParam b ee sg
                S.scale u' q))) := (spaceTime_spacePart _).symm
        _ = cobSpaceTime (spacePart ((D.position.eventModel t ht).param
              (saddlePositiveBoundaryEndParam
                (saddleBranchPairOfFinFour l).1
                (saddleBranchPairOfFinFour l).2 sg S.scale)))
              (tcoord ((D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam
                (saddleBranchPairOfFinFour l).1
                (saddleBranchPairOfFinFour l).2 sg S.scale))) := by
          rw [hta, htb, heq]
        _ = (D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam
              (saddleBranchPairOfFinFour l).1
              (saddleBranchPairOfFinFour l).2 sg S.scale) :=
          spaceTime_spacePart _
    have hparamEq : saddlePositiveArcToBoundaryParam b ee sg S.scale u' q =
        saddlePositiveBoundaryEndParam (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 sg S.scale := by
      apply (D.chronologicalEventEmbeddedShrink t ht).param_injOn _ _ hamb
      · rw [Metric.mem_ball, dist_zero_right]
        exact hnormArc
      · rw [Metric.mem_ball, dist_zero_right,
          norm_saddlePositiveBoundaryEndParam _ _ hsg_pos hsq_sg]
        exact hsg_rad
    have hgt := norm_saddlePositiveArcToBoundaryParam_gt b ee u' hu'quad
      hu'sign hu'signe hsg_pos hsq_sg hu'sg hq
    rw [hparamEq, norm_saddlePositiveBoundaryEndParam _ _ hsg_pos hsq_sg]
      at hgt
    exact lt_irrefl sg hgt
  have hgamma_notmark : ∀ w : I, ∀ l : Fin 4,
      gammaUp w ≠ A.point l := by
    intro w l heq
    have hlpair : A.point l = spacePart ((D.position.eventModel t ht).param
        (saddlePositiveBoundaryEndParam (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 sg S.scale)) := by
      have h := hApoint (saddleBranchPairOfFinFour l)
      rw [finFourOfSaddleBranchPair_saddleBranchPairOfFinFour] at h
      rw [h, hBEsg]
    rw [hlpair] at heq
    have heq' : spacePart (R.base.flow (B.toPath w) (S.scale ^ 2)) =
        spacePart ((D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam
          (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 sg S.scale)) := heq
    have hta := hflowed_time w
    have htb := hmark_time (saddleBranchPairOfFinFour l).1
      (saddleBranchPairOfFinFour l).2
    have hamb : R.base.flow (B.toPath w) (S.scale ^ 2) =
        (D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam
          (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 sg S.scale) := by
      calc
        R.base.flow (B.toPath w) (S.scale ^ 2) =
            cobSpaceTime (spacePart (R.base.flow (B.toPath w)
              (S.scale ^ 2)))
              (tcoord (R.base.flow (B.toPath w) (S.scale ^ 2))) :=
          (spaceTime_spacePart _).symm
        _ = cobSpaceTime (spacePart ((D.position.eventModel t ht).param
              (saddlePositiveBoundaryEndParam
                (saddleBranchPairOfFinFour l).1
                (saddleBranchPairOfFinFour l).2 sg S.scale)))
              (tcoord ((D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam
                (saddleBranchPairOfFinFour l).1
                (saddleBranchPairOfFinFour l).2 sg S.scale))) := by
          rw [hta, htb, heq']
        _ = (D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam
              (saddleBranchPairOfFinFour l).1
              (saddleBranchPairOfFinFour l).2 sg S.scale) :=
          spaceTime_spacePart _
    have hd1 := hflowed_dist w
    have hd2 : dist ((D.position.eventModel t ht).param (saddlePositiveBoundaryEndParam
        (saddleBranchPairOfFinFour l).1
        (saddleBranchPairOfFinFour l).2 sg S.scale))
        (D.position.eventCenter t ht) < eps / 4 := by
      apply hsg_chart
      rw [norm_saddlePositiveBoundaryEndParam _ _ hsg_pos hsq_sg]
    rw [hamb] at hd1
    linarith
  -- the trapped set
  let Γ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (pieceP '' Set.Ico 0 1) ∪ (Set.range gammaUp ∪ (pieceQ '' Set.Ico 0 1))
  have h0mem : (0 : I) ∈ Set.Ico (0 : I) 1 := by
    constructor
    · exact le_rfl
    · show (0 : I) < 1
      exact lt_of_le_of_ne (by
        change (0 : ℝ) ≤ 1
        norm_num) (by
        intro h
        have := congrArg (fun x : I => (x : ℝ)) h
        norm_num at this)
  have hΓ_pre : IsPreconnected Γ := by
    apply IsPreconnected.union (spacePart ((D.position.eventModel t ht).param up))
    · exact ⟨0, h0mem, hpieceP_zero⟩
    · exact Or.inl ⟨0, hgamma_zero⟩
    · exact isPreconnected_Ico.image pieceP pieceP.continuous.continuousOn
    · apply IsPreconnected.union (spacePart ((D.position.eventModel t ht).param uq))
      · exact ⟨1, hgamma_one⟩
      · exact ⟨0, h0mem, hpieceQ_zero⟩
      · rw [← Set.image_univ]
        exact isPreconnected_univ.image gammaUp
          gammaUp.continuous.continuousOn
      · exact isPreconnected_Ico.image pieceQ pieceQ.continuous.continuousOn
  -- membership of the trapped set in the marked orbit
  have hIdxSets : Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
      SaddleBranch.negative sg S.scale)) =
      Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
        SaddleBranch.positive sg S.scale)) := by
    exact congrArg Subtype.val horbitIdx
  have hbase_orbit_eq : Vs.orbit (spacePart
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase b sg S.scale)) =
      Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
        SaddleBranch.negative sg S.scale)) := by
    cases b
    · exact hIdxSets.symm
    · rfl
  have horb_yP : spacePart ((D.position.eventModel t ht).param up) ∈ Vs.orbit
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase SaddleBranch.negative
        sg S.scale)) := by
    have h := (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveParam_mem_branch_orbit_full (D.chronologicalEventFullRadiusSmooth t ht) hindex b sg
      S.scale up hup_quad hup_sign0 hsg_pos hsq_sg hupM hsgM hreg_s Vs
    rw [← hbase_orbit_eq]
    exact h
  have horb_yQ : spacePart ((D.position.eventModel t ht).param uq) ∈ Vs.orbit
      (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase SaddleBranch.negative
        sg S.scale)) := by
    have h := (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveParam_mem_branch_orbit_full (D.chronologicalEventFullRadiusSmooth t ht) hindex b sg
      S.scale uq huq_quad huq_sign0 hsg_pos hsq_sg huqM hsgM hreg_s Vs
    rw [← hbase_orbit_eq]
    exact h
  -- the orbit base point of the marking parametrization
  have hPp : Vs.orbit (((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitParam hindex
      SaddleBranch.negative sg S.scale hsg_pos hsq_sg hsg_rad hreg_s Vs).p) =
      Vs.orbit (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchBase
        SaddleBranch.negative sg S.scale)) := by
    show Vs.orbit (Vs.orbitPoint ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex hindex
      SaddleBranch.negative sg S.scale hsg_pos hsq_sg hsg_rad hreg_s Vs)) = _
    rw [← Vs.orbitPoint_orbit]
    exact (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex_coe hindex
      SaddleBranch.negative sg S.scale hsg_pos hsq_sg hsg_rad hreg_s Vs
  have hfibP : ∀ q : I, pieceP q ∈
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice S.scale hreg_s).fiber :=
    fun q => (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSpatialArcToBoundaryFull_mem_fiber (D.chronologicalEventFullRadiusSmooth t ht) hindex b
      SaddleBranch.negative sg S.scale up hup_quad hup_sign0 hsg_pos hsq_sg
      hupM hsgM hreg_s q
  have hfibQ : ∀ q : I, pieceQ q ∈
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice S.scale hreg_s).fiber :=
    fun q => (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSpatialArcToBoundaryFull_mem_fiber (D.chronologicalEventFullRadiusSmooth t ht) hindex b
      SaddleBranch.positive sg S.scale uq huq_quad huq_sign0 hsg_pos hsq_sg
      huqM hsgM hreg_s q
  have hfibG : ∀ w : I, gammaUp w ∈
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice S.scale hreg_s).fiber := by
    intro w
    change D.signedOutput.cobordism.G
      (cobSpaceTime (spacePart (R.base.flow (B.toPath w) (S.scale ^ 2)))
        (tcoord (D.position.eventCenter t ht) + S.scale ^ 2)) = 0
    rw [← hflowed_time w, spaceTime_spacePart]
    exact hflowed_fiber w
  have hΓ_orbit : ∀ x ∈ Γ, x ∈ Vs.orbit
      (((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitParam hindex SaddleBranch.negative sg
        S.scale hsg_pos hsq_sg hsg_rad hreg_s Vs).p) := by
    intro x hx
    rw [hPp]
    rcases hx with ⟨q, _, rfl⟩ | ⟨w, rfl⟩ | ⟨q, _, rfl⟩
    · have h := Vs.continuousMap_mem_orbit pieceP hfibP q
      rw [hpieceP_zero] at h
      rw [Vs.orbit_eq_of_mem horb_yP] at h
      exact h
    · have h := Vs.continuousMap_mem_orbit gammaUp hfibG w
      rw [hgamma_zero] at h
      rw [Vs.orbit_eq_of_mem horb_yP] at h
      exact h
    · have h := Vs.continuousMap_mem_orbit pieceQ hfibQ q
      rw [hpieceQ_zero] at h
      rw [Vs.orbit_eq_of_mem horb_yQ] at h
      exact h
  -- no marked point lies on the trapped set
  have hΓ_nomark : ∀ x ∈ Γ, ∀ l : Fin 4, x ≠ A.point l := by
    intro x hx l
    rcases hx with ⟨q, hq, rfl⟩ | ⟨w, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqlt : (q : ℝ) < 1 := by
        have h := hq.2
        exact h
      exact hpiece_notmark SaddleBranch.negative up hupM hupT' hup_quad
        hup_sign0 hup_sign1 hup_gt q hqlt l
    · exact hgamma_notmark w l
    · have hqlt : (q : ℝ) < 1 := by
        have h := hq.2
        exact h
      exact hpiece_notmark SaddleBranch.positive uq huqM huqT' huq_quad
        huq_sign0 huq_sign1 huq_gt q hqlt l
  -- the finite closed-cover selector traps the whole set in one cut
  have hclosedCut : ∀ i : Fin 4, IsClosed (A.cyclicCutRange i) := by
    intro i
    rw [← A.range_cyclicCutPath i]
    exact (isCompact_range (A.cyclicCutPath i).continuous).isClosed
  obtain ⟨rstar, hrstar⟩ :=
    IsPreconnected.subset_of_finite_closed_cover hΓ_pre A.cyclicCutRange
      hclosedCut
      (by
        intro x hx
        obtain ⟨i, hi⟩ := A.exists_mem_cyclicCutRange (hΓ_orbit x hx)
        exact Set.mem_iUnion.mpr ⟨i, hi⟩)
      (by
        intro i j hijne
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨hxΓ, hxi, hxj⟩
        obtain ⟨l, hl⟩ := A.mem_inter_cyclicCutRange_is_mark hijne hxi hxj
        exact hΓ_nomark x hxΓ l hl)
      ⟨spacePart ((D.position.eventModel t ht).param up), Or.inl ⟨0, h0mem, hpieceP_zero⟩⟩
  -- the two marks of the branch-`b` segment lie in the trapping cut
  have h01 : (0 : I) ≠ 1 := by
    intro h
    have := congrArg (fun x : I => (x : ℝ)) h
    norm_num at this
  have hmark_mem : ∀ (ee : SaddleBranch)
      (piece : C(I, EuclideanSpace ℝ (Fin (n + 1)))),
      (piece '' Set.Ico 0 1) ⊆ Γ →
      piece 1 = spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b ee sg S.scale) →
      spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b ee sg S.scale) ∈
        A.cyclicCutRange rstar := by
    intro ee piece hsub hone
    have hclosure : spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b ee sg
        S.scale) ∈ closure (piece '' Set.Ico 0 1) := by
      have h1 : (1 : I) ∈ closure (Set.Ico (0 : I) 1) := by
        rw [closure_Ico h01]
        exact ⟨by
          change (0 : ℝ) ≤ 1
          norm_num, le_rfl⟩
      have h2 : piece 1 ∈ piece '' closure (Set.Ico (0 : I) 1) :=
        ⟨1, h1, rfl⟩
      have h3 := image_closure_subset_closure_image piece.continuous h2
      rwa [hone] at h3
    have h4 : closure (piece '' Set.Ico 0 1) ⊆ A.cyclicCutRange rstar := by
      rw [← (hclosedCut rstar).closure_eq]
      exact closure_mono (hsub.trans hrstar)
    exact h4 hclosure
  have hmarkP_mem : spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b
      SaddleBranch.negative sg S.scale) ∈ A.cyclicCutRange rstar :=
    hmark_mem SaddleBranch.negative pieceP
      (fun x hx => Or.inl hx) hpieceP_one
  have hmarkQ_mem : spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b
      SaddleBranch.positive sg S.scale) ∈ A.cyclicCutRange rstar :=
    hmark_mem SaddleBranch.positive pieceQ
      (fun x hx => Or.inr (Or.inr hx)) hpieceQ_one
  -- and also in the segment's own cut
  have hsegcut : ∃ cIdx : Fin 4,
      Set.range ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSpatialSegment b sg S.scale hsg_pos hsq_sg
        hsg_rad) = A.cyclicCutRange cIdx := by
    cases b
    · exact ⟨cj, hcj⟩
    · exact ⟨ci, hci⟩
  obtain ⟨cb, hcb⟩ := hsegcut
  have hmarkP_seg : spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b
      SaddleBranch.negative sg S.scale) ∈ A.cyclicCutRange cb := by
    rw [← hcb]
    refine ⟨0, ?_⟩
    show spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment b sg S.scale hsg_pos hsq_sg
      hsg_rad 0) = _
    rw [(D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment_zero]
  have hmarkQ_seg : spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b
      SaddleBranch.positive sg S.scale) ∈ A.cyclicCutRange cb := by
    rw [← hcb]
    refine ⟨1, ?_⟩
    show spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment b sg S.scale hsg_pos hsq_sg
      hsg_rad 1) = _
    rw [(D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment_one]
  -- rewrite the marks as marking points
  have hApointP : A.point (finFourOfSaddleBranchPair
      (b, SaddleBranch.negative)) = spacePart
        ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b SaddleBranch.negative sg S.scale) :=
    hApoint (b, SaddleBranch.negative)
  have hApointQ : A.point (finFourOfSaddleBranchPair
      (b, SaddleBranch.positive)) = spacePart
        ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b SaddleBranch.positive sg S.scale) :=
    hApoint (b, SaddleBranch.positive)
  have hlPQ : finFourOfSaddleBranchPair (b, SaddleBranch.negative) ≠
      finFourOfSaddleBranchPair (b, SaddleBranch.positive) := by
    intro h
    have h2 := congrArg saddleBranchPairOfFinFour h
    rw [saddleBranchPairOfFinFour_finFourOfSaddleBranchPair,
      saddleBranchPairOfFinFour_finFourOfSaddleBranchPair] at h2
    have h3 := congrArg Prod.snd h2
    exact SaddleBranch.noConfusion h3
  have hcasesP1 := A.point_mem_cyclicCutRange_cases
    (l := finFourOfSaddleBranchPair (b, SaddleBranch.negative))
    (i := rstar) (by rw [hApointP]; exact hmarkP_mem)
  have hcasesQ1 := A.point_mem_cyclicCutRange_cases
    (l := finFourOfSaddleBranchPair (b, SaddleBranch.positive))
    (i := rstar) (by rw [hApointQ]; exact hmarkQ_mem)
  have hcasesP2 := A.point_mem_cyclicCutRange_cases
    (l := finFourOfSaddleBranchPair (b, SaddleBranch.negative))
    (i := cb) (by rw [hApointP]; exact hmarkP_seg)
  have hcasesQ2 := A.point_mem_cyclicCutRange_cases
    (l := finFourOfSaddleBranchPair (b, SaddleBranch.positive))
    (i := cb) (by rw [hApointQ]; exact hmarkQ_seg)
  -- the two cuts have the same endpoint pair, so they coincide
  have hreq : rstar = cb := by
    apply A.cyclicCut_eq_of_endpointPair_eq
    rcases hcasesP1 with h1 | h1 <;> rcases hcasesQ1 with h2 | h2
    · exact absurd (h1.trans h2.symm) hlPQ
    · -- lP realizes the source and lQ the target of the trapping cut
      rcases hcasesP2 with h3 | h3 <;> rcases hcasesQ2 with h4 | h4
      · exact absurd (h3.trans h4.symm) hlPQ
      · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
      · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
      · exact absurd (h3.trans h4.symm) hlPQ
    · -- lQ realizes the source and lP the target of the trapping cut
      rcases hcasesP2 with h3 | h3 <;> rcases hcasesQ2 with h4 | h4
      · exact absurd (h3.trans h4.symm) hlPQ
      · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
      · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩
      · exact absurd (h3.trans h4.symm) hlPQ
    · exact absurd (h1.trans h2.symm) hlPQ
  -- but the flowed source endpoint lies in the trapping cut and outside
  -- the local segment
  have hyP_mem : spacePart ((D.position.eventModel t ht).param up) ∈ A.cyclicCutRange rstar :=
    hrstar (Or.inl ⟨0, h0mem, hpieceP_zero⟩)
  rw [hreq, ← hcb] at hyP_mem
  obtain ⟨w, hw⟩ := hyP_mem
  -- the segment point is ambiently a chart point of radius at most `sg`
  have hseg_time := (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment_time hindex b sg S.scale hsg_pos
    hsq_sg hsg_rad w
  have hup_time : tcoord ((D.position.eventModel t ht).param up) =
      tcoord (D.position.eventCenter t ht) + S.scale ^ 2 :=
    htime_param up hupM hup_quad
  have hamb : (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment b sg S.scale hsg_pos hsq_sg hsg_rad w =
      (D.position.eventModel t ht).param up := by
    calc
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment b sg S.scale hsg_pos hsq_sg hsg_rad w =
          cobSpaceTime (spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment b sg S.scale
            hsg_pos hsq_sg hsg_rad w))
            (tcoord ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment b sg S.scale hsg_pos hsq_sg
              hsg_rad w)) := (spaceTime_spacePart _).symm
      _ = cobSpaceTime (spacePart ((D.position.eventModel t ht).param up))
            (tcoord ((D.position.eventModel t ht).param up)) := by
        rw [hseg_time, hup_time]
        have hw' : spacePart ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment b sg S.scale hsg_pos
            hsq_sg hsg_rad w) = spacePart ((D.position.eventModel t ht).param up) := hw
        rw [hw']
      _ = (D.position.eventModel t ht).param up := spaceTime_spacePart _
  have hsegdist : dist ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSegment b sg S.scale hsg_pos hsq_sg
      hsg_rad w) (D.position.eventCenter t ht) < eps / 4 := by
    show dist ((D.position.eventModel t ht).param (saddlePositiveSegmentParam b sg S.scale w))
      (D.position.eventCenter t ht) < eps / 4
    apply hsg_chart
    exact norm_saddlePositiveSegmentParam_le b hsg_pos hsq_sg w
  rw [hamb] at hsegdist
  linarith

end ValueSeparatedSignedMorsePackage

end Submission
