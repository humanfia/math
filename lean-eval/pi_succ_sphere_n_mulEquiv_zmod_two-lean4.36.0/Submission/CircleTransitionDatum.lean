import Mathlib
import Submission.TransitionQRLocalization
import Submission.TransitionPseudoInverse
import Submission.SOLocallySmoothCartesianDiscrepancy
import Submission.ConcreteConfigurationEntryRotationField
import Submission.FrameGaugeDictionary
import Submission.CodomainEquivDelta

/-!
# The circlewise jet factorization of two presentations of the same circles

Let `Xh` and `Yt` be two presentations whose common zero fiber is the canonical
round-circle union of a tamed field `V`.  This file builds, from nothing but
the orientation agreement of the two normal framings, the complete
Gram--Schmidt data required by the bridge entry:

* a globally smooth distortion `distortion`, upper triangular with positive
  diagonal everywhere and equal to the identity outside a ball;
* a slotwise family `soLoop` of circle-local `SO(n)` loops;
* the circlewise first-jet factorization `fderiv_factorization`;
* the tangent-field agreement `tauField_eq`.

The construction is the Gram--Schmidt factorization of the Moore--Penrose
transition of `TransitionPseudoInverse`, damped to the identity outside a tube
around the fiber.  Damping preserves upper-triangularity with positive diagonal
because the triangular matrices with positive diagonal form a *convex* set
containing the identity — this is why the `QR` currency, and not the polar one,
makes a compactly supported distortion possible at all.

The only input is `goodSet_of_fiber`: on the fiber the transition preserves
orientation.  That is equivalent to the tangent-field agreement itself
(`tauField_eq_of_fderiv_comp`), so it is not an extra assumption but a
restatement of one of the fields being produced.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace CircleTransitionDatum

open TransitionPseudoInverse TransitionQRLocalization

variable {n : ℕ} {Xf : FramedLevelSet n}

/-! ## Angles of unit vectors -/

theorem exists_angle {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ theta : ℝ, Real.cos theta = a ∧ Real.sin theta = b := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 1), sq_nonneg (a - 1)]
  rcases le_or_gt 0 b with hb | hb
  · refine ⟨Real.arccos a, Real.cos_arccos ha.1 ha.2, ?_⟩
    rw [Real.sin_arccos]
    have h1 : 1 - a ^ 2 = b ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hb]
  · refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg]
      exact Real.cos_arccos ha.1 ha.2
    · rw [Real.sin_neg, Real.sin_arccos]
      have h1 : 1 - a ^ 2 = b ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs, abs_of_neg hb]
      ring

/-! ## The canonical circle as a plane parametrization -/

section Circle

variable (V : TamedField Xf) (h2 : 2 ≤ n)

/-- The affine plane of the canonical circle of slot `P`, in Cartesian
coordinates. -/
def cpoint (P : V.OrbitIndex) (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  CanonicalRoundOrbit.center V h2 P + w.1 • CanonicalRoundOrbit.e₀ h2 +
    w.2 • CanonicalRoundOrbit.e₁ h2

theorem cpoint_cos_sin (P : V.OrbitIndex) (theta : ℝ) :
    cpoint V h2 P (Real.cos theta, Real.sin theta) =
      CanonicalRoundOrbit.point V h2 P theta := rfl

theorem contDiff_cpoint (P : V.OrbitIndex) : ContDiff ℝ ∞ (cpoint V h2 P) := by
  refine (contDiff_const.add ?_).add ?_
  · exact (contDiff_fst.smul contDiff_const)
  · exact (contDiff_snd.smul contDiff_const)

/-- The velocity of the canonical circle. -/
def cvel (theta : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (-Real.sin theta) • CanonicalRoundOrbit.e₀ h2 +
    Real.cos theta • CanonicalRoundOrbit.e₁ h2

theorem hasDerivAt_point (P : V.OrbitIndex) (theta : ℝ) :
    HasDerivAt (fun t => CanonicalRoundOrbit.point V h2 P t) (cvel h2 theta)
      theta := by
  have hc : HasDerivAt Real.cos (-Real.sin theta) theta := Real.hasDerivAt_cos theta
  have hs : HasDerivAt Real.sin (Real.cos theta) theta := Real.hasDerivAt_sin theta
  exact ((hc.smul_const (CanonicalRoundOrbit.e₀ h2)).const_add
    (CanonicalRoundOrbit.center V h2 P)).add
      (hs.smul_const (CanonicalRoundOrbit.e₁ h2))

theorem cvel_ne_zero (theta : ℝ) : cvel h2 theta ≠ (0 : EuclideanSpace ℝ (Fin (n + 1))) := by
  intro h
  have h0 : cvel h2 theta (⟨0, by omega⟩ : Fin (n + 1)) = 0 := by rw [h]; rfl
  have h1 : cvel h2 theta (⟨1, by omega⟩ : Fin (n + 1)) = 0 := by rw [h]; rfl
  simp [cvel, CanonicalRoundOrbit.e₀, CanonicalRoundOrbit.e₁] at h0 h1
  have := Real.sin_sq_add_cos_sq theta
  rw [h0, h1] at this
  norm_num at this

theorem point_mem_targetUnion (P : V.OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta ∈
      CanonicalRoundOrbit.targetUnion V h2 :=
  Set.mem_iUnion.mpr ⟨P, CanonicalRotationField.point_mem_target V h2 P theta⟩

theorem exists_point_of_mem_targetUnion {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ CanonicalRoundOrbit.targetUnion V h2) :
    ∃ (P : V.OrbitIndex) (theta : ℝ),
      CanonicalRoundOrbit.point V h2 P theta = x := by
  obtain ⟨P, hP⟩ := Set.mem_iUnion.mp hx
  obtain ⟨a, rfl⟩ := hP
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨P, 2 * Real.pi * t, ?_⟩
  show CanonicalRoundOrbit.point V h2 P (2 * Real.pi * t) =
    CanonicalRoundOrbit.circlePoint V h2 P _
  rw [CanonicalRoundOrbit.circlePoint,
    CanonicalRotationField.addCircleCartesian_coe_real t]
  rfl

variable (X : FramedLevelSet n)

theorem point_mem_fiber
    (hfib : X.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (P : V.OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta ∈ X.fiber := by
  rw [hfib]
  exact point_mem_targetUnion V h2 P theta

theorem surjective_fderiv_at_point
    (hfib : X.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (P : V.OrbitIndex) (theta : ℝ) :
    Function.Surjective
      (fderiv ℝ X.g (CanonicalRoundOrbit.point V h2 P theta)) :=
  X.regular _ (point_mem_fiber V h2 X hfib P theta)

/-- Both presentations are annihilated on the circle velocity. -/
theorem fderiv_cvel_eq_zero
    (hfib : X.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (P : V.OrbitIndex) (theta : ℝ) :
    fderiv ℝ X.g (CanonicalRoundOrbit.point V h2 P theta) (cvel h2 theta) = 0 := by
  have hzero : (fun t => X.g (CanonicalRoundOrbit.point V h2 P t))
      = fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin n)) := by
    funext t
    exact point_mem_fiber V h2 X hfib P t
  have hcomp : HasDerivAt (fun t => X.g (CanonicalRoundOrbit.point V h2 P t))
      (fderiv ℝ X.g (CanonicalRoundOrbit.point V h2 P theta) (cvel h2 theta))
      theta :=
    ((X.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      theta (hasDerivAt_point V h2 P theta)
  have hconst : HasDerivAt (fun t => X.g (CanonicalRoundOrbit.point V h2 P t))
      0 theta := by
    rw [hzero]
    exact hasDerivAt_const theta _
  exact hcomp.unique hconst

end Circle

/-! ## The good set -/

section Good

variable (Xh Yt : FramedLevelSet n)

/-- The open set on which the Moore--Penrose transition is defined and
orientation preserving. -/
def goodSet : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  unitSet Xh ∩
    {x | 0 < (PolarDecompositionCLM.clmMatrix (transition Xh Yt x)).det}

theorem continuousAt_det_transition {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ unitSet Xh) :
    ContinuousAt
      (fun y => (PolarDecompositionCLM.clmMatrix (transition Xh Yt y)).det) x := by
  have htr : ContinuousAt (transition Xh Yt) x :=
    ((contDiffOn_transition Xh Yt).contDiffAt
      ((isOpen_unitSet Xh).mem_nhds hx)).continuousAt
  have hmat : ContinuousAt
      (fun y => PolarDecompositionCLM.clmMatrix (transition Xh Yt y)) x := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have heq : (fun y => PolarDecompositionCLM.clmMatrix (transition Xh Yt y) i j)
        = fun y => (EuclideanSpace.proj i)
          ((transition Xh Yt y) (EuclideanSpace.single j (1 : ℝ))) := by
      funext y
      exact PolarDecompositionCLM.clmMatrix_apply _ i j
    rw [heq]
    exact ((EuclideanSpace.proj i).continuous.continuousAt).comp
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt).comp htr)
  exact ((Continuous.matrix_det continuous_id).continuousAt).comp hmat

theorem isOpen_goodSet : IsOpen (goodSet Xh Yt) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hU : unitSet Xh ∈ nhds x := (isOpen_unitSet Xh).mem_nhds hx.1
  have hpre : (fun y => (PolarDecompositionCLM.clmMatrix
      (transition Xh Yt y)).det) ⁻¹' (Set.Ioi 0) ∈ nhds x :=
    (continuousAt_det_transition Xh Yt hx.1).preimage_mem_nhds
      (Ioi_mem_nhds hx.2)
  exact Filter.inter_mem hU hpre

theorem mem_goodSet_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ goodSet Xh Yt ↔ x ∈ unitSet Xh ∧
      0 < (PolarDecompositionCLM.clmMatrix (transition Xh Yt x)).det := Iff.rfl

theorem contDiffOn_transition_goodSet :
    ContDiffOn ℝ ∞ (transition Xh Yt) (goodSet Xh Yt) :=
  (contDiffOn_transition Xh Yt).mono (fun _ hx => hx.1)

theorem det_pos_on_goodSet : ∀ x ∈ goodSet Xh Yt,
    0 < (PolarDecompositionCLM.clmMatrix (transition Xh Yt x)).det :=
  fun _ hx => hx.2

end Good

/-! ## The radius and the tube tolerance -/

section Cutoff

variable (Xh Yt : FramedLevelSet n)

theorem exists_bigRadius (X : FramedLevelSet n) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ X.fiber, ‖x‖ < R := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp X.fiber_bounded
  refine ⟨|C| + 1, by positivity, fun x hx => ?_⟩
  have h1 := hC x hx
  have h2 : C ≤ |C| := le_abs_self C
  linarith

/-- A radius containing the fiber. -/
def bigRadius (X : FramedLevelSet n) : ℝ := (exists_bigRadius X).choose

theorem bigRadius_pos (X : FramedLevelSet n) : 0 < bigRadius X :=
  (exists_bigRadius X).choose_spec.1

theorem norm_lt_bigRadius (X : FramedLevelSet n) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ X.fiber) : ‖x‖ < bigRadius X :=
  (exists_bigRadius X).choose_spec.2 x hx

theorem exists_eta (hgood : Xh.fiber ⊆ goodSet Xh Yt) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ‖x‖ ^ 2 ≤ 2 * bigRadius Xh ^ 2 → x ∉ goodSet Xh Yt →
        3 * eta ≤ ‖Xh.g x‖ ^ 2 := by
  set K : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x | ‖x‖ ^ 2 ≤ 2 * bigRadius Xh ^ 2} \ goodSet Xh Yt with hK
  by_cases hne : K.Nonempty
  · have hclosed : IsClosed K := by
      rw [hK, Set.diff_eq]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_le (continuous_norm.pow 2) continuous_const
      · exact (isOpen_goodSet Xh Yt).isClosed_compl
    have hbdd : Bornology.IsBounded K := by
      refine Bornology.IsBounded.subset (Metric.isBounded_closedBall
        (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))
        (r := Real.sqrt (2 * bigRadius Xh ^ 2))) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖x‖ ^ 2 ≤ 2 * bigRadius Xh ^ 2 := hx.1
      have h2 : (0:ℝ) ≤ ‖x‖ := norm_nonneg x
      nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * bigRadius Xh ^ 2),
        Real.sqrt_nonneg (2 * bigRadius Xh ^ 2)]
    have hcompact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    obtain ⟨x₀, hx₀, hmin⟩ := hcompact.exists_isMinOn hne
      ((Xh.smooth.continuous.norm.pow 2).continuousOn :
        ContinuousOn (fun x => ‖Xh.g x‖ ^ 2) K)
    have hpos : 0 < ‖Xh.g x₀‖ ^ 2 := by
      rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ ‖Xh.g x₀‖ ^ 2) with h | h
      · exfalso
        have hg : Xh.g x₀ = 0 := by
          have : ‖Xh.g x₀‖ = 0 := by nlinarith [norm_nonneg (Xh.g x₀)]
          exact norm_eq_zero.mp this
        exact hx₀.2 (hgood hg)
      · exact h
    refine ⟨‖Xh.g x₀‖ ^ 2 / 3, by positivity, ?_⟩
    intro x hx hxn
    have hxK : x ∈ K := ⟨hx, hxn⟩
    have hle : ‖Xh.g x₀‖ ^ 2 ≤ ‖Xh.g x‖ ^ 2 := isMinOn_iff.mp hmin x hxK
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro x hx hxn
    exact absurd ⟨x, hx, hxn⟩ hne

/-- The tube tolerance. -/
def eta (hgood : Xh.fiber ⊆ goodSet Xh Yt) : ℝ :=
  (exists_eta Xh Yt hgood).choose

theorem eta_pos (hgood : Xh.fiber ⊆ goodSet Xh Yt) : 0 < eta Xh Yt hgood :=
  (exists_eta Xh Yt hgood).choose_spec.1

theorem three_eta_le (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    (x : EuclideanSpace ℝ (Fin (n + 1)))
    (hx : ‖x‖ ^ 2 ≤ 2 * bigRadius Xh ^ 2) (hxn : x ∉ goodSet Xh Yt) :
    3 * eta Xh Yt hgood ≤ ‖Xh.g x‖ ^ 2 :=
  (exists_eta Xh Yt hgood).choose_spec.2 x hx hxn

/-- The tube cutoff: one on the fiber, supported in the good set and in a
ball. -/
def chi (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (1 - Real.smoothTransition (‖Xh.g x‖ ^ 2 / eta Xh Yt hgood - 1)) *
    (1 - Real.smoothTransition (‖x‖ ^ 2 / bigRadius Xh ^ 2 - 1))

theorem contDiff_chi (hgood : Xh.fiber ⊆ goodSet Xh Yt) :
    ContDiff ℝ ∞ (chi Xh Yt hgood) := by
  refine ContDiff.mul ?_ ?_
  · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((contDiff_norm_sq ℝ).comp Xh.smooth).div_const _).sub contDiff_const))
  · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).div_const _).sub contDiff_const))

theorem chi_nonneg (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ chi Xh Yt hgood x := by
  have h1 := Real.smoothTransition.le_one
    (‖Xh.g x‖ ^ 2 / eta Xh Yt hgood - 1)
  have h2 := Real.smoothTransition.le_one
    (‖x‖ ^ 2 / bigRadius Xh ^ 2 - 1)
  exact mul_nonneg (by linarith) (by linarith)

theorem chi_le_one (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : chi Xh Yt hgood x ≤ 1 := by
  have h1 := Real.smoothTransition.le_one
    (‖Xh.g x‖ ^ 2 / eta Xh Yt hgood - 1)
  have h2 := Real.smoothTransition.le_one
    (‖x‖ ^ 2 / bigRadius Xh ^ 2 - 1)
  have h1' := Real.smoothTransition.nonneg
    (‖Xh.g x‖ ^ 2 / eta Xh Yt hgood - 1)
  have h2' := Real.smoothTransition.nonneg
    (‖x‖ ^ 2 / bigRadius Xh ^ 2 - 1)
  rw [chi]
  nlinarith [mul_nonneg h1' h2']

theorem chi_eq_one_of_mem_fiber (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Xh.fiber) :
    chi Xh Yt hgood x = 1 := by
  have hg : Xh.g x = 0 := hx
  have h1 : ‖Xh.g x‖ ^ 2 / eta Xh Yt hgood - 1 ≤ 0 := by
    rw [hg]
    simp
  have hnorm : ‖x‖ < bigRadius Xh := norm_lt_bigRadius Xh hx
  have h2 : ‖x‖ ^ 2 / bigRadius Xh ^ 2 - 1 ≤ 0 := by
    have hR := bigRadius_pos Xh
    have h0 : (0:ℝ) ≤ ‖x‖ := norm_nonneg x
    rw [sub_nonpos, div_le_one (by positivity)]
    nlinarith
  rw [chi, Real.smoothTransition.zero_of_nonpos h1,
    Real.smoothTransition.zero_of_nonpos h2]
  norm_num

theorem chi_eq_zero_of_large (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : 2 * bigRadius Xh ^ 2 < ‖x‖ ^ 2) : chi Xh Yt hgood x = 0 := by
  have hR := bigRadius_pos Xh
  have h2 : 1 ≤ ‖x‖ ^ 2 / bigRadius Xh ^ 2 - 1 := by
    rw [le_sub_iff_add_le, show (1:ℝ) + 1 = 2 by norm_num,
      le_div_iff₀ (by positivity : (0:ℝ) < bigRadius Xh ^ 2)]
    linarith
  rw [chi, Real.smoothTransition.one_of_one_le h2]
  norm_num

theorem chi_eq_zero_of_far_field (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : 2 * eta Xh Yt hgood < ‖Xh.g x‖ ^ 2) : chi Xh Yt hgood x = 0 := by
  have he := eta_pos Xh Yt hgood
  have h1 : 1 ≤ ‖Xh.g x‖ ^ 2 / eta Xh Yt hgood - 1 := by
    rw [le_sub_iff_add_le, show (1:ℝ) + 1 = 2 by norm_num,
      le_div_iff₀ he]
    linarith
  rw [chi, Real.smoothTransition.one_of_one_le h1]
  norm_num

/-- Where the cutoff is nonzero the transition is defined and orientation
preserving. -/
theorem mem_goodSet_of_chi_ne_zero (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : chi Xh Yt hgood x ≠ 0) :
    x ∈ goodSet Xh Yt := by
  by_contra hmem
  rcases le_or_gt (‖x‖ ^ 2) (2 * bigRadius Xh ^ 2) with h | h
  · have h3 := three_eta_le Xh Yt hgood x h hmem
    have he := eta_pos Xh Yt hgood
    exact hx (chi_eq_zero_of_far_field Xh Yt hgood (by linarith))
  · exact hx (chi_eq_zero_of_large Xh Yt hgood h)

end Cutoff

/-! ## The damped triangular distortion -/

section Distortion

variable (Xh Yt : FramedLevelSet n) (hgood : Xh.fiber ⊆ goodSet Xh Yt)

/-- **The bridge-side distortion**: the triangular Gram--Schmidt factor of the
transition, damped to the identity outside a tube around the fiber. -/
def distortion (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  1 - chi Xh Yt hgood x •
    ((1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
      PolarDecompositionCLM.qrUpper (transition Xh Yt x))

theorem distortion_eq_one_of_chi_eq_zero
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : chi Xh Yt hgood x = 0) :
    distortion Xh Yt hgood x =
      (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  have hz : (0 : ℝ) •
      ((1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
        PolarDecompositionCLM.qrUpper (transition Xh Yt x)) = 0 := by
    ext v
    simp
  rw [distortion, hx, hz, sub_zero]

theorem distortion_eq_qrUpper_of_chi_eq_one
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : chi Xh Yt hgood x = 1) :
    distortion Xh Yt hgood x =
      PolarDecompositionCLM.qrUpper (transition Xh Yt x) := by
  rw [distortion, hx, one_smul, sub_sub_cancel]

theorem contDiff_distortion : ContDiff ℝ ∞ (distortion Xh Yt hgood) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ goodSet Xh Yt
  · have hq : ContDiffAt ℝ ∞
        (fun y => PolarDecompositionCLM.qrUpper (transition Xh Yt y)) x :=
      contDiffAt_qrUpper_of_contDiffOn (transition Xh Yt)
        (isOpen_goodSet Xh Yt) (contDiffOn_transition_goodSet Xh Yt)
        (det_pos_on_goodSet Xh Yt) hx
    exact contDiffAt_const.sub
      (((contDiff_chi Xh Yt hgood).contDiffAt).smul (contDiffAt_const.sub hq))
  · -- the cutoff vanishes on a neighbourhood
    have hnbhd : ∀ᶠ y in nhds x, chi Xh Yt hgood y = 0 := by
      rcases le_or_gt (‖x‖ ^ 2) (2 * bigRadius Xh ^ 2) with h | h
      · have h3 := three_eta_le Xh Yt hgood x h hx
        have he := eta_pos Xh Yt hgood
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) |
            2 * eta Xh Yt hgood < ‖Xh.g y‖ ^ 2} := by
          refine isOpen_lt continuous_const ?_
          exact (Xh.smooth.continuous.norm).pow 2
        have hmemx : x ∈ {y : EuclideanSpace ℝ (Fin (n + 1)) |
            2 * eta Xh Yt hgood < ‖Xh.g y‖ ^ 2} := by
          simp only [Set.mem_setOf_eq]
          linarith
        filter_upwards [hopen.mem_nhds hmemx] with y hy
        exact chi_eq_zero_of_far_field Xh Yt hgood hy
      · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) |
            2 * bigRadius Xh ^ 2 < ‖y‖ ^ 2} :=
          isOpen_lt continuous_const (continuous_norm.pow 2)
        filter_upwards [hopen.mem_nhds h] with y hy
        exact chi_eq_zero_of_large Xh Yt hgood hy
    refine ContDiffAt.congr_of_eventuallyEq
      (contDiffAt_const
        (c := (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) ?_
    filter_upwards [hnbhd] with y hy
    exact distortion_eq_one_of_chi_eq_zero Xh Yt hgood hy

theorem clmMatrix_distortion (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i j : Fin n) :
    PolarDecompositionCLM.clmMatrix (distortion Xh Yt hgood x) i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j -
        chi Xh Yt hgood x *
          ((1 : Matrix (Fin n) (Fin n) ℝ) i j -
            PolarDecompositionCLM.qrUpperMatrix (transition Xh Yt x) i j) := by
  rw [distortion, PolarDecompositionCLM.clmMatrix_sub,
    PolarDecompositionCLM.clmMatrix_smul, PolarDecompositionCLM.clmMatrix_sub,
    PolarDecompositionCLM.clmMatrix_one, PolarDecompositionCLM.clmMatrix_qrUpper]
  simp

theorem distortion_upper (x : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin n)
    (hij : j < i) :
    PolarDecompositionCLM.clmMatrix (distortion Xh Yt hgood x) i j = 0 := by
  rw [clmMatrix_distortion Xh Yt hgood x i j,
    Matrix.one_apply_ne (ne_of_gt hij),
    PolarDecompositionCLM.qrUpperMatrix_eq_zero_of_lt _ hij]
  ring

theorem distortion_diag_pos (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    0 < PolarDecompositionCLM.clmMatrix (distortion Xh Yt hgood x) i i := by
  rw [clmMatrix_distortion Xh Yt hgood x i i, Matrix.one_apply_eq]
  by_cases hc : chi Xh Yt hgood x = 0
  · rw [hc]; norm_num
  · have hmem := mem_goodSet_of_chi_ne_zero Xh Yt hgood hc
    have hpos := PolarDecompositionCLM.qrUpperMatrix_diag_pos
      (det_pos_on_goodSet Xh Yt x hmem) i
    have h0 := chi_nonneg Xh Yt hgood x
    have h1 := chi_le_one Xh Yt hgood x
    have hc' : 0 < chi Xh Yt hgood x := lt_of_le_of_ne h0 (Ne.symm hc)
    nlinarith [mul_pos hc' hpos]

theorem distortion_eq_id_outside (x : EuclideanSpace ℝ (Fin (n + 1)))
    (hx : 2 * bigRadius Xh ≤ ‖x‖) :
    distortion Xh Yt hgood x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hR := bigRadius_pos Xh
  have h : 2 * bigRadius Xh ^ 2 < ‖x‖ ^ 2 := by nlinarith
  rw [distortion_eq_one_of_chi_eq_zero Xh Yt hgood
    (chi_eq_zero_of_large Xh Yt hgood h)]
  rfl

end Distortion


/-! ## The tangent field from the jet factorization -/

section Tau

variable (Xh Yt : FramedLevelSet n)

/-- **A jet factorization with positive determinant preserves the oriented
unit kernel field.** -/
theorem tauField_eq_of_fderiv_comp {p : EuclideanSpace ℝ (Fin (n + 1))}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hC : fderiv ℝ Yt.g p = C.comp (fderiv ℝ Xh.g p))
    (hdet : 0 < (PolarDecompositionCLM.clmMatrix C).det) :
    tauField Yt.g p = tauField Xh.g p := by
  have hrow : (fun j => gradVec Yt.g j p)
      = normalRowAction (PolarDecompositionCLM.clmMatrix C)
        (fun j => gradVec Xh.g j p) := by
    funext j
    exact FrameGaugeDictionary.gradVec_eq_sum_of_fderiv_comp Xh Yt p C hC j
  have hker : kerCross Yt.g p
      = (PolarDecompositionCLM.clmMatrix C).det • kerCross Xh.g p := by
    show crossVec (fun j => gradVec Yt.g j p) = _
    rw [hrow]
    exact crossVec_frameRowAction_normals _ _
  set d : ℝ := (PolarDecompositionCLM.clmMatrix C).det with hd
  set kk : EuclideanSpace ℝ (Fin (n + 1)) := kerCross Xh.g p with hkk
  show ‖kerCross Yt.g p‖⁻¹ • kerCross Yt.g p = ‖kk‖⁻¹ • kk
  rw [hker, norm_smul, Real.norm_eq_abs, abs_of_pos hdet, smul_smul,
    mul_inv, mul_comm d⁻¹ ‖kk‖⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hdet),
    mul_one]

end Tau

/-! ## The slotwise `SO` loop family -/

section Loops

open scoped unitInterval

variable (V : TamedField Xf) (h2 : 2 ≤ n) (Xh Yt : FramedLevelSet n)

theorem continuousAt_of_contDiffAt_matrixToEuclidean {r : ℕ}
    {G : ℝ × ℝ → SOGroup r} {z : ℝ × ℝ}
    (hG : ContDiffAt ℝ ∞ (fun w => matrixToEuclidean
      ((G w : SOGroup r) : Matrix (Fin r) (Fin r) ℝ)) z) :
    ContinuousAt G z := by
  have h1 : ContinuousAt (fun w => euclideanToMatrix
      (matrixToEuclidean ((G w : SOGroup r) :
        Matrix (Fin r) (Fin r) ℝ))) z :=
    continuous_euclideanToMatrix.continuousAt.comp hG.continuousAt
  simp only [euclideanToMatrix_matrixToEuclidean] at h1
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_
  simpa [Function.comp_def] using h1

/-- The special-orthogonal Gram--Schmidt factor of the transition along the
plane of slot `P`. -/
def soCartesian (P : V.OrbitIndex) (w : ℝ × ℝ) : SOGroup n :=
  qrSOTotal (transition Xh Yt (cpoint V h2 P w))

theorem cpoint_mem_goodSet
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    (P : V.OrbitIndex) {w : ℝ × ℝ}
    (hw : w.1 ^ 2 + w.2 ^ 2 = 1) : cpoint V h2 P w ∈ goodSet Xh Yt := by
  obtain ⟨theta, hc, hs⟩ := exists_angle hw
  have hw' : w = (Real.cos theta, Real.sin theta) := by rw [hc, hs]
  rw [hw', cpoint_cos_sin]
  exact hgood (point_mem_fiber V h2 Xh hXfib P theta)

theorem contDiffAt_soCartesian_entry
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    (P : V.OrbitIndex) {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun w => ((soCartesian V h2 Xh Yt P w : SOGroup n) :
      Matrix (Fin n) (Fin n) ℝ) i j) z := by
  have hmem := cpoint_mem_goodSet V h2 Xh Yt hXfib hgood P hz
  have hbase := contDiffAt_qrSOTotal_of_contDiffOn (transition Xh Yt)
    (isOpen_goodSet Xh Yt) (contDiffOn_transition_goodSet Xh Yt)
    (det_pos_on_goodSet Xh Yt) hmem i j
  exact hbase.comp z (contDiff_cpoint V h2 P).contDiffAt

theorem contDiffAt_soCartesian
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hgood : Xh.fiber ⊆ goodSet Xh Yt)
    (P : V.OrbitIndex) {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    ContDiffAt ℝ ∞ (fun w => matrixToEuclidean
      ((soCartesian V h2 Xh Yt P w : SOGroup n) :
        Matrix (Fin n) (Fin n) ℝ)) z := by
  rw [contDiffAt_piLp]
  intro ij
  change ContDiffAt ℝ ∞ (fun w =>
    ((soCartesian V h2 Xh Yt P w : SOGroup n) :
      Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) z
  exact contDiffAt_soCartesian_entry V h2 Xh Yt hXfib hgood P hz ij.1 ij.2

/-- **The slotwise circle-local `SO(n)` loop of the transition.** -/
def soLoop (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hgood : Xh.fiber ⊆ goodSet Xh Yt) (P : V.OrbitIndex) :
    LocallySmoothCartesianSOLoop n where
  loop := by
    refine ⟨fun u : I => soCartesian V h2 Xh Yt P
      (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))), ?_⟩
    have hfun : (fun u : I => soCartesian V h2 Xh Yt P
          (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
        = fun u : I => soCartesian V h2 Xh Yt P
          (Real.cos (2 * Real.pi * (u : ℝ)),
            Real.sin (2 * Real.pi * (u : ℝ))) := by
      funext u
      rw [CanonicalRotationField.addCircleCartesian_coe_real]
    rw [hfun, continuous_iff_continuousAt]
    intro u
    have hth : Continuous fun u : I => 2 * Real.pi * (u : ℝ) :=
      continuous_const.mul continuous_subtype_val
    have hpair : Continuous fun u : I =>
        (Real.cos (2 * Real.pi * (u : ℝ)), Real.sin (2 * Real.pi * (u : ℝ))) :=
      (Real.continuous_cos.comp hth).prodMk (Real.continuous_sin.comp hth)
    exact (continuousAt_of_contDiffAt_matrixToEuclidean
      (contDiffAt_soCartesian V h2 Xh Yt hXfib hgood P
        (Real.cos_sq_add_sin_sq (2 * Real.pi * (u : ℝ))))).comp
      hpair.continuousAt
  closed := by
    show soCartesian V h2 Xh Yt P
        (addCircleCartesian ((((0 : I) : ℝ) : AddCircle (1 : ℝ))))
      = soCartesian V h2 Xh Yt P
        (addCircleCartesian ((((1 : I) : ℝ) : AddCircle (1 : ℝ))))
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h0, h1, CanonicalRotationField.addCircleCartesian_coe_real,
      CanonicalRotationField.addCircleCartesian_coe_real, mul_zero, mul_one,
      Real.cos_zero, Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi]
  cartesian := soCartesian V h2 Xh Yt P
  loop_eq_cartesian := fun _ => rfl
  cartesian_smoothAt_circle := fun _ hz =>
    contDiffAt_soCartesian V h2 Xh Yt hXfib hgood P hz

theorem soLoop_cartesian
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hgood : Xh.fiber ⊆ goodSet Xh Yt) (P : V.OrbitIndex) (w : ℝ × ℝ) :
    (soLoop V h2 Xh Yt hXfib hgood P).cartesian w =
      soCartesian V h2 Xh Yt P w := rfl

end Loops

/-! ## The circlewise first-jet factorization -/

section Jet

variable (V : TamedField Xf) (h2 : 2 ≤ n) (Xh Yt : FramedLevelSet n)

/-- The transition solves the first-jet equation at every canonical circle
point. -/
theorem transition_comp_at_point
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hYfib : Yt.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (P : V.OrbitIndex) (theta : ℝ) :
    (transition Xh Yt (CanonicalRoundOrbit.point V h2 P theta)).comp
        (fderiv ℝ Xh.g (CanonicalRoundOrbit.point V h2 P theta))
      = fderiv ℝ Yt.g (CanonicalRoundOrbit.point V h2 P theta) := by
  have hsurj := surjective_fderiv_at_point V h2 Xh hXfib P theta
  have hu : IsUnit (gram Xh (CanonicalRoundOrbit.point V h2 P theta)) :=
    isUnit_gram Xh hsurj
  refine transition_comp Xh Yt hu ?_
  exact fderiv_eq_zero_of_ker Xh Yt hsurj (cvel h2 theta) (cvel_ne_zero h2 theta)
    (fderiv_cvel_eq_zero V h2 Xh hXfib P theta)
    (fderiv_cvel_eq_zero V h2 Yt hYfib P theta)

theorem point_mem_goodSet
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hgood : Xh.fiber ⊆ goodSet Xh Yt) (P : V.OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta ∈ goodSet Xh Yt :=
  hgood (point_mem_fiber V h2 Xh hXfib P theta)

/-- **The circlewise first-jet factorization**, in the bracketing committed by
the bridge entry. -/
theorem fderiv_factorization
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hYfib : Yt.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hgood : Xh.fiber ⊆ goodSet Xh Yt) (P : V.OrbitIndex) (theta : ℝ) :
    fderiv ℝ Yt.g (CanonicalRoundOrbit.point V h2 P theta) =
      (SOFrameGauge.toCLM ((soLoop V h2 Xh Yt hXfib hgood P).cartesian
          (Real.cos theta, Real.sin theta))).comp
        ((distortion Xh Yt hgood
            (CanonicalRoundOrbit.point V h2 P theta)).comp
          (fderiv ℝ Xh.g (CanonicalRoundOrbit.point V h2 P theta))) := by
  have hmem := point_mem_goodSet V h2 Xh Yt hXfib hgood P theta
  have hdetp : 0 < (PolarDecompositionCLM.clmMatrix
      (transition Xh Yt (CanonicalRoundOrbit.point V h2 P theta))).det :=
    det_pos_on_goodSet Xh Yt _ hmem
  have hchi : chi Xh Yt hgood (CanonicalRoundOrbit.point V h2 P theta) = 1 :=
    chi_eq_one_of_mem_fiber Xh Yt hgood (point_mem_fiber V h2 Xh hXfib P theta)
  have hdist : distortion Xh Yt hgood
      (CanonicalRoundOrbit.point V h2 P theta)
      = PolarDecompositionCLM.qrUpper
        (transition Xh Yt (CanonicalRoundOrbit.point V h2 P theta)) :=
    distortion_eq_qrUpper_of_chi_eq_one Xh Yt hgood hchi
  have hso : (soLoop V h2 Xh Yt hXfib hgood P).cartesian
      (Real.cos theta, Real.sin theta)
      = qrSOTotal (transition Xh Yt
        (CanonicalRoundOrbit.point V h2 P theta)) := rfl
  rw [hdist, hso, ← ContinuousLinearMap.comp_assoc,
    ← qr_factorization_total _ hdetp]
  exact (transition_comp_at_point V h2 Xh Yt hXfib hYfib P theta).symm

/-- **The tangent-field agreement.** -/
theorem tauField_eq_at_point
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hYfib : Yt.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hgood : Xh.fiber ⊆ goodSet Xh Yt) (P : V.OrbitIndex) (theta : ℝ) :
    tauField Yt.g (CanonicalRoundOrbit.point V h2 P theta) =
      tauField Xh.g (CanonicalRoundOrbit.point V h2 P theta) := by
  have hmem := point_mem_goodSet V h2 Xh Yt hXfib hgood P theta
  exact tauField_eq_of_fderiv_comp Xh Yt _
    (transition_comp_at_point V h2 Xh Yt hXfib hYfib P theta).symm
    (det_pos_on_goodSet Xh Yt _ hmem)

end Jet


/-! ## The orientation input, in tangent-field form -/

section Orientation

variable (V : TamedField Xf) (h2 : 2 ≤ n) (Xh Yt : FramedLevelSet n)

theorem kerCross_eq_of_fderiv_comp {p : EuclideanSpace ℝ (Fin (n + 1))}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hC : fderiv ℝ Yt.g p = C.comp (fderiv ℝ Xh.g p)) :
    kerCross Yt.g p
      = (PolarDecompositionCLM.clmMatrix C).det • kerCross Xh.g p := by
  have hrow : (fun j => gradVec Yt.g j p)
      = normalRowAction (PolarDecompositionCLM.clmMatrix C)
        (fun j => gradVec Xh.g j p) := by
    funext j
    exact FrameGaugeDictionary.gradVec_eq_sum_of_fderiv_comp Xh Yt p C hC j
  show crossVec (fun j => gradVec Yt.g j p) = _
  rw [hrow]
  exact crossVec_frameRowAction_normals _ _

/-- A transition solving the jet equation at a regular point is invertible. -/
theorem det_transition_ne_zero {p : EuclideanSpace ℝ (Fin (n + 1))}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hC : fderiv ℝ Yt.g p = C.comp (fderiv ℝ Xh.g p))
    (hY : Function.Surjective (fderiv ℝ Yt.g p)) :
    (PolarDecompositionCLM.clmMatrix C).det ≠ 0 := by
  have hsurjC : Function.Surjective C := by
    intro v
    obtain ⟨u, hu⟩ := hY v
    refine ⟨fderiv ℝ Xh.g p u, ?_⟩
    rw [← hu, hC]
    rfl
  have hinjC : Function.Injective C :=
    (LinearMap.injective_iff_surjective (f := (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)))).mpr hsurjC
  exact det_clmMatrix_ne_zero_of_injective hinjC

/-- **Tangent-field agreement forces orientation agreement.** -/
theorem det_pos_of_tauField_eq {p : EuclideanSpace ℝ (Fin (n + 1))}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hC : fderiv ℝ Yt.g p = C.comp (fderiv ℝ Xh.g p))
    (hY : Function.Surjective (fderiv ℝ Yt.g p))
    (hX : Function.Surjective (fderiv ℝ Xh.g p))
    (htau : tauField Yt.g p = tauField Xh.g p) :
    0 < (PolarDecompositionCLM.clmMatrix C).det := by
  have hne := det_transition_ne_zero Xh Yt C hC hY
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exfalso
    have hker := kerCross_eq_of_fderiv_comp Xh Yt C hC
    have hreg : p ∈ regularSet Xh.g := hX
    have hknz : kerCross Xh.g p ≠ 0 := (kerCross_ne_zero_iff Xh.g p).mpr hreg
    have hknorm : ‖kerCross Xh.g p‖ ≠ 0 := norm_ne_zero_iff.mpr hknz
    have hflip : tauField Yt.g p = -tauField Xh.g p := by
      show ‖kerCross Yt.g p‖⁻¹ • kerCross Yt.g p
        = -(‖kerCross Xh.g p‖⁻¹ • kerCross Xh.g p)
      rw [hker, norm_smul, Real.norm_eq_abs, abs_of_neg hneg, smul_smul,
        ← neg_smul]
      congr 1
      field_simp
    rw [hflip] at htau
    have hsum : tauField Xh.g p + tauField Xh.g p = 0 := by
      nth_rewrite 1 [← htau]
      exact neg_add_cancel (tauField Xh.g p)
    have htwo : (2 : ℝ) • tauField Xh.g p = 0 := by
      rw [two_smul]
      exact hsum
    have hzero : tauField Xh.g p = 0 := by
      rcases smul_eq_zero.mp htwo with h | h
      · exact absurd h (by norm_num)
      · exact h
    have := norm_tauField hreg
    rw [hzero, norm_zero] at this
    norm_num at this
  · exact hpos

/-- **The orientation input in the currency of the datum's own `tau` field.** -/
theorem goodSet_of_tauField_eq
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hYfib : Yt.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (htau : ∀ (P : V.OrbitIndex) (theta : ℝ),
      tauField Yt.g (CanonicalRoundOrbit.point V h2 P theta) =
        tauField Xh.g (CanonicalRoundOrbit.point V h2 P theta)) :
    Xh.fiber ⊆ goodSet Xh Yt := by
  intro x hx
  have hx' : x ∈ CanonicalRoundOrbit.targetUnion V h2 := by
    rw [← hXfib]; exact hx
  obtain ⟨P, theta, rfl⟩ := exists_point_of_mem_targetUnion V h2 hx'
  have hXs := surjective_fderiv_at_point V h2 Xh hXfib P theta
  have hYs := surjective_fderiv_at_point V h2 Yt hYfib P theta
  refine ⟨mem_unitSet_of_surjective Xh hXs, ?_⟩
  exact det_pos_of_tauField_eq Xh Yt _
    (transition_comp_at_point V h2 Xh Yt hXfib hYfib P theta).symm
    hYs hXs (htau P theta)

end Orientation

end CircleTransitionDatum
end Submission
