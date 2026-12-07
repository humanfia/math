import Submission.ProductionMorseSaddleChartBandWindingExistence

/-!
# Once-around parametrizations built from an embedded orbit arc

`SaddleFlowBandMarking` asks, for each of the three branch orbits, for a
`SimpleClosedOrbitParam` — a once-around parametrization, injective except at
the identified endpoints — together with cut parameters whose *affine*
subinterval reparametrization matches a prescribed geometric arc.  For the two
`before` orbits of a saddle band the prescribed arc is the critical-slab flow
image of an `after` orbit arc, and no affine reparametrization of an intrinsic
parametrization can be expected to reproduce it.

This file removes that obstruction once and for all: the parametrization is
*built from the arc*.  Given any embedded arc `psi` lying in the orbit of its
own starting point, the orbit is a circle and `psi` covers a proper subarc of
it; completing `psi` by the intrinsic flow arc which closes the circle produces

`TamedField.arcClosedOrbitParam psi hp hmem hinj : SimpleClosedOrbitParam X V`

whose curve is `psi` on `[0, 1/2]`, so that

`arcClosedOrbitParam_curve_convexComb :
  (V.arcClosedOrbitParam psi hp hmem hinj).curve
      (Set.Icc.convexComb 0 halfI q) = psi q`

is exactly the shape demanded by `SaddleFlowBandMarking.coreArc₁_before`.

## Mechanism

The orbit of a fiber point `p` is homeomorphic to the period circle
`AddCircle (V.fundamentalPeriod hp)` by `TamedField.orbitCircleHomeomorph`, and
that homeomorphism carries the class of `t` to `V.flow p t`.  Hence:

* `arcPhase` reads the arc in the period circle and `arcLift` lifts it to `ℝ`
  through the covering `ℝ → AddCircle T`, anchored at `0`;
* `arc_eq_flow_arcLift` says the arc *is* `V.flow p` composed with its lift;
* an embedded arc has an injective, hence strictly monotone, lift, whose total
  increment `arcLift 1` therefore lies strictly between `-T` and `T`
  (`abs_arcLift_one_lt`);
* `arcLoopLift` extends the lift by the linear function which carries it to
  `± T`, and `arcClosedOrbitParam` is `V.flow p` composed with that extension.

Everything below `arcClosedOrbitParam` is elementary once-dimensional
monotonicity; nothing about frames, charts or Morse theory enters.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-- The midpoint of the unit interval. -/
def halfI : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem halfI_coe : ((halfI : I) : ℝ) = 1 / 2 := rfl

/-- Doubling map of the unit interval, clamped at `1`. -/
def doubleClampI : C(I, I) where
  toFun u := ⟨min (2 * (u : ℝ)) 1,
    ⟨le_min (by linarith [u.2.1]) zero_le_one, min_le_right _ _⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).min continuous_const

@[simp] theorem doubleClampI_coe (u : I) :
    ((doubleClampI u : I) : ℝ) = min (2 * (u : ℝ)) 1 := rfl

/-- The compression of the unit interval onto its first half. -/
def halfPoint (q : I) : I := Set.Icc.convexComb 0 halfI q

@[simp] theorem halfPoint_coe (q : I) : ((halfPoint q : I) : ℝ) = (q : ℝ) / 2 := by
  show (1 - (q : ℝ)) * ((0 : I) : ℝ) + (q : ℝ) * ((halfI : I) : ℝ) = (q : ℝ) / 2
  norm_num
  ring

theorem halfPoint_eq_convexComb (q : I) :
    Set.Icc.convexComb (0 : I) halfI q = halfPoint q := rfl

@[simp] theorem doubleClampI_halfPoint (q : I) : doubleClampI (halfPoint q) = q := by
  apply Subtype.ext
  rw [doubleClampI_coe, halfPoint_coe]
  rw [show 2 * ((q : ℝ) / 2) = (q : ℝ) by ring]
  exact min_eq_left q.2.2

@[simp] theorem doubleClampI_zero : doubleClampI 0 = 0 := by
  apply Subtype.ext
  rw [doubleClampI_coe]
  norm_num

@[simp] theorem doubleClampI_one : doubleClampI 1 = 1 := by
  apply Subtype.ext
  rw [doubleClampI_coe]
  norm_num

theorem doubleClampI_mono {u v : I} (huv : u ≤ v) : doubleClampI u ≤ doubleClampI v := by
  rw [← Subtype.coe_le_coe] at huv ⊢
  rw [doubleClampI_coe, doubleClampI_coe]
  exact min_le_min (by linarith) le_rfl

/-- Gluing a real function on the first half of the interval to a linear ramp
on the second half. -/
def doubleClampCombine (f : C(I, ℝ)) (c : ℝ) : C(I, ℝ) where
  toFun u := f (doubleClampI u) + c * max (2 * (u : ℝ) - 1) 0
  continuous_toFun := by
    apply Continuous.add
    · exact f.continuous.comp doubleClampI.continuous
    · exact continuous_const.mul
        (((continuous_const.mul continuous_subtype_val).sub
          continuous_const).max continuous_const)

@[simp] theorem doubleClampCombine_apply (f : C(I, ℝ)) (c : ℝ) (u : I) :
    doubleClampCombine f c u =
      f (doubleClampI u) + c * max (2 * (u : ℝ) - 1) 0 := rfl

@[simp] theorem doubleClampCombine_halfPoint (f : C(I, ℝ)) (c : ℝ) (q : I) :
    doubleClampCombine f c (halfPoint q) = f q := by
  rw [doubleClampCombine_apply, doubleClampI_halfPoint, halfPoint_coe,
    show 2 * ((q : ℝ) / 2) - 1 = (q : ℝ) - 1 by ring,
    max_eq_right (by linarith [q.2.2])]
  ring

@[simp] theorem doubleClampCombine_zero (f : C(I, ℝ)) (c : ℝ) :
    doubleClampCombine f c 0 = f 0 := by
  rw [doubleClampCombine_apply, doubleClampI_zero]
  norm_num

@[simp] theorem doubleClampCombine_one (f : C(I, ℝ)) (c : ℝ) :
    doubleClampCombine f c 1 = f 1 + c := by
  rw [doubleClampCombine_apply, doubleClampI_one]
  norm_num

theorem strictMono_doubleClampCombine {f : C(I, ℝ)} (hf : StrictMono f)
    {c : ℝ} (hc : 0 < c) : StrictMono (doubleClampCombine f c) := by
  intro u v huv
  have hlt : (u : ℝ) < (v : ℝ) := huv
  have hramp : max (2 * (u : ℝ) - 1) 0 ≤ max (2 * (v : ℝ) - 1) 0 :=
    max_le_max (by linarith) le_rfl
  have hdbl : doubleClampI u ≤ doubleClampI v := doubleClampI_mono huv.le
  rw [doubleClampCombine_apply, doubleClampCombine_apply]
  rcases lt_or_ge (u : ℝ) (1 / 2) with hu | hu
  · have hstrict : doubleClampI u < doubleClampI v := by
      rw [← Subtype.coe_lt_coe, doubleClampI_coe, doubleClampI_coe]
      have h1 : min (2 * (u : ℝ)) 1 = 2 * (u : ℝ) := min_eq_left (by linarith)
      rw [h1]
      rcases le_or_gt (2 * (v : ℝ)) 1 with hv | hv
      · rw [min_eq_left hv]; linarith
      · rw [min_eq_right hv.le]; linarith
    have := hf hstrict
    have hmul : c * max (2 * (u : ℝ) - 1) 0 ≤ c * max (2 * (v : ℝ) - 1) 0 :=
      mul_le_mul_of_nonneg_left hramp hc.le
    linarith
  · have hv : 1 / 2 < (v : ℝ) := by linarith
    have hmu : max (2 * (u : ℝ) - 1) 0 = 2 * (u : ℝ) - 1 :=
      max_eq_left (by linarith)
    have hmv : max (2 * (v : ℝ) - 1) 0 = 2 * (v : ℝ) - 1 :=
      max_eq_left (by linarith)
    have hstrict : c * max (2 * (u : ℝ) - 1) 0 < c * max (2 * (v : ℝ) - 1) 0 := by
      rw [hmu, hmv]
      exact mul_lt_mul_of_pos_left (by linarith) hc
    have := hf.monotone hdbl
    linarith

theorem strictAnti_doubleClampCombine {f : C(I, ℝ)} (hf : StrictAnti f)
    {c : ℝ} (hc : c < 0) : StrictAnti (doubleClampCombine f c) := by
  intro u v huv
  have hlt : (u : ℝ) < (v : ℝ) := huv
  have hramp : max (2 * (u : ℝ) - 1) 0 ≤ max (2 * (v : ℝ) - 1) 0 :=
    max_le_max (by linarith) le_rfl
  have hdbl : doubleClampI u ≤ doubleClampI v := doubleClampI_mono huv.le
  rw [doubleClampCombine_apply, doubleClampCombine_apply]
  rcases lt_or_ge (u : ℝ) (1 / 2) with hu | hu
  · have hstrict : doubleClampI u < doubleClampI v := by
      rw [← Subtype.coe_lt_coe, doubleClampI_coe, doubleClampI_coe]
      have h1 : min (2 * (u : ℝ)) 1 = 2 * (u : ℝ) := min_eq_left (by linarith)
      rw [h1]
      rcases le_or_gt (2 * (v : ℝ)) 1 with hv | hv
      · rw [min_eq_left hv]; linarith
      · rw [min_eq_right hv.le]; linarith
    have := hf hstrict
    have hmul : c * max (2 * (v : ℝ) - 1) 0 ≤ c * max (2 * (u : ℝ) - 1) 0 := by
      have := mul_le_mul_of_nonneg_left hramp (neg_nonneg.mpr hc.le)
      nlinarith
    linarith
  · have hv : 1 / 2 < (v : ℝ) := by linarith
    have hmu : max (2 * (u : ℝ) - 1) 0 = 2 * (u : ℝ) - 1 :=
      max_eq_left (by linarith)
    have hmv : max (2 * (v : ℝ) - 1) 0 = 2 * (v : ℝ) - 1 :=
      max_eq_left (by linarith)
    have hstrict : c * max (2 * (v : ℝ) - 1) 0 < c * max (2 * (u : ℝ) - 1) 0 := by
      rw [hmu, hmv]
      have : (2 : ℝ) * (u : ℝ) - 1 < 2 * (v : ℝ) - 1 := by linarith
      nlinarith
    have := hf.antitone hdbl
    linarith

/-! ## One-dimensional endpoint analysis of a strictly increasing period lift -/

theorem eq_cases_of_strictMono_period {T : ℝ} (hT : 0 < T) {Phi : I → ℝ}
    (hmono : StrictMono Phi) (h0 : Phi 0 = 0) (h1 : Phi 1 = T)
    {u v : I} {k : ℤ} (hk : Phi u - Phi v = (k : ℝ) * T) :
    u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  have hu0 : 0 ≤ Phi u := by rw [← h0]; exact hmono.monotone u.2.1
  have hu1 : Phi u ≤ T := by rw [← h1]; exact hmono.monotone u.2.2
  have hv0 : 0 ≤ Phi v := by rw [← h0]; exact hmono.monotone v.2.1
  have hv1 : Phi v ≤ T := by rw [← h1]; exact hmono.monotone v.2.2
  have hkle : (k : ℝ) ≤ 1 := by nlinarith
  have hkge : (-1 : ℝ) ≤ (k : ℝ) := by nlinarith
  have hkle' : k ≤ 1 := by exact_mod_cast hkle
  have hkge' : (-1 : ℤ) ≤ k := by exact_mod_cast hkge
  interval_cases k
  · -- k = -1
    right; left
    have hPu : Phi u = 0 := by push_cast at hk; linarith
    have hPv : Phi v = T := by push_cast at hk; linarith
    exact ⟨hmono.injective (by rw [hPu, h0]), hmono.injective (by rw [hPv, h1])⟩
  · -- k = 0
    left
    apply hmono.injective
    push_cast at hk
    linarith
  · -- k = 1
    right; right
    have hPu : Phi u = T := by push_cast at hk; linarith
    have hPv : Phi v = 0 := by push_cast at hk; linarith
    exact ⟨hmono.injective (by rw [hPu, h1]), hmono.injective (by rw [hPv, h0])⟩

namespace TamedField

variable {n : ℕ} {X : FramedLevelSet n} (V : TamedField X)

/-! ## The period circle, read additively -/

theorem coe_orbitCircleHomeomorph_add
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber)
    (c : AddCircle (V.fundamentalPeriod hp)) (t : ℝ) :
    ((V.orbitCircleHomeomorph hp
          (c + (t : AddCircle (V.fundamentalPeriod hp))) :
        ↥(V.orbit p)) : EuclideanSpace ℝ (Fin (n + 1))) =
      V.flow ((V.orbitCircleHomeomorph hp c : ↥(V.orbit p)) :
        EuclideanSpace ℝ (Fin (n + 1))) t := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective c
  have h1 : ((s : AddCircle (V.fundamentalPeriod hp)) +
      (t : AddCircle (V.fundamentalPeriod hp))) =
      ((s + t : ℝ) : AddCircle (V.fundamentalPeriod hp)) := rfl
  rw [h1, V.orbitCircleHomeomorph_coe, V.orbitCircleHomeomorph_coe,
    congrFun (V.flow_shift p s) t]

/-! ## The phase of an embedded orbit arc -/

variable (psi : C(I, EuclideanSpace ℝ (Fin (n + 1))))

/-- The intrinsic phase of an arc lying in the orbit of its own starting
point. -/
def arcPhase (hp : psi 0 ∈ X.fiber) (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) :
    C(I, AddCircle (V.fundamentalPeriod hp)) where
  toFun u := (V.orbitCircleHomeomorph hp).symm ⟨psi u, hmem u⟩
  continuous_toFun :=
    (V.orbitCircleHomeomorph hp).symm.continuous.comp
      (Continuous.subtype_mk psi.continuous hmem)

theorem orbitCircleHomeomorph_arcPhase (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (u : I) :
    ((V.orbitCircleHomeomorph hp (V.arcPhase psi hp hmem u) :
        ↥(V.orbit (psi 0))) : EuclideanSpace ℝ (Fin (n + 1))) = psi u :=
  congrArg Subtype.val ((V.orbitCircleHomeomorph hp).apply_symm_apply _)

theorem arcPhase_zero (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) :
    V.arcPhase psi hp hmem 0 = ((0 : ℝ) : AddCircle (V.fundamentalPeriod hp)) := by
  apply (V.orbitCircleHomeomorph hp).injective
  apply Subtype.ext
  rw [V.orbitCircleHomeomorph_arcPhase psi hp hmem 0, V.orbitCircleHomeomorph_coe,
    V.flow_zero]

/-- The canonical real lift of the arc phase, anchored at `0`. -/
def arcLift (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) : C(I, ℝ) := by
  letI : Fact (0 < V.fundamentalPeriod hp) := ⟨V.fundamentalPeriod_pos hp⟩
  exact (AddCircle.isCoveringMap_coe (V.fundamentalPeriod hp)).liftPath
    (V.arcPhase psi hp hmem) 0 (V.arcPhase_zero psi hp hmem)

@[simp] theorem arcLift_zero (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) :
    V.arcLift psi hp hmem 0 = 0 := by
  unfold arcLift
  apply IsCoveringMap.liftPath_zero

theorem arcLift_coe (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (u : I) :
    ((V.arcLift psi hp hmem u : ℝ) : AddCircle (V.fundamentalPeriod hp)) =
      V.arcPhase psi hp hmem u := by
  letI : Fact (0 < V.fundamentalPeriod hp) := ⟨V.fundamentalPeriod_pos hp⟩
  have h := congrFun
    ((AddCircle.isCoveringMap_coe (V.fundamentalPeriod hp)).liftPath_lifts
      (V.arcPhase psi hp hmem) 0 (V.arcPhase_zero psi hp hmem)) u
  simpa [arcLift] using h

/-- **The arc is the flow along its own lift.** -/
theorem arc_eq_flow_arcLift (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (u : I) :
    V.flow (psi 0) (V.arcLift psi hp hmem u) = psi u := by
  rw [← V.orbitCircleHomeomorph_coe hp (V.arcLift psi hp hmem u),
    V.arcLift_coe psi hp hmem u]
  exact V.orbitCircleHomeomorph_arcPhase psi hp hmem u

theorem arcLift_injective (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) :
    Injective (V.arcLift psi hp hmem) := by
  intro u v huv
  apply hinj
  rw [← V.arc_eq_flow_arcLift psi hp hmem u, ← V.arc_eq_flow_arcLift psi hp hmem v,
    huv]

theorem arcLift_strictMono_or_strictAnti (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) :
    StrictMono (V.arcLift psi hp hmem) ∨ StrictAnti (V.arcLift psi hp hmem) :=
  (V.arcLift psi hp hmem).continuous.strictMono_of_inj_boundedOrder'
    (V.arcLift_injective psi hp hmem hinj)

/-- The total phase increment of an embedded arc is strictly less than one
whole period in absolute value. -/
theorem abs_arcLift_one_lt (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) :
    |V.arcLift psi hp hmem 1| < V.fundamentalPeriod hp := by
  set T := V.fundamentalPeriod hp with hT
  have hTpos : 0 < T := V.fundamentalPeriod_pos hp
  by_contra hcon
  push_neg at hcon
  -- some parameter has lift exactly `T` or `-T`
  have hcont : Continuous (V.arcLift psi hp hmem) := (V.arcLift psi hp hmem).continuous
  have hzero : V.arcLift psi hp hmem 0 = 0 := V.arcLift_zero psi hp hmem
  have hkey : ∃ w : I, V.arcLift psi hp hmem w = T ∨
      V.arcLift psi hp hmem w = -T := by
    rcases le_or_gt 0 (V.arcLift psi hp hmem 1) with hpos | hneg
    · have hge : T ≤ V.arcLift psi hp hmem 1 := by
        rwa [abs_of_nonneg hpos] at hcon
      have hmem' : T ∈ Icc (V.arcLift psi hp hmem 0) (V.arcLift psi hp hmem 1) := by
        rw [hzero]; exact ⟨hTpos.le, hge⟩
      obtain ⟨w, -, hw⟩ := intermediate_value_Icc (a := (0 : I)) (b := (1 : I))
        (by exact zero_le_one) (Continuous.continuousOn hcont) hmem'
      exact ⟨w, Or.inl hw⟩
    · have hge : T ≤ -V.arcLift psi hp hmem 1 := by
        rwa [abs_of_neg hneg] at hcon
      have hmem' : -T ∈ Icc (V.arcLift psi hp hmem 1) (V.arcLift psi hp hmem 0) := by
        rw [hzero]; constructor <;> linarith
      obtain ⟨w, -, hw⟩ := intermediate_value_Icc' (a := (0 : I)) (b := (1 : I))
        (by exact zero_le_one) (Continuous.continuousOn hcont) hmem'
      exact ⟨w, Or.inr hw⟩
  obtain ⟨w, hw⟩ := hkey
  have hzcoe : ((0 : ℝ) : AddCircle T) = 0 := by
    exact (AddCircle.coe_eq_zero_iff T).mpr ⟨0, by simp⟩
  have hphase : V.arcPhase psi hp hmem w = V.arcPhase psi hp hmem 0 := by
    rw [← V.arcLift_coe psi hp hmem w, ← V.arcLift_coe psi hp hmem 0, hzero, hzcoe]
    rcases hw with hw | hw
    · rw [hw]
      exact (AddCircle.coe_eq_zero_iff T).mpr ⟨1, by simp⟩
    · rw [hw]
      exact (AddCircle.coe_eq_zero_iff T).mpr ⟨-1, by simp⟩
  have hpsi : psi w = psi 0 := by
    have h1 := V.orbitCircleHomeomorph_arcPhase psi hp hmem w
    have h2 := V.orbitCircleHomeomorph_arcPhase psi hp hmem 0
    rw [hphase] at h1
    exact h1.symm.trans h2
  have hw0 : w = 0 := hinj hpsi
  rw [hw0, hzero] at hw
  rcases hw with hw | hw
  · linarith
  · linarith

/-! ## Closing an embedded arc into a once-around loop -/

/-- The residual flow time which closes an embedded orbit arc into a full
period. -/
def arcCloseTime (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) : ℝ :=
  (if 0 < V.arcLift psi hp hmem 1 then V.fundamentalPeriod hp
    else -V.fundamentalPeriod hp) - V.arcLift psi hp hmem 1

/-- The full phase lift of the closed-up loop: the arc lift on the first half
of the interval, linear on the second. -/
def arcLoopLift (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) : C(I, ℝ) :=
  doubleClampCombine (V.arcLift psi hp hmem) (V.arcCloseTime psi hp hmem)

@[simp] theorem arcLoopLift_zero (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) :
    V.arcLoopLift psi hp hmem 0 = 0 := by
  rw [arcLoopLift, doubleClampCombine_zero, V.arcLift_zero]

@[simp] theorem arcLoopLift_halfPoint (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (q : I) :
    V.arcLoopLift psi hp hmem (halfPoint q) = V.arcLift psi hp hmem q := by
  rw [arcLoopLift, doubleClampCombine_halfPoint]

theorem arcLoopLift_one (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) :
    V.arcLoopLift psi hp hmem 1 =
      if 0 < V.arcLift psi hp hmem 1 then V.fundamentalPeriod hp
        else -V.fundamentalPeriod hp := by
  rw [arcLoopLift, doubleClampCombine_one, arcCloseTime]
  split <;> ring

theorem arcLift_one_ne_zero (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) :
    V.arcLift psi hp hmem 1 ≠ 0 := by
  intro h
  have h0 : V.arcLift psi hp hmem 1 = V.arcLift psi hp hmem 0 := by
    rw [h, V.arcLift_zero]
  have := V.arcLift_injective psi hp hmem hinj h0
  exact one_ne_zero this

/-- The closed-up phase lift increases from `0` to the fundamental period, or
decreases from `0` to its negative. -/
theorem arcLoopLift_strictMono_or_strictAnti (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) :
    (StrictMono (V.arcLoopLift psi hp hmem) ∧
        V.arcLoopLift psi hp hmem 1 = V.fundamentalPeriod hp) ∨
      (StrictAnti (V.arcLoopLift psi hp hmem) ∧
        V.arcLoopLift psi hp hmem 1 = -V.fundamentalPeriod hp) := by
  have habs := V.abs_arcLift_one_lt psi hp hmem hinj
  have hne := V.arcLift_one_ne_zero psi hp hmem hinj
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right
    have hanti : StrictAnti (V.arcLift psi hp hmem) := by
      rcases V.arcLift_strictMono_or_strictAnti psi hp hmem hinj with h | h
      · exfalso
        have := h (show (0 : I) < 1 by exact zero_lt_one)
        rw [V.arcLift_zero] at this
        linarith
      · exact h
    have hcpos : V.arcCloseTime psi hp hmem < 0 := by
      rw [arcCloseTime, ite_eq_right (by linarith)]
      have := abs_lt.mp habs
      linarith [this.1]
    refine ⟨strictAnti_doubleClampCombine hanti hcpos, ?_⟩
    rw [V.arcLoopLift_one psi hp hmem, ite_eq_right (by linarith)]
  · left
    have hmono : StrictMono (V.arcLift psi hp hmem) := by
      rcases V.arcLift_strictMono_or_strictAnti psi hp hmem hinj with h | h
      · exact h
      · exfalso
        have := h (show (0 : I) < 1 by exact zero_lt_one)
        rw [V.arcLift_zero] at this
        linarith
    have hcpos : 0 < V.arcCloseTime psi hp hmem := by
      rw [arcCloseTime, ite_eq_left hpos]
      have := abs_lt.mp habs
      linarith [this.2]
    refine ⟨strictMono_doubleClampCombine hmono hcpos, ?_⟩
    rw [V.arcLoopLift_one psi hp hmem, ite_eq_left hpos]

/-! ## The once-around parametrization built from an embedded arc -/

/-- The once-around curve determined by an embedded orbit arc. -/
def arcLoopCurve (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) :
    C(I, EuclideanSpace ℝ (Fin (n + 1))) where
  toFun u := V.flow (psi 0) (V.arcLoopLift psi hp hmem u)
  continuous_toFun :=
    (V.continuous_flow (psi 0)).comp (V.arcLoopLift psi hp hmem).continuous

@[simp] theorem arcLoopCurve_apply (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (u : I) :
    V.arcLoopCurve psi hp hmem u =
      V.flow (psi 0) (V.arcLoopLift psi hp hmem u) := rfl

theorem arcLoopCurve_halfPoint (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (q : I) :
    V.arcLoopCurve psi hp hmem (halfPoint q) = psi q := by
  rw [arcLoopCurve_apply, V.arcLoopLift_halfPoint psi hp hmem q,
    V.arc_eq_flow_arcLift psi hp hmem q]

theorem arcLoopCurve_zero (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) :
    V.arcLoopCurve psi hp hmem 0 = psi 0 := by
  rw [arcLoopCurve_apply, V.arcLoopLift_zero psi hp hmem, V.flow_zero]

theorem arcLoopCurve_closed (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) :
    V.arcLoopCurve psi hp hmem 0 = V.arcLoopCurve psi hp hmem 1 := by
  have hper := V.fundamentalPeriod_periodic hp
  rw [arcLoopCurve_apply, arcLoopCurve_apply, V.arcLoopLift_zero psi hp hmem]
  rcases V.arcLoopLift_strictMono_or_strictAnti psi hp hmem hinj with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]
    have := hper 0
    rw [zero_add] at this
    rw [this]
  · rw [h]
    have := hper (-V.fundamentalPeriod hp)
    rw [neg_add_cancel] at this
    rw [← this]

/-- **The once-around parametrization built from an embedded orbit arc.**  Its
curve restricted to the first half of the interval is the given arc. -/
def arcClosedOrbitParam (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) :
    SimpleClosedOrbitParam X V where
  p := psi 0
  hp := hp
  curve := V.arcLoopCurve psi hp hmem
  curve_zero := V.arcLoopCurve_zero psi hp hmem
  curve_closed := V.arcLoopCurve_closed psi hp hmem hinj
  curve_mem_orbit := fun u => ⟨_, rfl⟩
  curve_eq_cases := by
    intro u v huv
    have hT : 0 < V.fundamentalPeriod hp := V.fundamentalPeriod_pos hp
    have hflow : V.flow (psi 0) (V.arcLoopLift psi hp hmem u) =
        V.flow (psi 0) (V.arcLoopLift psi hp hmem v) := huv
    have hcoe : ((V.arcLoopLift psi hp hmem u : ℝ) :
        AddCircle (V.fundamentalPeriod hp)) =
        ((V.arcLoopLift psi hp hmem v : ℝ) :
          AddCircle (V.fundamentalPeriod hp)) := by
      apply (V.orbitCircleHomeomorph hp).injective
      apply Subtype.ext
      rw [V.orbitCircleHomeomorph_coe, V.orbitCircleHomeomorph_coe]
      exact hflow
    have hsub : ((V.arcLoopLift psi hp hmem u - V.arcLoopLift psi hp hmem v : ℝ) :
        AddCircle (V.fundamentalPeriod hp)) = 0 := by
      show ((V.arcLoopLift psi hp hmem u : ℝ) :
          AddCircle (V.fundamentalPeriod hp)) -
        ((V.arcLoopLift psi hp hmem v : ℝ) :
          AddCircle (V.fundamentalPeriod hp)) = 0
      rw [hcoe, sub_self]
    obtain ⟨k, hkk⟩ := (AddCircle.coe_eq_zero_iff (V.fundamentalPeriod hp)).mp hsub
    have hk : V.arcLoopLift psi hp hmem u - V.arcLoopLift psi hp hmem v =
        (k : ℝ) * V.fundamentalPeriod hp := by
      rw [← hkk]
      simp [zsmul_eq_mul]
    rcases V.arcLoopLift_strictMono_or_strictAnti psi hp hmem hinj with
      ⟨hmono, hone⟩ | ⟨hanti, hone⟩
    · exact eq_cases_of_strictMono_period hT hmono
        (V.arcLoopLift_zero psi hp hmem) hone hk
    · have hmono' : StrictMono (fun w : I => -(V.arcLoopLift psi hp hmem w)) := by
        intro a b hab
        exact neg_lt_neg (hanti hab)
      have hk' : (fun w : I => -(V.arcLoopLift psi hp hmem w)) u -
          (fun w : I => -(V.arcLoopLift psi hp hmem w)) v =
          ((-k : ℤ) : ℝ) * V.fundamentalPeriod hp := by
        show -(V.arcLoopLift psi hp hmem u) - -(V.arcLoopLift psi hp hmem v) = _
        push_cast
        linarith
      refine eq_cases_of_strictMono_period hT hmono' ?_ ?_ hk'
      · show -(V.arcLoopLift psi hp hmem 0) = 0
        rw [V.arcLoopLift_zero psi hp hmem, neg_zero]
      · show -(V.arcLoopLift psi hp hmem 1) = V.fundamentalPeriod hp
        rw [hone, neg_neg]

@[simp] theorem arcClosedOrbitParam_p (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) :
    (V.arcClosedOrbitParam psi hp hmem hinj).p = psi 0 := rfl

/-- **The prescribed arc is the affine subarc between the cut parameters `0`
and `1/2`.**  This is exactly the identity demanded by the `coreArc` fields of
`SaddleFlowBandMarking`. -/
theorem arcClosedOrbitParam_curve_convexComb (hp : psi 0 ∈ X.fiber)
    (hmem : ∀ u : I, psi u ∈ V.orbit (psi 0)) (hinj : Injective psi) (q : I) :
    (V.arcClosedOrbitParam psi hp hmem hinj).curve
        (Set.Icc.convexComb (0 : I) halfI q) = psi q :=
  V.arcLoopCurve_halfPoint psi hp hmem q

end TamedField

/-! ## Flow transport of an after-orbit subarc -/

section Transport

variable {n : ℕ} {C : LevelCobordismData n}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {tafter : ℝ} {hafter : sliceRegular C.G tafter}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}

theorem sliceAmbientSubarc_mem_fiber
    (P : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C tafter hafter) Vafter)
    (c₀ c₁ : I) (q : I) : P.sliceAmbientSubarc c₀ c₁ q ∈ C.fiber := by
  have hmem := Vafter.orbit_subset_fiber P.hp
    (P.curve_mem_orbit (Set.Icc.convexComb c₀ c₁ q))
  rw [SlabTamedField.sliceFLSAt_fiber] at hmem
  exact hmem

/-- The spatial arc obtained by flowing an after-orbit subarc across the
critical slab. -/
def transportedSubarc (R : CompactTimeTamedField C K)
    (P : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C tafter hafter) Vafter)
    (c₀ c₁ : I) (d : ℝ) : C(I, EuclideanSpace ℝ (Fin (n + 1))) where
  toFun q := spacePart (R.base.flow (P.sliceAmbientSubarc c₀ c₁ q) d)
  continuous_toFun :=
    continuous_spacePart.comp (R.flowShift (P.sliceAmbientSubarc c₀ c₁) d).continuous

@[simp] theorem transportedSubarc_apply (R : CompactTimeTamedField C K)
    (P : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C tafter hafter) Vafter)
    (c₀ c₁ : I) (d : ℝ) (q : I) :
    transportedSubarc R P c₀ c₁ d q =
      spacePart (R.base.flow
        (cobSpaceTime (P.curve (Set.Icc.convexComb c₀ c₁ q)) tafter) d) := rfl

theorem cobSpaceTime_transportedSubarc (R : CompactTimeTamedField C K)
    (P : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C tafter hafter) Vafter)
    (c₀ c₁ : I) (d : ℝ) {tbefore : ℝ} (q : I)
    (htime : tcoord (R.base.flow (P.sliceAmbientSubarc c₀ c₁ q) d) = tbefore) :
    cobSpaceTime (transportedSubarc R P c₀ c₁ d q) tbefore =
      R.base.flow (P.sliceAmbientSubarc c₀ c₁ q) d := by
  rw [← htime]
  exact spaceTime_spacePart _

theorem transportedSubarc_mem_fiber (R : CompactTimeTamedField C K)
    (P : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C tafter hafter) Vafter)
    (c₀ c₁ : I) (d : ℝ) {tbefore : ℝ} (hbefore : sliceRegular C.G tbefore) (q : I)
    (htime : tcoord (R.base.flow (P.sliceAmbientSubarc c₀ c₁ q) d) = tbefore) :
    transportedSubarc R P c₀ c₁ d q ∈
      (SlabTamedField.sliceFLSAt C tbefore hbefore).fiber := by
  rw [SlabTamedField.sliceFLSAt_fiber]
  show C.G (cobSpaceTime (transportedSubarc R P c₀ c₁ d q) tbefore) = 0
  rw [cobSpaceTime_transportedSubarc R P c₀ c₁ d q htime]
  exact R.base.flow_mem_fiber (sliceAmbientSubarc_mem_fiber P c₀ c₁ q) d

theorem flow_back (R : CompactTimeTamedField C K)
    (y : EuclideanSpace ℝ (Fin (n + 2))) (d : ℝ) :
    R.base.flow (R.base.flow y d) (-d) = y := by
  rw [congrFun (R.base.flow_shift y d) (-d), add_neg_cancel, R.base.flow_zero]

theorem injective_transportedSubarc (R : CompactTimeTamedField C K)
    (P : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C tafter hafter) Vafter)
    (c₀ c₁ : I) (d : ℝ) {tbefore : ℝ}
    (htime : ∀ q : I,
      tcoord (R.base.flow (P.sliceAmbientSubarc c₀ c₁ q) d) = tbefore)
    (hcurve : Function.Injective
      (fun q : I => P.curve (Set.Icc.convexComb c₀ c₁ q))) :
    Function.Injective (transportedSubarc R P c₀ c₁ d) := by
  intro q q' hqq'
  apply hcurve
  have h1 : R.base.flow (P.sliceAmbientSubarc c₀ c₁ q) d =
      R.base.flow (P.sliceAmbientSubarc c₀ c₁ q') d := by
    rw [← cobSpaceTime_transportedSubarc R P c₀ c₁ d q (htime q),
      ← cobSpaceTime_transportedSubarc R P c₀ c₁ d q' (htime q'), hqq']
  have h2 : P.sliceAmbientSubarc c₀ c₁ q = P.sliceAmbientSubarc c₀ c₁ q' := by
    rw [← flow_back R (P.sliceAmbientSubarc c₀ c₁ q) d, h1, flow_back]
  have h3 := congrArg spacePart h2
  show P.curve (Set.Icc.convexComb c₀ c₁ q) = P.curve (Set.Icc.convexComb c₀ c₁ q')
  simpa [SimpleClosedOrbitParam.sliceAmbientSubarc_apply] using h3

end Transport

section SubarcInjectivity

variable {n : ℕ} {X : FramedLevelSet n} {V : TamedField X}

theorem injective_convexComb {c₀ c₁ : I} (h01 : c₀ ≠ c₁) :
    Function.Injective (fun q : I => Set.Icc.convexComb c₀ c₁ q) := by
  intro q q' h
  have hc : (1 - (q : ℝ)) * (c₀ : ℝ) + (q : ℝ) * (c₁ : ℝ) =
      (1 - (q' : ℝ)) * (c₀ : ℝ) + (q' : ℝ) * (c₁ : ℝ) :=
    congrArg Subtype.val h
  have hne : (c₀ : ℝ) ≠ (c₁ : ℝ) := fun hcc => h01 (Subtype.ext hcc)
  apply Subtype.ext
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · nlinarith [hc, hlt]
  · nlinarith [hc, hlt]

theorem eq_zero_or_eq_zero_of_convexComb_eq_zero {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : (1 - q) * a + q * b = 0) : a = 0 ∨ b = 0 := by
  by_cases hane : a = 0
  · exact Or.inl hane
  · right
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hane)
    have hz1 : (1 - q) * a = 0 := by nlinarith
    have hz2 : q * b = 0 := by nlinarith
    have hq : q = 1 := by nlinarith
    rw [hq, one_mul] at hz2
    exact hz2

theorem eq_one_or_eq_one_of_convexComb_eq_one {a b : ℝ} (ha : a ≤ 1)
    (hb : b ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : (1 - q) * a + q * b = 1) : a = 1 ∨ b = 1 := by
  have h' : (1 - q) * (1 - a) + q * (1 - b) = 0 := by ring_nf; nlinarith [h]
  rcases eq_zero_or_eq_zero_of_convexComb_eq_zero (by linarith : (0:ℝ) ≤ 1 - a)
    (by linarith : (0:ℝ) ≤ 1 - b) hq0 hq1 h' with h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **A subarc of a once-around parametrization is embedded** as soon as its two
cut parameters are distinct and are not the two identified endpoints.  This is
the weakest condition that can possibly work: at the identified endpoints the
parametrization is by definition not injective. -/
theorem injective_curve_convexComb (P : SimpleClosedOrbitParam X V) {c₀ c₁ : I}
    (hne : c₀ ≠ c₁) (h01 : ¬(c₀ = 0 ∧ c₁ = 1)) (h10 : ¬(c₀ = 1 ∧ c₁ = 0)) :
    Function.Injective (fun q : I => P.curve (Set.Icc.convexComb c₀ c₁ q)) := by
  have hends : ∀ q q' : I, Set.Icc.convexComb c₀ c₁ q = 0 →
      Set.Icc.convexComb c₀ c₁ q' = 1 → False := by
    intro q q' hq hq'
    have hz : (1 - (q : ℝ)) * (c₀ : ℝ) + (q : ℝ) * (c₁ : ℝ) = 0 :=
      congrArg Subtype.val hq
    have ho : (1 - (q' : ℝ)) * (c₀ : ℝ) + (q' : ℝ) * (c₁ : ℝ) = 1 :=
      congrArg Subtype.val hq'
    have hzz := eq_zero_or_eq_zero_of_convexComb_eq_zero c₀.2.1 c₁.2.1
      q.2.1 q.2.2 hz
    have hoo := eq_one_or_eq_one_of_convexComb_eq_one c₀.2.2 c₁.2.2
      q'.2.1 q'.2.2 ho
    rcases hzz with h0 | h0 <;> rcases hoo with h1 | h1
    · rw [h0] at h1; norm_num at h1
    · exact h01 ⟨Subtype.ext h0, Subtype.ext h1⟩
    · exact h10 ⟨Subtype.ext h1, Subtype.ext h0⟩
    · rw [h0] at h1; norm_num at h1
  intro q q' h
  rcases P.curve_eq_cases h with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact injective_convexComb hne heq
  · exact absurd (hends q q' ha hb) not_false
  · exact absurd (hends q' q hb ha) not_false

end SubarcInjectivity

/-! ## The saddle flow band marking with freely constructed before orbits -/

namespace SaddleFlowBandMarking

variable {n : ℕ} {C : LevelCobordismData n}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The saddle band marking built from the after side alone.**

The two `before` parametrizations are not prescribed: they are *constructed*
from the two critical-slab flow images of the marked after subarcs by
`TamedField.arcClosedOrbitParam`, with cut parameters `0` and `1/2`.  Both
`coreArc` transport identities then hold by construction, so the remaining
input is purely geometric:

* the two backward flow images of the after subarcs lie in the compact core;
* the compact core sits at the time which the `before` flow time reaches;
* the two transported arcs are embedded;
* the two transported arcs meet the prescribed before-orbit components.

No affine reparametrization identity between intrinsic parametrizations is
demanded anywhere. -/
def ofAfterArcsFreeBefore
    (dbefore dafter : ℝ)
    (dbefore_safe : |dbefore| ≤ R.safeTime)
    (dafter_safe : |dafter| ≤ R.safeTime)
    (afterParam : SimpleClosedOrbitParam
      (SlabTamedField.sliceFLSAt C tafter hafter) Vafter)
    (afterParam_orbit : Vafter.orbitPoint Ohat ∈ Vafter.orbit afterParam.p)
    (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
    (mem₁ : ∀ q : I,
      R.base.flow (afterParam.sliceAmbientSubarc afterCut₀ afterCut₁ q)
        (-dafter) ∈ K)
    (mem₂ : ∀ q : I,
      R.base.flow (afterParam.sliceAmbientSubarc afterCut₂ afterCut₃ q)
        (-dafter) ∈ K)
    (hKtime : ∀ x ∈ K, tcoord x + dbefore = tbefore)
    (hcurve₁ : Function.Injective
      (fun q : I => afterParam.curve (Set.Icc.convexComb afterCut₀ afterCut₁ q)))
    (hcurve₂ : Function.Injective
      (fun q : I => afterParam.curve (Set.Icc.convexComb afterCut₂ afterCut₃ q)))
    (horb₁ : Vbefore.orbitPoint O₁ ∈ Vbefore.orbit
      (transportedSubarc R afterParam afterCut₀ afterCut₁ (dbefore - dafter) 0))
    (horb₂ : Vbefore.orbitPoint O₂ ∈ Vbefore.orbit
      (transportedSubarc R afterParam afterCut₂ afterCut₃ (dbefore - dafter) 0)) :
    SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat := by
  -- the two flow times compose
  have hcomp : ∀ (y : EuclideanSpace ℝ (Fin (n + 2))),
      R.base.flow (R.base.flow y (-dafter)) dbefore =
        R.base.flow y (dbefore - dafter) := by
    intro y
    rw [congrFun (R.base.flow_shift y (-dafter)) dbefore]
    congr 1
    ring
  have htime₁ : ∀ q : I,
      tcoord (R.base.flow (afterParam.sliceAmbientSubarc afterCut₀ afterCut₁ q)
        (dbefore - dafter)) = tbefore := by
    intro q
    rw [← hcomp, R.tcoord_flow (mem₁ q) dbefore_safe]
    exact hKtime _ (mem₁ q)
  have htime₂ : ∀ q : I,
      tcoord (R.base.flow (afterParam.sliceAmbientSubarc afterCut₂ afterCut₃ q)
        (dbefore - dafter)) = tbefore := by
    intro q
    rw [← hcomp, R.tcoord_flow (mem₂ q) dbefore_safe]
    exact hKtime _ (mem₂ q)
  have hfib₁ : ∀ q : I,
      transportedSubarc R afterParam afterCut₀ afterCut₁ (dbefore - dafter) q ∈
        (SlabTamedField.sliceFLSAt C tbefore hbefore).fiber := fun q =>
    transportedSubarc_mem_fiber R afterParam afterCut₀ afterCut₁ _ hbefore q
      (htime₁ q)
  have hfib₂ : ∀ q : I,
      transportedSubarc R afterParam afterCut₂ afterCut₃ (dbefore - dafter) q ∈
        (SlabTamedField.sliceFLSAt C tbefore hbefore).fiber := fun q =>
    transportedSubarc_mem_fiber R afterParam afterCut₂ afterCut₃ _ hbefore q
      (htime₂ q)
  have hmemorb₁ : ∀ q : I,
      transportedSubarc R afterParam afterCut₀ afterCut₁ (dbefore - dafter) q ∈
        Vbefore.orbit
          (transportedSubarc R afterParam afterCut₀ afterCut₁
            (dbefore - dafter) 0) := fun q =>
    Vbefore.continuousMap_mem_orbit _ hfib₁ q
  have hmemorb₂ : ∀ q : I,
      transportedSubarc R afterParam afterCut₂ afterCut₃ (dbefore - dafter) q ∈
        Vbefore.orbit
          (transportedSubarc R afterParam afterCut₂ afterCut₃
            (dbefore - dafter) 0) := fun q =>
    Vbefore.continuousMap_mem_orbit _ hfib₂ q
  have hinj₁ : Function.Injective
      (transportedSubarc R afterParam afterCut₀ afterCut₁ (dbefore - dafter)) :=
    injective_transportedSubarc R afterParam afterCut₀ afterCut₁ _ htime₁ hcurve₁
  have hinj₂ : Function.Injective
      (transportedSubarc R afterParam afterCut₂ afterCut₃ (dbefore - dafter)) :=
    injective_transportedSubarc R afterParam afterCut₂ afterCut₃ _ htime₂ hcurve₂
  refine SaddleFlowBandMarking.ofAfterArcs dbefore dafter dbefore_safe dafter_safe
    afterParam afterParam_orbit
    (Vbefore.arcClosedOrbitParam
      (transportedSubarc R afterParam afterCut₀ afterCut₁ (dbefore - dafter))
      (hfib₁ 0) hmemorb₁ hinj₁)
    ?_
    (Vbefore.arcClosedOrbitParam
      (transportedSubarc R afterParam afterCut₂ afterCut₃ (dbefore - dafter))
      (hfib₂ 0) hmemorb₂ hinj₂)
    ?_
    afterCut₀ afterCut₁ afterCut₂ afterCut₃ 0 halfI 0 halfI
    ?_ ?_ ?_ ?_
  · exact horb₁
  · exact horb₂
  · intro q
    exact mem₁ q
  · intro q
    exact mem₂ q
  · intro q
    show R.base.flow (R.base.flow
        (afterParam.sliceAmbientSubarc afterCut₀ afterCut₁ q) (-dafter)) dbefore = _
    rw [hcomp,
      Vbefore.arcClosedOrbitParam_curve_convexComb
        (transportedSubarc R afterParam afterCut₀ afterCut₁ (dbefore - dafter))
        (hfib₁ 0) hmemorb₁ hinj₁ q]
    exact (cobSpaceTime_transportedSubarc R afterParam afterCut₀ afterCut₁
      (dbefore - dafter) q (htime₁ q)).symm
  · intro q
    show R.base.flow (R.base.flow
        (afterParam.sliceAmbientSubarc afterCut₂ afterCut₃ q) (-dafter)) dbefore = _
    rw [hcomp,
      Vbefore.arcClosedOrbitParam_curve_convexComb
        (transportedSubarc R afterParam afterCut₂ afterCut₃ (dbefore - dafter))
        (hfib₂ 0) hmemorb₂ hinj₂ q]
    exact (cobSpaceTime_transportedSubarc R afterParam afterCut₂ afterCut₃
      (dbefore - dafter) q (htime₂ q)).symm

end SaddleFlowBandMarking

end Submission
