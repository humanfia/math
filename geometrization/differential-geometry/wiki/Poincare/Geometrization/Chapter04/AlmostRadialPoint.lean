module

public import Poincare.Geometrization.Chapter04.HyperbolicFiniteDifference

@[expose] public section

/-!
# GC blueprint, Chapter 4: almost-radial points

This file formalizes AC20.  A near-minimizing rectifiable curve is
reparameterized to be Lipschitz, its first hit on a prescribed metric sphere
is constructed, and the two comparison-angle estimates are proved with the
hyperbolic cosine law.
-/

open Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

structure FirstSphereHit
    {X : Type*} [MetricSpace X] (x u : X) (t pathBound : ℝ) where
  point : X
  distance_eq : dist x point = t
  remaining_le : dist point u ≤ pathBound - t
  initialPath : Curve 0 1 X
  initialPath_continuous : Continuous initialPath
  initialPath_joins : initialPath.Joins x point
  initialPath_mem_closedBall : ∀ z, initialPath z ∈ Metric.closedBall x t

theorem cos_hyperbolicComparisonAngle
    {X : Type*} [PseudoMetricSpace X] {p x y : X}
    (hpx : 0 < dist p x) (hpy : 0 < dist p y) :
    Real.cos (hyperbolicComparisonAngle p x y) =
      hyperbolicComparisonCosine (dist p x) (dist p y) (dist x y) := by
  have hsum : dist x y ≤ dist p x + dist p y := by
    have h := dist_triangle x p y
    rw [dist_comm x p] at h
    exact h
  have hdiff : |dist p x - dist p y| ≤ dist x y := by
    rw [abs_le]
    constructor
    · have h := dist_triangle p x y
      linarith
    · have h := dist_triangle p y x
      rw [dist_comm y x] at h
      linarith
  rw [hyperbolicComparisonAngle]
  apply Real.cos_arccos
  · exact neg_one_le_hyperbolicComparisonCosine hpx hpy dist_nonneg hsum
  · exact hyperbolicComparisonCosine_le_one hpx hpy dist_nonneg hdiff

theorem one_add_hyperbolicComparisonCosine
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 + hyperbolicComparisonCosine a b c =
      (Real.cosh (a + b) - Real.cosh c) /
        (Real.sinh a * Real.sinh b) := by
  rw [hyperbolicComparisonCosine,
    ite_eq_right (by simp [ha.ne', hb.ne']), Real.cosh_add]
  field_simp [Real.sinh_ne_zero.mpr ha.ne',
    Real.sinh_ne_zero.mpr hb.ne']
  ring

theorem one_sub_hyperbolicComparisonCosine
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - hyperbolicComparisonCosine a b c =
      (Real.cosh c - Real.cosh (a - b)) /
        (Real.sinh a * Real.sinh b) := by
  rw [hyperbolicComparisonCosine,
    ite_eq_right (by simp [ha.ne', hb.ne']), Real.cosh_sub]
  field_simp [Real.sinh_ne_zero.mpr ha.ne',
    Real.sinh_ne_zero.mpr hb.ne']
  ring

theorem hyperbolicComparisonCosine_comm (a b c : ℝ) :
    hyperbolicComparisonCosine a b c = hyperbolicComparisonCosine b a c := by
  by_cases h : a = 0 ∨ b = 0
  · have h' : b = 0 ∨ a = 0 := h.symm
    simp [hyperbolicComparisonCosine, h, h']
  · have h' : ¬ (b = 0 ∨ a = 0) := by tauto
    simp only [hyperbolicComparisonCosine, ite_eq_right h, ite_eq_right h']
    ring

theorem cosh_sub_cosh_le_sinh_mul
    {w v B : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) (hvB : v ≤ B) :
    Real.cosh v - Real.cosh w ≤ Real.sinh B * (v - w) := by
  have hB0 : 0 ≤ B := hw.trans (hwv.trans hvB)
  have hderiv : ∀ z ∈ Set.Icc w B,
      HasDerivWithinAt Real.cosh (Real.sinh z) (Set.Icc w B) z := by
    intro z _
    exact (Real.hasDerivAt_cosh z).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Ico w B, ‖Real.sinh z‖ ≤ Real.sinh B := by
    intro z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sinh_nonneg_iff.mpr
      (hw.trans hz.1))]
    exact Real.sinh_le_sinh.mpr hz.2.le
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    hderiv hbound v ⟨hwv, hvB⟩
  rw [Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg hw, abs_of_nonneg (hw.trans hwv)]
      exact hwv)))] at hmv
  exact hmv

theorem exists_firstSphereHit_of_lipschitz_curve
    {X : Type*} [MetricSpace X] {x u : X} {t : ℝ} {K : ℝ≥0}
    (ht : 0 < t) (htu : t < dist x u)
    (η : Curve 0 1 X) (hηjoins : η.Joins x u)
    (hηlip : LipschitzWith K η) :
    Nonempty (FirstSphereHit x u t K) := by
  let q0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let q1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hη0 : η q0 = x := hηjoins.1
  have hη1 : η q1 = u := hηjoins.2
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun q ↦ dist x (η q)
  have hf : Continuous f := continuous_const.dist hηlip.continuous
  have hf0 : f q0 = 0 := by simp [f, hη0]
  have hf1 : f q1 = dist x u := by simp [f, hη1]
  let hit : Set (Set.Icc (0 : ℝ) 1) := {q | f q = t}
  have hhitClosed : IsClosed hit := by
    exact isClosed_eq hf continuous_const
  have hhitCompact : IsCompact hit := by
    simpa only [univ_inter] using isCompact_univ.inter_right hhitClosed
  have hhitNonempty : hit.Nonempty := by
    have htRange : t ∈ Set.range f := by
      apply intermediate_value_univ q0 q1 hf
      rw [hf0, hf1]
      exact ⟨ht.le, htu.le⟩
    obtain ⟨q, hq⟩ := htRange
    exact ⟨q, hq⟩
  obtain ⟨τ, hτhit, hτmin⟩ := hhitCompact.exists_isMinOn
    hhitNonempty continuous_subtype_val.continuousOn
  have hτeq : f τ = t := hτhit
  have hτpos : 0 < (τ : ℝ) := by
    by_contra hnot
    have hτzero : (τ : ℝ) = 0 := le_antisymm (le_of_not_gt hnot) τ.2.1
    have hτq0 : τ = q0 := Subtype.ext hτzero
    rw [hτq0, hf0] at hτeq
    linarith
  have hbefore (σ : Set.Icc (0 : ℝ) 1) (hστ : (σ : ℝ) ≤ τ) :
      f σ ≤ t := by
    by_contra hnot
    have htσ : t < f σ := lt_of_not_ge hnot
    let embed : Set.Icc (0 : ℝ) (σ : ℝ) → Set.Icc (0 : ℝ) 1 :=
      fun z ↦ ⟨z, z.2.1, z.2.2.trans σ.2.2⟩
    let g : Set.Icc (0 : ℝ) (σ : ℝ) → ℝ := fun z ↦ f (embed z)
    have hg : Continuous g := hf.comp (by
      exact continuous_subtype_val.subtype_mk _)
    let s0 : Set.Icc (0 : ℝ) (σ : ℝ) := ⟨0, ⟨le_rfl, σ.2.1⟩⟩
    let s1 : Set.Icc (0 : ℝ) (σ : ℝ) := ⟨σ, ⟨σ.2.1, le_rfl⟩⟩
    have hg0 : g s0 = 0 := by
      change f q0 = 0
      exact hf0
    have hg1 : g s1 = f σ := rfl
    have htRange : t ∈ Set.range g := by
      haveI : PreconnectedSpace (Set.Icc (0 : ℝ) (σ : ℝ)) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      apply intermediate_value_univ s0 s1 hg
      rw [hg0, hg1]
      exact ⟨ht.le, htσ.le⟩
    obtain ⟨ρ, hρ⟩ := htRange
    let ρ' : Set.Icc (0 : ℝ) 1 := embed ρ
    have hρhit : ρ' ∈ hit := hρ
    have hτρ : (τ : ℝ) ≤ ρ' := hτmin hρhit
    have hρσ : (ρ' : ℝ) ≤ σ := ρ.2.2
    have hστ' : (σ : ℝ) ≤ τ := hστ
    have hEq : (σ : ℝ) = τ := le_antisymm hστ' (hτρ.trans hρσ)
    have hστEq : σ = τ := Subtype.ext hEq
    rw [hστEq, hτeq] at htσ
    exact (lt_irrefl t) htσ
  let y : X := η τ
  have hxy : dist x y = t := hτeq
  have htKτ : t ≤ (K : ℝ) * (τ : ℝ) := by
    have hdist := hηlip.dist_le_mul q0 τ
    rw [hη0] at hdist
    change dist x y ≤ (K : ℝ) * dist q0 τ at hdist
    rw [hxy] at hdist
    have hdistParam : dist q0 τ = (τ : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, show (q0 : ℝ) = 0 by rfl,
        abs_of_nonpos]
      · ring
      · linarith [τ.2.1]
    rwa [hdistParam] at hdist
  have hyu : dist y u ≤ (K : ℝ) * (1 - (τ : ℝ)) := by
    have hdist := hηlip.dist_le_mul τ q1
    rw [hη1] at hdist
    change dist y u ≤ (K : ℝ) * dist τ q1 at hdist
    have hdistParam : dist τ q1 = 1 - (τ : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, show (q1 : ℝ) = 1 by rfl,
        abs_of_nonpos]
      · ring
      · linarith [τ.2.2]
    rwa [hdistParam] at hdist
  have hyuBound : dist y u ≤ (K : ℝ) - t := by
    calc
      dist y u ≤ (K : ℝ) * (1 - (τ : ℝ)) := hyu
      _ ≤ (K : ℝ) - t := by nlinarith
  let initial : Curve 0 1 X := fun z ↦
    η ⟨(z : ℝ) * (τ : ℝ),
      mul_nonneg z.2.1 τ.2.1,
      (mul_le_of_le_one_left τ.2.1 z.2.2).trans τ.2.2⟩
  have hinitialCont : Continuous initial := by
    apply hηlip.continuous.comp
    exact (continuous_subtype_val.mul continuous_const).subtype_mk _
  have hinitial0 : initial q0 = x := by
    rw [← hη0]
    apply congrArg η
    apply Subtype.ext
    simp [q0]
  have hinitial1 : initial q1 = y := by
    apply congrArg η
    apply Subtype.ext
    simp [q1]
  have hinitialMem : ∀ z, initial z ∈ Metric.closedBall x t := by
    intro z
    rw [Metric.mem_closedBall, dist_comm]
    apply hbefore
    exact mul_le_of_le_one_left τ.2.1 z.2.2
  exact ⟨⟨y, hxy, hyuBound, initial, hinitialCont,
    ⟨hinitial0, hinitial1⟩, hinitialMem⟩⟩

/-- The comparison constant in the almost-radial-point construction. -/
noncomputable def almostRadialConstant (a A : ℝ) : ℝ :=
  Real.sinh (A + 1) / Real.sinh (a / 2)

/-- The error fraction used in the almost-radial-point construction. -/
noncomputable def almostRadialNu (δ a A : ℝ) : ℝ :=
  min (δ ^ 2) (min ((1 - Real.cos δ) / almostRadialConstant a A) 1)

theorem almostRadialConstant_pos {a A : ℝ} (ha : 0 < a) (haA : a ≤ A) :
    0 < almostRadialConstant a A := by
  unfold almostRadialConstant
  have hden : 0 < Real.sinh (a / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hnum : 0 < Real.sinh (A + 1) := Real.sinh_pos_iff.mpr (by linarith)
  positivity

theorem almostRadialNu_pos {a A δ : ℝ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 100) (ha : 0 < a) (haA : a ≤ A) :
    0 < almostRadialNu δ a A := by
  have hδpi : δ ≤ Real.pi := by
    linarith [Real.two_le_pi]
  have hcoslt : Real.cos δ < 1 := by
    have h := Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by exact ⟨le_rfl, Real.pi_pos.le⟩)
      (show δ ∈ Set.Icc 0 Real.pi by exact ⟨hδ.le, hδpi⟩) hδ
    simpa using h
  have hC : 0 < almostRadialConstant a A := almostRadialConstant_pos ha haA
  unfold almostRadialNu
  exact lt_min (sq_pos_of_pos hδ) (lt_min (div_pos (sub_pos.mpr hcoslt) hC) zero_lt_one)

theorem almost_radial_cosine_bounds
    {a A δ r s t : ℝ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 100)
    (ha : 0 < a) (haA : a ≤ A)
    (har : a ≤ r) (hrA : r ≤ A)
    (ht : 0 < t) (htsmall : t ≤ min 1 (a / 2))
    (hlower : r - t ≤ s)
    (hupper : s < r - t + almostRadialNu δ a A * t) :
    1 + hyperbolicComparisonCosine s t r ≤ 1 - Real.cos δ ∧
      1 - hyperbolicComparisonCosine r t s ≤ 1 - Real.cos δ := by
  let C : ℝ := almostRadialConstant a A
  let ν : ℝ := almostRadialNu δ a A
  have hC : 0 < C := almostRadialConstant_pos ha haA
  have hν : 0 < ν := almostRadialNu_pos hδ hδsmall ha haA
  have hνsq : ν ≤ δ ^ 2 := by
    exact min_le_left _ _
  have hνfrac : ν ≤ (1 - Real.cos δ) / C := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hνone : ν ≤ 1 := by
    exact (min_le_right _ _).trans (min_le_right _ _)
  have htone : t ≤ 1 := htsmall.trans (min_le_left _ _)
  have hta : t ≤ a / 2 := htsmall.trans (min_le_right _ _)
  have hrpos : 0 < r := ha.trans_le har
  have hrtpos : 0 < r - t := by linarith
  have hsLower : a / 2 ≤ s := by linarith
  have hspos : 0 < s := lt_of_lt_of_le (by linarith : 0 < a / 2) hsLower
  have hBpos : 0 < A + 1 := by linarith
  have hνt : ν * t ≤ 1 := by nlinarith
  have hstB : s + t ≤ A + 1 := by
    have : s + t < r + ν * t := by
      dsimp only [ν]
      linarith [hupper]
    linarith
  have hsB : s ≤ A + 1 := by linarith
  have hrst : r ≤ s + t := by linarith
  have hrts : r - t ≤ s := hlower
  have hgap : C * ν ≤ 1 - Real.cos δ := by
    have := (le_div_iff₀ hC).mp hνfrac
    simpa [mul_comm] using this
  have hsinhHalf : 0 < Real.sinh (a / 2) :=
    Real.sinh_pos_iff.mpr (by linarith)
  have hsinhT : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hsinhS : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hspos
  have hsinhR : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hrpos
  have hsinhB0 : 0 ≤ Real.sinh (A + 1) :=
    (Real.sinh_pos_iff.mpr hBpos).le
  have hsinhTLower : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht.le
  have hsinhSLower : Real.sinh (a / 2) ≤ Real.sinh s :=
    Real.sinh_le_sinh.mpr hsLower
  have hsinhRLower : Real.sinh (a / 2) ≤ Real.sinh r :=
    Real.sinh_le_sinh.mpr (by linarith)
  have hdenS : 0 < Real.sinh s * Real.sinh t := mul_pos hsinhS hsinhT
  have hdenR : 0 < Real.sinh r * Real.sinh t := mul_pos hsinhR hsinhT
  have hdenSLower :
      Real.sinh (a / 2) * t ≤ Real.sinh s * Real.sinh t := by
    calc
      Real.sinh (a / 2) * t ≤ Real.sinh s * t :=
        mul_le_mul_of_nonneg_right hsinhSLower ht.le
      _ ≤ Real.sinh s * Real.sinh t :=
        mul_le_mul_of_nonneg_left hsinhTLower hsinhS.le
  have hdenRLower :
      Real.sinh (a / 2) * t ≤ Real.sinh r * Real.sinh t := by
    calc
      Real.sinh (a / 2) * t ≤ Real.sinh r * t :=
        mul_le_mul_of_nonneg_right hsinhRLower ht.le
      _ ≤ Real.sinh r * Real.sinh t :=
        mul_le_mul_of_nonneg_left hsinhTLower hsinhR.le
  have hnumY := cosh_sub_cosh_le_sinh_mul hrpos.le hrst hstB
  have hnumX := cosh_sub_cosh_le_sinh_mul hrtpos.le hrts hsB
  have hshortY : s + t - r ≤ ν * t := by
    have := hupper
    dsimp only [ν]
    linarith
  have hshortX : s - (r - t) ≤ ν * t := by
    have := hupper
    dsimp only [ν]
    linarith
  have hscaleIdentity :
      Real.sinh (A + 1) * (ν * t) =
        (C * ν) * (Real.sinh (a / 2) * t) := by
    dsimp only [C, almostRadialConstant]
    field_simp [Real.sinh_ne_zero.mpr (by linarith : (a / 2) ≠ 0)]
  constructor
  · rw [one_add_hyperbolicComparisonCosine hspos ht]
    apply (div_le_iff₀ hdenS).mpr
    calc
      Real.cosh (s + t) - Real.cosh r ≤
          Real.sinh (A + 1) * (s + t - r) := hnumY
      _ ≤ Real.sinh (A + 1) * (ν * t) :=
        mul_le_mul_of_nonneg_left hshortY hsinhB0
      _ = (C * ν) * (Real.sinh (a / 2) * t) := hscaleIdentity
      _ ≤ (C * ν) * (Real.sinh s * Real.sinh t) :=
        mul_le_mul_of_nonneg_left hdenSLower (mul_nonneg hC.le hν.le)
      _ ≤ (1 - Real.cos δ) * (Real.sinh s * Real.sinh t) :=
        mul_le_mul_of_nonneg_right hgap hdenS.le
  · rw [one_sub_hyperbolicComparisonCosine hrpos ht]
    apply (div_le_iff₀ hdenR).mpr
    calc
      Real.cosh s - Real.cosh (r - t) ≤
          Real.sinh (A + 1) * (s - (r - t)) := hnumX
      _ ≤ Real.sinh (A + 1) * (ν * t) :=
        mul_le_mul_of_nonneg_left hshortX hsinhB0
      _ = (C * ν) * (Real.sinh (a / 2) * t) := hscaleIdentity
      _ ≤ (C * ν) * (Real.sinh r * Real.sinh t) :=
        mul_le_mul_of_nonneg_left hdenRLower (mul_nonneg hC.le hν.le)
      _ ≤ (1 - Real.cos δ) * (Real.sinh r * Real.sinh t) :=
        mul_le_mul_of_nonneg_right hgap hdenR.le

theorem almost_radial_arccos_bounds
    {a A δ r s t : ℝ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 100)
    (ha : 0 < a) (haA : a ≤ A)
    (har : a ≤ r) (hrA : r ≤ A)
    (ht : 0 < t) (htsmall : t ≤ min 1 (a / 2))
    (hlower : r - t ≤ s)
    (hupper : s < r - t + almostRadialNu δ a A * t) :
    Real.pi - δ ≤ Real.arccos (hyperbolicComparisonCosine s t r) ∧
      Real.arccos (hyperbolicComparisonCosine r t s) ≤ δ := by
  obtain ⟨hy, hx⟩ := almost_radial_cosine_bounds hδ hδsmall ha haA
    har hrA ht htsmall hlower hupper
  have hδpi : δ ≤ Real.pi := by linarith [Real.two_le_pi]
  have htarget0 : 0 ≤ Real.pi - δ := by linarith
  have htargetPi : Real.pi - δ ≤ Real.pi := by linarith
  constructor
  · have hQ : hyperbolicComparisonCosine s t r ≤
        Real.cos (Real.pi - δ) := by
      rw [Real.cos_pi_sub]
      linarith
    have h := Real.arccos_le_arccos hQ
    rwa [Real.arccos_cos htarget0 htargetPi] at h
  · have hQ : Real.cos δ ≤ hyperbolicComparisonCosine r t s := by
      linarith
    have h := Real.arccos_le_arccos hQ
    rwa [Real.arccos_cos hδ.le hδpi] at h

/-- All conclusions supplied by the almost-radial point in AC20. -/
structure AlmostRadialPoint
    {X : Type*} [MetricSpace X] (x u : X) (δ a A t : ℝ) where
  point : X
  distance_eq : dist x point = t
  remaining_lower : dist x u - t ≤ dist point u
  remaining_upper :
    dist point u < dist x u - t + almostRadialNu δ a A * t
  angle_at_point :
    Real.pi - δ ≤ hyperbolicComparisonAngle point x u
  angle_at_base : hyperbolicComparisonAngle x point u ≤ δ
  drop_lower :
    (1 - δ ^ 2) * t ≤ dist x u - dist point u
  drop_upper : dist x u - dist point u ≤ t
  initialPath : Curve 0 1 X
  initialPath_continuous : Continuous initialPath
  initialPath_joins : initialPath.Joins x point
  initialPath_mem_closedBall :
    ∀ z, initialPath z ∈ Metric.closedBall x t

/-- **AC20, an almost-short path supplies an almost-radial point.**
The construction uses a first sphere hit of a near-minimizing rectifiable
curve; in particular, no minimizing path is assumed. -/
theorem exists_almostRadialPoint
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {x u : X} {a A δ t : ℝ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 100)
    (ha : 0 < a) (haA : a ≤ A)
    (hrLower : a ≤ dist x u) (hrUpper : dist x u ≤ A)
    (ht : 0 < t) (htsmall : t ≤ min 1 (a / 2)) :
    Nonempty (AlmostRadialPoint x u δ a A t) := by
  let ν : ℝ := almostRadialNu δ a A
  have hν : 0 < ν := almostRadialNu_pos hδ hδsmall ha haA
  have hνsq : ν ≤ δ ^ 2 := min_le_left _ _
  have hta : t ≤ a / 2 := htsmall.trans (min_le_right _ _)
  have htr : t < dist x u := by linarith
  have herror : 0 < ν * t := mul_pos hν ht
  obtain ⟨γ, hγcont, hγjoins, hγlength⟩ :=
    hX.exists_curve_length_lt x u herror
  have hγfinite : curveLength γ ≠ ∞ := ne_top_of_lt hγlength
  obtain ⟨η, hηends, hηlip⟩ :=
    γ.exists_lipschitz_reparameterization hγcont hγfinite
  let q0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let q1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hη0 : γ q0 = x := by simpa [q0] using hγjoins.1
  have hη1 : γ q1 = u := by simpa [q1] using hγjoins.2
  have hη0 : η q0 = x := by
    calc
      η q0 = γ q0 := by simpa [q0] using hηends.1
      _ = x := hη0
  have hη1 : η q1 = u := by
    calc
      η q1 = γ q1 := by simpa [q1] using hηends.2
      _ = u := hη1
  have hηjoins : η.Joins x u := by
    exact ⟨hη0, hη1⟩
  have hlength :
      ((curveLength γ).toNNReal : ℝ) < dist x u + ν * t := by
    simp only [ENNReal.coe_toNNReal_eq_toReal]
    exact ENNReal.toReal_lt_of_lt_ofReal hγlength
  obtain ⟨hit⟩ := exists_firstSphereHit_of_lipschitz_curve
    ht htr η hηjoins hηlip
  let y : X := hit.point
  have hxy : dist x y = t := hit.distance_eq
  have hlower : dist x u - t ≤ dist y u := by
    have htri := dist_triangle x y u
    rw [hxy] at htri
    linarith
  have hupper :
      dist y u < dist x u - t + ν * t := by
    have hremain := hit.remaining_le
    change dist y u ≤ ((curveLength γ).toNNReal : ℝ) - t at hremain
    linarith
  have hangles := almost_radial_arccos_bounds hδ hδsmall ha haA
    hrLower hrUpper ht htsmall hlower (by simpa [ν] using hupper)
  have hyx : dist y x = t := by simpa only [dist_comm] using hxy
  have hangleY : Real.pi - δ ≤ hyperbolicComparisonAngle y x u := by
    rw [hyperbolicComparisonAngle, hyx,
      hyperbolicComparisonCosine_comm t (dist y u) (dist x u)]
    exact hangles.1
  have hangleX : hyperbolicComparisonAngle x y u ≤ δ := by
    rw [hyperbolicComparisonAngle, hxy,
      hyperbolicComparisonCosine_comm t (dist x u) (dist y u)]
    exact hangles.2
  have hνt : ν * t ≤ δ ^ 2 * t :=
    mul_le_mul_of_nonneg_right hνsq ht.le
  have hdropLower :
      (1 - δ ^ 2) * t ≤ dist x u - dist y u := by
    linarith
  have hdropUpper : dist x u - dist y u ≤ t := by
    linarith
  exact ⟨⟨y, hxy, hlower, by simpa [ν] using hupper,
    hangleY, hangleX, hdropLower, hdropUpper,
    hit.initialPath, hit.initialPath_continuous, hit.initialPath_joins,
    hit.initialPath_mem_closedBall⟩⟩

end

end Poincare.Geometrization.Chapter04
