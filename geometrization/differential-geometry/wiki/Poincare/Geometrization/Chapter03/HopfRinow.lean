module

public import Poincare.Geometrization.Chapter03.CurveCompactness
public import Mathlib.Analysis.ConstantSpeed

@[expose] public section

/-!
# GC blueprint, Chapter 3: the metric Hopf--Rinow theorem

This file develops the next source item after compactness of uniformly
Lipschitz curves.  The final theorem requires three ingredients: extraction
of near-minimizing curves from the length-space infimum, arclength
reparameterization, and propagation of compact metric balls.  The first of
these is proved below together with the endpoint lower bound on length.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- The distance between the endpoints of a unit-interval curve is bounded
by its extended length. -/
theorem edist_endpoints_le_curveLength {X : Type*} [PseudoEMetricSpace X]
    (γ : Curve 0 1 X) :
    edist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩) ≤ curveLength γ := by
  exact eVariationOn.edist_le γ (Set.mem_univ _) (Set.mem_univ _)

/-- Real metric form of `edist_endpoints_le_curveLength`. -/
theorem ofReal_dist_endpoints_le_curveLength {X : Type*} [PseudoMetricSpace X]
    (γ : Curve 0 1 X) :
    ENNReal.ofReal (dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)) ≤
      curveLength γ := by
  simpa only [edist_dist] using edist_endpoints_le_curveLength γ

/-- Every continuous curve admitted by the length-space infimum has length
at least the metric distance between its prescribed endpoints. -/
theorem IsMetricLengthSpace.dist_le_curveLength
    {X : Type*} [PseudoMetricSpace X] (hX : IsMetricLengthSpace X)
    {x y : X} {γ : Curve 0 1 X} (hγc : Continuous γ)
    (hγxy : γ.Joins x y) :
    ENNReal.ofReal (dist x y) ≤ curveLength γ := by
  rw [hX x y]
  apply sInf_le
  exact ⟨γ, hγc, hγxy, rfl⟩

/-- In a metric length space, for every positive real error there is an
actual continuous joining curve whose length is strictly below
`d(x,y) + ε`.  This is the exact approximation consequence of the infimum
definition used in the printed Hopf--Rinow proof. -/
theorem IsMetricLengthSpace.exists_curve_length_lt
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    (x y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Curve 0 1 X,
      Continuous γ ∧ γ.Joins x y ∧
        curveLength γ < ENNReal.ofReal (dist x y + ε) := by
  let lengths : Set ℝ≥0∞ := {ℓ : ℝ≥0∞ |
    ∃ γ : Curve 0 1 X,
      Continuous γ ∧ γ.Joins x y ∧ curveLength γ = ℓ}
  have hdist : ENNReal.ofReal (dist x y) = sInf lengths := hX x y
  have hlt : sInf lengths < ENNReal.ofReal (dist x y + ε) := by
    rw [← hdist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 (lt_add_of_pos_right _ hε)
  obtain ⟨ℓ, hℓ, hℓlt⟩ := (sInf_lt_iff.mp hlt)
  rcases hℓ with ⟨γ, hγc, hγxy, hγℓ⟩
  exact ⟨γ, hγc, hγxy, hγℓ.trans_lt hℓlt⟩

/-- A near-minimizing curve extracted from a length space always has finite
extended length, so the bounded-variation reparameterization API applies. -/
theorem IsMetricLengthSpace.exists_finite_curve
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X) (x y : X) :
    ∃ γ : Curve 0 1 X,
      Continuous γ ∧ γ.Joins x y ∧ curveLength γ ≠ ∞ := by
  obtain ⟨γ, hγc, hγxy, hγlt⟩ :=
    hX.exists_curve_length_lt x y (ε := 1) zero_lt_one
  exact ⟨γ, hγc, hγxy, ne_top_of_lt hγlt⟩

/-- Arclength reparameterization on the unit interval.  A continuous curve
of finite extended length can be replaced by a curve with the same endpoints
whose Lipschitz constant is the real value of that length.  Constant pieces
are handled by mathlib's generalized inverse in `naturalParameterization`;
the zero-length case is split off only to make the endpoint argument direct.
-/
theorem Curve.exists_lipschitz_reparameterization
    {X : Type*} [MetricSpace X] (γ : Curve 0 1 X)
    (hγc : Continuous γ) (hγfinite : curveLength γ ≠ ∞) :
    ∃ η : Curve 0 1 X,
      η.Joins (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩) ∧
        LipschitzWith (curveLength γ).toNNReal η := by
  let a : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let L : ℝ≥0∞ := curveLength γ
  let C : ℝ≥0 := L.toNNReal
  by_cases hL0 : L = 0
  · have hab : γ a = γ b := by
      apply eq_of_edist_eq_zero
      apply nonpos_iff_eq_zero.mp
      have hle : edist (γ a) (γ b) ≤ L := by
        simpa [L, curveLength] using
          eVariationOn.edist_le γ (Set.mem_univ a) (Set.mem_univ b)
      simpa [hL0] using hle
    let η : Curve 0 1 X := fun _ ↦ γ a
    refine ⟨η, ?_, ?_⟩
    · constructor
      · rfl
      · change γ a = γ b
        exact hab
    · have hC0 : C = 0 := by
        simp [C, hL0]
      change LipschitzWith C η
      rw [hC0]
      exact LipschitzWith.const (γ a)
  · have hBV : BoundedVariationOn γ Set.univ := by
      change eVariationOn γ Set.univ ≠ ∞
      simpa [curveLength] using hγfinite
    let v : Set.Icc (0 : ℝ) 1 → ℝ := variationOnFromTo γ Set.univ a
    have hv_cont : Continuous v := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (hBV.continuousAt_variationOnFromTo_iff a t).2 hγc.continuousAt
    have hv_mono : Monotone v := by
      rw [← monotoneOn_univ]
      exact variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn (Set.mem_univ a)
    have hva : v a = 0 := by
      exact variationOnFromTo.self γ Set.univ a
    have hab_univ : Set.Icc a b = Set.univ := by
      ext t
      simp only [Set.mem_Icc, Set.mem_univ, iff_true]
      exact ⟨t.2.1, t.2.2⟩
    have hvb : v b = L.toReal := by
      change variationOnFromTo γ Set.univ a b = L.toReal
      rw [variationOnFromTo.eq_of_le γ Set.univ (show a ≤ b by
        change (0 : ℝ) ≤ 1
        norm_num)]
      simp only [Set.univ_inter, hab_univ]
      rfl
    have hv_image : v '' Set.univ = Set.Icc 0 L.toReal := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t, -, rfl⟩
        constructor
        · rw [← hva]
          exact hv_mono (by exact t.2.1)
        · rw [← hvb]
          exact hv_mono (by exact t.2.2)
      · intro r hr
        have hr' : r ∈ Set.Icc (v a) (v b) := by simpa [hva, hvb] using hr
        obtain ⟨t, ht⟩ := intermediate_value_univ a b hv_cont hr'
        exact ⟨t, Set.mem_univ t, ht⟩
    let p : ℝ → X := naturalParameterization γ Set.univ a
    have hp_unit : HasUnitSpeedOn p (Set.Icc 0 L.toReal) := by
      have himage : variationOnFromTo γ Set.univ a '' Set.univ =
          Set.Icc 0 L.toReal := by
        simpa [v] using hv_image
      have hunit := has_unit_speed_naturalParameterization γ
        hBV.locallyBoundedVariationOn (Set.mem_univ a)
      rw [himage] at hunit
      simpa [p] using hunit
    let η : Curve 0 1 X := fun t ↦ p ((t : ℝ) * L.toReal)
    have hparam_mem (t : Set.Icc (0 : ℝ) 1) :
        (t : ℝ) * L.toReal ∈ Set.Icc 0 L.toReal := by
      constructor
      · exact mul_nonneg t.2.1 ENNReal.toReal_nonneg
      · exact mul_le_of_le_one_left ENNReal.toReal_nonneg t.2.2
    have hηa : η a = γ a := by
      have ha0 := edist_naturalParameterization_eq_zero
        hBV.locallyBoundedVariationOn (Set.mem_univ a) (Set.mem_univ a)
      have haeq := edist_eq_zero.mp ha0
      have hself : variationOnFromTo γ Set.univ a a = 0 :=
        variationOnFromTo.self γ Set.univ a
      rw [hself] at haeq
      simpa [η, p, a] using haeq
    have hηb : η b = γ b := by
      have hb0 := edist_naturalParameterization_eq_zero
        hBV.locallyBoundedVariationOn (Set.mem_univ a) (Set.mem_univ b)
      have hbeq := edist_eq_zero.mp hb0
      have hend : variationOnFromTo γ Set.univ a b = L.toReal := by
        simpa [v] using hvb
      rw [hend] at hbeq
      simpa [η, p, b] using hbeq
    refine ⟨η, ?_, ?_⟩
    · constructor
      · simpa [a] using hηa
      · simpa [b] using hηb
    · apply LipschitzWith.of_dist_le_mul
      intro s t
      wlog hst : s ≤ t generalizing s t
      · rw [dist_comm s t, dist_comm (η s) (η t)]
        exact this t s (le_of_not_ge hst)
      have hust : (s : ℝ) * L.toReal ≤ (t : ℝ) * L.toReal :=
        mul_le_mul_of_nonneg_right hst ENNReal.toReal_nonneg
      have hvar := hp_unit (hparam_mem s) (hparam_mem t)
      have hed : edist (η s) (η t) ≤
          ENNReal.ofReal (((t : ℝ) * L.toReal) - ((s : ℝ) * L.toReal)) := by
        calc
          edist (η s) (η t) ≤ eVariationOn p
              (Set.Icc 0 L.toReal ∩
                Set.Icc ((s : ℝ) * L.toReal) ((t : ℝ) * L.toReal)) := by
            exact eVariationOn.edist_le p
              ⟨hparam_mem s, Set.left_mem_Icc.mpr hust⟩
              ⟨hparam_mem t, Set.right_mem_Icc.mpr hust⟩
          _ = ENNReal.ofReal
              (((t : ℝ) * L.toReal) - ((s : ℝ) * L.toReal)) := by
            simpa only [NNReal.coe_one, one_mul] using hvar
      have hreal : dist (η s) (η t) ≤
          ((t : ℝ) * L.toReal) - ((s : ℝ) * L.toReal) := by
        rw [← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hust), ← edist_dist]
        exact hed
      change dist (η s) (η t) ≤ L.toReal * dist s t
      have hst_real : (s : ℝ) ≤ (t : ℝ) := hst
      have hdist_st : dist s t = (t : ℝ) - (s : ℝ) := by
        change dist (s : ℝ) (t : ℝ) = (t : ℝ) - (s : ℝ)
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst_real)]
        ring
      rw [hdist_st]
      nlinarith

/-- A continuous joining curve meets every metric sphere whose radius lies
between zero and the endpoint distance.  This is the intermediate-value
step in the compact-ball part of metric Hopf--Rinow. -/
theorem Curve.exists_parameter_dist_eq
    {X : Type*} [MetricSpace X] {x y : X} {γ : Curve 0 1 X}
    (hγc : Continuous γ) (hγxy : γ.Joins x y)
    {r : ℝ} (hr₀ : 0 ≤ r) (hrxy : r ≤ dist x y) :
    ∃ t : Set.Icc (0 : ℝ) 1, dist x (γ t) = r := by
  let a : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ dist x (γ t)
  have hf : Continuous f := continuous_const.dist hγc
  have hγa : γ a = x := by simpa [a] using hγxy.1
  have hγb : γ b = y := by simpa [b] using hγxy.2
  have hr : r ∈ Set.Icc (f a) (f b) := by
    simpa [f, hγa, hγb] using And.intro hr₀ hrxy
  exact intermediate_value_univ a b hf hr

/-- If a finite-length curve from `x` to `y` first reaches a point `z` at
radial distance `r`, then the remaining endpoint distance is at most the
unused part of the curve length.  No geodesicity is assumed. -/
theorem Curve.dist_to_endpoint_le_toReal_curveLength_sub
    {X : Type*} [MetricSpace X] {x y : X} {γ : Curve 0 1 X}
    (hγxy : γ.Joins x y) (hγfinite : curveLength γ ≠ ∞)
    (t : Set.Icc (0 : ℝ) 1) {r : ℝ} (hrt : dist x (γ t) = r) :
    dist (γ t) y ≤ (curveLength γ).toReal - r := by
  let a : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let initial : ℝ≥0∞ := eVariationOn γ (Set.Icc a t)
  let terminal : ℝ≥0∞ := eVariationOn γ (Set.Icc t b)
  have hat : a ≤ t := by
    exact t.2.1
  have htb : t ≤ b := by
    exact t.2.2
  have hab_univ : Set.Icc a b = Set.univ := by
    ext u
    simp only [Set.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨u.2.1, u.2.2⟩
  have hsum : initial + terminal = curveLength γ := by
    simpa [initial, terminal, curveLength, hab_univ] using
      eVariationOn.Icc_add_Icc γ (s := Set.univ) hat htb (Set.mem_univ t)
  have hinitial_le : initial ≤ curveLength γ := by
    exact eVariationOn.mono γ (Set.subset_univ _)
  have hterminal_le : terminal ≤ curveLength γ := by
    exact eVariationOn.mono γ (Set.subset_univ _)
  have hinitial_ne : initial ≠ ∞ := ne_top_of_le_ne_top hγfinite hinitial_le
  have hterminal_ne : terminal ≠ ∞ := ne_top_of_le_ne_top hγfinite hterminal_le
  have hr_initial : r ≤ initial.toReal := by
    rw [← hrt, dist_edist]
    apply ENNReal.toReal_mono hinitial_ne
    have hγa : γ a = x := by simpa [a] using hγxy.1
    rw [← hγa]
    simpa [initial] using
      eVariationOn.edist_le γ (s := Set.Icc a t)
        (Set.left_mem_Icc.mpr hat) (Set.right_mem_Icc.mpr hat)
  have hterminal_dist : dist (γ t) y ≤ terminal.toReal := by
    rw [dist_edist]
    apply ENNReal.toReal_mono hterminal_ne
    have hγb : γ b = y := by simpa [b] using hγxy.2
    rw [← hγb]
    simpa [terminal] using
      eVariationOn.edist_le γ (s := Set.Icc t b)
        (Set.left_mem_Icc.mpr htb) (Set.right_mem_Icc.mpr htb)
  have hsum_real : initial.toReal + terminal.toReal = (curveLength γ).toReal := by
    rw [← ENNReal.toReal_add hinitial_ne hterminal_ne, hsum]
  linarith

/-- Approximate radial predecessor supplied by the length-space axiom.  For
`r ≤ d(x,y)` it finds a point exactly on the radius-`r` sphere and leaves a
tail shorter than `d(x,y)-r+ε`. -/
theorem IsMetricLengthSpace.exists_radial_predecessor
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    (x y : X) {r ε : ℝ} (hr₀ : 0 ≤ r) (hrxy : r ≤ dist x y)
    (hε : 0 < ε) :
    ∃ z : X, dist x z = r ∧ dist z y < dist x y - r + ε := by
  obtain ⟨γ, hγc, hγxy, hγlt⟩ := hX.exists_curve_length_lt x y hε
  obtain ⟨t, hrt⟩ := γ.exists_parameter_dist_eq hγc hγxy hr₀ hrxy
  have hγfinite : curveLength γ ≠ ∞ := ne_top_of_lt hγlt
  refine ⟨γ t, hrt, ?_⟩
  have htail := γ.dist_to_endpoint_le_toReal_curveLength_sub hγxy hγfinite t hrt
  have hlen : (curveLength γ).toReal < dist x y + ε :=
    ENNReal.toReal_lt_of_lt_ofReal hγlt
  linarith

/-- **Compact-ball extension step for metric Hopf--Rinow.**

In a locally compact length space, every compact closed ball of nonnegative
radius is contained in a strictly larger compact closed ball with the same
center.  Local compactness supplies compact neighborhoods of the old ball,
compactness reduces them to a finite family, and a Lebesgue number together
with `exists_radial_predecessor` captures the new annulus. -/
theorem IsMetricLengthSpace.exists_larger_isCompact_closedBall
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    (hX : IsMetricLengthSpace X) (x : X) {R : ℝ} (hR₀ : 0 ≤ R)
    (hRcompact : IsCompact (Metric.closedBall x R)) :
    ∃ R' : ℝ, R < R' ∧ IsCompact (Metric.closedBall x R') := by
  classical
  choose C hCcompact hCnhds using fun z : X ↦ exists_compact_mem_nhds z
  obtain ⟨T, hTcover⟩ := hRcompact.elim_finite_subcover
      (fun z : Metric.closedBall x R ↦ interior (C z))
      (fun _ ↦ isOpen_interior) (by
        intro z hz
        exact Set.mem_iUnion.2
          ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hCnhds z)⟩)
  let I := {z : Metric.closedBall x R // z ∈ T}
  let U : I → Set X := fun z ↦ interior (C z.1.1)
  have hcover : Metric.closedBall x R ⊆ ⋃ i : I, U i := by
    intro z hz
    rcases Set.mem_iUnion₂.1 (hTcover hz) with ⟨w, hwT, hzw⟩
    exact Set.mem_iUnion.2 ⟨⟨w, hwT⟩, hzw⟩
  obtain ⟨δ, hδ, hLeb⟩ :=
    lebesgue_number_lemma_of_metric hRcompact (c := U)
      (fun _ ↦ isOpen_interior) hcover
  let K : Set X := ⋃ i : I, C i.1.1
  have hKcompact : IsCompact K := by
    exact isCompact_iUnion fun i : I ↦ hCcompact i.1.1
  have hsubset : Metric.closedBall x (R + δ / 2) ⊆ K := by
    intro y hy
    have hy_bound : dist x y ≤ R + δ / 2 := by
      simpa [Metric.mem_closedBall, dist_comm] using hy
    by_cases hyR : dist x y ≤ R
    · obtain ⟨i, hi⟩ := hLeb y (by simpa [Metric.mem_closedBall, dist_comm] using hyR)
      exact Set.mem_iUnion.2 ⟨i, interior_subset (hi (Metric.mem_ball_self hδ))⟩
    · have hRy : R ≤ dist x y := le_of_lt (lt_of_not_ge hyR)
      obtain ⟨z, hxz, hzy⟩ := hX.exists_radial_predecessor x y hR₀ hRy
        (show 0 < δ / 4 by positivity)
      have hzR : z ∈ Metric.closedBall x R := by
        simp [Metric.mem_closedBall, dist_comm, hxz]
      obtain ⟨i, hi⟩ := hLeb z hzR
      apply Set.mem_iUnion.2
      refine ⟨i, interior_subset (hi ?_)⟩
      rw [Metric.mem_ball]
      rw [dist_comm]
      linarith
  refine ⟨R + δ / 2, by linarith, ?_⟩
  exact hKcompact.of_isClosed_subset Metric.isClosed_closedBall hsubset

/-- Nonnegative radii for which the closed ball about `x` is compact. -/
def compactBallRadii {X : Type*} [MetricSpace X] (x : X) : Set ℝ :=
  {R : ℝ | 0 ≤ R ∧ IsCompact (Metric.closedBall x R)}

/-- If the compact-ball radii about a point have a finite supremum, then the
closed ball at that supremum is compact.  Completeness supplies completeness
of the closed ball; total boundedness follows by approximating the supremum
from below and using radial predecessors for the thin remaining annulus. -/
theorem IsMetricLengthSpace.isCompact_closedBall_csSup
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) (x : X)
    (hne : (compactBallRadii x).Nonempty)
    (hbdd : BddAbove (compactBallRadii x)) :
    IsCompact (Metric.closedBall x (sSup (compactBallRadii x))) := by
  apply TotallyBounded.isCompact_of_isClosed
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    have hbelow : sSup (compactBallRadii x) - ε / 4 < sSup (compactBallRadii x) := by
      linarith
    obtain ⟨r, hr, hrlow⟩ := exists_lt_of_lt_csSup hne hbelow
    have hrle : r ≤ sSup (compactBallRadii x) := le_csSup hbdd hr
    obtain ⟨centers, hcenters_sub, hcenters_finite, hcenters_cover⟩ :=
      hr.2.finite_cover_balls (show 0 < ε / 2 by positivity)
    refine ⟨centers, hcenters_finite, ?_⟩
    intro y hy
    have hy_sup : dist x y ≤ sSup (compactBallRadii x) := by
      simpa [Metric.mem_closedBall, dist_comm] using hy
    by_cases hyr : dist x y ≤ r
    · rcases Set.mem_iUnion₂.1
          (hcenters_cover (by simpa [Metric.mem_closedBall, dist_comm] using hyr)) with
        ⟨c, hc, hyc⟩
      apply Set.mem_iUnion₂.2
      refine ⟨c, hc, ?_⟩
      exact Metric.ball_subset_ball (by linarith : ε / 2 ≤ ε) hyc
    · have hry : r ≤ dist x y := le_of_lt (lt_of_not_ge hyr)
      obtain ⟨z, hxz, hzy⟩ := hX.exists_radial_predecessor x y hr.1 hry
        (show 0 < ε / 4 by positivity)
      have hz : z ∈ Metric.closedBall x r := by
        simp [Metric.mem_closedBall, dist_comm, hxz]
      rcases Set.mem_iUnion₂.1 (hcenters_cover hz) with ⟨c, hc, hzc⟩
      apply Set.mem_iUnion₂.2
      refine ⟨c, hc, ?_⟩
      rw [Metric.mem_ball] at hzc ⊢
      calc
        dist y c ≤ dist y z + dist z c := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          apply add_lt_add
          · rw [dist_comm]
            linarith
          · exact hzc
        _ = ε := by ring
  · exact Metric.isClosed_closedBall

/-- **Properness half of metric Hopf--Rinow.**

A complete locally compact metric length space is proper.  The proof follows
the printed source plan: compact-ball radii are nonempty; if bounded, their
supremum is again a compact radius and the compact-ball extension lemma gives
a contradiction.  Hence compact radii are unbounded and every closed ball is
a closed subset of a larger compact one. -/
theorem IsMetricLengthSpace.properSpace
    {X : Type*} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    (hX : IsMetricLengthSpace X) : ProperSpace X := by
  refine ⟨fun x R ↦ ?_⟩
  have hne : (compactBallRadii x).Nonempty := by
    obtain ⟨r, hr₀, hrcompact⟩ := Metric.exists_isCompact_closedBall x
    exact ⟨r, hr₀.le, hrcompact⟩
  have hunbounded : ¬ BddAbove (compactBallRadii x) := by
    intro hbdd
    let ρ := sSup (compactBallRadii x)
    have hρcompact : IsCompact (Metric.closedBall x ρ) := by
      exact hX.isCompact_closedBall_csSup x hne hbdd
    obtain ⟨r, hr⟩ := hne
    have hrρ : r ≤ ρ := le_csSup hbdd hr
    have hρ₀ : 0 ≤ ρ := hr.1.trans hrρ
    obtain ⟨ρ', hρρ', hρ'compact⟩ :=
      hX.exists_larger_isCompact_closedBall x hρ₀ hρcompact
    have hρ'mem : ρ' ∈ compactBallRadii x :=
      ⟨hρ₀.trans hρρ'.le, hρ'compact⟩
    exact (not_le_of_gt hρρ') (le_csSup hbdd hρ'mem)
  obtain ⟨r, hr, hRr⟩ := (not_bddAbove_iff.1 hunbounded R)
  exact hr.2.of_isClosed_subset Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall hRr.le)

/-- **Geodesic half of metric Hopf--Rinow.**

In a proper metric length space, every pair of points is joined by a
constant-speed minimizing geodesic.  We choose curves whose lengths tend to
the endpoint distance, reparameterize them with their arclength Lipschitz
constants, and apply Arzelà--Ascoli inside one compact closed ball.  Passing
the varying Lipschitz estimates to the limit gives the sharp constant
`dist x y`; the triangle inequality then forces equality on every
subinterval. -/
theorem IsMetricLengthSpace.geodesicSpace_of_proper
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : IsMetricLengthSpace X) : IsMetricGeodesicSpace X := by
  intro x y
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by
    simp only [ε]
    positivity
  choose γ hγcont hγjoins hγlength using
    fun n ↦ hX.exists_curve_length_lt x y (hεpos n)
  have hγfinite (n : ℕ) : curveLength (γ n) ≠ ∞ :=
    ne_top_of_lt (hγlength n)
  choose η hηjoins hηlip using
    fun n ↦ (γ n).exists_lipschitz_reparameterization
      (hγcont n) (hγfinite n)
  let C : ℝ≥0 := ⟨dist x y + 1, by positivity⟩
  have hlength_le_C (n : ℕ) : (curveLength (γ n)).toNNReal ≤ C := by
    change (curveLength (γ n)).toReal ≤ dist x y + 1
    have hreal : (curveLength (γ n)).toReal < dist x y + ε n :=
      ENNReal.toReal_lt_of_lt_ofReal (hγlength n)
    have hεle : ε n ≤ 1 := by
      simp only [ε]
      rw [div_le_one₀ (by positivity)]
      norm_num
    linarith
  have hηlipC (n : ℕ) : LipschitzWith C (η n) :=
    (hηlip n).weaken (hlength_le_C n)
  let a : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let B : Set X := Metric.closedBall x (dist x y + 1)
  have hηmem (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : η n t ∈ B := by
    have hdist_ta : dist t a ≤ 1 := by
      change dist (t : ℝ) 0 ≤ 1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      exact t.2.2
    have hxa : η n a = x := by
      rw [(hηjoins n).1]
      simpa [a] using (hγjoins n).1
    change dist (η n t) x ≤ dist x y + 1
    calc
      dist (η n t) x = dist (η n t) (η n a) := by rw [hxa]
      _ ≤ (C : ℝ) * dist t a :=
        (hηlipC n).dist_le_mul t a
      _ ≤ (dist x y + 1) * 1 := by
        exact mul_le_mul_of_nonneg_left hdist_ta (by positivity)
      _ = dist x y + 1 := by ring
  let ξ : ℕ → Curve 0 1 B := fun n t ↦ ⟨η n t, hηmem n t⟩
  have hξlip (n : ℕ) : LipschitzWith C (ξ n) := by
    exact (hηlipC n).subtype_mk (hηmem n)
  obtain ⟨φ, hφ, ξlim, hξlimlip, hξconv⟩ :=
    exists_uniformly_convergent_subsequence_of_lipschitz C ξ hξlip
  let ηlim : Curve 0 1 X := fun t ↦ (ξlim t : X)
  have hpoint (t : Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n ↦ η (φ n) t) atTop (nhds (ηlim t)) := by
    have ht := hξconv.tendsto_at t
    have ht' := continuous_subtype_val.continuousAt.tendsto.comp ht
    change Tendsto (fun n ↦ ((ξ (φ n) t : B) : X)) atTop
      (nhds ((ξlim t : B) : X))
    exact ht'
  have hηlim_a : ηlim a = x := by
    have hseq : (fun n ↦ η (φ n) a) = (fun _ : ℕ ↦ x) := by
      funext n
      rw [(hηjoins (φ n)).1]
      simpa [a] using (hγjoins (φ n)).1
    have hx : Tendsto (fun n ↦ η (φ n) a) atTop (nhds x) := by
      rw [hseq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hpoint a) hx
  have hηlim_b : ηlim b = y := by
    have hseq : (fun n ↦ η (φ n) b) = (fun _ : ℕ ↦ y) := by
      funext n
      rw [(hηjoins (φ n)).2]
      simpa [b] using (hγjoins (φ n)).2
    have hy : Tendsto (fun n ↦ η (φ n) b) atTop (nhds y) := by
      rw [hseq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hpoint b) hy
  have hεtend : Tendsto (fun n ↦ ε (φ n)) atTop (nhds 0) := by
    change Tendsto ((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ φ) atTop (nhds 0)
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  let D : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
  have hηlimlip : LipschitzWith D ηlim := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hdistlim :
        Tendsto (fun n ↦ dist (η (φ n) s) (η (φ n) t)) atTop
          (nhds (dist (ηlim s) (ηlim t))) :=
      (hpoint s).dist (hpoint t)
    have hrhslim :
        Tendsto (fun n ↦ (dist x y + ε (φ n)) * dist s t) atTop
          (nhds (dist x y * dist s t)) := by
      have hsum : Tendsto (fun n ↦ dist x y + ε (φ n)) atTop
          (nhds (dist x y + 0)) :=
        (tendsto_const_nhds (x := dist x y)).add hεtend
      simpa using hsum.mul_const (dist s t)
    change dist (ηlim s) (ηlim t) ≤ dist x y * dist s t
    apply le_of_tendsto_of_tendsto' hdistlim hrhslim
    intro n
    calc
      dist (η (φ n) s) (η (φ n) t) ≤
          ((curveLength (γ (φ n))).toNNReal : ℝ) * dist s t :=
        (hηlip (φ n)).dist_le_mul s t
      _ ≤ (dist x y + ε (φ n)) * dist s t := by
        apply mul_le_mul_of_nonneg_right _ dist_nonneg
        exact (ENNReal.toReal_lt_of_lt_ofReal (hγlength (φ n))).le
  refine ⟨ηlim, hηlimlip.continuous, ?_, ?_⟩
  · constructor
    · simpa [a] using hηlim_a
    · simpa [b] using hηlim_b
  · intro s t
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]
      exact this t s (le_of_not_ge hst)
    have hst_real : (s : ℝ) ≤ (t : ℝ) := hst
    have hdist_st : dist s t = (t : ℝ) - (s : ℝ) := by
      change dist (s : ℝ) (t : ℝ) = (t : ℝ) - (s : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst_real)]
      ring
    have hdist_as : dist a s = (s : ℝ) := by
      change dist (0 : ℝ) (s : ℝ) = (s : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr s.2.1)]
      ring
    have hdist_tb : dist t b = 1 - (t : ℝ) := by
      change dist (t : ℝ) 1 = 1 - (t : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.2.2)]
      ring
    have hxs : dist x (ηlim s) ≤ dist x y * (s : ℝ) := by
      calc
        dist x (ηlim s) = dist (ηlim a) (ηlim s) := by rw [hηlim_a]
        _ ≤ (D : ℝ) * dist a s := hηlimlip.dist_le_mul a s
        _ = dist x y * (s : ℝ) := by rw [hdist_as]; rfl
    have hty : dist (ηlim t) y ≤ dist x y * (1 - (t : ℝ)) := by
      calc
        dist (ηlim t) y = dist (ηlim t) (ηlim b) := by rw [hηlim_b]
        _ ≤ (D : ℝ) * dist t b := hηlimlip.dist_le_mul t b
        _ = dist x y * (1 - (t : ℝ)) := by rw [hdist_tb]; rfl
    have hst_upper :
        dist (ηlim s) (ηlim t) ≤ dist x y * ((t : ℝ) - (s : ℝ)) := by
      calc
        dist (ηlim s) (ηlim t) ≤ (D : ℝ) * dist s t :=
          hηlimlip.dist_le_mul s t
        _ = dist x y * ((t : ℝ) - (s : ℝ)) := by rw [hdist_st]; rfl
    have htriangle :
        dist x y ≤ dist x (ηlim s) + dist (ηlim s) (ηlim t) +
          dist (ηlim t) y := by
      calc
        dist x y ≤ dist x (ηlim s) + dist (ηlim s) y := dist_triangle _ _ _
        _ ≤ dist x (ηlim s) +
            (dist (ηlim s) (ηlim t) + dist (ηlim t) y) := by
          gcongr
          exact dist_triangle _ _ _
        _ = dist x (ηlim s) + dist (ηlim s) (ηlim t) +
            dist (ηlim t) y := by ring
    have heq :
        dist (ηlim s) (ηlim t) = dist x y * ((t : ℝ) - (s : ℝ)) := by
      apply le_antisymm hst_upper
      nlinarith [show 0 ≤ dist x y from dist_nonneg]
    rw [heq, abs_of_nonpos (sub_nonpos.mpr hst_real)]
    ring

/-- **Metric Hopf--Rinow theorem.**  A complete locally compact metric
length space is both proper and geodesic. -/
theorem metric_hopf_rinow
    {X : Type*} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    (hX : IsMetricLengthSpace X) :
    ProperSpace X ∧ IsMetricGeodesicSpace X := by
  let hproper : ProperSpace X := hX.properSpace
  letI := hproper
  exact ⟨hproper, hX.geodesicSpace_of_proper⟩

/-- In particular, a proper metric length space is geodesic. -/
theorem proper_lengthSpace_geodesic
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : IsMetricLengthSpace X) : IsMetricGeodesicSpace X :=
  hX.geodesicSpace_of_proper

end

end Poincare.Geometrization.Chapter03
