module

public import Poincare.Geometrization.Chapter04.FiniteRadialComparison
public import Poincare.Geometrization.Chapter04.FiniteConfigurationLimit

@[expose] public section

/-!
# GC blueprint, Chapter 4: uniform finite-distance stability

This file proves AC31 using compactness of bounded arrays of five-point
distances.  The labels `0,1,2,3,4` represent `q,x,y,u,v`.  The defect bound
is chosen for these real arrays before any metric-space carrier is supplied.
The limit may identify labels; its separation quotient is the metric space
to which AC30 applies.
-/

open Filter Set Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- The radial and separation inequalities in AC31, written on the five
fixed labels `q,x,y,u,v`.  The defect `η` is an independent real parameter. -/
structure ApproximateRadialFivePoint
    (d : Fin 5 → Fin 5 → ℝ) (a D t ε η : ℝ) : Prop where
  qx_bounds : a ≤ d 0 1 ∧ d 0 1 ≤ D
  qy_bounds : a ≤ d 0 2 ∧ d 0 2 ≤ D
  xy_separation : ε ≤ d 1 2
  qu_eq : d 0 3 = t * d 0 1
  ux_bounds : (1 - t) * d 0 1 ≤ d 3 1 ∧ d 3 1 ≤ (1 - t) * d 0 1 + η
  qv_eq : d 0 4 = t * d 0 2
  vy_bounds : (1 - t) * d 0 2 ≤ d 4 2 ∧ d 4 2 ≤ (1 - t) * d 0 2 + η

/-- All radial constraints pass to coordinatewise limits, including a
varying defect parameter.  In particular a defect tending to zero produces
the exact radial equalities required by AC30. -/
theorem ApproximateRadialFivePoint.of_tendsto
    {d : ℕ → Fin 5 → Fin 5 → ℝ} {l : Fin 5 → Fin 5 → ℝ}
    {a D t ε η : ℝ} {δ : ℕ → ℝ}
    (hdata : ∀ k, ApproximateRadialFivePoint (d k) a D t ε (δ k))
    (hlim : ∀ i j, Tendsto (fun k ↦ d k i j) atTop (𝓝 (l i j)))
    (hδ : Tendsto δ atTop (𝓝 η)) :
    ApproximateRadialFivePoint l a D t ε η := by
  refine {
    qx_bounds := ?_
    qy_bounds := ?_
    xy_separation := ?_
    qu_eq := ?_
    ux_bounds := ?_
    qv_eq := ?_
    vy_bounds := ?_ }
  · exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim 0 1)
        (fun k ↦ (hdata k).qx_bounds.1),
      le_of_tendsto_of_tendsto' (hlim 0 1) tendsto_const_nhds
        (fun k ↦ (hdata k).qx_bounds.2)⟩
  · exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim 0 2)
        (fun k ↦ (hdata k).qy_bounds.1),
      le_of_tendsto_of_tendsto' (hlim 0 2) tendsto_const_nhds
        (fun k ↦ (hdata k).qy_bounds.2)⟩
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim 1 2)
      (fun k ↦ (hdata k).xy_separation)
  · exact le_antisymm
      (le_of_tendsto_of_tendsto' (hlim 0 3)
        (tendsto_const_nhds.mul (hlim 0 1)) (fun k ↦ (hdata k).qu_eq.le))
      (le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hlim 0 1))
        (hlim 0 3) (fun k ↦ (hdata k).qu_eq.ge))
  · exact ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hlim 0 1))
        (hlim 3 1) (fun k ↦ (hdata k).ux_bounds.1),
      le_of_tendsto_of_tendsto' (hlim 3 1)
        ((tendsto_const_nhds.mul (hlim 0 1)).add hδ)
        (fun k ↦ (hdata k).ux_bounds.2)⟩
  · exact le_antisymm
      (le_of_tendsto_of_tendsto' (hlim 0 4)
        (tendsto_const_nhds.mul (hlim 0 2)) (fun k ↦ (hdata k).qv_eq.le))
      (le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hlim 0 2))
        (hlim 0 4) (fun k ↦ (hdata k).qv_eq.ge))
  · exact ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hlim 0 2))
        (hlim 4 2) (fun k ↦ (hdata k).vy_bounds.1),
      le_of_tendsto_of_tendsto' (hlim 4 2)
        ((tendsto_const_nhds.mul (hlim 0 2)).add hδ)
        (fun k ↦ (hdata k).vy_bounds.2)⟩

/-- The uniform defect is chosen on the fixed space of real distance arrays.
The metric realization appears only after taking a convergent subsequence,
so collisions between limiting labels are allowed. -/
theorem uniform_finite_distance_stability_arrays
    {a D t ε : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (ht0 : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : FiniteDistanceArray (Fin 5),
      FiniteDistanceArray.IsPseudoMetric d →
      FiniteDistanceArray.HasFourPointComparison d →
      (∀ i j, d i j ∈ Set.Icc 0 (2 * D)) →
      ApproximateRadialFivePoint d a D t ε η →
      ((t * D / Real.sinh D) / 2) * d 1 2 ≤ d 3 4 := by
  classical
  by_contra h
  push Not at h
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by intro k; dsimp only [δ]; positivity
  have hbad : ∀ k, ∃ d : FiniteDistanceArray (Fin 5),
      FiniteDistanceArray.IsPseudoMetric d ∧
      FiniteDistanceArray.HasFourPointComparison d ∧
      (∀ i j, d i j ∈ Set.Icc 0 (2 * D)) ∧
      ApproximateRadialFivePoint d a D t ε (δ k) ∧
      d 3 4 < ((t * D / Real.sinh D) / 2) * d 1 2 := by
    intro k
    exact h (δ k) (hδpos k)
  choose d hd hfour hbound hdata hviolate using hbad
  obtain ⟨l, _hlBound, φ, hφ, hlim⟩ :=
    FiniteDistanceArray.exists_bounded_subsequence d hbound
  have hlPseudo : FiniteDistanceArray.IsPseudoMetric l :=
    FiniteDistanceArray.isPseudoMetric_of_tendsto (fun k ↦ hd (φ k)) hlim
  have hlFour : FiniteDistanceArray.HasFourPointComparison l :=
    FiniteDistanceArray.hasFourPointComparison_of_tendsto (fun k ↦ hfour (φ k)) hlim
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlData : ApproximateRadialFivePoint l a D t ε 0 :=
    ApproximateRadialFivePoint.of_tendsto (fun k ↦ hdata (φ k)) hlim
      (hδlim.comp hφ.tendsto_atTop)
  have hlux : l 3 1 = (1 - t) * l 0 1 := by
    exact le_antisymm (by simpa only [add_zero] using hlData.ux_bounds.2)
      hlData.ux_bounds.1
  have hlvy : l 4 2 = (1 - t) * l 0 2 := by
    exact le_antisymm (by simpa only [add_zero] using hlData.vy_bounds.2)
      hlData.vy_bounds.1
  have hcomparison : (t * D / Real.sinh D) * l 1 2 ≤ l 3 4 := by
    have h := finite_radial_comparison_on
      (FiniteDistanceArray.four_point_realization hlPseudo hlFour)
      (q := FiniteDistanceArray.point hlPseudo 0)
      (x := FiniteDistanceArray.point hlPseudo 1)
      (y := FiniteDistanceArray.point hlPseudo 2)
      (u := FiniteDistanceArray.point hlPseudo 3)
      (v := FiniteDistanceArray.point hlPseudo 4)
      (by trivial) (by trivial) (by trivial) (by trivial) (by trivial)
      (by simpa only [FiniteDistanceArray.dist_point_eq] using ha.trans_le hlData.qx_bounds.1)
      (by simpa only [FiniteDistanceArray.dist_point_eq] using hlData.qx_bounds.2)
      (by simpa only [FiniteDistanceArray.dist_point_eq] using ha.trans_le hlData.qy_bounds.1)
      (by simpa only [FiniteDistanceArray.dist_point_eq] using hlData.qy_bounds.2)
      ht0 ht1
      (by simpa only [FiniteDistanceArray.dist_point_eq] using hlData.qu_eq)
      (by simpa only [FiniteDistanceArray.dist_point_eq] using hlux)
      (by simpa only [FiniteDistanceArray.dist_point_eq] using hlData.qv_eq)
      (by simpa only [FiniteDistanceArray.dist_point_eq] using hlvy)
    simpa only [FiniteDistanceArray.dist_point_eq] using h
  have hviolateLimit : l 3 4 ≤ ((t * D / Real.sinh D) / 2) * l 1 2 :=
    le_of_tendsto_of_tendsto' (hlim 3 4)
      (tendsto_const_nhds.mul (hlim 1 2)) (fun k ↦ (hviolate (φ k)).le)
  have hpositive := mul_pos
    (finite_radial_factor_pos (ha.trans_le haD) ht0)
    (hε.trans_le hlData.xy_separation)
  nlinarith

universe u

/-- **AC31, uniform finite-distance stability.**

The existential quantifier for `η` precedes the metric-space carrier, so the
same positive defect works for all five-point metric configurations in any
fixed universe.  Its construction uses only `a`, `D`, `t`, and `ε`. -/
theorem uniform_finite_distance_stability
    {a D t ε : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (ht0 : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {X : Type u} [MetricSpace X] (q x y u v : X),
      HasFourPointLowerComparisonAtMinusOneOn ({q, x, y, u, v} : Set X) →
      (a ≤ dist q x ∧ dist q x ≤ D) →
      (a ≤ dist q y ∧ dist q y ≤ D) → ε ≤ dist x y →
      dist q u = t * dist q x →
      ((1 - t) * dist q x ≤ dist u x ∧ dist u x ≤ (1 - t) * dist q x + η) →
      dist q v = t * dist q y →
      ((1 - t) * dist q y ≤ dist v y ∧ dist v y ≤ (1 - t) * dist q y + η) →
      ((t * D / Real.sinh D) / 2) * dist x y ≤ dist u v := by
  obtain ⟨η, hη, hstable⟩ := uniform_finite_distance_stability_arrays ha haD ht0 ht1 hε
  refine ⟨η, hη, ?_⟩
  intro X inst q x y u v hfour hqx hqy hxy hqu hux hqv hvy
  let p : Fin 5 → X := ![q, x, y, u, v]
  let d : FiniteDistanceArray (Fin 5) := fun i j ↦ dist (p i) (p j)
  have hd : FiniteDistanceArray.IsPseudoMetric d :=
    FiniteDistanceArray.isPseudoMetric_dist p
  have hpMem : ∀ i, p i ∈ ({q, x, y, u, v} : Set X) := by
    intro i
    fin_cases i <;> simp [p]
  have hdFour : FiniteDistanceArray.HasFourPointComparison d :=
    FiniteDistanceArray.hasFourPointComparison_dist hfour p hpMem
  have hpD : ∀ i, dist q (p i) ≤ D := by
    intro i
    fin_cases i
    · change dist q q ≤ D
      simpa only [dist_self] using (ha.trans_le haD).le
    · exact hqx.2
    · exact hqy.2
    · change dist q u ≤ D
      rw [hqu]
      calc
        t * dist q x ≤ dist q x := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right ht1.le (dist_nonneg (x := q) (y := x))
        _ ≤ D := hqx.2
    · change dist q v ≤ D
      rw [hqv]
      calc
        t * dist q y ≤ dist q y := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right ht1.le (dist_nonneg (x := q) (y := y))
        _ ≤ D := hqy.2
  have hdBound : ∀ i j, d i j ∈ Set.Icc 0 (2 * D) := by
    intro i j
    refine ⟨dist_nonneg, ?_⟩
    calc
      d i j ≤ dist (p i) q + dist q (p j) := dist_triangle _ _ _
      _ = dist q (p i) + dist q (p j) := by rw [dist_comm (p i) q]
      _ ≤ D + D := add_le_add (hpD i) (hpD j)
      _ = 2 * D := by ring
  have hradial : ApproximateRadialFivePoint d a D t ε η :=
    ⟨hqx, hqy, hxy, hqu, hux, hqv, hvy⟩
  exact hstable d hd hdFour hdBound hradial

/-- The common-region form of AC31, used for finite packing transport.
The defect is still chosen before the ambient metric space or region. -/
theorem uniform_finite_distance_stability_on
    {a D t ε : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (ht0 : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {X : Type u} [MetricSpace X] {Ω : Set X},
      HasFourPointLowerComparisonAtMinusOneOn Ω → ∀ {q x y u v : X},
      q ∈ Ω → x ∈ Ω → y ∈ Ω → u ∈ Ω → v ∈ Ω →
      (a ≤ dist q x ∧ dist q x ≤ D) →
      (a ≤ dist q y ∧ dist q y ≤ D) → ε ≤ dist x y →
      dist q u = t * dist q x →
      ((1 - t) * dist q x ≤ dist u x ∧ dist u x ≤ (1 - t) * dist q x + η) →
      dist q v = t * dist q y →
      ((1 - t) * dist q y ≤ dist v y ∧ dist v y ≤ (1 - t) * dist q y + η) →
      ((t * D / Real.sinh D) / 2) * dist x y ≤ dist u v := by
  obtain ⟨η, hη, hstable⟩ := uniform_finite_distance_stability.{u} ha haD ht0 ht1 hε
  refine ⟨η, hη, ?_⟩
  intro X inst Ω hfour q x y u v hq hx hy hu hv hqx hqy hxy hqu hux hqv hvy
  have hsubset : ({q, x, y, u, v} : Set X) ⊆ Ω := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  apply hstable q x y u v ?_ hqx hqy hxy hqu hux hqv hvy
  intro w hw z hz z' hz' z'' hz''
  exact hfour w (hsubset hw) z (hsubset hz) z' (hsubset hz') z'' (hsubset hz'')

end

end Poincare.Geometrization.Chapter04
