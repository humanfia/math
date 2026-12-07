import Submission.SphereTheorem.GlobalGeodesic
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Topology.UniformSpace.Ascoli

open scoped Bundle ContDiff Interval Manifold Topology ENNReal
open Bundle Set Metric
open Filter

namespace Submission.SphereTheorem

structure IsMetricSegment {X : Type*} [PseudoMetricSpace X]
    (p q : X) (curve : ℝ → X) : Prop where
  start_eq : curve 0 = p
  end_eq : curve 1 = q
  dist_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    dist (curve s) (curve t) = |t - s| * dist p q

noncomputable def joinMetricSegments {X : Type*} [PseudoMetricSpace X]
    (left right : ℝ → X) (time : ℝ) : X :=
  if time ≤ (1 : ℝ) / 2 then left (2 * time) else right (2 * time - 1)

lemma joinMetricSegments_apply_of_le {X : Type*} [PseudoMetricSpace X]
    (left right : ℝ → X)
    {time : ℝ} (htime : time ≤ (1 : ℝ) / 2) :
    joinMetricSegments left right time = left (2 * time) := by
  rw [joinMetricSegments, if_pos htime]

lemma joinMetricSegments_apply_of_lt {X : Type*} [PseudoMetricSpace X]
    (left right : ℝ → X)
    {time : ℝ} (htime : (1 : ℝ) / 2 < time) :
    joinMetricSegments left right time = right (2 * time - 1) := by
  rw [joinMetricSegments, if_neg (not_le_of_gt htime)]

set_option maxHeartbeats 1000000 in
theorem IsMetricSegment.join_at_midpoint
    {X : Type*} [PseudoMetricSpace X]
    {p midpoint q : X} {left right : ℝ → X}
    (hleft : IsMetricSegment p midpoint left)
    (hright : IsMetricSegment midpoint q right)
    (hmidpointLeft : dist p midpoint = dist p q / 2)
    (hmidpointRight : dist midpoint q = dist p q / 2) :
    IsMetricSegment p q (joinMetricSegments left right) := by
  have hdistanceNonneg : 0 ≤ dist p q := dist_nonneg
  refine ⟨?_, ?_, ?_⟩
  · norm_num [joinMetricSegments, hleft.start_eq]
  · norm_num [joinMetricSegments, hright.end_eq]
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  by_cases htleft : t ≤ 1 / 2
  · have hsleft : s ≤ 1 / 2 := hst.trans htleft
    rw [joinMetricSegments_apply_of_le left right hsleft,
      joinMetricSegments_apply_of_le left right htleft,
      hleft.dist_eq (2 * s) (by constructor <;> linarith [hs.1, hs.2])
        (2 * t) (by constructor <;> linarith [ht.1, ht.2]),
      hmidpointLeft]
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * t - 2 * s)]
    ring
  by_cases hsright : 1 / 2 < s
  · have htright : 1 / 2 < t := hsright.trans_le hst
    rw [joinMetricSegments_apply_of_lt left right hsright,
      joinMetricSegments_apply_of_lt left right htright,
      hright.dist_eq (2 * s - 1) (by constructor <;> linarith [hs.1, hs.2])
        (2 * t - 1) (by constructor <;> linarith [ht.1, ht.2]),
      hmidpointRight]
    rw [abs_of_nonneg (by linarith : 0 ≤ (2 * t - 1) - (2 * s - 1))]
    ring
  · have hsleft : s ≤ 1 / 2 := le_of_not_gt hsright
    have htright : 1 / 2 < t := lt_of_not_ge htleft
    rw [joinMetricSegments_apply_of_le left right hsleft,
      joinMetricSegments_apply_of_lt left right htright]
    have hsLeftMem : 2 * s ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hs.1]
    have htRightMem : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [ht.2]
    have hleftToMidpoint : dist (left (2 * s)) midpoint =
        (1 / 2 - s) * dist p q := by
      rw [← hleft.end_eq,
        hleft.dist_eq (2 * s) hsLeftMem 1 (by constructor <;> norm_num),
        hmidpointLeft]
      rw [abs_of_nonneg (by linarith : 0 ≤ (1 : ℝ) - 2 * s)]
      ring
    have hmidpointToRight : dist midpoint (right (2 * t - 1)) =
        (t - 1 / 2) * dist p q := by
      rw [← hright.start_eq,
        hright.dist_eq 0 (by constructor <;> norm_num) (2 * t - 1) htRightMem,
        hmidpointRight]
      rw [abs_of_nonneg (by linarith : 0 ≤ (2 * t - 1) - 0)]
      ring
    apply le_antisymm
    · calc
        dist (left (2 * s)) (right (2 * t - 1)) ≤
            dist (left (2 * s)) midpoint + dist midpoint (right (2 * t - 1)) :=
          dist_triangle _ _ _
        _ = (t - s) * dist p q := by
          rw [hleftToMidpoint, hmidpointToRight]
          ring
    · have hpToLeft : dist p (left (2 * s)) = s * dist p q := by
        calc
          dist p (left (2 * s)) = dist (left 0) (left (2 * s)) := by
            rw [hleft.start_eq]
          _ = |2 * s - 0| * dist p midpoint :=
            hleft.dist_eq 0 (by constructor <;> norm_num) (2 * s) hsLeftMem
          _ = s * dist p q := by
            rw [hmidpointLeft,
              abs_of_nonneg (sub_nonneg.mpr (mul_nonneg (by norm_num) hs.1))]
            ring
      have hrightToQ : dist (right (2 * t - 1)) q = (1 - t) * dist p q := by
        calc
          dist (right (2 * t - 1)) q = dist (right (2 * t - 1)) (right 1) := by
            rw [hright.end_eq]
          _ = |1 - (2 * t - 1)| * dist midpoint q :=
            hright.dist_eq (2 * t - 1) htRightMem 1 (by constructor <;> norm_num)
          _ = (1 - t) * dist p q := by
            rw [hmidpointRight,
              abs_of_nonneg (by linarith [ht.2] : 0 ≤ (1 : ℝ) - (2 * t - 1))]
            ring
      have hglobal := dist_triangle4 p (left (2 * s))
        (right (2 * t - 1)) q
      rw [hpToLeft, hrightToQ] at hglobal
      linarith

noncomputable def joinMetricSegmentsAt
    {X : Type*} [PseudoMetricSpace X]
    (left right : ℝ → X) (cut time : ℝ) : X :=
  if time ≤ cut then left (time / cut)
  else right ((time - cut) / (1 - cut))

lemma joinMetricSegmentsAt_apply_of_le
    {X : Type*} [PseudoMetricSpace X]
    (left right : ℝ → X) (cut : ℝ)
    {time : ℝ} (htime : time ≤ cut) :
    joinMetricSegmentsAt left right cut time = left (time / cut) := by
  rw [joinMetricSegmentsAt, if_pos htime]

lemma joinMetricSegmentsAt_apply_of_lt
    {X : Type*} [PseudoMetricSpace X]
    (left right : ℝ → X) (cut : ℝ)
    {time : ℝ} (htime : cut < time) :
    joinMetricSegmentsAt left right cut time =
      right ((time - cut) / (1 - cut)) := by
  rw [joinMetricSegmentsAt, if_neg (not_le_of_gt htime)]

set_option maxHeartbeats 1000000 in
theorem IsMetricSegment.join_at_proportional_cut
    {X : Type*} [PseudoMetricSpace X]
    {p middle q : X} {left right : ℝ → X}
    (hleft : IsMetricSegment p middle left)
    (hright : IsMetricSegment middle q right)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1)
    (hleftDistance : dist p middle = cut * dist p q)
    (hrightDistance : dist middle q = (1 - cut) * dist p q) :
    IsMetricSegment p q (joinMetricSegmentsAt left right cut) := by
  have hcutNe : cut ≠ 0 := ne_of_gt hcutPositive
  have honeCutPositive : 0 < 1 - cut := sub_pos.mpr hcutOne
  have honeCutNe : 1 - cut ≠ 0 := ne_of_gt honeCutPositive
  refine ⟨?_, ?_, ?_⟩
  · rw [joinMetricSegmentsAt_apply_of_le left right cut hcutPositive.le]
    simp only [zero_div, hleft.start_eq]
  · rw [joinMetricSegmentsAt_apply_of_lt left right cut hcutOne]
    have hscaled : ((1 : ℝ) - cut) / (1 - cut) = 1 :=
      div_self honeCutNe
    rw [hscaled, hright.end_eq]
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  by_cases htleft : t ≤ cut
  · have hsleft : s ≤ cut := hst.trans htleft
    have hsScaled : s / cut ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hs.1 hcutPositive.le
      · exact (div_le_one hcutPositive).2 hsleft
    have htScaled : t / cut ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg ht.1 hcutPositive.le
      · exact (div_le_one hcutPositive).2 htleft
    rw [joinMetricSegmentsAt_apply_of_le left right cut hsleft,
      joinMetricSegmentsAt_apply_of_le left right cut htleft,
      hleft.dist_eq (s / cut) hsScaled (t / cut) htScaled,
      hleftDistance]
    rw [abs_of_nonneg
      ((div_le_div_iff_of_pos_right hcutPositive).2 hst |> sub_nonneg.mpr)]
    field_simp
  by_cases hsright : cut < s
  · have htright : cut < t := hsright.trans_le hst
    have hsScaled : (s - cut) / (1 - cut) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hsright.le) honeCutPositive.le
      · exact (div_le_one honeCutPositive).2 (by linarith [hs.2])
    have htScaled : (t - cut) / (1 - cut) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr htright.le) honeCutPositive.le
      · exact (div_le_one honeCutPositive).2 (by linarith [ht.2])
    rw [joinMetricSegmentsAt_apply_of_lt left right cut hsright,
      joinMetricSegmentsAt_apply_of_lt left right cut htright,
      hright.dist_eq ((s - cut) / (1 - cut)) hsScaled
        ((t - cut) / (1 - cut)) htScaled,
      hrightDistance]
    rw [abs_of_nonneg
      ((div_le_div_iff_of_pos_right honeCutPositive).2
        (by linarith : s - cut ≤ t - cut) |> sub_nonneg.mpr)]
    field_simp
    ring
  · have hsleft : s ≤ cut := le_of_not_gt hsright
    have htright : cut < t := lt_of_not_ge htleft
    have hsScaled : s / cut ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hs.1 hcutPositive.le
      · exact (div_le_one hcutPositive).2 hsleft
    have htScaled : (t - cut) / (1 - cut) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr htright.le) honeCutPositive.le
      · exact (div_le_one honeCutPositive).2 (by linarith [ht.2])
    rw [joinMetricSegmentsAt_apply_of_le left right cut hsleft,
      joinMetricSegmentsAt_apply_of_lt left right cut htright]
    have hleftToMiddle :
        dist (left (s / cut)) middle = (cut - s) * dist p q := by
      rw [← hleft.end_eq,
        hleft.dist_eq (s / cut) hsScaled 1 (by constructor <;> norm_num),
        hleftDistance]
      rw [abs_of_nonneg (by
        exact sub_nonneg.mpr ((div_le_one hcutPositive).2 hsleft))]
      field_simp
    have hmiddleToRight :
        dist middle (right ((t - cut) / (1 - cut))) =
          (t - cut) * dist p q := by
      rw [← hright.start_eq,
        hright.dist_eq 0 (by constructor <;> norm_num)
          ((t - cut) / (1 - cut)) htScaled,
        hrightDistance]
      rw [abs_of_nonneg (by
        simpa only [sub_zero] using
          div_nonneg (sub_nonneg.mpr htright.le) honeCutPositive.le)]
      field_simp
      ring
    apply le_antisymm
    · calc
        dist (left (s / cut)) (right ((t - cut) / (1 - cut))) ≤
            dist (left (s / cut)) middle +
              dist middle (right ((t - cut) / (1 - cut))) :=
          dist_triangle _ _ _
        _ = (t - s) * dist p q := by
          rw [hleftToMiddle, hmiddleToRight]
          ring
    · have hpToLeft :
          dist p (left (s / cut)) = s * dist p q := by
        calc
          dist p (left (s / cut)) =
              dist (left 0) (left (s / cut)) := by rw [hleft.start_eq]
          _ = |s / cut - 0| * dist p middle :=
            hleft.dist_eq 0 (by constructor <;> norm_num)
              (s / cut) hsScaled
          _ = s * dist p q := by
            rw [sub_zero, hleftDistance,
              abs_of_nonneg
                (div_nonneg hs.1 hcutPositive.le)]
            field_simp
      have hrightToQ :
          dist (right ((t - cut) / (1 - cut))) q =
            (1 - t) * dist p q := by
        calc
          dist (right ((t - cut) / (1 - cut))) q =
              dist (right ((t - cut) / (1 - cut))) (right 1) := by
                rw [hright.end_eq]
          _ = |1 - (t - cut) / (1 - cut)| * dist middle q :=
            hright.dist_eq ((t - cut) / (1 - cut)) htScaled
              1 (by constructor <;> norm_num)
          _ = (1 - t) * dist p q := by
            rw [hrightDistance,
              abs_of_nonneg (by
                exact sub_nonneg.mpr
                  ((div_le_one honeCutPositive).2 (by linarith [ht.2])))]
            field_simp
            ring
      have hglobal := dist_triangle4 p (left (s / cut))
        (right ((t - cut) / (1 - cut))) q
      rw [hpToLeft, hrightToQ] at hglobal
      linarith

theorem IsMetricSegment.lipschitzOn
    {X : Type*} [PseudoMetricSpace X]
    {p q : X} {curve : ℝ → X} (hcurve : IsMetricSegment p q curve) :
    LipschitzOnWith ⟨dist p q, dist_nonneg⟩ curve (Icc (0 : ℝ) 1) := by
  let speed : NNReal := ⟨dist p q, dist_nonneg⟩
  change LipschitzOnWith speed curve (Icc (0 : ℝ) 1)
  intro s hs t ht
  rw [edist_dist, hcurve.dist_eq s hs t ht, ENNReal.ofReal_mul
    (abs_nonneg _), show (speed : ENNReal) = ENNReal.ofReal (dist p q) by
      rw [ENNReal.coe_nnreal_eq]
      rfl,
    edist_dist, Real.dist_eq, abs_sub_comm]
  exact le_of_eq (mul_comm _ _)

theorem IsMetricSegment.continuousOn
    {X : Type*} [PseudoMetricSpace X]
    {p q : X} {curve : ℝ → X} (hcurve : IsMetricSegment p q curve) :
    ContinuousOn curve (Icc (0 : ℝ) 1) :=
  hcurve.lipschitzOn.continuousOn

noncomputable def curveVelocityAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    (curve : ℝ → X) (time : ℝ) : TangentSpace I (curve time) :=
  Submission.GeodesicODE.modelToTangent I (curve time) (curve time)
    (deriv (fun s => extChartAt I (curve time) (curve s)) time)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

noncomputable def minimizingNormalPackage (p : M) :
    Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p :=
  Classical.choice
    (Submission.NormalNeighborhood.totallyNormal_manifold_local_equiv_two I M p)

noncomputable def minimizingCoordinatePackage (p : M) :=
  (minimizingNormalPackage (I := I) p).coordinatePackage

noncomputable def minimizingLowerPackage (p : M) :=
  (minimizingCoordinatePackage (I := I) p).toTotallyNormalCoordinatePackage

noncomputable def minimizingNormalRadius (p : M) : ℝ :=
  Classical.choose
    (Submission.NormalNeighborhood.stronglyConvex_ball
      (minimizingCoordinatePackage (I := I) p))

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem minimizingNormalRadius_spec (p : M) :
    0 < minimizingNormalRadius (I := I) p ∧
      ball (minimizingCoordinatePackage (I := I) p).center
          (minimizingNormalRadius (I := I) p) ⊆
        ball (minimizingCoordinatePackage (I := I) p).center
          (minimizingCoordinatePackage (I := I) p).pairRadius ∧
      ∀ x ∈ ball (minimizingCoordinatePackage (I := I) p).center
          (minimizingNormalRadius (I := I) p),
        ∀ y ∈ ball (minimizingCoordinatePackage (I := I) p).center
            (minimizingNormalRadius (I := I) p),
          CMDiff[Icc 0 (minimizingLowerPackage (I := I) p).time] 1
              ((minimizingLowerPackage (I := I) p).radialPathBetween x y) ∧
          (minimizingLowerPackage (I := I) p).radialPathBetween x y 0 =
              (extChartAt I p).symm x ∧
          (minimizingLowerPackage (I := I) p).radialPathBetween x y
                  (minimizingLowerPackage (I := I) p).time =
              (extChartAt I p).symm y ∧
          (∀ t ∈ Icc 0 (minimizingLowerPackage (I := I) p).time,
            (minimizingLowerPackage (I := I) p).radialPathBetween x y t ∈
              (minimizingLowerPackage (I := I) p).coordinateBall) ∧
          Manifold.pathELength I
              ((minimizingLowerPackage (I := I) p).radialPathBetween x y)
              0 (minimizingLowerPackage (I := I) p).time =
            Manifold.riemannianEDist I
              ((extChartAt I p).symm x) ((extChartAt I p).symm y) ∧
          ∀ s ∈ Icc 0 (minimizingLowerPackage (I := I) p).time,
            ∀ t ∈ Icc 0 (minimizingLowerPackage (I := I) p).time,
              Manifold.riemannianEDist I
                  ((minimizingLowerPackage (I := I) p).radialPathBetween x y s)
                  ((minimizingLowerPackage (I := I) p).radialPathBetween x y t) =
                ENNReal.ofReal (|t - s| * Real.sqrt
                  (Submission.NormalNeighborhood.coordinateEnergy I M p
                    ((minimizingLowerPackage (I := I) p).initialState x y))) := by
  simpa only [minimizingNormalRadius, minimizingCoordinatePackage,
    minimizingLowerPackage] using
      (Classical.choose_spec
        (Submission.NormalNeighborhood.stronglyConvex_ball
          (minimizingCoordinatePackage (I := I) p)))

noncomputable def minimizingNormalSet (p : M) : Set M :=
  (extChartAt I p).source ∩ extChartAt I p ⁻¹' ball
    (minimizingCoordinatePackage (I := I) p).center
      (minimizingNormalRadius (I := I) p)

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem minimizingNormalSet_isOpen (p : M) :
    IsOpen (minimizingNormalSet (I := I) p) := by
  simpa only [minimizingNormalSet, extChartAt_source] using
    (isOpen_extChartAt_preimage p (isOpen_ball : IsOpen
      (ball (minimizingCoordinatePackage (I := I) p).center
        (minimizingNormalRadius (I := I) p))))

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem center_mem_minimizingNormalSet (p : M) :
    p ∈ minimizingNormalSet (I := I) p := by
  refine ⟨mem_extChartAt_source p, ?_⟩
  rw [mem_preimage, mem_ball,
    (minimizingCoordinatePackage (I := I) p).center_eq, dist_self]
  exact (minimizingNormalRadius_spec (I := I) p).1

private noncomputable def localMetricRadialRadius (p : M) : ℝ :=
  Classical.choose
    (Submission.NormalNeighborhood.metricGeodesic_local_radial
      (minimizingNormalPackage (I := I) p))

noncomputable def metricRadialRadius (p : M) : ℝ :=
  min (localMetricRadialRadius (I := I) p) (minimizingNormalRadius (I := I) p)

omit [CompleteSpace E] in
theorem metricRadialRadius_spec (p : M) :
    0 < metricRadialRadius (I := I) p ∧
      ball (minimizingCoordinatePackage (I := I) p).center
          (metricRadialRadius (I := I) p) ⊆
        ball (minimizingCoordinatePackage (I := I) p).center
          (minimizingCoordinatePackage (I := I) p).pairRadius ∧
      ∀ (curve : ℝ → M) (a b speed : ℝ), a < b → 0 < speed →
        (∀ t ∈ Icc a b,
          curve t ∈ (extChartAt I p).source ∧
            extChartAt I p (curve t) ∈
              ball (minimizingCoordinatePackage (I := I) p).center
                (metricRadialRadius (I := I) p)) →
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
          Manifold.riemannianEDist I (curve s) (curve t) =
            ENNReal.ofReal (|t - s| * speed)) →
        ∀ t ∈ Icc a b,
          curve t =
            ((minimizingNormalPackage (I := I) p).radialOrbit
              (curve a) (curve b)
              ((minimizingCoordinatePackage (I := I) p).time *
                (t - a) / (b - a))).1 := by
  obtain ⟨hlocPos, hlocSubset, hloc⟩ := Classical.choose_spec
    (Submission.NormalNeighborhood.metricGeodesic_local_radial
      (minimizingNormalPackage (I := I) p))
  refine ⟨lt_min hlocPos (minimizingNormalRadius_spec (I := I) p).1, ?_, ?_⟩
  · intro x hx
    apply hlocSubset
    rw [mem_ball] at hx ⊢
    exact hx.trans_le (min_le_left _ _)
  · intro curve a b speed hab hspeed hlocal hdist
    apply hloc curve a b speed hab hspeed ?_ hdist
    intro t ht
    have hpoint := hlocal t ht
    refine ⟨hpoint.1, ?_⟩
    rw [mem_ball] at hpoint ⊢
    exact hpoint.2.trans_le (min_le_left _ _)

omit [CompleteSpace E] in
theorem metricRadialRadius_le_minimizingNormalRadius (p : M) :
    metricRadialRadius (I := I) p ≤ minimizingNormalRadius (I := I) p := by
  exact min_le_right _ _

noncomputable def metricRadialSet (p : M) : Set M :=
  (extChartAt I p).source ∩ extChartAt I p ⁻¹'
    ball (minimizingCoordinatePackage (I := I) p).center
      (metricRadialRadius (I := I) p)

omit [CompleteSpace E] in
theorem metricRadialSet_isOpen (p : M) :
    IsOpen (metricRadialSet (I := I) p) := by
  simpa only [metricRadialSet, extChartAt_source] using
    (isOpen_extChartAt_preimage p (isOpen_ball : IsOpen
      (ball (minimizingCoordinatePackage (I := I) p).center
        (metricRadialRadius (I := I) p))))

omit [CompleteSpace E] in
theorem center_mem_metricRadialSet (p : M) :
    p ∈ metricRadialSet (I := I) p := by
  refine ⟨mem_extChartAt_source p, ?_⟩
  rw [mem_preimage, mem_ball,
    (minimizingCoordinatePackage (I := I) p).center_eq, dist_self]
  exact (metricRadialRadius_spec (I := I) p).1

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] in
include I in
theorem exists_uniform_metric_radial_cover [CompactSpace M] :
    ∃ δ > (0 : ℝ), ∀ x : M, ∃ center : M,
      ball x δ ⊆ metricRadialSet (I := I) center := by
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun p : M => metricRadialSet_isOpen (I := I) p) (by
      intro p _
      exact mem_iUnion.2 ⟨p, center_mem_metricRadialSet (I := I) p⟩)
  exact ⟨δ, hδ, fun x => hcover x (mem_univ x)⟩

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] in
include I in
theorem exists_uniform_bounded_metric_radial_cover [CompactSpace M]
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ δ > (0 : ℝ), ∀ x : M, ∃ center : M,
      ball x δ ⊆ metricRadialSet (I := I) center ∩ ball center bound := by
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun p : M => (metricRadialSet_isOpen (I := I) p).inter isOpen_ball) (by
      intro p _
      exact mem_iUnion.2 ⟨p, center_mem_metricRadialSet (I := I) p,
        mem_ball_self hbound⟩)
  exact ⟨δ, hδ, fun x => hcover x (mem_univ x)⟩

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] in
include I in
theorem IsMetricSegment.radial_on_short_interval [CompactSpace M]
    {p q : M} {curve : ℝ → M} (hcurve : IsMetricSegment p q curve)
    {δ : ℝ}
    (hcover : ∀ x : M, ∃ center : M,
      ball x δ ⊆ metricRadialSet (I := I) center)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a < b) (hspeed : 0 < dist p q)
    (hshort : (b - a) * dist p q < δ) :
    ∃ center : M,
      (∀ t ∈ Icc a b, curve t ∈ metricRadialSet (I := I) center) ∧
      ∀ t ∈ Icc a b,
        curve t =
          ((minimizingNormalPackage (I := I) center).radialOrbit
            (curve a) (curve b)
            ((minimizingCoordinatePackage (I := I) center).time *
              (t - a) / (b - a))).1 := by
  obtain ⟨center, hball⟩ := hcover (curve a)
  have hlocal (t : ℝ) (ht : t ∈ Icc a b) :
      curve t ∈ metricRadialSet (I := I) center := by
    apply hball
    rw [mem_ball, hcurve.dist_eq t
      ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ a ha]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a)
      hspeed.le).trans_lt hshort
  refine ⟨center, hlocal,
    (metricRadialRadius_spec (I := I) center).2.2 curve a b (dist p q)
      hab hspeed ?_ ?_⟩
  · intro t ht
    exact (hlocal t ht)
  · intro s hs t ht
    rw [← IsRiemannianManifold.out, edist_dist,
      hcurve.dist_eq s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
        t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩]

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] in
theorem IsMetricSegment.radial_on_short_interval_bounded
    {p q : M} {curve : ℝ → M} (hcurve : IsMetricSegment p q curve)
    {δ bound : ℝ}
    (hcover : ∀ x : M, ∃ center : M,
      ball x δ ⊆ metricRadialSet (I := I) center ∩ ball center bound)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a < b) (hspeed : 0 < dist p q)
    (hshort : (b - a) * dist p q < δ) :
    ∃ center : M,
      (∀ t ∈ Icc a b,
        curve t ∈ metricRadialSet (I := I) center ∩ ball center bound) ∧
      ∀ t ∈ Icc a b,
        curve t =
          ((minimizingNormalPackage (I := I) center).radialOrbit
            (curve a) (curve b)
            ((minimizingCoordinatePackage (I := I) center).time *
              (t - a) / (b - a))).1 := by
  obtain ⟨center, hball⟩ := hcover (curve a)
  have hlocal (t : ℝ) (ht : t ∈ Icc a b) :
      curve t ∈ metricRadialSet (I := I) center ∩ ball center bound := by
    apply hball
    rw [mem_ball, hcurve.dist_eq t
      ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ a ha]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a)
      hspeed.le).trans_lt hshort
  refine ⟨center, hlocal,
    (metricRadialRadius_spec (I := I) center).2.2 curve a b (dist p q)
      hab hspeed ?_ ?_⟩
  · intro t ht
    exact (hlocal t ht).1
  · intro s hs t ht
    rw [← IsRiemannianManifold.out, edist_dist,
      hcurve.dist_eq s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
        t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩]

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem globalGeodesicOrbit_snd_eq_curveVelocityAt [CompactSpace M]
    (initial : TangentBundle I M) (time : ℝ) :
    (globalGeodesicOrbit (I := I) (M := M) initial time).2 =
      curveVelocityAt (I := I)
        (fun s => (globalGeodesicOrbit (I := I) (M := M) initial s).1) time := by
  let orbit := globalGeodesicOrbit (I := I) (M := M) initial
  let state := orbit time
  have horbit := globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) initial
  have hcoordinate :=
    (IsMIntegralCurveOn.geodesicSpray_hasDerivWithinAt_coordinates
      state (horbit.isMIntegralCurveOn univ) rfl (mem_univ time)
        (mem_extChartAt_source state.1)).hasDerivAt univ_mem
  have hfirstRaw := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
    time hcoordinate
  have hfirst : HasDerivAt
      (fun s => extChartAt I state.1 (orbit s).1)
      (extChartAt I.tangent state state).2 time := by
    dsimp only [orbit, state]
    convert hfirstRaw using 1
    · rfl
    · simp only [Submission.GeodesicODE.coordinateField,
        Submission.GeodesicODE.extChartAt_tangent_apply]
      dsimp only [state]
      rfl
  change state.2 = Submission.GeodesicODE.modelToTangent I state.1 state.1
    (deriv (fun s => extChartAt I state.1 (orbit s).1) time)
  rw [hfirst.deriv, Submission.GeodesicODE.extChartAt_tangent_apply]
  exact (modelToTangent_tangentCoordChange_self (I := I) state.1 state.1
    (mem_extChartAt_source state.1) state.2).symm

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem globalGeodesicOrbits_eq_at_of_position_eventuallyEq [CompactSpace M]
    (first second : TangentBundle I M) (time : ℝ)
    (hposition :
      (fun s => (globalGeodesicOrbit (I := I) (M := M) first s).1) =ᶠ[𝓝 time]
        (fun s => (globalGeodesicOrbit (I := I) (M := M) second s).1)) :
    globalGeodesicOrbit (I := I) (M := M) first time =
      globalGeodesicOrbit (I := I) (M := M) second time := by
  let firstOrbit := globalGeodesicOrbit (I := I) (M := M) first
  let secondOrbit := globalGeodesicOrbit (I := I) (M := M) second
  generalize hfirstState : firstOrbit time = firstState
  generalize hsecondState : secondOrbit time = secondState
  obtain ⟨firstBase, firstVelocity⟩ := firstState
  obtain ⟨secondBase, secondVelocity⟩ := secondState
  have hbase : (firstOrbit time).1 = (secondOrbit time).1 :=
    hposition.self_of_nhds
  rw [hfirstState, hsecondState] at hbase
  change firstBase = secondBase at hbase
  subst secondBase
  change firstOrbit time = secondOrbit time
  rw [hfirstState, hsecondState]
  apply Bundle.TotalSpace.ext (x := (⟨firstBase, firstVelocity⟩ : TangentBundle I M))
    (y := (⟨firstBase, secondVelocity⟩ : TangentBundle I M)) rfl
  apply heq_of_eq
  have hfirstVelocity := globalGeodesicOrbit_snd_eq_curveVelocityAt
    (I := I) (M := M) first time
  have hsecondVelocity := globalGeodesicOrbit_snd_eq_curveVelocityAt
    (I := I) (M := M) second time
  change (firstOrbit time).2 = _ at hfirstVelocity
  change (secondOrbit time).2 = _ at hsecondVelocity
  rw [hfirstState] at hfirstVelocity
  rw [hsecondState] at hsecondVelocity
  rw [hfirstVelocity, hsecondVelocity]
  unfold curveVelocityAt
  rw [hposition.self_of_nhds]
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hposition] with s hs
  rw [hs]

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem globalGeodesicOrbits_eq_of_position_eventuallyEq [CompactSpace M]
    (first second : TangentBundle I M) (time : ℝ)
    (hposition :
      (fun s => (globalGeodesicOrbit (I := I) (M := M) first s).1) =ᶠ[𝓝 time]
        (fun s => (globalGeodesicOrbit (I := I) (M := M) second s).1)) :
    globalGeodesicOrbit (I := I) (M := M) first =
      globalGeodesicOrbit (I := I) (M := M) second := by
  apply globalGeodesicOrbit_unique (I := I) (M := M)
    (globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) first)
    (globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) second)
  exact globalGeodesicOrbits_eq_at_of_position_eventuallyEq
    (I := I) (M := M) first second time hposition

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] in
include I in
theorem IsMetricSegment.exists_globalOrbit_eqOn_short_interval [CompactSpace M]
    {p q : M} {curve : ℝ → M} (hcurve : IsMetricSegment p q curve)
    {δ : ℝ}
    (hcover : ∀ x : M, ∃ center : M,
      ball x δ ⊆ metricRadialSet (I := I) center)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a < b) (hspeed : 0 < dist p q)
    (hshort : (b - a) * dist p q < δ) :
    ∃ initial : TangentBundle I M,
      ‖initial.2‖ = dist p q ∧
      ∀ t ∈ Icc a b,
        (globalGeodesicOrbit (I := I) (M := M) initial t).1 = curve t := by
  obtain ⟨center, hlocal, hradial⟩ :=
    hcurve.radial_on_short_interval (I := I) hcover ha hb hab hspeed hshort
  let package := minimizingNormalPackage (I := I) center
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let duration := package.coordinatePackage.time
  let rate := duration / (b - a)
  let baseInitial := package.initialState (curve a) (curve b)
  let scaledInitial := Submission.GeodesicFlow.fiberScale I rate baseInitial
  let absoluteInitial :=
    globalGeodesicOrbit (I := I) (M := M) scaledInitial (-a)
  have haNeighborhood : curve a ∈ package.neighborhood := by
    have haSet := hlocal a ⟨le_rfl, hab.le⟩
    exact ⟨by simpa only [extChartAt_source] using haSet.1,
      (metricRadialRadius_spec (I := I) center).2.1 haSet.2⟩
  have hbNeighborhood : curve b ∈ package.neighborhood := by
    have hbSet := hlocal b ⟨hab.le, le_rfl⟩
    exact ⟨by simpa only [extChartAt_source] using hbSet.1,
      (metricRadialRadius_spec (I := I) center).2.1 hbSet.2⟩
  have haNormalRadius : extChartAt I center (curve a) ∈ ball
      (minimizingCoordinatePackage (I := I) center).center
      (minimizingNormalRadius (I := I) center) := by
    have haSet := hlocal a ⟨le_rfl, hab.le⟩
    change curve a ∈ (extChartAt I center).source ∩
      extChartAt I center ⁻¹' ball
        (minimizingCoordinatePackage (I := I) center).center
          (metricRadialRadius (I := I) center) at haSet
    have haBall := haSet.2
    change extChartAt I center (curve a) ∈ ball
      (minimizingCoordinatePackage (I := I) center).center
        (metricRadialRadius (I := I) center) at haBall
    rw [mem_ball] at haBall ⊢
    exact haBall.trans_le
      (metricRadialRadius_le_minimizingNormalRadius (I := I) center)
  have hbNormalRadius : extChartAt I center (curve b) ∈ ball
      (minimizingCoordinatePackage (I := I) center).center
      (minimizingNormalRadius (I := I) center) := by
    have hbSet := hlocal b ⟨hab.le, le_rfl⟩
    change curve b ∈ (extChartAt I center).source ∩
      extChartAt I center ⁻¹' ball
        (minimizingCoordinatePackage (I := I) center).center
          (metricRadialRadius (I := I) center) at hbSet
    have hbBall := hbSet.2
    change extChartAt I center (curve b) ∈ ball
      (minimizingCoordinatePackage (I := I) center).center
        (metricRadialRadius (I := I) center) at hbBall
    rw [mem_ball] at hbBall ⊢
    exact hbBall.trans_le
      (metricRadialRadius_le_minimizingNormalRadius (I := I) center)
  have hsegment := (minimizingNormalRadius_spec (I := I) center).2.2
    (extChartAt I center (curve a)) haNormalRadius
    (extChartAt I center (curve b)) hbNormalRadius
  have hradialDistance := hsegment.2.2.2.2.2
    0 (show (0 : ℝ) ∈ Icc 0 duration by
      exact ⟨le_rfl, package.coordinatePackage.time_pos.le⟩)
    duration (show duration ∈ Icc 0 duration by
      exact ⟨package.coordinatePackage.time_pos.le, le_rfl⟩)
  have haChart := (hlocal a ⟨le_rfl, hab.le⟩).1
  have hbChart := (hlocal b ⟨hab.le, le_rfl⟩).1
  rw [show duration = (minimizingLowerPackage (I := I) center).time by rfl]
    at hradialDistance
  rw [hsegment.2.1, hsegment.2.2.1,
    (extChartAt I center).left_inv haChart,
    (extChartAt I center).left_inv hbChart,
    ← IsRiemannianManifold.out, edist_dist,
    hcurve.dist_eq a ha b hb, abs_of_pos (sub_pos.mpr hab), sub_zero,
    abs_of_pos (minimizingLowerPackage (I := I) center).time_pos]
    at hradialDistance
  have hrealDistance := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (sub_nonneg.mpr hab.le) dist_nonneg)
    (mul_nonneg (minimizingLowerPackage (I := I) center).time_pos.le
      (Real.sqrt_nonneg _))).mp hradialDistance
  have henergyDistance : duration * Real.sqrt
      (Submission.NormalNeighborhood.coordinateEnergy I M center
        (lower.initialState (extChartAt I center (curve a))
          (extChartAt I center (curve b)))) =
      (b - a) * dist p q := by
    apply Eq.symm
    simpa only [duration, package, lower, minimizingCoordinatePackage,
      minimizingLowerPackage] using hrealDistance
  have hbaseSource : baseInitial ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I center)).source := by
    have hcoordinatePosition :
        (lower.initialState (extChartAt I center (curve a))
          (extChartAt I center (curve b))).1 ∈ (extChartAt I center).target :=
      lower.flowPackage.stateDomain_fst_mem_chartTarget
        (lower.initialState_mem_flowDomain haNeighborhood.2 hbNeighborhood.2)
    have hcoordinateTangent :=
      Submission.NormalNeighborhood.coordinateState_mem_zeroTangentChartTarget
        hcoordinatePosition
    change (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I center)).symm
        (lower.initialState (extChartAt I center (curve a))
          (extChartAt I center (curve b))) ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I center)).source
    exact (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I center)).map_target
        hcoordinateTangent
  have hbaseEnergy := coordinateEnergy_extChartAt_tangent
    (I := I) (M := M)
    (Submission.NormalNeighborhood.zeroTangentState I center)
    baseInitial hbaseSource
  rw [package.initialState_coordinates haNeighborhood hbNeighborhood]
    at hbaseEnergy
  have hbaseEnergy' :
      Submission.NormalNeighborhood.coordinateEnergy I M center
          (lower.initialState (extChartAt I center (curve a))
            (extChartAt I center (curve b))) =
        tangentEnergy (I := I) (M := M) baseInitial := by
    simpa only [Submission.NormalNeighborhood.zeroTangentState, lower] using hbaseEnergy
  have hbaseNorm : ‖baseInitial.2‖ = Real.sqrt
      (Submission.NormalNeighborhood.coordinateEnergy I M center
        (lower.initialState (extChartAt I center (curve a))
          (extChartAt I center (curve b)))) := by
    rw [hbaseEnergy']
    simp only [tangentEnergy, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  have hratePos : 0 < rate :=
    div_pos package.coordinatePackage.time_pos (sub_pos.mpr hab)
  have hscaledNorm : ‖scaledInitial.2‖ = dist p q := by
    rw [show ‖scaledInitial.2‖ = |rate| * ‖baseInitial.2‖ by
      simpa only [scaledInitial] using
        (Submission.GeodesicFlow.fiberScale_norm I rate baseInitial),
      abs_of_pos hratePos, hbaseNorm]
    calc
      rate * Real.sqrt
          (Submission.NormalNeighborhood.coordinateEnergy I M center
            (lower.initialState (extChartAt I center (curve a))
              (extChartAt I center (curve b)))) =
          (duration * Real.sqrt
            (Submission.NormalNeighborhood.coordinateEnergy I M center
              (lower.initialState (extChartAt I center (curve a))
                (extChartAt I center (curve b))))) / (b - a) := by
            dsimp only [rate]
            ring
      _ = ((b - a) * dist p q) / (b - a) := by rw [henergyDistance]
      _ = dist p q := by field_simp [sub_ne_zero.mpr hab.ne']
  have hnegativeA : -a ∈ Ioo (-|a| - 1) (|a| + 1) := by
    constructor <;> nlinarith [le_abs_self a, neg_le_abs a]
  have hzero : (0 : ℝ) ∈ Ioo (-|a| - 1) (|a| + 1) := by
    constructor <;> nlinarith [abs_nonneg a]
  have hshiftNorm := tangentNorm_conservation (I := I) (M := M)
    (globalGeodesicOrbit (I := I) (M := M) scaledInitial)
    ((globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M)
      scaledInitial).isMIntegralCurveOn _)
    (-a) hnegativeA 0 hzero
  rw [globalGeodesicOrbit_initial] at hshiftNorm
  have habsoluteNorm : ‖absoluteInitial.2‖ = dist p q := by
    calc
      ‖absoluteInitial.2‖ = ‖scaledInitial.2‖ := by
        simpa only [absoluteInitial] using hshiftNorm
      _ = dist p q := hscaledNorm
  refine ⟨absoluteInitial, habsoluteNorm, ?_⟩
  intro t ht
  have htime : duration * (t - a) / (b - a) ∈ Icc (0 : ℝ) duration := by
    have hdenominator : 0 < b - a := sub_pos.mpr hab
    constructor
    · exact div_nonneg
        (mul_nonneg package.coordinatePackage.time_pos.le
          (sub_nonneg.mpr ht.1)) hdenominator.le
    · apply (div_le_iff₀ hdenominator).2
      nlinarith [package.coordinatePackage.time_pos, ht.2]
  have htimeInterior : duration * (t - a) / (b - a) ∈
      Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    change duration * (t - a) / (b - a) ∈
      Ioo (0 - lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
    rw [lower.intrinsicFlowPackage_epsilon]
    exact ⟨lt_of_lt_of_le
      (sub_neg.mpr lower.flowPackage.variation.ε_pos) htime.1,
      htime.2.trans_lt lower.time_mem.2⟩
  have habsolute := globalGeodesicOrbit_add (I := I) (M := M)
    scaledInitial (-a) t
  have hscaled := globalGeodesicOrbit_scale (I := I) (M := M)
    baseInitial rate (t - a)
  have hradialOrbit := globalGeodesicOrbit_eq_radialOrbit
    (I := I) (M := M) package haNeighborhood hbNeighborhood htimeInterior
  calc
    (globalGeodesicOrbit (I := I) (M := M) absoluteInitial t).1 =
        (globalGeodesicOrbit (I := I) (M := M) scaledInitial (t - a)).1 := by
      simpa only [absoluteInitial, sub_eq_add_neg] using congrArg Bundle.TotalSpace.proj habsolute
    _ = (globalGeodesicOrbit (I := I) (M := M) baseInitial
          ((t - a) * rate)).1 := by
      simpa only [scaledInitial, Submission.GeodesicFlow.fiberScale]
        using congrArg Bundle.TotalSpace.proj hscaled
    _ = (globalGeodesicOrbit (I := I) (M := M) baseInitial
          (duration * (t - a) / (b - a))).1 := by
      congr 2
      dsimp only [rate]
      ring
    _ = (package.radialOrbit (curve a) (curve b)
          (duration * (t - a) / (b - a))).1 := by
      dsimp only [baseInitial]
      exact congrArg Bundle.TotalSpace.proj hradialOrbit
    _ = curve t := (hradial t ht).symm

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] in
include I in
theorem exists_uniform_short_metric_segment [CompactSpace M] :
    ∃ δ > (0 : ℝ), ∀ p q : M, dist p q < δ →
      ∃ curve : ℝ → M, IsMetricSegment p q curve := by
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun p : M => minimizingNormalSet_isOpen (I := I) p) (by
      intro p _
      exact mem_iUnion.2 ⟨p, center_mem_minimizingNormalSet (I := I) p⟩)
  refine ⟨δ, hδ, ?_⟩
  intro p q hpq
  obtain ⟨center, hball⟩ := hcover p (mem_univ p)
  have hpSet : p ∈ minimizingNormalSet (I := I) center :=
    hball (mem_ball_self hδ)
  have hqSet : q ∈ minimizingNormalSet (I := I) center :=
    hball (mem_ball.mpr (by simpa [dist_comm] using hpq))
  let package := minimizingNormalPackage (I := I) center
  let lower := minimizingLowerPackage (I := I) center
  let x := extChartAt I center p
  let y := extChartAt I center q
  have hx : x ∈ ball package.coordinatePackage.center
      (minimizingNormalRadius (I := I) center) := hpSet.2
  have hy : y ∈ ball package.coordinatePackage.center
      (minimizingNormalRadius (I := I) center) := hqSet.2
  have hsegment := (minimizingNormalRadius_spec (I := I) center).2.2 x hx y hy
  let curve : ℝ → M := fun t => lower.radialPathBetween x y (lower.time * t)
  have hpSource : p ∈ (extChartAt I center).source := by
    exact hpSet.1
  have hqSource : q ∈ (extChartAt I center).source := by
    exact hqSet.1
  have hcurveStart : curve 0 = p := by
    dsimp only [curve]
    rw [mul_zero, hsegment.2.1, (extChartAt I center).left_inv hpSource]
  have hcurveEnd : curve 1 = q := by
    dsimp only [curve]
    rw [mul_one, hsegment.2.2.1, (extChartAt I center).left_inv hqSource]
  let speed := Real.sqrt
    (Submission.NormalNeighborhood.coordinateEnergy I M center
      (lower.initialState x y))
  have hscale : lower.time * speed = dist p q := by
    have hendpointDistance := hsegment.2.2.2.2.2 0
      (by constructor <;> linarith [lower.time_pos]) lower.time
      (by constructor <;> linarith [lower.time_pos])
    rw [hsegment.2.1, hsegment.2.2.1,
      (extChartAt I center).left_inv hpSource,
      (extChartAt I center).left_inv hqSource,
      ← IsRiemannianManifold.out, edist_dist] at hendpointDistance
    have hreal := (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp hendpointDistance
    rw [sub_zero, abs_of_pos lower.time_pos] at hreal
    change dist p q = lower.time * speed at hreal
    exact hreal.symm
  refine ⟨curve, hcurveStart, hcurveEnd, ?_⟩
  intro s hs t ht
  have hsTime : lower.time * s ∈ Icc (0 : ℝ) lower.time := by
    constructor
    · exact mul_nonneg lower.time_pos.le hs.1
    · nlinarith [lower.time_pos, hs.2]
  have htTime : lower.time * t ∈ Icc (0 : ℝ) lower.time := by
    constructor
    · exact mul_nonneg lower.time_pos.le ht.1
    · nlinarith [lower.time_pos, ht.2]
  apply (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
    (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [← edist_dist,
    IsRiemannianManifold.out (I := I) (curve s) (curve t)]
  change Manifold.riemannianEDist I
      (lower.radialPathBetween x y (lower.time * s))
      (lower.radialPathBetween x y (lower.time * t)) = _
  rw [
    hsegment.2.2.2.2.2 (lower.time * s) hsTime (lower.time * t) htTime]
  congr 1
  calc
    |lower.time * t - lower.time * s| * speed =
        lower.time * |t - s| * speed := by
      rw [← mul_sub, abs_mul, abs_of_pos lower.time_pos]
    _ = |t - s| * (lower.time * speed) := by ring
    _ = |t - s| * dist p q := by rw [hscale]

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
include I in
theorem exists_approximate_metric_midpoint
    (p q : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : M,
      dist p z < dist p q / 2 + ε ∧
      dist z q < dist p q / 2 + ε := by
  have hradius : Manifold.riemannianEDist I p q <
      ENNReal.ofReal (dist p q + ε) := by
    rw [← IsRiemannianManifold.out, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff
        (by linarith [show 0 ≤ dist p q from dist_nonneg])]
    linarith
  obtain ⟨path, hpathZero, hpathOne, hpathSmooth, hpathLength⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt (I := I) hradius
  have hdistContinuous : ContinuousOn (fun time => dist p (path time)) (Icc 0 1) := by
    intro time htime
    exact (continuous_const.dist continuous_id).continuousAt.comp_continuousWithinAt
      (hpathSmooth.continuousOn time htime)
  have hhalfMem : dist p q / 2 ∈
      Icc (dist p (path 0)) (dist p (path 1)) := by
    rw [hpathZero, hpathOne, dist_self]
    constructor <;> linarith [show 0 ≤ dist p q from dist_nonneg]
  obtain ⟨time, htime, hmidpoint⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hdistContinuous hhalfMem
  let z := path time
  let firstLength := Manifold.pathELength I path 0 time
  let secondLength := Manifold.pathELength I path time 1
  let totalLength := Manifold.pathELength I path 0 1
  have htotalTop : totalLength ≠ ⊤ := by
    apply ne_of_lt
    exact hpathLength.trans ENNReal.ofReal_lt_top
  have hfirstLe : firstLength ≤ totalLength :=
    Manifold.pathELength_mono (I := I) (γ := path) le_rfl htime.2
  have hsecondLe : secondLength ≤ totalLength :=
    Manifold.pathELength_mono (I := I) (γ := path) htime.1 le_rfl
  have hfirstTop : firstLength ≠ ⊤ := ne_top_of_le_ne_top htotalTop hfirstLe
  have hsecondTop : secondLength ≠ ⊤ := ne_top_of_le_ne_top htotalTop hsecondLe
  have hadd : firstLength + secondLength = totalLength :=
    Manifold.pathELength_add (I := I) (γ := path) htime.1 htime.2
  have haddReal : firstLength.toReal + secondLength.toReal = totalLength.toReal := by
    rw [← ENNReal.toReal_add hfirstTop hsecondTop, hadd]
  have htotalReal : totalLength.toReal < dist p q + ε := by
    have h := (ENNReal.toReal_lt_toReal htotalTop ENNReal.ofReal_ne_top).2
      hpathLength
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ dist p q + ε)] using h
  have hfirstSmooth : CMDiff[Icc 0 time] 1 path :=
    hpathSmooth.mono (Icc_subset_Icc le_rfl htime.2)
  have hsecondSmooth : CMDiff[Icc time 1] 1 path :=
    hpathSmooth.mono (Icc_subset_Icc htime.1 le_rfl)
  have hfirstEDist : edist p z ≤ firstLength := by
    rw [show edist p z = Manifold.riemannianEDist I p z from
      IsRiemannianManifold.out p z]
    exact Manifold.riemannianEDist_le_pathELength
      (I := I) hfirstSmooth hpathZero rfl htime.1
  have hsecondEDist : edist z q ≤ secondLength := by
    rw [show edist z q = Manifold.riemannianEDist I z q from
      IsRiemannianManifold.out z q]
    exact Manifold.riemannianEDist_le_pathELength
      (I := I) hsecondSmooth rfl hpathOne htime.2
  have hfirstDist : dist p z ≤ firstLength.toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hfirstTop hfirstEDist
  have hsecondDist : dist z q ≤ secondLength.toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hsecondTop hsecondEDist
  have hz : dist p z = dist p q / 2 := hmidpoint
  refine ⟨z, ?_, ?_⟩
  · calc
      dist p z ≤ firstLength.toReal := hfirstDist
      _ < dist p q / 2 + ε := by
        have hhalfSecond : dist p q / 2 ≤ secondLength.toReal := by
          calc
            dist p q / 2 ≤ dist z q := by
              linarith [dist_triangle p z q]
            _ ≤ secondLength.toReal := hsecondDist
        linarith
  · calc
      dist z q ≤ secondLength.toReal := hsecondDist
      _ < dist p q / 2 + ε := by
        have hhalfFirst : dist p q / 2 ≤ firstLength.toReal := by
          rw [← hz]
          exact hfirstDist
        linarith

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
include I in
theorem exists_metric_midpoint [CompactSpace M] (p q : M) :
    ∃ z : M,
      dist p z = dist p q / 2 ∧
      dist z q = dist p q / 2 := by
  let approximateMidpoint : ℕ → M := fun n =>
    Classical.choose (exists_approximate_metric_midpoint (I := I) p q
      (show 0 < (1 : ℝ) / (n + 1) by positivity))
  have approximateMidpoint_spec (n : ℕ) :
      dist p (approximateMidpoint n) < dist p q / 2 + 1 / (n + 1) ∧
      dist (approximateMidpoint n) q < dist p q / 2 + 1 / (n + 1) :=
    Classical.choose_spec (exists_approximate_metric_midpoint (I := I) p q
      (show 0 < (1 : ℝ) / (n + 1) by positivity))
  obtain ⟨z, subsequence, hsubsequence, hlimit⟩ :=
    CompactSpace.tendsto_subseq approximateMidpoint
  have herror : Tendsto (fun n : ℕ => (1 : ℝ) / (subsequence n + 1))
      atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsubsequence.tendsto_atTop
  have hbound : Tendsto
      (fun n : ℕ => dist p q / 2 + 1 / (subsequence n + 1))
      atTop (𝓝 (dist p q / 2)) := by
    simpa using tendsto_const_nhds.add herror
  have hleftLimit : Tendsto
      (fun n : ℕ => dist p (approximateMidpoint (subsequence n)))
      atTop (𝓝 (dist p z)) :=
    tendsto_const_nhds.dist hlimit
  have hrightLimit : Tendsto
      (fun n : ℕ => dist (approximateMidpoint (subsequence n)) q)
      atTop (𝓝 (dist z q)) :=
    hlimit.dist tendsto_const_nhds
  have hleft : dist p z ≤ dist p q / 2 :=
    le_of_tendsto_of_tendsto hleftLimit hbound <|
      Eventually.of_forall fun n => (approximateMidpoint_spec (subsequence n)).1.le
  have hright : dist z q ≤ dist p q / 2 :=
    le_of_tendsto_of_tendsto hrightLimit hbound <|
      Eventually.of_forall fun n => (approximateMidpoint_spec (subsequence n)).2.le
  refine ⟨z, ?_, ?_⟩ <;> linarith [dist_triangle p z q]

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
include I in
theorem exists_metric_segment_of_dyadic_bound [CompactSpace M]
    {δ : ℝ}
    (hshort : ∀ p q : M, dist p q < δ →
      ∃ curve : ℝ → M, IsMetricSegment p q curve)
    (level : ℕ) (p q : M)
    (hbound : ((1 : ℝ) / 2) ^ level * dist p q < δ) :
    ∃ curve : ℝ → M, IsMetricSegment p q curve := by
  induction level generalizing p q with
  | zero =>
      apply hshort p q
      simpa using hbound
  | succ level inductionHypothesis =>
      obtain ⟨midpoint, hmidpointLeft, hmidpointRight⟩ :=
        exists_metric_midpoint (I := I) p q
      have hleftBound : ((1 : ℝ) / 2) ^ level * dist p midpoint < δ := by
        rw [hmidpointLeft]
        calc
          ((1 : ℝ) / 2) ^ level * (dist p q / 2) =
              ((1 : ℝ) / 2) ^ (level + 1) * dist p q := by
            rw [pow_succ]
            ring
          _ < δ := hbound
      have hrightBound : ((1 : ℝ) / 2) ^ level * dist midpoint q < δ := by
        rw [hmidpointRight]
        calc
          ((1 : ℝ) / 2) ^ level * (dist p q / 2) =
              ((1 : ℝ) / 2) ^ (level + 1) * dist p q := by
            rw [pow_succ]
            ring
          _ < δ := hbound
      obtain ⟨left, hleft⟩ :=
        inductionHypothesis p midpoint hleftBound
      obtain ⟨right, hright⟩ :=
        inductionHypothesis midpoint q hrightBound
      exact ⟨joinMetricSegments left right,
        hleft.join_at_midpoint hright hmidpointLeft hmidpointRight⟩

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] in
include I in
theorem exists_global_metric_segment [CompactSpace M] (p q : M) :
    ∃ curve : ℝ → M, IsMetricSegment p q curve := by
  obtain ⟨δ, hδ, hshort⟩ := exists_uniform_short_metric_segment (I := I) (M := M)
  by_cases hpq : p = q
  · subst q
    refine ⟨fun _ => p, ?_⟩
    exact ⟨rfl, rfl, fun s _ t _ => by simp⟩
  · have hdistance : 0 < dist p q := dist_pos.mpr hpq
    obtain ⟨level, hlevel⟩ := exists_pow_lt_of_lt_one
      (div_pos hδ hdistance) (by norm_num : (1 : ℝ) / 2 < 1)
    apply exists_metric_segment_of_dyadic_bound (I := I) hshort level p q
    exact (lt_div_iff₀ hdistance).mp hlevel

omit [CompleteSpace E] in
include I in
theorem exists_global_metric_segment_through_of_distance_add [CompactSpace M]
    {p middle q : M}
    (hfirst : p ≠ middle) (hlast : middle ≠ q)
    (hdistance : dist p q = dist p middle + dist middle q) :
    ∃ (cut : ℝ) (curve : ℝ → M),
      0 < cut ∧ cut < 1 ∧
        IsMetricSegment p q curve ∧ curve cut = middle := by
  have hfirstDistance : 0 < dist p middle := dist_pos.mpr hfirst
  have hlastDistance : 0 < dist middle q := dist_pos.mpr hlast
  have hpqDistance : 0 < dist p q := by
    rw [hdistance]
    positivity
  let cut := dist p middle / dist p q
  have hcutPositive : 0 < cut :=
    div_pos hfirstDistance hpqDistance
  have hcutOne : cut < 1 := by
    rw [div_lt_one hpqDistance]
    rw [hdistance]
    linarith
  obtain ⟨left, hleft⟩ :=
    exists_global_metric_segment (I := I) p middle
  obtain ⟨right, hright⟩ :=
    exists_global_metric_segment (I := I) middle q
  have hleftDistance :
      dist p middle = cut * dist p q := by
    dsimp only [cut]
    field_simp
  have hrightDistance :
      dist middle q = (1 - cut) * dist p q := by
    dsimp only [cut]
    rw [hdistance]
    field_simp
    ring
  let curve := joinMetricSegmentsAt left right cut
  have hcurve : IsMetricSegment p q curve :=
    hleft.join_at_proportional_cut hright cut hcutPositive hcutOne
      hleftDistance hrightDistance
  refine ⟨cut, curve, hcutPositive, hcutOne, hcurve, ?_⟩
  change joinMetricSegmentsAt left right cut cut = middle
  rw [joinMetricSegmentsAt_apply_of_le left right cut le_rfl]
  rw [div_self (ne_of_gt hcutPositive), hleft.end_eq]

omit [CompleteSpace E] in
include I in
theorem exists_globalOrbit_around_middle_of_distance_add [CompactSpace M]
    {p middle q : M}
    (hfirst : p ≠ middle) (hlast : middle ≠ q)
    (hdistance : dist p q = dist p middle + dist middle q) :
    ∃ (cut ε : ℝ) (curve : ℝ → M) (initial : TangentBundle I M),
      0 < ε ∧
        curve cut = middle ∧
        ∀ time ∈ Icc (cut - ε) (cut + ε),
          (globalGeodesicOrbit (I := I) (M := M) initial time).1 =
            curve time := by
  obtain ⟨cut, curve, hcutPositive, hcutOne, hcurve, hmiddle⟩ :=
    exists_global_metric_segment_through_of_distance_add
      (I := I) hfirst hlast hdistance
  obtain ⟨δ, hδ, hcover⟩ :=
    exists_uniform_metric_radial_cover (I := I) (M := M)
  have hdistancePositive : 0 < dist p q := by
    rw [hdistance]
    exact add_pos (dist_pos.mpr hfirst) (dist_pos.mpr hlast)
  let margin := min cut (min (1 - cut) (δ / dist p q))
  have hmarginPositive : 0 < margin := by
    dsimp only [margin]
    exact lt_min hcutPositive
      (lt_min (sub_pos.mpr hcutOne) (div_pos hδ hdistancePositive))
  let ε := margin / 4
  have hε : 0 < ε := div_pos hmarginPositive (by norm_num)
  have hεCut : ε < cut := by
    have hmarginCut : margin ≤ cut := min_le_left _ _
    dsimp only [ε]
    nlinarith
  have hεOneCut : ε < 1 - cut := by
    have hmarginOneCut : margin ≤ 1 - cut :=
      (min_le_right cut _).trans (min_le_left _ _)
    dsimp only [ε]
    nlinarith
  have ha : cut - ε ∈ Icc (0 : ℝ) 1 := by
    constructor
    · linarith
    · linarith
  have hb : cut + ε ∈ Icc (0 : ℝ) 1 := by
    constructor
    · linarith
    · linarith
  have hab : cut - ε < cut + ε := by linarith
  have hshort :
      ((cut + ε) - (cut - ε)) * dist p q < δ := by
    have hmarginDelta :
        margin ≤ δ / dist p q :=
      (min_le_right cut _).trans (min_le_right _ _)
    have hhalfDelta :
        2 * ε * dist p q ≤ δ / 2 := by
      dsimp only [ε]
      have hdistanceNonnegative : 0 ≤ dist p q := dist_nonneg
      calc
        2 * (margin / 4) * dist p q =
            (margin * dist p q) / 2 := by ring
        _ ≤ ((δ / dist p q) * dist p q) / 2 := by
          gcongr
        _ = δ / 2 := by
          field_simp
    linarith
  obtain ⟨initial, _, horbit⟩ :=
    hcurve.exists_globalOrbit_eqOn_short_interval
      (I := I) hcover ha hb hab hdistancePositive hshort
  exact ⟨cut, ε, curve, initial, hε, hmiddle, horbit⟩

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] in
include I in
theorem exists_globalGeodesicOrbit_eq_metricSegment [CompactSpace M]
    {p q : M} (curve : ℝ → M) (hcurve : IsMetricSegment p q curve)
    (hpq : p ≠ q) :
    ∃ initial : TangentBundle I M,
      initial.1 = p ∧
      ‖initial.2‖ = dist p q ∧
      (globalGeodesicOrbit (I := I) (M := M) initial 1).1 = q ∧
      IsMetricSegment p q
        (fun t => (globalGeodesicOrbit (I := I) (M := M) initial t).1) ∧
      ∀ time ∈ Icc (0 : ℝ) 1,
        (globalGeodesicOrbit (I := I) (M := M) initial time).1 =
          curve time := by
  obtain ⟨δ, hδ, hcover⟩ := exists_uniform_metric_radial_cover
    (I := I) (M := M)
  have hspeed : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨meshIndex, hmeshIndex⟩ := exists_nat_gt
    (max 2 (2 * dist p q / δ))
  let meshSize : ℕ := meshIndex + 2
  have hmeshSizePos : 0 < (meshSize : ℝ) := by
    positivity
  have hmeshIndexBound : 2 * dist p q / δ < (meshSize : ℝ) := by
    exact (lt_of_le_of_lt (le_max_right 2 (2 * dist p q / δ))
      hmeshIndex).trans (by dsimp only [meshSize]; push_cast; linarith)
  have hmeshShort : ((2 : ℝ) / meshSize) * dist p q < δ := by
    calc
      ((2 : ℝ) / meshSize) * dist p q =
          (2 * dist p q) / meshSize := by ring
      _ < δ := (div_lt_iff₀ hmeshSizePos).2 <| by
        have hscaled := (div_lt_iff₀ hδ).1 hmeshIndexBound
        nlinarith
  let meshTime (index : ℕ) : ℝ := index / (meshSize : ℝ)
  have patchExists (index : ℕ) (hindex : index + 2 ≤ meshSize) :
      ∃ initial : TangentBundle I M,
        ‖initial.2‖ = dist p q ∧
        ∀ t ∈ Icc (meshTime index) (meshTime (index + 2)),
          (globalGeodesicOrbit (I := I) (M := M) initial t).1 = curve t := by
    have hindexLe : index ≤ meshSize := by omega
    have hleft : meshTime index ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) hmeshSizePos.le
      · apply (div_le_one hmeshSizePos).2
        exact_mod_cast hindexLe
    have hright : meshTime (index + 2) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) hmeshSizePos.le
      · apply (div_le_one hmeshSizePos).2
        exact_mod_cast hindex
    have hleftRight : meshTime index < meshTime (index + 2) := by
      apply (div_lt_div_iff_of_pos_right hmeshSizePos).2
      exact_mod_cast (show index < index + 2 by omega)
    apply hcurve.exists_globalOrbit_eqOn_short_interval (I := I)
      hcover hleft hright hleftRight hspeed
    convert hmeshShort using 1
    dsimp only [meshTime]
    push_cast
    field_simp
    ring
  let patchInitial (index : ℕ) (hindex : index + 2 ≤ meshSize) :
      TangentBundle I M := Classical.choose (patchExists index hindex)
  have patchSpec (index : ℕ) (hindex : index + 2 ≤ meshSize) :
      ∀ t ∈ Icc (meshTime index) (meshTime (index + 2)),
        (globalGeodesicOrbit (I := I) (M := M)
          (patchInitial index hindex) t).1 = curve t :=
    (Classical.choose_spec (patchExists index hindex)).2
  have patchNorm (index : ℕ) (hindex : index + 2 ≤ meshSize) :
      ‖(patchInitial index hindex).2‖ = dist p q :=
    (Classical.choose_spec (patchExists index hindex)).1
  have adjacentPatches (index : ℕ) (hindex : index + 3 ≤ meshSize)
      (hleftIndex : index + 2 ≤ meshSize)
      (hrightIndex : index + 1 + 2 ≤ meshSize) :
      globalGeodesicOrbit (I := I) (M := M) (patchInitial index hleftIndex) =
        globalGeodesicOrbit (I := I) (M := M)
          (patchInitial (index + 1) hrightIndex) := by
    let overlapTime := (meshTime (index + 1) + meshTime (index + 2)) / 2
    have hoverlap : overlapTime ∈ Ioo (meshTime (index + 1)) (meshTime (index + 2)) := by
      have hstrict : meshTime (index + 1) < meshTime (index + 2) := by
        apply (div_lt_div_iff_of_pos_right hmeshSizePos).2
        exact_mod_cast (show index + 1 < index + 2 by omega)
      constructor <;> dsimp only [overlapTime] <;> linarith
    apply globalGeodesicOrbits_eq_of_position_eventuallyEq
      (I := I) (M := M) _ _ overlapTime
    filter_upwards [isOpen_Ioo.mem_nhds hoverlap] with t ht
    rw [patchSpec index hleftIndex t
      ⟨(show meshTime index ≤ meshTime (index + 1) by
          apply (div_le_div_iff_of_pos_right hmeshSizePos).2
          exact_mod_cast (show index ≤ index + 1 by omega)).trans ht.1.le, ht.2.le⟩,
      patchSpec (index + 1) hrightIndex t ⟨ht.1.le,
        ht.2.le.trans (show meshTime (index + 2) ≤ meshTime (index + 3) by
          apply (div_le_div_iff_of_pos_right hmeshSizePos).2
          exact_mod_cast (show index + 2 ≤ index + 3 by omega))⟩]
  have hzeroIndex : 0 + 2 ≤ meshSize := by
    dsimp only [meshSize]
    omega
  have patchEq (index : ℕ) (hindex : index + 2 ≤ meshSize) :
      globalGeodesicOrbit (I := I) (M := M) (patchInitial 0 hzeroIndex) =
        globalGeodesicOrbit (I := I) (M := M) (patchInitial index hindex) := by
    induction index with
    | zero =>
        rw [show hindex = hzeroIndex from Subsingleton.elim _ _]
    | succ index inductionHypothesis =>
        have hprevious : index + 2 ≤ meshSize := by omega
        exact (inductionHypothesis hprevious).trans
          (adjacentPatches index (by omega) hprevious (by omega))
  have hlastIndex : meshIndex + 2 ≤ meshSize := by
    rfl
  let initial := patchInitial 0 hzeroIndex
  have orbitEqCurve (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (globalGeodesicOrbit (I := I) (M := M) initial t).1 = curve t := by
    let index : ℕ := min ⌊t * (meshSize : ℝ)⌋₊ meshIndex
    have hindex : index + 2 ≤ meshSize := by
      dsimp only [index, meshSize]
      omega
    have hscaledNonneg : 0 ≤ t * (meshSize : ℝ) :=
      mul_nonneg ht.1 hmeshSizePos.le
    have hfloorLower :
        (⌊t * (meshSize : ℝ)⌋₊ : ℝ) ≤ t * (meshSize : ℝ) :=
      Nat.floor_le hscaledNonneg
    have hfloorUpper :
        t * (meshSize : ℝ) < (⌊t * (meshSize : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hleft : meshTime index ≤ t := by
      apply (div_le_iff₀ hmeshSizePos).2
      by_cases hfloor : ⌊t * (meshSize : ℝ)⌋₊ ≤ meshIndex
      · simpa only [index, min_eq_left hfloor] using hfloorLower
      · have hindexFloor :
            (meshIndex : ℝ) ≤ (⌊t * (meshSize : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast (le_of_lt (lt_of_not_ge hfloor))
        simpa only [index, min_eq_right (le_of_not_ge hfloor)] using
          hindexFloor.trans hfloorLower
    have hright : t ≤ meshTime (index + 2) := by
      apply (le_div_iff₀ hmeshSizePos).2
      by_cases hfloor : ⌊t * (meshSize : ℝ)⌋₊ ≤ meshIndex
      · rw [show index = ⌊t * (meshSize : ℝ)⌋₊ by
          exact min_eq_left hfloor]
        push_cast
        linarith
      · rw [show index = meshIndex by
          exact min_eq_right (le_of_not_ge hfloor)]
        dsimp only [meshSize]
        push_cast
        nlinarith [ht.2]
    have horbits := patchEq index hindex
    change (globalGeodesicOrbit (I := I) (M := M)
        (patchInitial 0 hzeroIndex) t).1 = curve t
    rw [horbits]
    exact patchSpec index hindex t ⟨hleft, hright⟩
  refine ⟨initial, ?_, ?_, ?_, ?_, orbitEqCurve⟩
  · have hstart := patchSpec 0 hzeroIndex 0 (by
      constructor
      · simp [meshTime]
      · dsimp only [meshTime]
        positivity)
    rw [globalGeodesicOrbit_initial] at hstart
    simpa only [initial, hcurve.start_eq] using hstart
  · exact patchNorm 0 hzeroIndex
  · have hend := patchSpec meshIndex hlastIndex 1 (by
      have hleft : meshTime meshIndex ≤ 1 := by
        apply (div_le_one hmeshSizePos).2
        dsimp only [meshSize]
        push_cast
        linarith
      constructor
      · exact hleft
      · dsimp only [meshTime, meshSize]
        push_cast
        field_simp
        norm_num)
    have horbits := patchEq meshIndex hlastIndex
    rw [← horbits] at hend
    simpa only [initial, hcurve.end_eq] using hend
  · refine ⟨?_, ?_, ?_⟩
    · rw [orbitEqCurve 0 (by constructor <;> norm_num), hcurve.start_eq]
    · rw [orbitEqCurve 1 (by constructor <;> norm_num), hcurve.end_eq]
    · intro s hs t ht
      rw [orbitEqCurve s hs, orbitEqCurve t ht]
      exact hcurve.dist_eq s hs t ht

omit [CompleteSpace E] in
include I in
theorem exists_globalGeodesicOrbit_metricSegment [CompactSpace M]
    (p q : M) (hpq : p ≠ q) :
    ∃ initial : TangentBundle I M,
      initial.1 = p ∧
      ‖initial.2‖ = dist p q ∧
      (globalGeodesicOrbit (I := I) (M := M) initial 1).1 = q ∧
      IsMetricSegment p q
        (fun t => (globalGeodesicOrbit (I := I) (M := M) initial t).1) := by
  obtain ⟨curve, hcurve⟩ :=
    exists_global_metric_segment (I := I) p q
  obtain ⟨initial, hbase, hnorm, hend, hsegment, _⟩ :=
    exists_globalGeodesicOrbit_eq_metricSegment
      (I := I) curve hcurve hpq
  exact ⟨initial, hbase, hnorm, hend, hsegment⟩

omit [CompleteSpace E] in
include I in
theorem exists_globalGeodesicOrbit_through_of_distance_add [CompactSpace M]
    {p middle q : M}
    (hfirst : p ≠ middle) (hlast : middle ≠ q)
    (hdistance : dist p q = dist p middle + dist middle q) :
    ∃ (cut : ℝ) (initial : TangentBundle I M),
      0 < cut ∧ cut < 1 ∧
        initial.1 = p ∧
        ‖initial.2‖ = dist p q ∧
        (globalGeodesicOrbit (I := I) (M := M) initial cut).1 = middle ∧
        (globalGeodesicOrbit (I := I) (M := M) initial 1).1 = q ∧
        IsMetricSegment p q
          (fun time =>
            (globalGeodesicOrbit (I := I) (M := M) initial time).1) := by
  obtain ⟨cut, curve, hcutPositive, hcutOne, hcurve, hmiddle⟩ :=
    exists_global_metric_segment_through_of_distance_add
      (I := I) hfirst hlast hdistance
  have hpq : p ≠ q := by
    apply dist_pos.mp
    rw [hdistance]
    exact add_pos (dist_pos.mpr hfirst) (dist_pos.mpr hlast)
  obtain ⟨initial, hbase, hnorm, hend, hsegment, horbit⟩ :=
    exists_globalGeodesicOrbit_eq_metricSegment
      (I := I) curve hcurve hpq
  refine ⟨cut, initial, hcutPositive, hcutOne, hbase, hnorm, ?_,
    hend, hsegment⟩
  rw [horbit cut ⟨hcutPositive.le, hcutOne.le⟩, hmiddle]

omit [CompleteSpace E] in
include I in
theorem exists_globalGeodesicOrbit_midpoint_of_equal_distance_add
    [CompactSpace M]
    {p middle q : M}
    (hfirst : p ≠ middle) (hlast : middle ≠ q)
    (hdistance : dist p q = dist p middle + dist middle q)
    (hequal : dist p middle = dist middle q) :
    ∃ initial : TangentBundle I M,
      initial.1 = p ∧
        ‖initial.2‖ = 2 * dist p middle ∧
        (globalGeodesicOrbit (I := I) (M := M) initial (1 / 2)).1 =
          middle ∧
        (globalGeodesicOrbit (I := I) (M := M) initial 1).1 = q ∧
        IsMetricSegment p q
          (fun time =>
            (globalGeodesicOrbit (I := I) (M := M) initial time).1) := by
  obtain ⟨cut, initial, hcutPositive, hcutOne, hbase, hnorm,
    hmiddle, hend, hsegment⟩ :=
    exists_globalGeodesicOrbit_through_of_distance_add
      (I := I) hfirst hlast hdistance
  have hcutDistance :
      dist p middle = cut * dist p q := by
    have hdist := hsegment.dist_eq
      0 (by constructor <;> norm_num)
      cut ⟨hcutPositive.le, hcutOne.le⟩
    rw [hsegment.start_eq, hmiddle, sub_zero,
      abs_of_nonneg hcutPositive.le] at hdist
    exact hdist
  have hpMiddle : 0 < dist p middle := dist_pos.mpr hfirst
  have hcut : cut = 1 / 2 := by
    rw [hdistance, ← hequal] at hcutDistance
    nlinarith
  refine ⟨initial, hbase, ?_, ?_, hend, hsegment⟩
  · rw [hnorm, hdistance, ← hequal]
    ring
  · rw [← hcut, hmiddle]

omit [CompleteSpace E] in
include I in
theorem exists_globalGeodesicOrbit_endpoint [CompactSpace M]
    (p q : M) (hpq : p ≠ q) :
    ∃ initial : TangentBundle I M,
      initial.1 = p ∧
      ‖initial.2‖ = dist p q ∧
      (globalGeodesicOrbit (I := I) (M := M) initial 1).1 = q := by
  obtain ⟨initial, hbase, hnorm, hend, _⟩ :=
    exists_globalGeodesicOrbit_metricSegment (I := I) p q hpq
  exact ⟨initial, hbase, hnorm, hend⟩

omit [CompleteSpace E] in
include I in
theorem exists_unitSpeed_minimizing_geodesic [CompactSpace M]
    (p q : M) (hpq : p ≠ q) :
    ∃ velocity : TangentSpace I p,
      ‖velocity‖ = 1 ∧
      geodesic (I := I) (M := M) p velocity (dist p q) = q ∧
      ∀ s ∈ Icc (0 : ℝ) (dist p q), ∀ t ∈ Icc (0 : ℝ) (dist p q),
        dist (geodesic (I := I) (M := M) p velocity s)
            (geodesic (I := I) (M := M) p velocity t) = |t - s| := by
  obtain ⟨initial, hbase, hnorm, _, hsegment⟩ :=
    exists_globalGeodesicOrbit_metricSegment (I := I) p q hpq
  rcases initial with ⟨base, initialVelocity⟩
  change base = p at hbase
  subst base
  have hdistance : 0 < dist p q := dist_pos.mpr hpq
  let velocity : TangentSpace I p := (dist p q)⁻¹ • initialVelocity
  refine ⟨velocity, ?_, ?_, ?_⟩
  · dsimp only [velocity]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdistance), hnorm]
    exact inv_mul_cancel₀ hdistance.ne'
  · have hscale : geodesic (I := I) (M := M) p velocity (dist p q) =
        geodesic (I := I) (M := M) p initialVelocity 1 := by
      simpa only [velocity, mul_inv_cancel₀ hdistance.ne'] using
        geodesic_scale (I := I) (M := M) p initialVelocity
          (dist p q)⁻¹ (dist p q)
    rw [hscale]
    simpa only [geodesic] using hsegment.end_eq
  · intro s hs t ht
    have hsScaled : s * (dist p q)⁻¹ ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg hs.1 (inv_pos.mpr hdistance).le
      · calc
          s * (dist p q)⁻¹ ≤ dist p q * (dist p q)⁻¹ :=
            mul_le_mul_of_nonneg_right hs.2 (inv_pos.mpr hdistance).le
          _ = 1 := mul_inv_cancel₀ hdistance.ne'
    have htScaled : t * (dist p q)⁻¹ ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg ht.1 (inv_pos.mpr hdistance).le
      · calc
          t * (dist p q)⁻¹ ≤ dist p q * (dist p q)⁻¹ :=
            mul_le_mul_of_nonneg_right ht.2 (inv_pos.mpr hdistance).le
          _ = 1 := mul_inv_cancel₀ hdistance.ne'
    have hsGeodesic : geodesic (I := I) (M := M) p velocity s =
        geodesic (I := I) (M := M) p initialVelocity (s * (dist p q)⁻¹) := by
      simpa only [velocity] using
        geodesic_scale (I := I) (M := M) p initialVelocity
          (dist p q)⁻¹ s
    have htGeodesic : geodesic (I := I) (M := M) p velocity t =
        geodesic (I := I) (M := M) p initialVelocity (t * (dist p q)⁻¹) := by
      simpa only [velocity] using
        geodesic_scale (I := I) (M := M) p initialVelocity
          (dist p q)⁻¹ t
    rw [hsGeodesic, htGeodesic]
    change dist
      ((globalGeodesicOrbit (I := I) (M := M)
        (⟨p, initialVelocity⟩ : TangentBundle I M) (s * (dist p q)⁻¹)).1)
      ((globalGeodesicOrbit (I := I) (M := M)
        (⟨p, initialVelocity⟩ : TangentBundle I M) (t * (dist p q)⁻¹)).1) = |t - s|
    rw [hsegment.dist_eq (s * (dist p q)⁻¹) hsScaled
      (t * (dist p q)⁻¹) htScaled]
    rw [show t * (dist p q)⁻¹ - s * (dist p q)⁻¹ =
        (t - s) * (dist p q)⁻¹ by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hdistance)]
    field_simp

omit [CompleteSpace E] in
include I in
theorem exists_minimizing_expMap_vector [CompactSpace M]
    (p q : M) (hpq : p ≠ q) :
    ∃ w : TangentSpace I p,
      ‖w‖ = dist p q ∧ expMap (I := I) (M := M) p w = q := by
  obtain ⟨initial, hbase, hnorm, hend⟩ :=
    exists_globalGeodesicOrbit_endpoint (I := I) p q hpq
  rcases initial with ⟨base, velocity⟩
  change base = p at hbase
  subst base
  refine ⟨velocity, hnorm, ?_⟩
  simpa only [expMap, geodesic] using hend

omit [CompleteSpace E] in
include I in
theorem exists_unit_expMap_vector [CompactSpace M]
    (p q : M) (hpq : p ≠ q) :
    ∃ v : TangentSpace I p,
      ‖v‖ = 1 ∧
      expMap (I := I) (M := M) p ((dist p q) • v) = q := by
  obtain ⟨w, hnorm, hendpoint⟩ :=
    exists_minimizing_expMap_vector (I := I) p q hpq
  have hdistance : 0 < dist p q := dist_pos.mpr hpq
  let v : TangentSpace I p := (dist p q)⁻¹ • w
  refine ⟨v, ?_, ?_⟩
  · dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdistance), hnorm]
    exact inv_mul_cancel₀ hdistance.ne'
  · have hscale : (dist p q) • v = w := by
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ hdistance.ne', one_smul]
    rw [hscale, hendpoint]

end Submission.SphereTheorem
