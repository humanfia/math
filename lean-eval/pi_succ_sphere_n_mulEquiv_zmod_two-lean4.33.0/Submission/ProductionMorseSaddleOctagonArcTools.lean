import Submission.ProductionMorseSaddleOctagonCapstone

/-!
# Tools for placing the eight band arcs in the event chart

Small, self-contained lemmas used by `ProductionMorseSaddleOctagonSupply`:

* coordinate evaluation of a chart map is continuous, and a nowhere-vanishing
  continuous real function on `I` has a constant sign;
* the two *level* dichotomies: a chart parameter on the before level satisfies
  `x ^ 2 - y ^ 2 = -(s ^ 2)`, so its second coordinate never vanishes, and
  dually on the after level;
* the chart reading of an arc lying on a local branch segment, *keeping the
  coordinate sign* of the segment's branch label;
* reading a branch label off a known coordinate sign.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## Continuity and sign constancy -/

/-- Coordinate evaluation along a continuous chart map is continuous. -/
theorem continuous_chartCoord (η : C(I, EuclideanSpace ℝ (Fin 2))) (i : Fin 2) :
    Continuous (fun u : I => η u i) := by
  first
  | exact (continuous_apply i).comp (WithLp.continuous_ofLp _ _ |>.comp
      η.continuous)
  | exact (EuclideanSpace.proj i).continuous.comp η.continuous

/-- A nowhere-vanishing continuous real function on the interval has a constant
strict sign. -/
theorem sign_constant_of_ne_zero {f : I → ℝ} (hf : Continuous f)
    (h : ∀ u, f u ≠ 0) : (∀ u, 0 < f u) ∨ (∀ u, f u < 0) := by
  rcases lt_or_gt_of_ne (h 0) with hneg | hpos
  · right
    intro u
    rcases lt_or_gt_of_ne (h u) with h1 | h1
    · exact h1
    · exact absurd (intermediate_value_univ (0 : I) u hf
        (show (0 : ℝ) ∈ Set.Icc (f 0) (f u) from ⟨le_of_lt hneg, le_of_lt h1⟩))
        (by rintro ⟨v, hv⟩; exact h v hv)
  · left
    intro u
    rcases lt_or_gt_of_ne (h u) with h1 | h1
    · exact absurd (intermediate_value_univ u (0 : I) hf
        (show (0 : ℝ) ∈ Set.Icc (f u) (f 0) from ⟨le_of_lt h1, le_of_lt hpos⟩))
        (by rintro ⟨v, hv⟩; exact h v hv)
    · exact h1

/-! ## Reading a branch label off a coordinate sign -/

theorem signedBranch_pos_iff (b : SaddleBranch) (x : ℝ) :
    0 < signedBranch b x ↔ (b = .positive ∧ 0 < x) ∨ (b = .negative ∧ x < 0) := by
  cases b <;> simp [signedBranch] <;> constructor <;> intro h <;> linarith

theorem eq_positive_of_signedBranch_pos {b : SaddleBranch} {x : ℝ}
    (h : 0 < signedBranch b x) (hx : 0 < x) : b = .positive := by
  cases b with
  | positive => rfl
  | negative =>
      exfalso
      have : (0 : ℝ) < -x := h
      linarith

theorem eq_negative_of_signedBranch_pos {b : SaddleBranch} {x : ℝ}
    (h : 0 < signedBranch b x) (hx : x < 0) : b = .negative := by
  cases b with
  | positive =>
      exfalso
      have : (0 : ℝ) < x := h
      linarith
  | negative => rfl

theorem pos_of_signedBranch_pos_positive {x : ℝ}
    (h : 0 < signedBranch .positive x) : 0 < x := h

theorem neg_of_signedBranch_pos_negative {x : ℝ}
    (h : 0 < signedBranch .negative x) : x < 0 := by
  have : (0 : ℝ) < -x := h
  linarith

/-! ## The two level dichotomies -/

section Levels

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- A chart parameter whose chart image sits on the *before* saddle level has
`x ^ 2 - y ^ 2 = -(s ^ 2)`. -/
theorem chartParam_quadratic_before (hindex : M.index = .saddle) {s : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < M.radius)
    (htime : tcoord (M.localPoint v) = tcoord center - s ^ 2) :
    v 0 ^ 2 - v 1 ^ 2 = -(s ^ 2) := by
  have h := M.localPoint_time v hv
  rw [htime, hindex] at h
  have h2 : morseQuadratic .saddle (v 0, v 1) = v 0 ^ 2 - v 1 ^ 2 := rfl
  rw [h2] at h
  linarith

/-- A chart parameter whose chart image sits on the *after* saddle level has
`x ^ 2 - y ^ 2 = s ^ 2`. -/
theorem chartParam_quadratic_after (hindex : M.index = .saddle) {s : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < M.radius)
    (htime : tcoord (M.localPoint v) = tcoord center + s ^ 2) :
    v 0 ^ 2 - v 1 ^ 2 = s ^ 2 := by
  have h := M.localPoint_time v hv
  rw [htime, hindex] at h
  have h2 : morseQuadratic .saddle (v 0, v 1) = v 0 ^ 2 - v 1 ^ 2 := rfl
  rw [h2] at h
  linarith

/-- **The before level never crosses the `x`-axis in the chart.** -/
theorem chartMap_before_snd_sign (hindex : M.index = .saddle) {s : ℝ}
    (hs0 : s ≠ 0) (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hnorm : ∀ u : I, ‖η u‖ < M.radius)
    (htime : ∀ u : I, tcoord (M.localPoint (η u)) = tcoord center - s ^ 2) :
    (∀ u : I, 0 < η u 1) ∨ (∀ u : I, η u 1 < 0) := by
  refine sign_constant_of_ne_zero (continuous_chartCoord η 1) (fun u hzero => ?_)
  have h := chartParam_quadratic_before (M := M) hindex (hnorm u) (htime u)
  rw [hzero] at h
  have hs2 : 0 < s ^ 2 := by positivity
  nlinarith [sq_nonneg (η u 0)]

/-- **The after level never crosses the `y`-axis in the chart.** -/
theorem chartMap_after_fst_sign (hindex : M.index = .saddle) {s : ℝ}
    (hs0 : s ≠ 0) (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hnorm : ∀ u : I, ‖η u‖ < M.radius)
    (htime : ∀ u : I, tcoord (M.localPoint (η u)) = tcoord center + s ^ 2) :
    (∀ u : I, 0 < η u 0) ∨ (∀ u : I, η u 0 < 0) := by
  refine sign_constant_of_ne_zero (continuous_chartCoord η 0) (fun u hzero => ?_)
  have h := chartParam_quadratic_after (M := M) hindex (hnorm u) (htime u)
  rw [hzero] at h
  have hs2 : 0 < s ^ 2 := by positivity
  nlinarith [sq_nonneg (η u 1)]

end Levels

/-! ## Chart readings of local branch segments, with their coordinate sign -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **A chart reading of an arc on an upper local branch segment, with the
sign of its first coordinate.** -/
theorem exists_chartMap_sign_of_saddlePositiveSpatialSegment
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hmem : ∀ u : I, spacePart (ζ u) ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad))
    (htime : ∀ u : I, tcoord (ζ u) = tcoord center + s ^ 2) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ ρ) ∧
      (∀ u : I, 0 < signedBranch b (η u 0)) ∧
      (∀ u : I, M.localPoint (η u) = ζ u) := by
  obtain ⟨φ, hφ⟩ := exists_continuous_preimage_of_injective_range
    (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad)
    (T.saddlePositiveSpatialSegment_injective hindex b ρ s hρ hs hρrad)
    ⟨fun u => spacePart (ζ u), continuous_spacePart.comp ζ.continuous⟩ hmem
  refine ⟨(saddlePositiveSegmentParam b ρ s).comp φ, fun u => ?_, fun u => ?_,
    fun u => ?_⟩
  · change ‖saddlePositiveSegmentParam b ρ s (φ u)‖ ≤ ρ
    exact norm_saddlePositiveSegmentParam_le b hρ hs (φ u)
  · change 0 < signedBranch b (saddlePositiveSegmentParam b ρ s (φ u) 0)
    exact signedBranch_saddlePositiveSegmentParam_apply_zero_pos b hs0 (φ u)
  · change M.localPoint (saddlePositiveSegmentParam b ρ s (φ u)) = ζ u
    have hspace : spacePart (M.localPoint
        (saddlePositiveSegmentParam b ρ s (φ u))) = spacePart (ζ u) := hφ u
    have htimeseg : tcoord (M.localPoint
        (saddlePositiveSegmentParam b ρ s (φ u))) = tcoord center + s ^ 2 :=
      T.saddlePositiveSegment_time hindex b ρ s hρ hs hρrad (φ u)
    calc M.localPoint (saddlePositiveSegmentParam b ρ s (φ u))
        = cobSpaceTime
            (spacePart (M.localPoint (saddlePositiveSegmentParam b ρ s (φ u))))
            (tcoord (M.localPoint
              (saddlePositiveSegmentParam b ρ s (φ u)))) :=
          (spaceTime_spacePart _).symm
      _ = cobSpaceTime (spacePart (ζ u)) (tcoord (ζ u)) := by
          rw [hspace, htimeseg, htime u]
      _ = ζ u := spaceTime_spacePart _

/-- **A chart reading of an arc on a lower local branch segment, with the sign
of its second coordinate.** -/
theorem exists_chartMap_sign_of_saddleNegativeSpatialSegment
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hmem : ∀ u : I, spacePart (ζ u) ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad))
    (htime : ∀ u : I, tcoord (ζ u) = tcoord center - s ^ 2) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ ρ) ∧
      (∀ u : I, 0 < signedBranch b (η u 1)) ∧
      (∀ u : I, M.localPoint (η u) = ζ u) := by
  obtain ⟨φ, hφ⟩ := exists_continuous_preimage_of_injective_range
    (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad)
    (T.saddleNegativeSpatialSegment_injective hindex b ρ s hρ hs hρrad)
    ⟨fun u => spacePart (ζ u), continuous_spacePart.comp ζ.continuous⟩ hmem
  refine ⟨(saddleNegativeSegmentParam b ρ s).comp φ, fun u => ?_, fun u => ?_,
    fun u => ?_⟩
  · change ‖saddleNegativeSegmentParam b ρ s (φ u)‖ ≤ ρ
    exact norm_saddleNegativeSegmentParam_le b hρ hs (φ u)
  · change 0 < signedBranch b (saddleNegativeSegmentParam b ρ s (φ u) 1)
    exact signedBranch_saddleNegativeSegmentParam_apply_one_pos b hs0 (φ u)
  · change M.localPoint (saddleNegativeSegmentParam b ρ s (φ u)) = ζ u
    have hspace : spacePart (M.localPoint
        (saddleNegativeSegmentParam b ρ s (φ u))) = spacePart (ζ u) := hφ u
    have htimeseg : tcoord (M.localPoint
        (saddleNegativeSegmentParam b ρ s (φ u))) = tcoord center - s ^ 2 :=
      T.saddleNegativeSegment_time hindex b ρ s hρ hs hρrad (φ u)
    calc M.localPoint (saddleNegativeSegmentParam b ρ s (φ u))
        = cobSpaceTime
            (spacePart (M.localPoint (saddleNegativeSegmentParam b ρ s (φ u))))
            (tcoord (M.localPoint
              (saddleNegativeSegmentParam b ρ s (φ u)))) :=
          (spaceTime_spacePart _).symm
      _ = cobSpaceTime (spacePart (ζ u)) (tcoord (ζ u)) := by
          rw [hspace, htimeseg, htime u]
      _ = ζ u := spaceTime_spacePart _

end StandardMorseEventAt.EmbeddedShrink

end Submission
