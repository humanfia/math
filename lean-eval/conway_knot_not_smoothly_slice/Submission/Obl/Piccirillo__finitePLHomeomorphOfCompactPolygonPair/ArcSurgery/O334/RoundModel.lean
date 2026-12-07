
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Essential
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Rounding
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.smin, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:21-22, lib 73afa41051ce.
/-- A smooth minimum, equal to `min x y` when `2ε ≤ |x - y|`. -/
noncomputable def smin (ε x y : ℝ) : ℝ := (x + y) / 2 - roundedAbs ε ((x - y) / 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.corner, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:24-26, lib 73afa41051ce.
/-- The corner with signs `(s₁, s₂)` in the `(b, c)` plane. -/
def corner (s₁ s₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.2 = 0 ∧ 0 ≤ s₁ * p.1) ∨ (p.1 = 0 ∧ 0 ≤ s₂ * p.2)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.roundCorner, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:28-30, lib 73afa41051ce.
/-- Slide a point along the diagonal `(s₁, s₂)` onto the rounded corner `smin = 0`. -/
noncomputable def roundCorner (ε s₁ s₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - s₁ * smin ε (s₁ * p.1) (s₂ * p.2), p.2 - s₂ * smin ε (s₁ * p.1) (s₂ * p.2))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeRound, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:35-39, lib 73afa41051ce.
/-- Rounding inside the tube, the identity outside it. -/
noncomputable def tubeRound (T : TubeData q ρ d ad) (ε s₁ s₂ : ℝ) (y : Y) : Y := by
  classical
  exact if y ∈ T.τ.target then
    T.τ ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) else y

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
section Model
variable {ε x y : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.min_eq_half_sub_abs, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:53-58, lib 73afa41051ce.
private theorem min_eq_half_sub_abs (x y : ℝ) : min x y = (x + y) / 2 - |(x - y) / 2| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.abs_lt_roundedAbs, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:60-68, lib 73afa41051ce.
private theorem abs_lt_roundedAbs {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : |u| < a) :
    |u| < roundedAbs a u := by
  have hlt : u ^ 2 / a ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_abs u, abs_nonneg u]
  have hst : 0 < Real.smoothTransition (1 - u ^ 2 / a ^ 2) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  rw [roundedAbs, Real.lt_sqrt (abs_nonneg u), sq_abs]
  nlinarith [mul_pos (sq_pos_of_pos ha) hst]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.smin_eq_min, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:70-74, lib 73afa41051ce.
theorem smin_eq_min (hε : 0 < ε) (h : 2 * ε ≤ |x - y|) : smin ε x y = min x y := by
  have h' : ε ≤ |(x - y) / 2| := by
    rw [abs_div, abs_two]
    linarith
  rw [smin, roundedAbs_eq_abs hε h', min_eq_half_sub_abs]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.smin_le_min, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:76-78, lib 73afa41051ce.
theorem smin_le_min (hε : 0 < ε) : smin ε x y ≤ min x y := by
  rw [smin, min_eq_half_sub_abs]
  linarith [abs_le_roundedAbs hε ((x - y) / 2)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.min_sub_le_smin, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:80-82, lib 73afa41051ce.
theorem min_sub_le_smin (hε : 0 < ε) : min x y - ε ≤ smin ε x y := by
  rw [smin, min_eq_half_sub_abs]
  linarith [roundedAbs_le_abs_add hε ((x - y) / 2)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.smin_lt_min, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:84-89, lib 73afa41051ce.
theorem smin_lt_min (hε : 0 < ε) (h : |x - y| < 2 * ε) : smin ε x y < min x y := by
  have h' : |(x - y) / 2| < ε := by
    rw [abs_div, abs_two]
    linarith
  rw [smin, min_eq_half_sub_abs]
  linarith [abs_lt_roundedAbs hε h']

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.smin_add, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:91-93, lib 73afa41051ce.
theorem smin_add (ε x y t : ℝ) : smin ε (x + t) (y + t) = smin ε x y + t := by
  rw [smin, smin, show (x + t - (y + t)) / 2 = (x - y) / 2 by ring]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.contDiff_smin, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:95-98, lib 73afa41051ce.
theorem contDiff_smin (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun p : ℝ × ℝ => smin ε p.1 p.2) :=
  ((contDiff_fst.add contDiff_snd).div_const 2).sub
    ((contDiff_roundedAbs hε).comp ((contDiff_fst.sub contDiff_snd).div_const 2))

end Model
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
section Model
variable {ε x y : ℝ}
variable {s₁ s₂ : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.abs_eq_one_of_mul_self, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:102-104, lib 73afa41051ce.
private theorem abs_eq_one_of_mul_self {s : ℝ} (hs : s * s = 1) : |s| = 1 := by
  have := abs_mul_abs_self s
  nlinarith [abs_nonneg s]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.mul_mul_self_cancel, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:106-107, lib 73afa41051ce.
private theorem mul_mul_self_cancel {s : ℝ} (hs : s * s = 1) (a : ℝ) : s * (s * a) = a := by
  rw [← mul_assoc, hs, one_mul]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eq_of_mul_eq_mul_sign, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:109-111, lib 73afa41051ce.
private theorem eq_of_mul_eq_mul_sign {s : ℝ} (hs : s * s = 1) {a b : ℝ} (h : s * a = s * b) :
    a = b :=
  mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hs) h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.roundCorner_fst_mul, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:113-116, lib 73afa41051ce.
private theorem roundCorner_fst_mul (hs₁ : s₁ * s₁ = 1) (p : ℝ × ℝ) :
    s₁ * (roundCorner ε s₁ s₂ p).1 = s₁ * p.1 - smin ε (s₁ * p.1) (s₂ * p.2) := by
  simp only [roundCorner]
  linear_combination (-smin ε (s₁ * p.1) (s₂ * p.2)) * hs₁

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.roundCorner_snd_mul, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:118-121, lib 73afa41051ce.
private theorem roundCorner_snd_mul (hs₂ : s₂ * s₂ = 1) (p : ℝ × ℝ) :
    s₂ * (roundCorner ε s₁ s₂ p).2 = s₂ * p.2 - smin ε (s₁ * p.1) (s₂ * p.2) := by
  simp only [roundCorner]
  linear_combination (-smin ε (s₁ * p.1) (s₂ * p.2)) * hs₂

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.corner_nonneg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:123-130, lib 73afa41051ce.
/-- Corner points have nonnegative signed coordinates, one of them zero. -/
private theorem corner_nonneg {p : ℝ × ℝ} (hp : p ∈ corner s₁ s₂) :
    0 ≤ s₁ * p.1 ∧ 0 ≤ s₂ * p.2 ∧ min (s₁ * p.1) (s₂ * p.2) = 0 := by
  rcases hp with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · rw [h2, mul_zero]
    exact ⟨h1, le_rfl, min_eq_right h1⟩
  · rw [h1, mul_zero]
    exact ⟨le_rfl, h2, min_eq_left h2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.abs_sub_corner, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:132-138, lib 73afa41051ce.
private theorem abs_sub_corner (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) {p : ℝ × ℝ}
    (hp : p ∈ corner s₁ s₂) : |s₁ * p.1 - s₂ * p.2| = max |p.1| |p.2| := by
  rcases hp with ⟨hb, -⟩ | ⟨hb, -⟩
  · rw [hb, mul_zero, sub_zero, abs_zero, max_eq_left (abs_nonneg _), abs_mul,
      abs_eq_one_of_mul_self hs₁, one_mul]
  · rw [hb, mul_zero, zero_sub, abs_neg, abs_zero, max_eq_right (abs_nonneg _), abs_mul,
      abs_eq_one_of_mul_self hs₂, one_mul]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.smin_roundCorner, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:140-145, lib 73afa41051ce.
/-- Every rounded point lies on the rounded corner. -/
theorem smin_roundCorner (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) (p : ℝ × ℝ) :
    smin ε (s₁ * (roundCorner ε s₁ s₂ p).1) (s₂ * (roundCorner ε s₁ s₂ p).2) = 0 := by
  rw [roundCorner_fst_mul hs₁, roundCorner_snd_mul hs₂, sub_eq_add_neg, sub_eq_add_neg,
    smin_add]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.smin_corner_far, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:147-151, lib 73afa41051ce.
private theorem smin_corner_far (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    {p : ℝ × ℝ} (hp : p ∈ corner s₁ s₂) (hfar : 2 * ε ≤ max |p.1| |p.2|) :
    smin ε (s₁ * p.1) (s₂ * p.2) = 0 := by
  rw [smin_eq_min hε (by rw [abs_sub_corner hs₁ hs₂ hp]; exact hfar)]
  exact (corner_nonneg hp).2.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.roundCorner_eq_self, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:153-158, lib 73afa41051ce.
/-- Away from the axis the corner is not moved. -/
theorem roundCorner_eq_self (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    {p : ℝ × ℝ} (hp : p ∈ corner s₁ s₂) (hfar : 2 * ε ≤ max |p.1| |p.2|) :
    roundCorner ε s₁ s₂ p = p := by
  have h := smin_corner_far hε hs₁ hs₂ hp hfar
  simp only [roundCorner, h, mul_zero, sub_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.roundCorner_quadrant, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:160-169, lib 73afa41051ce.
/-- Near the axis the corner is pushed into the open quadrant, off both planes. -/
theorem roundCorner_quadrant (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    {p : ℝ × ℝ} (hp : p ∈ corner s₁ s₂) (hnear : max |p.1| |p.2| < 2 * ε) :
    0 < s₁ * (roundCorner ε s₁ s₂ p).1 ∧ 0 < s₂ * (roundCorner ε s₁ s₂ p).2 := by
  obtain ⟨h1, h2, hmin⟩ := corner_nonneg hp
  have hlt := smin_lt_min hε (x := s₁ * p.1) (y := s₂ * p.2)
    (by rw [abs_sub_corner hs₁ hs₂ hp]; exact hnear)
  rw [hmin] at hlt
  rw [roundCorner_fst_mul hs₁, roundCorner_snd_mul hs₂]
  constructor <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.roundCorner_bound, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:171-191, lib 73afa41051ce.
/-- Rounded corner points stay close to the corner point. -/
theorem roundCorner_bound (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    {p : ℝ × ℝ} (hp : p ∈ corner s₁ s₂) :
    |(roundCorner ε s₁ s₂ p).1| ≤ |p.1| + ε ∧ |(roundCorner ε s₁ s₂ p).2| ≤ |p.2| + ε := by
  obtain ⟨-, -, hmin⟩ := corner_nonneg hp
  have hle := smin_le_min hε (x := s₁ * p.1) (y := s₂ * p.2)
  have hge := min_sub_le_smin hε (x := s₁ * p.1) (y := s₂ * p.2)
  rw [hmin] at hle hge
  have hm : |smin ε (s₁ * p.1) (s₂ * p.2)| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [roundCorner]
  constructor
  · calc |p.1 - s₁ * smin ε (s₁ * p.1) (s₂ * p.2)|
        ≤ |p.1| + |s₁ * smin ε (s₁ * p.1) (s₂ * p.2)| := abs_sub _ _
      _ = |p.1| + |smin ε (s₁ * p.1) (s₂ * p.2)| := by
        rw [abs_mul, abs_eq_one_of_mul_self hs₁, one_mul]
      _ ≤ |p.1| + ε := by linarith
  · calc |p.2 - s₂ * smin ε (s₁ * p.1) (s₂ * p.2)|
        ≤ |p.2| + |s₂ * smin ε (s₁ * p.1) (s₂ * p.2)| := abs_sub _ _
      _ = |p.2| + |smin ε (s₁ * p.1) (s₂ * p.2)| := by
        rw [abs_mul, abs_eq_one_of_mul_self hs₂, one_mul]
      _ ≤ |p.2| + ε := by linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_smin_sign, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:193-196, lib 73afa41051ce.
set_option maxHeartbeats 1200000 in
private theorem continuous_smin_sign (hε : 0 < ε) :
    Continuous (fun p : ℝ × ℝ => smin ε (s₁ * p.1) (s₂ * p.2)) := by
  change Continuous ((fun z : ℝ × ℝ => smin ε z.1 z.2) ∘
    fun p : ℝ × ℝ => (s₁ * p.1, s₂ * p.2))
  apply (contDiff_smin hε).continuous.comp
  exact (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_roundCorner, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:198-200, lib 73afa41051ce.
theorem continuous_roundCorner (hε : 0 < ε) : Continuous (roundCorner ε s₁ s₂) :=
  (continuous_fst.sub (continuous_const.mul (continuous_smin_sign hε))).prodMk
    (continuous_snd.sub (continuous_const.mul (continuous_smin_sign hε)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eq_of_min_eq_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:202-210, lib 73afa41051ce.
/-- Two points with `min = 0` and the same difference coincide. -/
private theorem eq_of_min_eq_zero {x y x' y' : ℝ} (h : min x y = 0) (h' : min x' y' = 0)
    (hd : x - y = x' - y') : x = x' ∧ y = y' := by
  have h1 := min_le_left x y
  have h2 := min_le_right x y
  have h3 := min_le_left x' y'
  have h4 := min_le_right x' y'
  rcases min_choice x y with e | e <;> rcases min_choice x' y' with e' | e' <;>
    constructor <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.roundCorner_injOn, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:212-221, lib 73afa41051ce.
theorem roundCorner_injOn (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) :
    InjOn (roundCorner ε s₁ s₂) (corner s₁ s₂) := by
  intro p hp p' hp' h
  have e1 : s₁ * (roundCorner ε s₁ s₂ p).1 = s₁ * (roundCorner ε s₁ s₂ p').1 := by rw [h]
  have e2 : s₂ * (roundCorner ε s₁ s₂ p).2 = s₂ * (roundCorner ε s₁ s₂ p').2 := by rw [h]
  rw [roundCorner_fst_mul hs₁, roundCorner_fst_mul hs₁] at e1
  rw [roundCorner_snd_mul hs₂, roundCorner_snd_mul hs₂] at e2
  obtain ⟨k1, k2⟩ := eq_of_min_eq_zero (corner_nonneg hp).2.2 (corner_nonneg hp').2.2
    (by linarith)
  exact Prod.ext (eq_of_mul_eq_mul_sign hs₁ k1) (eq_of_mul_eq_mul_sign hs₂ k2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_corner_of_smin, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:223-280, lib 73afa41051ce.
/-- Every point of the rounded corner is the rounding of a corner point which is no farther
from the axis. -/
theorem exists_corner_of_smin (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    {p : ℝ × ℝ} (hp : smin ε (s₁ * p.1) (s₂ * p.2) = 0) :
    ∃ p₀ ∈ corner s₁ s₂, roundCorner ε s₁ s₂ p₀ = p ∧
      |p₀.1| ≤ max |p.1| |p.2| ∧ |p₀.2| ≤ max |p.1| |p.2| := by
  have hmin : 0 ≤ min (s₁ * p.1) (s₂ * p.2) := hp ▸ smin_le_min hε
  have hx : 0 ≤ s₁ * p.1 := hmin.trans (min_le_left _ _)
  have hy : 0 ≤ s₂ * p.2 := hmin.trans (min_le_right _ _)
  set u := s₁ * p.1 - s₂ * p.2 with hu
  set p₀ : ℝ × ℝ := (s₁ * max u 0, s₂ * max (-u) 0) with hp₀
  have hX : s₁ * p₀.1 = max u 0 := mul_mul_self_cancel hs₁ _
  have hY : s₂ * p₀.2 = max (-u) 0 := mul_mul_self_cancel hs₂ _
  have hcorner : p₀ ∈ corner s₁ s₂ := by
    rcases le_total 0 u with h | h
    · left
      refine ⟨?_, hX ▸ le_max_right _ _⟩
      change s₂ * max (-u) 0 = 0
      rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
    · right
      refine ⟨?_, hY ▸ le_max_right _ _⟩
      change s₁ * max u 0 = 0
      rw [max_eq_right h, mul_zero]
  refine ⟨p₀, hcorner, ?_, ?_, ?_⟩
  · have h0 := smin_roundCorner (ε := ε) hs₁ hs₂ p₀
    have e1 := roundCorner_fst_mul (ε := ε) (s₂ := s₂) hs₁ p₀
    have e2 := roundCorner_snd_mul (ε := ε) (s₁ := s₁) hs₂ p₀
    rw [hX, hY] at e1 e2
    have hdiff : max u 0 - max (-u) 0 = u := max_zero_sub_eq_self u
    set A := s₁ * (roundCorner ε s₁ s₂ p₀).1 with hA
    set B := s₂ * (roundCorner ε s₁ s₂ p₀).2 with hB
    have ht := smin_add ε A B (s₁ * p.1 - A)
    rw [show A + (s₁ * p.1 - A) = s₁ * p.1 by ring,
      show B + (s₁ * p.1 - A) = s₂ * p.2 by linarith, hp, h0] at ht
    have hxA : s₁ * p.1 = A := by linarith
    have hyB : s₂ * p.2 = B := by linarith
    exact Prod.ext (eq_of_mul_eq_mul_sign hs₁ (hA ▸ hxA.symm))
      (eq_of_mul_eq_mul_sign hs₂ (hB ▸ hyB.symm))
  · have h1 : |p₀.1| = max u 0 := by
      change |s₁ * max u 0| = max u 0
      rw [abs_mul, abs_eq_one_of_mul_self hs₁, one_mul, abs_of_nonneg (le_max_right _ _)]
    have hup : u ≤ |p.1| := by
      have : s₁ * p.1 ≤ |p.1| := by
        calc s₁ * p.1 ≤ |s₁ * p.1| := le_abs_self _
          _ = |p.1| := by rw [abs_mul, abs_eq_one_of_mul_self hs₁, one_mul]
      linarith
    rw [h1]
    exact max_le (hup.trans (le_max_left _ _)) ((abs_nonneg _).trans (le_max_left _ _))
  · have h2 : |p₀.2| = max (-u) 0 := by
      change |s₂ * max (-u) 0| = max (-u) 0
      rw [abs_mul, abs_eq_one_of_mul_self hs₂, one_mul, abs_of_nonneg (le_max_right _ _)]
    have hup : -u ≤ |p.2| := by
      have : s₂ * p.2 ≤ |p.2| := by
        calc s₂ * p.2 ≤ |s₂ * p.2| := le_abs_self _
          _ = |p.2| := by rw [abs_mul, abs_eq_one_of_mul_self hs₂, one_mul]
      linarith
    rw [h2]
    exact max_le (hup.trans (le_max_right _ _)) ((abs_nonneg _).trans (le_max_left _ _))

end Model
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
section Tube
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OnCorner, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:291-293, lib 73afa41051ce.
/-- Points of the tube whose model coordinates are a corner point over `[0, L]`. -/
def OnCorner (T : TubeData q ρ d ad) (s₁ s₂ : ℝ) (y : Y) : Prop :=
  y ∈ T.τ.target → (T.τ.symm y).2 ∈ corner s₁ s₂ ∧ 0 ≤ (T.τ.symm y).1 ∧ (T.τ.symm y).1 ≤ T.L

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeRound_eq_self_aux, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:296-304, lib 73afa41051ce.
omit [T2Space Y] in
private theorem tubeRound_eq_self_aux (T : TubeData q ρ d ad) {ε s₁ s₂ : ℝ} (hε : 0 < ε)
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) {y : Y} (hy : OnCorner T s₁ s₂ y)
    (hfar : y ∈ T.τ.target → 2 * ε ≤ max |(T.τ.symm y).2.1| |(T.τ.symm y).2.2|) :
    tubeRound T ε s₁ s₂ y = y := by
  unfold tubeRound
  split_ifs with h
  · rw [roundCorner_eq_self hε hs₁ hs₂ (hy h).1 (hfar h)]
    exact T.τ.right_inv h
  · rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeRound_eq_of_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:307-310, lib 73afa41051ce.
omit [T2Space Y] in
private theorem tubeRound_eq_of_mem (T : TubeData q ρ d ad) {ε s₁ s₂ : ℝ} {y : Y}
    (hy : y ∈ T.τ.target) :
    tubeRound T ε s₁ s₂ y = T.τ ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) := by
  simp only [tubeRound, hy, ↓reduceIte]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeRound_of_mem_aux, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:313-340, lib 73afa41051ce.
omit [T2Space Y] in
private theorem tubeRound_of_mem_aux (T : TubeData q ρ d ad) {ε s₁ s₂ : ℝ} (hε : 0 < ε)
    (hεr : 4 * ε < T.r) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) {y : Y}
    (hy : y ∈ T.τ.target) (hc : OnCorner T s₁ s₂ y) :
    ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) ∈ tubeBox T.L T.r ∧
      tubeRound T ε s₁ s₂ y = T.τ ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) ∧
      tubeRound T ε s₁ s₂ y ∈ T.τ.target ∧
      T.τ.symm (tubeRound T ε s₁ s₂ y) =
        ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) := by
  have hsrc : T.τ.symm y ∈ tubeBox T.L T.r := T.source_eq ▸ T.τ.map_target hy
  have hbox : ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) ∈ tubeBox T.L T.r := by
    obtain ⟨ha, hb, hc'⟩ := hsrc
    refine ⟨ha, ?_⟩
    by_cases hfar : 2 * ε ≤ max |(T.τ.symm y).2.1| |(T.τ.symm y).2.2|
    · rw [roundCorner_eq_self hε hs₁ hs₂ (hc hy).1 hfar]
      exact ⟨hb, hc'⟩
    · rw [not_le] at hfar
      obtain ⟨h1, h2⟩ := roundCorner_bound hε hs₁ hs₂ (hc hy).1
      have hb' : |(T.τ.symm y).2.1| < 2 * ε := lt_of_le_of_lt (le_max_left _ _) hfar
      have hc'' : |(T.τ.symm y).2.2| < 2 * ε := lt_of_le_of_lt (le_max_right _ _) hfar
      exact ⟨abs_lt.mp (by linarith), abs_lt.mp (by linarith)⟩
  have heq := tubeRound_eq_of_mem T (ε := ε) (s₁ := s₁) (s₂ := s₂) hy
  have hbox' : ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) ∈ T.τ.source :=
    T.source_eq ▸ hbox
  refine ⟨hbox, heq, ?_, ?_⟩
  · rw [heq]
    exact T.τ.map_source hbox'
  · rw [heq]
    exact T.τ.left_inv hbox'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isCompact_innerBox, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:342-345, lib 73afa41051ce.
/-- The compact part `[0, L] × [-2ε, 2ε]²` of the box. -/
private theorem isCompact_innerBox (L ε : ℝ) :
    IsCompact (Icc 0 L ×ˢ (Icc (-(2 * ε)) (2 * ε) ×ˢ Icc (-(2 * ε)) (2 * ε))) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.innerBox_subset, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:348-353, lib 73afa41051ce.
omit [T2Space Y] in
private theorem innerBox_subset (T : TubeData q ρ d ad) {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    Icc 0 T.L ×ˢ (Icc (-(2 * ε)) (2 * ε) ×ˢ Icc (-(2 * ε)) (2 * ε)) ⊆ T.τ.source := by
  rw [T.source_eq]
  rintro ⟨a, b, c⟩ ⟨⟨ha0, haL⟩, ⟨hb0, hb1⟩, ⟨hc0, hc1⟩⟩
  have := T.r_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuousOn_tubeRound, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:355-404, lib 73afa41051ce.
/-- Rounding a map with values on a corner is continuous where the map is. -/
theorem continuousOn_tubeRound (T : TubeData q ρ d ad) {ε s₁ s₂ : ℝ} (hε : 0 < ε)
    (hεr : 4 * ε < T.r) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    {Z : Type*} [TopologicalSpace Z] {f : Z → Y} {U : Set Z} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hc : ∀ z ∈ U, OnCorner T s₁ s₂ (f z)) :
    ContinuousOn (tubeRound T ε s₁ s₂ ∘ f) U := by
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 T.L ×ˢ (Icc (-(2 * ε)) (2 * ε) ×ˢ Icc (-(2 * ε)) (2 * ε))
    with hK
  have hKs : K ⊆ T.τ.source := innerBox_subset T hε hεr
  have hτK : IsClosed (T.τ '' K) :=
    ((isCompact_innerBox T.L ε).image_of_continuousOn (T.τ.continuousOn.mono hKs)).isClosed
  have hV₁ : IsOpen (U ∩ f ⁻¹' T.τ.target) := hf.isOpen_inter_preimage hU T.τ.open_target
  have hV₂ : IsOpen (U ∩ f ⁻¹' (T.τ '' K)ᶜ) := hf.isOpen_inter_preimage hU hτK.isOpen_compl
  have h₁ : ContinuousOn (tubeRound T ε s₁ s₂ ∘ f) (U ∩ f ⁻¹' T.τ.target) := by
    have hs : ContinuousOn (fun z => T.τ.symm (f z)) (U ∩ f ⁻¹' T.τ.target) :=
      T.τ.continuousOn_symm.comp (hf.mono inter_subset_left) (fun z hz => hz.2)
    have hm : ContinuousOn
        (fun z => ((T.τ.symm (f z)).1, roundCorner ε s₁ s₂ (T.τ.symm (f z)).2))
        (U ∩ f ⁻¹' T.τ.target) :=
      (continuous_fst.comp_continuousOn hs).prodMk
        ((continuous_roundCorner hε).comp_continuousOn (continuous_snd.comp_continuousOn hs))
    have hg : ContinuousOn
        (fun z => T.τ ((T.τ.symm (f z)).1, roundCorner ε s₁ s₂ (T.τ.symm (f z)).2))
        (U ∩ f ⁻¹' T.τ.target) := by
      refine T.τ.continuousOn.comp hm ?_
      intro z hz
      rw [T.source_eq]
      exact (tubeRound_of_mem_aux T hε hεr hs₁ hs₂ hz.2 (hc z hz.1)).1
    refine hg.congr ?_
    intro z hz
    exact (tubeRound_of_mem_aux T hε hεr hs₁ hs₂ hz.2 (hc z hz.1)).2.1
  have h₂ : ContinuousOn (tubeRound T ε s₁ s₂ ∘ f) (U ∩ f ⁻¹' (T.τ '' K)ᶜ) := by
    refine (hf.mono inter_subset_left).congr ?_
    intro z hz
    apply tubeRound_eq_self_aux T hε hs₁ hs₂ (hc z hz.1)
    intro hfz
    obtain ⟨-, ha0, haL⟩ := hc z hz.1 hfz
    by_contra hlt
    rw [not_le] at hlt
    apply hz.2
    refine ⟨T.τ.symm (f z), ⟨⟨ha0, haL⟩, ?_, ?_⟩, T.τ.right_inv hfz⟩
    · exact abs_le.mp ((le_max_left _ _).trans hlt.le)
    · exact abs_le.mp ((le_max_right _ _).trans hlt.le)
  intro z hz
  by_cases hfz : f z ∈ T.τ.target
  · exact (h₁.continuousAt (hV₁.mem_nhds ⟨hz, hfz⟩)).continuousWithinAt
  · have hK' : f z ∉ T.τ '' K := by
      rintro ⟨w, hwK, hw⟩
      exact hfz (hw ▸ T.τ.map_source (hKs hwK))
    exact (h₂.continuousAt (hV₂.mem_nhds ⟨hz, hK'⟩)).continuousWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeRound_eq_self, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:406-411, lib 73afa41051ce.
/-- Rounding does not move points off the tube or corner points far from the axis. -/
theorem tubeRound_eq_self (T : TubeData q ρ d ad) {ε s₁ s₂ : ℝ} (hε : 0 < ε)
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) {y : Y} (hy : OnCorner T s₁ s₂ y)
    (hfar : y ∈ T.τ.target → 2 * ε ≤ max |(T.τ.symm y).2.1| |(T.τ.symm y).2.2|) :
    tubeRound T ε s₁ s₂ y = y :=
  tubeRound_eq_self_aux T hε hs₁ hs₂ hy hfar

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeRound_of_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:413-422, lib 73afa41051ce.
/-- In the tube, rounding is the model rounding, and stays in the box. -/
theorem tubeRound_of_mem (T : TubeData q ρ d ad) {ε s₁ s₂ : ℝ} (hε : 0 < ε)
    (hεr : 4 * ε < T.r) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) {y : Y}
    (hy : y ∈ T.τ.target) (hc : OnCorner T s₁ s₂ y) :
    ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) ∈ tubeBox T.L T.r ∧
      tubeRound T ε s₁ s₂ y = T.τ ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) ∧
      tubeRound T ε s₁ s₂ y ∈ T.τ.target ∧
      T.τ.symm (tubeRound T ε s₁ s₂ y) =
        ((T.τ.symm y).1, roundCorner ε s₁ s₂ (T.τ.symm y).2) :=
  tubeRound_of_mem_aux T hε hεr hs₁ hs₂ hy hc

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.seamFwd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:426-428, lib 73afa41051ce.
/-- The model straightening `(a, b, c) ↦ (⟨σ a + k, s₁ b - s₂ c⟩, smin ε (s₁ b) (s₂ c))`. -/
private noncomputable def seamFwd (ε s₁ s₂ σ k : ℝ) (p : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (⟨σ * p.1 + k, s₁ * p.2.1 - s₂ * p.2.2⟩, smin ε (s₁ * p.2.1) (s₂ * p.2.2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.seamBwd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:430-433, lib 73afa41051ce.
/-- The inverse of `seamFwd`. -/
private noncomputable def seamBwd (ε s₁ s₂ σ k : ℝ) (w : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (σ * (w.1.re - k), s₁ * (w.2 + roundedAbs ε (w.1.im / 2) + w.1.im / 2),
    s₂ * (w.2 + roundedAbs ε (w.1.im / 2) - w.1.im / 2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.seamFwd_snd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:435-436, lib 73afa41051ce.
private theorem seamFwd_snd (ε s₁ s₂ σ k : ℝ) (p : ℝ × ℝ × ℝ) :
    (seamFwd ε s₁ s₂ σ k p).2 = smin ε (s₁ * p.2.1) (s₂ * p.2.2) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.seamFwd_re, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:438-439, lib 73afa41051ce.
private theorem seamFwd_re (ε s₁ s₂ σ k : ℝ) (p : ℝ × ℝ × ℝ) :
    (seamFwd ε s₁ s₂ σ k p).1.re = σ * p.1 + k := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.seamBwd_seamFwd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:441-448, lib 73afa41051ce.
private theorem seamBwd_seamFwd {ε s₁ s₂ σ k : ℝ} (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    (hσ : σ * σ = 1) (p : ℝ × ℝ × ℝ) : seamBwd ε s₁ s₂ σ k (seamFwd ε s₁ s₂ σ k p) = p := by
  obtain ⟨a, b, c⟩ := p
  simp only [seamFwd, seamBwd, smin, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a * hσ
  · linear_combination b * hs₁
  · linear_combination c * hs₂

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.seamFwd_seamBwd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:450-465, lib 73afa41051ce.
private theorem seamFwd_seamBwd {ε s₁ s₂ σ k : ℝ} (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    (hσ : σ * σ = 1) (w : ℂ × ℝ) : seamFwd ε s₁ s₂ σ k (seamBwd ε s₁ s₂ σ k w) = w := by
  obtain ⟨z, v⟩ := w
  set X := v + roundedAbs ε (z.im / 2) + z.im / 2 with hX
  set Z := v + roundedAbs ε (z.im / 2) - z.im / 2 with hZ
  have h1 : s₁ * (s₁ * X) = X := mul_mul_self_cancel hs₁ X
  have h2 : s₂ * (s₂ * Z) = Z := mul_mul_self_cancel hs₂ Z
  have h3 : σ * (σ * (z.re - k)) + k = z.re := by linear_combination (z.re - k) * hσ
  show ((⟨σ * (σ * (z.re - k)) + k, s₁ * (s₁ * X) - s₂ * (s₂ * Z)⟩ : ℂ),
      smin ε (s₁ * (s₁ * X)) (s₂ * (s₂ * Z))) = (z, v)
  rw [h1, h2, h3]
  have h4 : X - Z = z.im := by rw [hX, hZ]; ring
  have h5 : smin ε X Z = v := by
    rw [smin, show (X - Z) / 2 = z.im / 2 by rw [h4], hX, hZ]
    ring
  rw [h4, h5]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.contDiff_seamFwd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:467-481, lib 73afa41051ce.
set_option maxHeartbeats 1200000 in
private theorem contDiff_seamFwd {ε : ℝ} (hε : 0 < ε) (s₁ s₂ σ k : ℝ) :
    ContDiff ℝ (↑(⊤ : ENat)) (seamFwd ε s₁ s₂ σ k) := by
  have hb : ContDiff ℝ (↑(⊤ : ENat)) (fun p : ℝ × ℝ × ℝ => s₁ * p.2.1) :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have hc : ContDiff ℝ (↑(⊤ : ENat)) (fun p : ℝ × ℝ × ℝ => s₂ * p.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  have ha : ContDiff ℝ (↑(⊤ : ENat)) (fun p : ℝ × ℝ × ℝ => σ * p.1 + k) :=
    (contDiff_const.mul contDiff_fst).add contDiff_const
  have h1 : ContDiff ℝ (↑(⊤ : ENat))
      (fun p : ℝ × ℝ × ℝ => (⟨σ * p.1 + k, s₁ * p.2.1 - s₂ * p.2.2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk (hb.sub hc))
  have h2 : ContDiff ℝ (↑(⊤ : ENat))
      (fun p : ℝ × ℝ × ℝ => smin ε (s₁ * p.2.1) (s₂ * p.2.2)) := by
    change ContDiff ℝ (↑(⊤ : ENat)) ((fun z : ℝ × ℝ => smin ε z.1 z.2) ∘
      fun p : ℝ × ℝ × ℝ => (s₁ * p.2.1,s₂ * p.2.2))
    exact (contDiff_smin hε).comp (hb.prodMk hc)
  exact h1.prodMk h2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.contDiff_seamBwd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:483-492, lib 73afa41051ce.
private theorem contDiff_seamBwd {ε : ℝ} (hε : 0 < ε) (s₁ s₂ σ k : ℝ) :
    ContDiff ℝ (↑(⊤ : ENat)) (seamBwd ε s₁ s₂ σ k) := by
  have hre : ContDiff ℝ (↑(⊤ : ENat)) (fun w : ℂ × ℝ => w.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ (↑(⊤ : ENat)) (fun w : ℂ × ℝ => w.1.im / 2) :=
    (Complex.imCLM.contDiff.comp contDiff_fst).div_const 2
  have hR : ContDiff ℝ (↑(⊤ : ENat)) (fun w : ℂ × ℝ => w.2 + roundedAbs ε (w.1.im / 2)) :=
    contDiff_snd.add ((contDiff_roundedAbs hε).comp him)
  exact (contDiff_const.mul (hre.sub contDiff_const)).prodMk
    ((contDiff_const.mul (hR.add him)).prodMk (contDiff_const.mul (hR.sub him)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.seamModel, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:494-502, lib 73afa41051ce.
/-- The model straightening as a homeomorphism. -/
private noncomputable def seamModel {ε : ℝ} (hε : 0 < ε) {s₁ s₂ σ : ℝ} (k : ℝ) (hs₁ : s₁ * s₁ = 1)
    (hs₂ : s₂ * s₂ = 1) (hσ : σ * σ = 1) : (ℝ × ℝ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun := seamFwd ε s₁ s₂ σ k
  invFun := seamBwd ε s₁ s₂ σ k
  left_inv := seamBwd_seamFwd hs₁ hs₂ hσ
  right_inv := seamFwd_seamBwd hs₁ hs₂ hσ
  continuous_toFun := (contDiff_seamFwd hε s₁ s₂ σ k).continuous
  continuous_invFun := (contDiff_seamBwd hε s₁ s₂ σ k).continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_seam_chart_aux, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:505-546, lib 73afa41051ce.
omit [T2Space Y] in
/-- A chart around `T.τ p` given by the model straightening, over an open set `A` of heights. -/
private theorem exists_seam_chart_aux (hq : IsLocalHomeomorph q) (T : TubeData q ρ d ad)
    {ε s₁ s₂ σ : ℝ} (k : ℝ) (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    (hσ : σ * σ = 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeBox T.L T.r)
    {A : Set ℝ} (hA : IsOpen A) (hpA : p.1 ∈ A)
    {W : Set Y} (hW : IsOpen W) (hpW : T.τ p ∈ W) :
    ∃ (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen O ∧ T.τ p ∈ O ∧ O ⊆ T.τ.target ∧ O ⊆ W ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧ ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      ∀ x ∈ O, (T.τ.symm x).1 ∈ A ∧
        (ρ (q x) = 0 ↔ (T.τ.symm x).1 = 0 ∨ (T.τ.symm x).1 = T.L) ∧
        φ (q x) = seamFwd ε s₁ s₂ σ k (T.τ.symm x) := by
  have hps : p ∈ T.τ.source := T.source_eq ▸ hp
  obtain ⟨O₀, hO₀, hpO₀, -, hinj₀, θ, hθs, hθτ, hθ, hθsymm⟩ :=
    T.smooth (T.τ p) (T.τ.map_source hps)
  set O := O₀ ∩ W ∩ (T.τ.target ∩ T.τ.symm ⁻¹' (Prod.fst ⁻¹' A)) with hOdef
  have hO : IsOpen O :=
    (hO₀.inter hW).inter (T.τ.isOpen_inter_preimage_symm (hA.preimage continuous_fst))
  have hOO₀ : O ⊆ O₀ := fun x hx => hx.1.1
  have hqO : IsOpen (q '' O) := hq.isOpenMap O hO
  set φ := (θ.restrOpen (q '' O) hqO).transHomeomorph (seamModel hε k hs₁ hs₂ hσ) with hφdef
  have hφsrc : φ.source = q '' O := by
    rw [hφdef, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.restrOpen_source, hθs]
    exact inter_eq_right.mpr (image_mono hOO₀)
  have hφapp : ∀ w, φ w = seamFwd ε s₁ s₂ σ k (θ w) := fun w => rfl
  refine ⟨O, φ, hO, ⟨⟨hpO₀, hpW⟩, T.τ.map_source hps, ?_⟩, fun x hx => hx.2.1,
    fun x hx => hx.1.2, hinj₀.mono hOO₀, hφsrc.symm, ?_, ?_, ?_⟩
  · show (T.τ.symm (T.τ p)).1 ∈ A
    rw [T.τ.left_inv hps]
    exact hpA
  · rw [hφsrc]
    have h1 : ContDiffOn ℝ (↑(⊤ : ENat)) θ (q '' O) := hθ.mono (hθs ▸ image_mono hOO₀)
    exact (contDiff_seamFwd hε s₁ s₂ σ k).comp_contDiffOn h1
  · have hmaps : MapsTo (seamBwd ε s₁ s₂ σ k) φ.target θ.target := fun w hw => hw.1
    exact hθsymm.comp (contDiff_seamBwd hε s₁ s₂ σ k).contDiffOn hmaps
  · intro x hx
    have hxt : x ∈ T.τ.target := hx.2.1
    refine ⟨hx.2.2, ?_, ?_⟩
    · have h := T.level _ (T.source_eq ▸ T.τ.map_target hxt)
      rwa [T.τ.right_inv hxt] at h
    · rw [hφapp, hθτ x hx.1.1]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_seam_chart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:548-631, lib 73afa41051ce.
/-- A smooth chart of the rounded corner surface `smin = 0` over `[0, L]` at any of its
points, inside any prescribed neighbourhood. At the walls `a = 0`, `a = L` the chart is a
neat half-plane chart whose real coordinate cuts out the level. -/
theorem exists_seam_chart (hq : IsLocalHomeomorph q) (T : TubeData q ρ d ad)
    {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeBox T.L T.r)
    (hsm : smin ε (s₁ * p.2.1) (s₂ * p.2.2) = 0) (ha : 0 ≤ p.1 ∧ p.1 ≤ T.L)
    {W : Set Y} (hW : IsOpen W) (hpW : T.τ p ∈ W) :
    ∃ (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen O ∧ T.τ p ∈ O ∧ O ⊆ T.τ.target ∧ O ⊆ W ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧ ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (0 < p.1 → p.1 < T.L → ∀ x ∈ O, 0 < (T.τ.symm x).1 ∧ (T.τ.symm x).1 < T.L ∧
        ((φ (q x)).2 = 0 ↔ smin ε (s₁ * (T.τ.symm x).2.1) (s₂ * (T.τ.symm x).2.2) = 0)) ∧
      (p.1 = 0 → ∀ x ∈ O, (T.τ.symm x).1 < T.L ∧
        ((φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0 ↔
          smin ε (s₁ * (T.τ.symm x).2.1) (s₂ * (T.τ.symm x).2.2) = 0 ∧
            0 ≤ (T.τ.symm x).1) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)) ∧
      (p.1 = T.L → ∀ x ∈ O, 0 < (T.τ.symm x).1 ∧
        ((φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0 ↔
          smin ε (s₁ * (T.τ.symm x).2.1) (s₂ * (T.τ.symm x).2.2) = 0 ∧
            (T.τ.symm x).1 ≤ T.L) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)) := by
  have hL := T.L_pos
  rcases eq_or_lt_of_le ha.1 with h0 | h0
  · -- `p` on the wall `a = 0`
    obtain ⟨O, φ, hO, hpO, hOt, hOW, hinj, hsrc, hφ, hφs, hx⟩ :=
      exists_seam_chart_aux hq T (σ := -1) 0 hε hs₁ hs₂ (by norm_num) hp (A := Iio T.L)
        isOpen_Iio (show p.1 < T.L by rw [← h0]; exact hL) hW hpW
    refine ⟨O, φ, hO, hpO, hOt, hOW, hinj, hsrc, hφ, hφs, ?_, ?_, ?_⟩
    · intro h
      exact absurd h (by rw [← h0]; exact lt_irrefl 0)
    · intro _ x hxO
      obtain ⟨hxA, hlev, hφx⟩ := hx x hxO
      have hxA' : (T.τ.symm x).1 < T.L := hxA
      refine ⟨hxA', ?_, ?_⟩
      · rw [hφx, seamFwd_snd, seamFwd_re]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      · rw [hlev, hφx, seamFwd_re]
        constructor
        · rintro (h | h) <;> linarith
        · intro h
          left
          linarith
    · intro h
      exfalso
      linarith
  · rcases eq_or_lt_of_le ha.2 with hL' | hL'
    · -- `p` on the wall `a = L`
      obtain ⟨O, φ, hO, hpO, hOt, hOW, hinj, hsrc, hφ, hφs, hx⟩ :=
        exists_seam_chart_aux hq T (σ := 1) (-T.L) hε hs₁ hs₂ (by norm_num) hp (A := Ioi 0)
          isOpen_Ioi h0 hW hpW
      refine ⟨O, φ, hO, hpO, hOt, hOW, hinj, hsrc, hφ, hφs, ?_, ?_, ?_⟩
      · intro _ h
        exact absurd hL' h.ne
      · intro h
        exfalso
        linarith
      · intro _ x hxO
        obtain ⟨hxA, hlev, hφx⟩ := hx x hxO
        have hxA' : 0 < (T.τ.symm x).1 := hxA
        refine ⟨hxA', ?_, ?_⟩
        · rw [hφx, seamFwd_snd, seamFwd_re]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
        · rw [hlev, hφx, seamFwd_re]
          constructor
          · rintro (h | h) <;> linarith
          · intro h
            right
            linarith
    · -- `p` over the open slab
      obtain ⟨O, φ, hO, hpO, hOt, hOW, hinj, hsrc, hφ, hφs, hx⟩ :=
        exists_seam_chart_aux hq T (σ := 1) 0 hε hs₁ hs₂ (by norm_num) hp (A := Ioo 0 T.L)
          isOpen_Ioo ⟨h0, hL'⟩ hW hpW
      refine ⟨O, φ, hO, hpO, hOt, hOW, hinj, hsrc, hφ, hφs, ?_, ?_, ?_⟩
      · intro _ _ x hxO
        obtain ⟨hxA, -, hφx⟩ := hx x hxO
        exact ⟨hxA.1, hxA.2, by rw [hφx, seamFwd_snd]⟩
      · intro h
        exfalso
        linarith
      · intro h
        exfalso
        linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeStraight, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:635-642, lib 73afa41051ce.
/-- The straight-line deformation in tube coordinates from `f` to `e` (the identity in time
off the tube). -/
private noncomputable def tubeStraight (T : TubeData q ρ d ad) (f e : C(Disk, Y))
    (sz : unitInterval × Disk) : Y := by
  classical
  exact if f sz.2 ∈ T.τ.target then
    T.τ ((1 - (sz.1 : ℝ)) • T.τ.symm (f sz.2) + (sz.1 : ℝ) • T.τ.symm (e sz.2))
  else f sz.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeStraight_of_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:645-652, lib 73afa41051ce.
omit [T2Space Y] in
private theorem tubeStraight_of_mem (T : TubeData q ρ d ad) (f e : C(Disk, Y)) {s : unitInterval}
    {z : Disk} (h : f z ∈ T.τ.target) :
    tubeStraight T f e (s, z) =
      T.τ ((1 - (s : ℝ)) • T.τ.symm (f z) + (s : ℝ) • T.τ.symm (e z)) := by
  unfold tubeStraight
  split_ifs with h'
  · rfl
  · exact absurd h h'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeStraight_of_not_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:655-660, lib 73afa41051ce.
omit [T2Space Y] in
private theorem tubeStraight_of_not_mem (T : TubeData q ρ d ad) (f e : C(Disk, Y))
    {s : unitInterval} {z : Disk} (h : f z ∉ T.τ.target) : tubeStraight T f e (s, z) = f z := by
  unfold tubeStraight
  split_ifs with h'
  · exact absurd h' h
  · rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeStraight_mem_source, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:663-670, lib 73afa41051ce.
omit [T2Space Y] in
private theorem tubeStraight_mem_source (T : TubeData q ρ d ad) {f e : C(Disk, Y)}
    (hmem : ∀ z, f z ∈ T.τ.target → e z ∈ T.τ.target ∧ (T.τ.symm (e z)).1 = (T.τ.symm (f z)).1)
    (s : unitInterval) {z : Disk} (h : f z ∈ T.τ.target) :
    (1 - (s : ℝ)) • T.τ.symm (f z) + (s : ℝ) • T.τ.symm (e z) ∈ tubeBox T.L T.r := by
  have hconv : Convex ℝ (tubeBox T.L T.r) :=
    (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))
  exact hconv (T.source_eq ▸ T.τ.map_target h) (T.source_eq ▸ T.τ.map_target (hmem z h).1)
    (sub_nonneg.mpr s.2.2) s.2.1 (by ring)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.straight_fst, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:672-675, lib 73afa41051ce.
private theorem straight_fst {u v : ℝ × ℝ × ℝ} (s : ℝ) (h : v.1 = u.1) :
    ((1 - s) • u + s • v).1 = u.1 := by
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_tubeStraight, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:677-725, lib 73afa41051ce.
private theorem continuous_tubeStraight (T : TubeData q ρ d ad) {f e : C(Disk, Y)}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKb : K ⊆ tubeBox T.L T.r)
    (hfe : ∀ z, f z ∉ T.τ '' K → e z = f z)
    (hmem : ∀ z, f z ∈ T.τ.target → e z ∈ T.τ.target ∧ (T.τ.symm (e z)).1 = (T.τ.symm (f z)).1) :
    Continuous (tubeStraight T f e) := by
  have hKs : K ⊆ T.τ.source := T.source_eq ▸ hKb
  have hτK : IsClosed (T.τ '' K) :=
    (hK.image_of_continuousOn (T.τ.continuousOn.mono hKs)).isClosed
  have hKt : T.τ '' K ⊆ T.τ.target := by
    rintro _ ⟨w, hw, rfl⟩
    exact T.τ.map_source (hKs hw)
  have hf2 : Continuous (fun sz : unitInterval × Disk => f sz.2) :=
    f.continuous.comp continuous_snd
  have he2 : Continuous (fun sz : unitInterval × Disk => e sz.2) :=
    e.continuous.comp continuous_snd
  have hV₁ : IsOpen {sz : unitInterval × Disk | f sz.2 ∈ T.τ.target} :=
    T.τ.open_target.preimage hf2
  have hV₂ : IsOpen {sz : unitInterval × Disk | f sz.2 ∉ T.τ '' K} :=
    hτK.isOpen_compl.preimage hf2
  have h₁ : ContinuousOn (tubeStraight T f e) {sz | f sz.2 ∈ T.τ.target} := by
    have hA : ContinuousOn (fun sz : unitInterval × Disk => T.τ.symm (f sz.2))
        {sz | f sz.2 ∈ T.τ.target} :=
      T.τ.continuousOn_symm.comp hf2.continuousOn (fun sz h => h)
    have hB : ContinuousOn (fun sz : unitInterval × Disk => T.τ.symm (e sz.2))
        {sz | f sz.2 ∈ T.τ.target} :=
      T.τ.continuousOn_symm.comp he2.continuousOn (fun sz h => (hmem _ h).1)
    have hs : Continuous (fun sz : unitInterval × Disk => (sz.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hC : ContinuousOn (fun sz : unitInterval × Disk =>
        (1 - (sz.1 : ℝ)) • T.τ.symm (f sz.2) + (sz.1 : ℝ) • T.τ.symm (e sz.2))
        {sz | f sz.2 ∈ T.τ.target} :=
      ((continuous_const.sub hs).continuousOn.smul hA).add (hs.continuousOn.smul hB)
    refine (T.τ.continuousOn.comp hC ?_).congr ?_
    · intro sz h
      rw [T.source_eq]
      exact tubeStraight_mem_source T hmem sz.1 h
    · rintro ⟨s, z⟩ h
      exact tubeStraight_of_mem T f e h
  have h₂ : ContinuousOn (tubeStraight T f e) {sz | f sz.2 ∉ T.τ '' K} := by
    refine hf2.continuousOn.congr ?_
    rintro ⟨s, z⟩ h
    by_cases h' : f z ∈ T.τ.target
    · rw [tubeStraight_of_mem T f e h', hfe z h, ← add_smul, sub_add_cancel, one_smul,
        T.τ.right_inv h']
    · exact tubeStraight_of_not_mem T f e h'
  refine continuous_iff_continuousAt.mpr fun sz => ?_
  by_cases h : f sz.2 ∈ T.τ.target
  · exact h₁.continuousAt (hV₁.mem_nhds h)
  · exact h₂.continuousAt (hV₂.mem_nhds fun h' => h (hKt h'))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.essential_iff_of_tube_move, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RoundModel.lean:727-791, lib 73afa41051ce.
/-- Essentiality is unchanged by a modification inside the tube which keeps the `a`
coordinate and moves only points of a fixed compact part of the box: the straight-line
homotopy in tube coordinates keeps the boundary in the level surface. -/
theorem essential_iff_of_tube_move (hq : Continuous q) (T : TubeData q ρ d ad)
    {f e : C(Disk, Y)} {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKb : K ⊆ tubeBox T.L T.r)
    (hfe : ∀ z, f z ∉ T.τ '' K → e z = f z)
    (hmem : ∀ z, f z ∈ T.τ.target → e z ∈ T.τ.target ∧ (T.τ.symm (e z)).1 = (T.τ.symm (f z)).1)
    (hfz : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (f z)) = 0) :
    Essential q ρ f ↔ Essential q ρ e := by
  have hKs : K ⊆ T.τ.source := T.source_eq ▸ hKb
  have hKt : T.τ '' K ⊆ T.τ.target := by
    rintro _ ⟨w, hw, rfl⟩
    exact T.τ.map_source (hKs hw)
  have hlev : ∀ y ∈ T.τ.target,
      (ρ (q y) = 0 ↔ (T.τ.symm y).1 = 0 ∨ (T.τ.symm y).1 = T.L) := by
    intro y hy
    have h := T.level _ (T.source_eq ▸ T.τ.map_target hy)
    rwa [T.τ.right_inv hy] at h
  have hez : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (e z)) = 0 := by
    intro z hz
    by_cases h : f z ∈ T.τ.target
    · obtain ⟨he, ha⟩ := hmem z h
      rw [hlev _ he, ha, ← hlev _ h]
      exact hfz z hz
    · rw [hfe z (fun h' => h (hKt h'))]
      exact hfz z hz
  have hG := continuous_tubeStraight T hK hKb hfe hmem
  have hGlev : ∀ (s : unitInterval) (z : Disk), ‖(z : ℂ)‖ = 1 →
      ρ (q (tubeStraight T f e (s, z))) = 0 := by
    intro s z hz
    by_cases h : f z ∈ T.τ.target
    · rw [tubeStraight_of_mem T f e h]
      have hc := tubeStraight_mem_source T hmem s h
      rw [T.level _ hc, straight_fst _ (hmem z h).2, ← hlev _ h]
      exact hfz z hz
    · rw [tubeStraight_of_not_mem T f e h]
      exact hfz z hz
  let H : ContinuousMap.Homotopy (boundaryMap hq hfz) (boundaryMap hq hez) :=
    { toFun := fun sz => ⟨q (tubeStraight T f e (sz.1, boundaryInclusion sz.2)),
        hGlev _ _ (mem_sphere_zero_iff_norm.mp sz.2.property)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact hq.comp (hG.comp
          (continuous_fst.prodMk (boundaryInclusion.continuous.comp continuous_snd)))
      map_zero_left := by
        intro z
        apply Subtype.ext
        show q (tubeStraight T f e (0, boundaryInclusion z)) = q (f (boundaryInclusion z))
        congr 1
        by_cases h : f (boundaryInclusion z) ∈ T.τ.target
        · rw [tubeStraight_of_mem T f e h, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul,
            add_zero]
          exact T.τ.right_inv h
        · exact tubeStraight_of_not_mem T f e h
      map_one_left := by
        intro z
        apply Subtype.ext
        show q (tubeStraight T f e (1, boundaryInclusion z)) = q (e (boundaryInclusion z))
        congr 1
        by_cases h : f (boundaryInclusion z) ∈ T.τ.target
        · rw [tubeStraight_of_mem T f e h, Set.Icc.coe_one, sub_self, zero_smul, one_smul,
            zero_add]
          exact T.τ.right_inv (hmem _ h).1
        · rw [tubeStraight_of_not_mem T f e h, hfe _ (fun h' => h (hKt h'))] }
  exact essential_iff_of_boundary_homotopic hq hq hfz hez ⟨H⟩

end Tube
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
