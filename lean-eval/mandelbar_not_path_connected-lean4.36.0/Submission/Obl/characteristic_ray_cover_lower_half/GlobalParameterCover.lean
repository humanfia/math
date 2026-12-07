import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.IntegerCycleCertificate

-- v4.36 port: noncomputable section
noncomputable section


/-! Geometric soundness of a finite rectangular parameter cover, for the three
alternatives of o115: (T) the parameter is within `1/100` of `cW`, (R) every landing
point of the canonical `371`-ray is repelling for `f^10`, (N) no Mandelbar parameter
near it has a common `371`/`404` landing.

The rectangles, disk checks and leaf kinds are those of o064's global cover
(branch x0328, `GlobalParameterCover`); only `Rectangle.Covered` is new. -/

open Complex Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half
namespace GlobalParameterCover

structure Rectangle where
  xlo : ℚ
  xhi : ℚ
  ylo : ℚ
  yhi : ℚ

scoped instance : DecidableEq Rectangle := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (Rectangle.mk.injEq _ _ _ _ _ _ _ _)).symm

def Rectangle.Mem (B : Rectangle) (c : ℂ) : Prop :=
  B.xlo ≤ c.re ∧ c.re ≤ B.xhi ∧ B.ylo ≤ c.im ∧ c.im ≤ B.yhi

def Rectangle.left (B : Rectangle) (axis : Bool) (m : ℚ) : Rectangle :=
  if axis then ⟨B.xlo, B.xhi, B.ylo, m⟩ else ⟨B.xlo, m, B.ylo, B.yhi⟩

def Rectangle.right (B : Rectangle) (axis : Bool) (m : ℚ) : Rectangle :=
  if axis then ⟨B.xlo, B.xhi, m, B.yhi⟩ else ⟨m, B.xhi, B.ylo, B.yhi⟩

lemma Rectangle.mem_split {B : Rectangle} {c : ℂ} (hc : B.Mem c) (axis : Bool) (m : ℚ) :
    (B.left axis m).Mem c ∨ (B.right axis m).Mem c := by
  rcases hc with ⟨h1, h2, h3, h4⟩
  cases axis
  · rcases le_total c.re (m : ℝ) with h | h
    · exact Or.inl ⟨h1, h, h3, h4⟩
    · exact Or.inr ⟨h, h2, h3, h4⟩
  · rcases le_total c.im (m : ℝ) with h | h
    · exact Or.inl ⟨h1, h2, h3, h⟩
    · exact Or.inr ⟨h1, h2, h, h4⟩

private lemma interval_sq_upper {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  by_cases hx : 0 ≤ x
  · exact (sq_le_sq₀ hx (hx.trans h2) |>.mpr h2).trans (le_max_right _ _)
  · have ha : 0 ≤ -a := by linarith
    have hh := (sq_le_sq₀ (by linarith : 0 ≤ -x) ha).mpr (by linarith : -x ≤ -a)
    have hh' : x ^ 2 ≤ a ^ 2 := by simpa only [neg_sq] using hh
    exact hh'.trans (le_max_left (a ^ 2) (b ^ 2))

def Rectangle.DiskCheck (B : Rectangle) (D : RationalRayDisk) : Prop :=
  0 < D.radius ∧
    max ((B.xlo - D.x) ^ 2) ((B.xhi - D.x) ^ 2) +
      max ((B.ylo - D.y) ^ 2) ((B.yhi - D.y) ^ 2) < D.radius ^ 2

scoped instance rectangleDiskCheckDecidable (B : Rectangle) (D : RationalRayDisk) :
    Decidable (B.DiskCheck D) := inferInstanceAs (Decidable (_ ∧ _))

lemma Rectangle.disk_mem {B : Rectangle} {D : RationalRayDisk}
    (h : B.DiskCheck D) {c : ℂ} (hc : B.Mem c) : ‖c - D.center‖ < (D.radius : ℝ) := by
  have hx := interval_sq_upper (sub_le_sub_right hc.1 (D.x : ℝ))
    (sub_le_sub_right hc.2.1 (D.x : ℝ))
  have hy := interval_sq_upper (sub_le_sub_right hc.2.2.1 (D.y : ℝ))
    (sub_le_sub_right hc.2.2.2 (D.y : ℝ))
  have hr : (0 : ℝ) < D.radius := by exact_mod_cast h.1
  have hd : max (((B.xlo : ℝ) - D.x) ^ 2) (((B.xhi : ℝ) - D.x) ^ 2) +
      max (((B.ylo : ℝ) - D.y) ^ 2) (((B.yhi : ℝ) - D.y) ^ 2) < (D.radius : ℝ) ^ 2 := by
    exact_mod_cast h.2
  have he : ‖c - D.center‖ ^ 2 = (c.re - D.x) ^ 2 + (c.im - D.y) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [RationalRayDisk.center, Complex.sub_re, Complex.sub_im, pow_two]
  nlinarith [norm_nonneg (c - D.center)]

def intervalMinSq (a b : ℚ) : ℚ := if 0 ≤ a then a ^ 2 else if b ≤ 0 then b ^ 2 else 0

lemma intervalMinSq_le {a b : ℚ} {x : ℝ} (h1 : (a : ℝ) ≤ x) (h2 : x ≤ b) :
    (intervalMinSq a b : ℝ) ≤ x ^ 2 := by
  unfold intervalMinSq
  split_ifs with ha hb
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    simpa only [Rat.cast_pow] using (sq_le_sq₀ ha' (ha'.trans h1)).mpr h1
  · have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    have h := (sq_le_sq₀ (neg_nonneg.mpr hb') (by linarith : 0 ≤ -x)).mpr
      (by linarith : -(b : ℝ) ≤ -x)
    simpa only [Rat.cast_pow, neg_sq] using h
  · simpa only [Rat.cast_zero] using sq_nonneg x

def Rectangle.OutsideCheck (B : Rectangle) : Prop :=
  4 < intervalMinSq B.xlo B.xhi + intervalMinSq B.ylo B.yhi

scoped instance rectangleOutsideCheckDecidable (B : Rectangle) : Decidable B.OutsideCheck :=
  inferInstanceAs (Decidable (_ < _))

lemma Rectangle.outside {B : Rectangle} (h : B.OutsideCheck) {c : ℂ} (hc : B.Mem c) : 2 < ‖c‖ := by
  have hx := intervalMinSq_le hc.1 hc.2.1
  have hy := intervalMinSq_le hc.2.2.1 hc.2.2.2
  have hh : (4 : ℝ) < (intervalMinSq B.xlo B.xhi : ℝ) + intervalMinSq B.ylo B.yhi := by
    exact_mod_cast h
  have he : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg c]

/-- The three alternatives of o115 at a parameter, with the canonical Böttcher chart. -/
def Good (c : ℂ) : Prop :=
  ‖c - cW‖ ≤ 1 / 100 ∨
    (∀ p : ℂ, Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      1 < ‖deriv ((Tantibar c)^[10]) p‖) ∨
    ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → ¬ CharacteristicCommonLanding a

def Rectangle.Covered (B : Rectangle) : Prop :=
  ∀ c : ℂ, B.Mem c → c ∈ Mandelbar → Good c

lemma Rectangle.Covered.split {B : Rectangle} (axis : Bool) (m : ℚ)
    (hl : (B.left axis m).Covered) (hr : (B.right axis m).Covered) : B.Covered := by
  intro c hc hcM
  rcases Rectangle.mem_split hc axis m with h | h
  · exact hl c h hcM
  · exact hr c h hcM

lemma Rectangle.Covered.target {B : Rectangle}
    (h : B.DiskCheck ⟨-5883 / 5000, 447 / 2500, 1 / 100⟩) : B.Covered := by
  intro c hc _
  have hh := Rectangle.disk_mem h hc
  left
  simpa [RationalRayDisk.center, cW] using hh.le

lemma Rectangle.Covered.outside {B : Rectangle} (h : B.OutsideCheck) : B.Covered := by
  intro c hc hcM
  exact ((not_lt_of_ge (norm_le_two_of_mem_mandelbar hcM)) (Rectangle.outside h hc)).elim

lemma Rectangle.Covered.repelling {B : Rectangle} {P : IntegerRayDisk}
    (h : B.DiskCheck P.toRat) (hrep : IntegerParameterRepelling P) : B.Covered := by
  intro c hc hcM
  exact Or.inr (Or.inl (hrep c hcM (Rectangle.disk_mem h hc).le))

lemma Rectangle.Covered.notCommon {B : Rectangle} {P : IntegerRayDisk}
    (h : B.DiskCheck P.toRat) (hno : IntegerParameterNotCommon P) : B.Covered := by
  intro c hc _
  have hcB : c ∈ ball P.toRat.center (P.toRat.radius : ℝ) := by
    simpa only [mem_ball, dist_eq_norm] using Rectangle.disk_mem h hc
  refine Or.inr (Or.inr ?_)
  filter_upwards [isOpen_ball.mem_nhds hcB] with a haB haM
  have haP : ‖a - P.toRat.center‖ ≤ (P.toRat.radius : ℝ) := by
    exact (show ‖a - P.toRat.center‖ < (P.toRat.radius : ℝ) by
      simpa only [mem_ball, dist_eq_norm] using haB).le
  exact hno a haM haP

lemma Rectangle.Covered.escape {B : Rectangle} {D : RationalRayDisk}
    (h : B.DiskCheck D)
    (he : ∀ c : ℂ, ‖c - D.center‖ ≤ (D.radius : ℝ) → c ∉ Mandelbar) : B.Covered := by
  intro c hc hcM
  exact (he c (Rectangle.disk_mem h hc).le hcM).elim

/-- Every Mandelbar parameter in the closed lower half plane satisfies one of the three
alternatives, given the two lower subtrees of the cover. -/
theorem good_of_lower_cover (hl : (⟨-2, 0, -2, 0⟩ : Rectangle).Covered)
    (hr : (⟨0, 2, -2, 0⟩ : Rectangle).Covered) {c : ℂ} (hc : c ∈ Mandelbar)
    (him : c.im ≤ 0) : Good c := by
  have hn := norm_le_two_of_mem_mandelbar hc
  obtain ⟨hr1, hr2⟩ := abs_le.mp ((abs_re_le_norm c).trans hn)
  obtain ⟨hi1, _⟩ := abs_le.mp ((abs_im_le_norm c).trans hn)
  rcases le_total c.re 0 with h0 | h0
  · exact hl c ⟨by simpa using hr1, by simpa using h0, by simpa using hi1,
      by simpa using him⟩ hc
  · exact hr c ⟨by simpa using h0, by simpa using hr2, by simpa using hi1,
      by simpa using him⟩ hc

end GlobalParameterCover
end Submission.Obl.characteristic_ray_cover_lower_half
