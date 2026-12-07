import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


/-! Outward-rounded integer intervals for exact finite certificates. -/

open Set

namespace Submission.Obl.localized_attachment_neutral_data
namespace ExactIntervals

/-- Every endpoint denotes an integer multiple of `2⁻⁴⁰`. -/
def scale : ℤ := 1099511627776

lemma scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
lemma scale_ne_zero : (scale : ℝ) ≠ 0 := scale_pos.ne'

noncomputable def real (a : ℤ) : ℝ := (a : ℝ) / (scale : ℝ)

structure Interval where
  lo : ℤ
  hi : ℤ

scoped instance : DecidableEq Interval := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (Interval.mk.injEq _ _ _ _)).symm

def Interval.Mem (a : Interval) (x : ℝ) : Prop := real a.lo ≤ x ∧ x ≤ real a.hi

lemma Interval.mem_iff_scaled (a : Interval) (x : ℝ) :
    a.Mem x ↔ (a.lo : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (a.hi : ℝ) := by
  simp only [Interval.Mem, real, div_le_iff₀ scale_pos, le_div_iff₀ scale_pos, mul_comm x]

def Interval.point (a : ℤ) : Interval := ⟨a, a⟩
def Interval.int (a : ℤ) : Interval := .point (a * scale)
def Interval.add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Interval.neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩
def Interval.sub (a b : Interval) : Interval := a.add b.neg

def Interval.mul (a b : Interval) : Interval :=
  ⟨min (min (a.lo * b.lo) (a.hi * b.lo)) (min (a.lo * b.hi) (a.hi * b.hi)) / scale,
    -((-max (max (a.lo * b.lo) (a.hi * b.lo)) (max (a.lo * b.hi) (a.hi * b.hi))) / scale)⟩

def Interval.sq (a : Interval) : Interval :=
  ⟨(if 0 ≤ a.lo then a.lo * a.lo else if a.hi ≤ 0 then a.hi * a.hi else 0) / scale,
    -((-max (a.lo * a.lo) (a.hi * a.hi)) / scale)⟩

def Interval.inter (a b : Interval) : Interval := ⟨max a.lo b.lo, min a.hi b.hi⟩

def Interval.containsZero (a : Interval) : Bool := a.lo ≤ 0 && 0 ≤ a.hi

def Interval.empty (a : Interval) : Bool := a.hi < a.lo

lemma Interval.mem_point (a : ℤ) : (Interval.point a).Mem (real a) := ⟨le_rfl, le_rfl⟩

lemma Interval.mem_int (a : ℤ) : (Interval.int a).Mem (a : ℝ) := by
  rw [Interval.mem_iff_scaled]
  simp [Interval.int, Interval.point, mul_comm]

lemma Interval.mem_add {a b : Interval} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) := by
  rw [Interval.mem_iff_scaled] at hx hy ⊢
  simp only [Interval.add, Int.cast_add]
  constructor <;> nlinarith

lemma Interval.mem_neg {a : Interval} {x : ℝ} (hx : a.Mem x) : a.neg.Mem (-x) := by
  rw [Interval.mem_iff_scaled] at hx ⊢
  simp only [Interval.neg, Int.cast_neg]
  constructor <;> nlinarith

lemma Interval.mem_sub {a b : Interval} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  simpa only [Interval.sub, sub_eq_add_neg] using Interval.mem_add hx (Interval.mem_neg hy)

private lemma product_bounds {a x b : ℝ} (c : ℝ) (hax : a ≤ x) (hxb : x ≤ b) :
    min (a * c) (b * c) ≤ x * c ∧ x * c ≤ max (a * c) (b * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hax hc),
      (mul_le_mul_of_nonneg_right hxb hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxb hc),
      (mul_le_mul_of_nonpos_right hax hc).trans (le_max_left _ _)⟩

private lemma rounded_lower {a : ℤ} {x : ℝ}
    (h : (a : ℝ) ≤ (scale : ℝ) ^ 2 * x) : ((a / scale : ℤ) : ℝ) ≤ (scale : ℝ) * x := by
  have he : ((a / scale : ℤ) : ℝ) * (scale : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast Int.ediv_mul_le a (by norm_num [scale] : scale ≠ 0)
  nlinarith [scale_pos]

private lemma rounded_upper {a : ℤ} {x : ℝ}
    (h : (scale : ℝ) ^ 2 * x ≤ (a : ℝ)) :
    ((-((-a) / scale) : ℤ) : ℝ) ≥ (scale : ℝ) * x := by
  have hh := rounded_lower (a := -a) (x := -x) (by push_cast; nlinarith)
  push_cast at hh ⊢
  linarith

lemma Interval.mem_mul {a b : Interval} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  rw [Interval.mem_iff_scaled] at hx hy ⊢
  have hl := product_bounds (a.lo : ℝ) hy.1 hy.2
  have hu := product_bounds (a.hi : ℝ) hy.1 hy.2
  rw [mul_comm ((scale : ℝ) * y) (a.lo : ℝ), mul_comm (b.lo : ℝ) (a.lo : ℝ),
    mul_comm (b.hi : ℝ) (a.lo : ℝ)] at hl
  rw [mul_comm ((scale : ℝ) * y) (a.hi : ℝ), mul_comm (b.lo : ℝ) (a.hi : ℝ),
    mul_comm (b.hi : ℝ) (a.hi : ℝ)] at hu
  have hm := product_bounds ((scale : ℝ) * y) hx.1 hx.2
  have hlow : (min (min (a.lo * b.lo) (a.hi * b.lo))
      (min (a.lo * b.hi) (a.hi * b.hi)) : ℤ) ≤ (scale : ℝ) ^ 2 * (x * y) := by
    push_cast
    rw [min_min_min_comm]
    have hh := (min_le_min hl.1 hu.1).trans hm.1
    nlinarith only [hh]
  have hupp : (scale : ℝ) ^ 2 * (x * y) ≤ (max (max (a.lo * b.lo) (a.hi * b.lo))
      (max (a.lo * b.hi) (a.hi * b.hi)) : ℤ) := by
    push_cast
    rw [max_max_max_comm]
    have hh := hm.2.trans (max_le_max hl.2 hu.2)
    nlinarith only [hh]
  exact ⟨rounded_lower hlow, rounded_upper hupp⟩

lemma Interval.mem_sq {a : Interval} {x : ℝ} (hx : a.Mem x) : a.sq.Mem (x ^ 2) := by
  rw [Interval.mem_iff_scaled] at hx ⊢
  constructor
  · apply rounded_lower
    split_ifs with h h
    · push_cast
      have hh : (0 : ℝ) ≤ a.lo := by exact_mod_cast h
      nlinarith [sq_nonneg ((scale : ℝ) * x - a.lo)]
    · push_cast
      have hh : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith [sq_nonneg ((scale : ℝ) * x - a.hi)]
    · simp only [Int.cast_zero]
      positivity
  · apply rounded_upper
    push_cast
    by_cases h : 0 ≤ (scale : ℝ) * x
    · have hh := sq_le_sq₀ h (le_trans h hx.2) |>.mpr hx.2
      have hm := le_max_right ((a.lo : ℝ) * a.lo) ((a.hi : ℝ) * a.hi)
      nlinarith only [hh, hm]
    · have hh : (0 : ℝ) ≤ -a.lo := by linarith [hx.1]
      have he := sq_le_sq₀ (neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))) hh |>.mpr (show -((scale : ℝ) * x) ≤ -(a.lo : ℝ) by linarith [hx.1])
      have hm := le_max_left ((a.lo : ℝ) * a.lo) ((a.hi : ℝ) * a.hi)
      nlinarith only [he, hm]

lemma Interval.mem_inter {a b : Interval} {x : ℝ} (ha : a.Mem x) (hb : b.Mem x) :
    (a.inter b).Mem x := by
  rw [Interval.mem_iff_scaled] at ha hb ⊢
  simp only [Interval.inter, Int.cast_max, Int.cast_min, max_le_iff, le_min_iff]
  exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩

lemma Interval.containsZero_of_mem {a : Interval} (h : a.Mem 0) : a.containsZero = true := by
  rw [Interval.mem_iff_scaled] at h
  simpa only [Interval.containsZero, Bool.and_eq_true, decide_eq_true_eq] using
    (show a.lo ≤ 0 ∧ 0 ≤ a.hi by exact_mod_cast (by simpa using h : (a.lo : ℝ) ≤ 0 ∧ 0 ≤ (a.hi : ℝ)))

lemma Interval.not_empty_of_mem {a : Interval} {x : ℝ} (h : a.Mem x) : a.empty = false := by
  rw [Interval.mem_iff_scaled] at h
  have hh : a.lo ≤ a.hi := by exact_mod_cast h.1.trans h.2
  simp [Interval.empty, not_lt_of_ge hh]

/-- Enclose the rational number `a / d`; the positive denominator is checked separately. -/
def Interval.rat (a d : ℤ) : Interval :=
  ⟨(a * scale) / d, -((-a * scale) / d)⟩

lemma Interval.mem_rat (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (Interval.rat a d).Mem ((a : ℝ) / (d : ℝ)) := by
  rw [Interval.mem_iff_scaled]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h₁ : (((a * scale) / d : ℤ) : ℝ) * (d : ℝ) ≤ (a : ℝ) * (scale : ℝ) := by
    exact_mod_cast Int.ediv_mul_le (a * scale) hd.ne'
  have h₂ : (((-a * scale) / d : ℤ) : ℝ) * (d : ℝ) ≤ -(a : ℝ) * (scale : ℝ) := by
    exact_mod_cast Int.ediv_mul_le (-a * scale) hd.ne'
  have he : ((a : ℝ) / (d : ℝ)) * (d : ℝ) = (a : ℝ) := div_mul_cancel₀ _ hdR.ne'
  dsimp only [Interval.rat]
  push_cast
  constructor <;> nlinarith [scale_pos]

lemma Interval.real_mono {a b : ℤ} (h : a ≤ b) : real a ≤ real b := by
  apply div_le_div_of_nonneg_right _ scale_pos.le
  exact_mod_cast h

lemma Interval.mem_of_bounds {a b : Interval} {x : ℝ}
    (ha : b.lo ≤ a.lo) (hb : a.hi ≤ b.hi) (hx : a.Mem x) : b.Mem x :=
  ⟨(Interval.real_mono ha).trans hx.1, hx.2.trans (Interval.real_mono hb)⟩

lemma Interval.mem_left_or_right {a : Interval} {x : ℝ} (hx : a.Mem x) (m : ℤ) :
    (Interval.mk a.lo m).Mem x ∨ (Interval.mk m a.hi).Mem x := by
  rcases le_total x (real m) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
