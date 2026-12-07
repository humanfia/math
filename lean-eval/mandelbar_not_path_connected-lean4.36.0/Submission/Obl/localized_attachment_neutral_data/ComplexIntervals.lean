import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.ExactIntervals
import Submission.Seed.Mandelbar.Basic

-- v4.36 port: noncomputable section
noncomputable section


/-! Complex rectangles and their exact polynomial images. -/

open Complex Set
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.localized_attachment_neutral_data
namespace ExactIntervals

structure Rectangle where
  re : Interval
  im : Interval

scoped instance : DecidableEq Rectangle := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (Rectangle.mk.injEq _ _ _ _)).symm

def Rectangle.Mem (a : Rectangle) (z : ℂ) : Prop := a.re.Mem z.re ∧ a.im.Mem z.im

def Rectangle.int (n : ℤ) : Rectangle := ⟨.int n, .int 0⟩
def Rectangle.rat (x y d : ℤ) : Rectangle := ⟨.rat x d, .rat y d⟩
def Rectangle.add (a b : Rectangle) : Rectangle := ⟨a.re.add b.re, a.im.add b.im⟩
def Rectangle.neg (a : Rectangle) : Rectangle := ⟨a.re.neg, a.im.neg⟩
def Rectangle.sub (a b : Rectangle) : Rectangle := a.add b.neg

def Rectangle.mul (a b : Rectangle) : Rectangle :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

def Rectangle.conj (a : Rectangle) : Rectangle := ⟨a.re, a.im.neg⟩
def Rectangle.sq (a : Rectangle) : Rectangle :=
  ⟨a.re.sq.sub a.im.sq, (a.re.mul a.im).add (a.re.mul a.im)⟩

def Rectangle.normSq (a : Rectangle) : Interval := a.re.sq.add a.im.sq

def Rectangle.step (c z : Rectangle) : Rectangle := z.sq.conj.add c

def Rectangle.clipTwo (a : Rectangle) : Rectangle :=
  let unit : Interval := ⟨-2 * scale, 2 * scale⟩
  ⟨a.re.inter unit, a.im.inter unit⟩

def Rectangle.containsZero (a : Rectangle) : Bool :=
  a.re.containsZero && a.im.containsZero

def Rectangle.empty (a : Rectangle) : Bool := a.re.empty || a.im.empty

lemma Rectangle.mem_int (n : ℤ) : (Rectangle.int n).Mem (n : ℂ) := by
  exact ⟨by simpa only [Rectangle.int, Complex.intCast_re] using Interval.mem_int n, by simpa only [Rectangle.int, Complex.intCast_im, Int.cast_zero] using Interval.mem_int 0⟩

lemma Rectangle.mem_rat (x y : ℤ) {d : ℤ} (hd : 0 < d) :
    (Rectangle.rat x y d).Mem (Complex.mk ((x : ℝ) / (d : ℝ)) ((y : ℝ) / (d : ℝ))) :=
  ⟨Interval.mem_rat x hd, Interval.mem_rat y hd⟩

lemma Rectangle.mem_add {a b : Rectangle} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) :=
  ⟨Interval.mem_add hx.1 hy.1, Interval.mem_add hx.2 hy.2⟩

lemma Rectangle.mem_neg {a : Rectangle} {x : ℂ} (hx : a.Mem x) : a.neg.Mem (-x) :=
  ⟨Interval.mem_neg hx.1, Interval.mem_neg hx.2⟩

lemma Rectangle.mem_sub {a b : Rectangle} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  simpa only [Rectangle.sub, sub_eq_add_neg] using Rectangle.mem_add hx (Rectangle.mem_neg hy)

lemma Rectangle.mem_mul {a b : Rectangle} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) :=
  ⟨Interval.mem_sub (Interval.mem_mul hx.1 hy.1) (Interval.mem_mul hx.2 hy.2),
    Interval.mem_add (Interval.mem_mul hx.1 hy.2) (Interval.mem_mul hx.2 hy.1)⟩

lemma Rectangle.mem_conj {a : Rectangle} {x : ℂ} (hx : a.Mem x) : a.conj.Mem (conj x) :=
  ⟨hx.1, Interval.mem_neg hx.2⟩

lemma Rectangle.mem_sq {a : Rectangle} {x : ℂ} (hx : a.Mem x) : a.sq.Mem (x ^ 2) := by
  have hre : (x ^ 2).re = x.re ^ 2 - x.im ^ 2 := by simp [pow_two]
  have him : (x ^ 2).im = x.re * x.im + x.re * x.im := by simp [pow_two]; ring
  exact ⟨hre ▸ Interval.mem_sub (Interval.mem_sq hx.1) (Interval.mem_sq hx.2),
    him ▸ Interval.mem_add (Interval.mem_mul hx.1 hx.2) (Interval.mem_mul hx.1 hx.2)⟩

lemma Rectangle.mem_normSq {a : Rectangle} {x : ℂ} (hx : a.Mem x) :
    a.normSq.Mem (‖x‖ ^ 2) := by
  have he : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [he]
  exact Interval.mem_add (Interval.mem_sq hx.1) (Interval.mem_sq hx.2)

lemma Rectangle.mem_step {C Z : Rectangle} {c z : ℂ} (hc : C.Mem c) (hz : Z.Mem z) :
    (C.step Z).Mem (Tantibar c z) := by
  simpa only [Rectangle.step, Tantibar, map_pow] using
    Rectangle.mem_add (Rectangle.mem_conj (Rectangle.mem_sq hz)) hc

lemma Rectangle.mem_clipTwo {a : Rectangle} {x : ℂ} (hx : a.Mem x) (hn : ‖x‖ ≤ 2) :
    a.clipTwo.Mem x := by
  have hre := Complex.abs_re_le_norm x
  have him := Complex.abs_im_le_norm x
  have hr : |x.re| ≤ 2 := hre.trans hn
  have hi : |x.im| ≤ 2 := him.trans hn
  have he : real (-2 * scale) = -2 ∧ real (2 * scale) = 2 := by
    norm_num [real, scale]
  exact ⟨Interval.mem_inter hx.1 (by simpa only [Interval.Mem, he.1, he.2] using abs_le.mp hr),
    Interval.mem_inter hx.2 (by simpa only [Interval.Mem, he.1, he.2] using abs_le.mp hi)⟩

lemma Rectangle.containsZero_of_mem {a : Rectangle} (h : a.Mem 0) : a.containsZero = true := by
  simp only [Rectangle.containsZero, Bool.and_eq_true]
  exact ⟨Interval.containsZero_of_mem h.1, Interval.containsZero_of_mem h.2⟩

lemma Rectangle.not_empty_of_mem {a : Rectangle} {z : ℂ} (h : a.Mem z) : a.empty = false := by
  simp only [Rectangle.empty, Bool.or_eq_false_iff]
  exact ⟨Interval.not_empty_of_mem h.1, Interval.not_empty_of_mem h.2⟩

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
