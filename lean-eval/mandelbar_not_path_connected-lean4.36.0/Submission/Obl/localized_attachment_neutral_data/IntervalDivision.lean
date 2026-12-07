import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.ComplexIntervals

-- v4.36 port: noncomputable section
noncomputable section


/-! Outward-rounded reciprocals and inverse quadratic refinements. -/

open Complex
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.localized_attachment_neutral_data
namespace ExactIntervals

def Interval.inv (a : Interval) : Interval :=
  ⟨(scale * scale) / a.hi, -((-scale * scale) / a.lo)⟩

lemma Interval.mem_pos {a : Interval} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo) : 0 < x := by
  have hp : 0 < real a.lo := div_pos (by exact_mod_cast ha) scale_pos
  exact hp.trans_le hx.1

lemma Interval.mem_inv {a : Interval} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo) :
    a.inv.Mem x⁻¹ := by
  have hlo : 0 < real a.lo := div_pos (by exact_mod_cast ha) scale_pos
  have hxpos := Interval.mem_pos hx ha
  have hhi : 0 < a.hi := by
    have hh : 0 < real a.hi := hxpos.trans_le hx.2
    have : (0 : ℝ) < (a.hi : ℝ) := (div_pos_iff_of_pos_right scale_pos).mp hh
    exact_mod_cast this
  have h₁ := (Interval.mem_rat scale hhi).1
  have h₂ := (Interval.mem_rat scale ha).2
  have hi₁ := inv_anti₀ hxpos hx.2
  have hi₂ := inv_anti₀ hlo hx.1
  simp only [real, inv_div] at hi₁ hi₂
  exact ⟨h₁.trans hi₁, hi₂.trans h₂⟩

def Rectangle.scaleReal (a : Rectangle) (r : Interval) : Rectangle :=
  ⟨a.re.mul r, a.im.mul r⟩

def Rectangle.div (a b : Rectangle) : Rectangle := (a.mul b.conj).scaleReal b.normSq.inv

lemma Rectangle.mem_div {a b : Rectangle} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y)
    (hb : 0 < b.normSq.lo) : (a.div b).Mem (x / y) := by
  have hm := Rectangle.mem_mul hx (Rectangle.mem_conj hy)
  have hi := Interval.mem_inv (Rectangle.mem_normSq hy) hb
  have hre : (x / y).re = (x * conj y).re * (‖y‖ ^ 2)⁻¹ := by
    simp [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm]
    <;> ring
  have him : (x / y).im = (x * conj y).im * (‖y‖ ^ 2)⁻¹ := by
    simp [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm]
    <;> ring
  constructor
  · change ((a.mul b.conj).re.mul b.normSq.inv).Mem (x / y).re
    rw [hre]
    exact Interval.mem_mul hm.1 hi
  · change ((a.mul b.conj).im.mul b.normSq.inv).Mem (x / y).im
    rw [him]
    exact Interval.mem_mul hm.2 hi

def Rectangle.inter (a b : Rectangle) : Rectangle := ⟨a.re.inter b.re, a.im.inter b.im⟩

lemma Rectangle.mem_inter {a b : Rectangle} {x : ℂ} (ha : a.Mem x) (hb : b.Mem x) :
    (a.inter b).Mem x := ⟨Interval.mem_inter ha.1 hb.1, Interval.mem_inter ha.2 hb.2⟩

/-- If `w=f_c(z)`, division by `z+a` refines an enclosure of `z`. -/
def Rectangle.inverseStep (C Z W A : Rectangle) : Rectangle :=
  if 0 < (Z.add A).normSq.lo then
    Z.inter (A.add (((W.sub C).conj.sub A.sq).div (Z.add A)))
  else Z

lemma Rectangle.mem_inverseStep {C Z W A : Rectangle} {c z w a : ℂ}
    (hc : C.Mem c) (hz : Z.Mem z) (hw : W.Mem w) (ha : A.Mem a)
    (he : Tantibar c z = w) : (C.inverseStep Z W A).Mem z := by
  unfold Rectangle.inverseStep
  split_ifs with h
  · have hden := Rectangle.mem_add hz ha
    have hn : z + a ≠ 0 := by
      have hp := Interval.mem_pos (Rectangle.mem_normSq hden) h
      intro heq
      simp [heq] at hp
    have hm := Rectangle.mem_add ha (Rectangle.mem_div
      (Rectangle.mem_sub (Rectangle.mem_conj (Rectangle.mem_sub hw hc)) (Rectangle.mem_sq ha)) hden h)
    have he' : a + (conj (w - c) - a ^ 2) / (z + a) = z := by
      rw [← he]
      simp only [Tantibar, add_sub_cancel_right, map_pow, conj_conj]
      field_simp
      <;> ring
    rw [he'] at hm
    exact Rectangle.mem_inter hz hm
  · exact hz

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
