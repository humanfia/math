import Submission.Obl.Clifford__gaussianFirstBarrier.Select

/-! ## Normalization by the winning signed derivative -/
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open N (dec)
open scoped N
open Drive

def measure (r q σ s c : ℝ) (p z W : Grid) : Data :=
  ⟨r,q,W.u,price σ c W.a,W.a/W.u,W.v/W.u,delta r c/(σ*W.u),1e-12*s/(σ*W.u),p,z⟩

def data (a V : Function2) (r q σ s c : ℝ) :=
  measure r q σ s c (read a (r,q)) (read (dx a) (r,q)) (read V (r,q))

variable {a A f V : Function2} {r q σ s c b t : ℝ} {z : Row}

theorem level_low (c : ℝ) : 1.8e-8 ≤ level c := by unfold level; split <;> norm_num
theorem level_pos (c : ℝ) : 0 < level c := lt_of_lt_of_le (by norm_num) (level_low c)

theorem Selected.level_eq (h : Selected z r q b c) : z.m.real = level c := by
  simp only [Row.m,h.tip,level]
  split <;> norm_num [N.real,dec,N.scale]

theorem Selected.mu_eq (h : Selected z r q b c) : z.μ.real = μ c := by
  simp only [Row.μ,h.tip,μ]
  split
  · rw [N.num 2000000000000000000000000000]; norm_num
  · rw [N.num 200000000000000000000000000000000]; norm_num

theorem Selected.scale (h : Selected z r q b c) (hV : Control V) :
    (if z.tip then dec 8 19 else dec 28 22).Has (V (r,q)) := by
  rw [N.Has]
  by_cases ht : z.tip = true
  · rw [ite_eq_left ht]
    exact (hV.inner _ h.dom (by change r ≤ 0.98; linarith [h.rle])).trans
      (by norm_num [N.real,dec,N.scale])
  · rw [ite_eq_right ht]
    have hb := h.middle (Bool.eq_false_iff.mpr ht)
    exact (hV.middle _ h.dom ⟨hb.trans h.low,by change r ≤ 0.97; linarith [h.rle]⟩).trans
      (by norm_num [N.real,dec,N.scale])

theorem Selected.price_bound (h : Selected z r q b c) (hV : Control V) (hs : |σ| = 1) :
    z.κ.Has (price σ c (V (r,q))) ∧ z.κ₀.real ≤ -price σ c (V (r,q)) := by
  have hu := h.scale hV
  have hc := abs_le.mp (show |σ*V (r,q)| ≤ (if z.tip then dec 8 19 else dec 28 22).real by rw [abs_mul,hs,one_mul]; exact hu.bound)
  simp only [N.Has,Row.κ,Row.κ₀,h.tip,price,κ,μ,abs_le] at hc ⊢
  by_cases ht : c ≤ 0.0015 <;> simp only [ht,↓reduceIte] at hc ⊢
  · rw [N.num 6600000000,N.num 3400000000]
    norm_num [N.real,dec,N.scale] at hc
    push_cast
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [hc.1,hc.2]
  · rw [N.num 1560000000000,N.num 440000000000]
    norm_num [N.real,dec,N.scale] at hc
    push_cast
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [hc.1,hc.2]

namespace Summit
variable (h : Summit V (r,q) σ s c)
include h

theorem positive : 0 < σ*dx V (r,q) := (level_pos c).trans_le h.high

theorem sign_eq : σ*dx V (r,q) = |dx V (r,q)| := by
  nth_rw 1 [← abs_of_pos h.positive]
  rw [abs_mul,h.sign,one_mul]

theorem ne : dx V (r,q) ≠ 0 := right_ne_zero_of_mul h.positive.ne'

theorem slope_ratio : |dy V (r,q)/dx V (r,q)| ≤ 1.45 := by
  rw [abs_div,← h.sign_eq,div_le_iff₀ h.positive]
  linarith only [h.other,h.high,level_low c]

theorem ordered_ratio :
    0 ≤ (1-dy V (r,q)/dx V (r,q))/2 ∧ (1-dy V (r,q)/dx V (r,q))/2 ≤ 1.25 := by
  have hm : σ*dx V (r,q)*(1-dy V (r,q)/dx V (r,q)) = 2*(σ*dt V (r,q)) := by
    rw [mul_assoc,mul_sub,mul_div_cancel₀ _ h.ne,dx,dy]
    ring
  have hp := nonneg_of_mul_nonneg_right (hm.ge.trans' (mul_nonneg (by norm_num) h.ordered)) h.positive
  exact ⟨div_nonneg hp (by norm_num),by linarith [(abs_le.mp h.slope_ratio).1]⟩

theorem points_ratio : 0 ≤ (1e-12*s/(σ*dx V (r,q)))/q := by
  have hs : 0 ≤ s/q := by
    rw [show s/q = s*q/q^2 by have ht : q ≠ 0 := h.angle; field_simp]
    exact div_nonneg ((abs_nonneg q).trans_eq h.points) (sq_nonneg _)
  rw [div_right_comm,mul_div_assoc]
  exact div_nonneg (mul_nonneg (by norm_num) hs) h.positive.le

theorem selected : ∃ z : Row, Selected z r q (dy V (r,q)/dx V (r,q)) c :=
  select h.mem h.center h.close h.slope_ratio

theorem m_le (hz : Selected z r q b c) : z.m.real ≤ |dx V (r,q)| := by
  rw [hz.level_eq,← h.sign_eq]
  exact h.high

theorem coeff (hz : Selected z r q b c) (hV : Control V) :
    z.v.Has (V (r,q)/dx V (r,q)) ∧ z.d.Has (delta r c/(σ*dx V (r,q))) ∧
    z.tilt.Has (1e-12*s/(σ*dx V (r,q))) := by
  have hm : 0 < z.m.real := by rw [hz.level_eq]; exact level_pos _
  have hb := h.m_le hz
  have hd : (dec 32 4).Has (delta r c) := by
    rw [N.Has,delta,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6.4),
      show (dec 32 4).real = 0.0032 by norm_num [N.real,dec,N.scale]]
    have ht : |r-c| < 0.0005 := h.close
    linarith
  have ht : (dec 1 12).Has (1e-12*s) := by
    rw [N.Has,abs_mul,h.side]; norm_num [N.real,dec,N.scale]
  rw [h.sign_eq]
  refine ⟨?_,hd.div hb hm,ht.div hb hm⟩
  have hu := ((hz.scale hV).div hb hm).bound
  rw [abs_div,abs_abs] at hu
  rw [N.Has,abs_div]
  exact hu

end Summit
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
