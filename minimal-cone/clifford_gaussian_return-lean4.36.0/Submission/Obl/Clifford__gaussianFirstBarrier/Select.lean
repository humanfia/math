import Submission.Obl.Clifford__gaussianFirstBarrier.Gain

/-! ## Selection of a row at the peak -/
open Set
open Submission.Lib.CliffordStripTrials (domain)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open N (dec)
open scoped N
open Row (mark cut tiny)

theorem zero_real : (0 : N).real = 0 := (N.num 0).trans (by norm_num)
theorem one_real : (1 : N).real = 1 := (N.num 1).trans (by norm_num)
theorem two_real : (2 : N).real = 2 := (N.num 2).trans (by norm_num)
theorem cut_real : cut.real = 9e-6 := by norm_num [cut,N.real,dec,N.scale]
theorem tiny_real : tiny.real = 0.003 := by norm_num [tiny,N.real,dec,N.scale]

structure Selected (z : Row) (r q b c : ℝ) : Prop where
  ok : z.provision
  dom : (r,q) ∈ domain
  low : z.lo.real ≤ r
  high : r ≤ z.hi.real
  cap : z.hi.real ≤ 0.95
  tip : z.tip = true ↔ c ≤ 0.0015
  middle : z.tip = false → 0.001 ≤ z.lo.real
  close : z.close = true ↔ z.tip = false ∧ x r q ≤ 9e-6 ∧ |b| ≤ 0.003
  slope : |b| ≤ 1.45
  bottom : z.tip = true → r ≤ 0.002

theorem marks {r : ℝ} (n : ℕ) (hl : (mark 0).real ≤ r) (hh : r ≤ (mark (n+1)).real) :
    ∃ i ≤ n, (mark i).real ≤ r ∧ r ≤ (mark (i+1)).real := by
  induction n with
  | zero => exact ⟨0,le_rfl,hl,hh⟩
  | succ n ih =>
    rcases le_total (mark (n+1)).real r with h|h
    · exact ⟨n+1,le_rfl,h,hh⟩
    obtain ⟨i,hi,h₁,h₂⟩ := ih h
    exact ⟨i,Nat.le_succ_of_le hi,h₁,h₂⟩

theorem marks_range : ∀ i : Fin 20,
    (dec 1 3).val ≤ (mark i.val).val ∧ (mark (i.val+1)).val ≤ (dec 95 2).val := by decide +kernel

theorem select {r q b c : ℝ} (hp : (r,q) ∈ domain)
    (hc : c ∈ Icc (0:ℝ) 0.93) (hd : |r-c| < 0.0005) (hb : |b| ≤ 1.45) :
    ∃ z : Row, Selected z r q b c := by
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans hp.1
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
  by_cases ht : c ≤ 0.0015
  · have hr : r ≤ 0.002 := by linarith
    exact ⟨Row.top,Row.top_ok,hp,by change (0:N).real ≤ r; rwa [zero_real],
      hr.trans (by norm_num [Row.top,N.real,dec,N.scale]),by norm_num [Row.top,N.real,dec,N.scale],
      iff_of_true rfl ht,by simp [Row.top],by simp [Row.top],hb,fun _ => hr⟩
  have hu : (mark 0).real ≤ r := by
    change (dec 1 3).real ≤ r
    rw [show (dec 1 3).real = 0.001 by norm_num [N.real,dec,N.scale]]
    linarith
  have hv : r ≤ (mark (19+1)).real := by
    change r ≤ (dec 950 3).real
    rw [show (dec 950 3).real = 0.95 by norm_num [N.real,dec,N.scale]]
    linarith [hc.2]
  obtain ⟨i,hi,hl,hh⟩ := marks 19 hu hv
  let j : Fin 20 := ⟨i,by omega⟩
  let d := decide (x r q ≤ 9e-6 ∧ |b| ≤ 0.003)
  have hm := marks_range j
  refine ⟨Row.band i d,Row.bands_ok j d,hp,hl,hh,?_,?_,?_,?_,hb,?_⟩
  · exact (N.mono hm.2).trans (by norm_num [N.real,dec,N.scale])
  · simp [Row.band,ht]
  · exact fun _ => le_trans (by norm_num [N.real,dec,N.scale]) (N.mono hm.1)
  · simp [Row.band,d]
  · simp [Row.band]

namespace Selected
variable {z : Row} {r q b c : ℝ} (h : Selected z r q b c)
include h

theorem rle : r ≤ 0.95 := h.high.trans h.cap

theorem coord : z.x.Has (x r q) := by
  obtain ⟨hx,hy,he⟩ := halves h.dom
  apply N.Has.of_nn hx
  rw [Row.x]
  split
  · rw [cut_real]; exact (h.close.mp ‹_›).2.1
  · exact le_trans (by linarith : x r q ≤ r) h.high

theorem other : z.b.Has b := by
  rw [N.Has,Row.b]
  split
  · rw [tiny_real]; exact (h.close.mp ‹_›).2.2
  · exact h.slope.trans (by norm_num [N.real,dec,N.scale])

theorem x_lower {p : Grid} (hd : 0.0199 ≤ D r q p) : z.X₀.real ≤ X r q p := by
  have hx := lower h.dom hd
  rw [Row.X₀]
  split
  · rw [zero_real]
    exact le_trans (by positivity) hx.1
  have hb : x r q ≤ 0.002 := by
    by_cases ht : z.tip = true
    · obtain ⟨_,hy,he⟩ := halves h.dom
      linarith [h.bottom ht]
    · have hj : z.close = true := by
        by_contra hn
        simp [Row.far,ht,hn] at *
      linarith [(h.close.mp hj).2.1]
  exact le_trans (by rw [show (dec 198 4).real = 0.0198 by norm_num [N.real,dec,N.scale]]
                     linarith) hx.2.1

theorem q_lower (hc : z.close = true) : 0 < z.q₀.real ∧ z.q₀.real ≤ |q| := by
  obtain ⟨ht,hx,_⟩ := h.close.mp hc
  have hl := h.middle ht
  have h₀ : (dec 18 6).real = 18e-6 := by norm_num [N.real,dec,N.scale]
  rw [Row.q₀,N.real_diff (by linarith),h₀]
  unfold x at hx
  exact ⟨by linarith,by linarith [h.low,neg_le_abs q]⟩

theorem extra : z.slack.real ≤ x r q+y r q*b^2 := by
  obtain ⟨hx,hy,he⟩ := halves h.dom
  rw [Row.slack]
  split
  case isFalse => rw [zero_real]; positivity
  case isTrue hf =>
    obtain ⟨ht,hc⟩ : z.tip = false ∧ z.close = false := by simpa [Row.far] using hf
    have hl := h.middle ht
    have hm : cut.real ≤ z.lo.real := by rw [cut_real]; linarith
    apply (N.real_floor ..).trans
    rw [N.real_diff hm,cut_real]
    rcases le_total (x r q) 9e-6 with h₁|h₁
    · have hv : 0.003 < |b| := by
        by_contra! hg
        have := h.close.mpr ⟨ht,h₁,hg⟩
        simp [hc] at this
      have hw := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.003) hv.le 2
      rw [sq_abs] at hw
      linarith only [hx,h.low,he,h₁,mul_le_mul_of_nonneg_left hw hy]
    · linarith only [h.low,h.rle,h₁,mul_nonneg hy (sq_nonneg b)]

end Selected
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
