import Submission.Lib.CliffordJetWindow.Chart
import Submission.Lib.CliffordMiddleWindow.Check

/-! # Pointwise control in scaled triangle coordinates -/
open Set Finset
open Submission.Lib.CliffordJetWindow
open Submission.Lib.CliffordPacked (K Model Point)
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordMiddleWindow

variable {s : ℝ} {t : M} {u : Point}

theorem segment_mem {i : ℕ} (hl : (i:ℝ) ≤ 8*s) (hr : 8*s ≤ i+1) :
    ∃ u : Point, (segment 8 i).Has u s := by
  let u : Point := ⟨16*s-(2*i+1), 0, abs_le.mpr ⟨by linarith, by linarith⟩,by norm_num⟩
  have h := (Model.frac_has grid u (2*i+1) 0 (show 0 < 2*8 by decide)).add
    ((Model.X_has (g := grid) u (by decide)).mul (Model.frac_has grid u 1 0
      (show 0 < 2*8 by decide)))
  refine ⟨u,?_⟩
  convert h using 1
  · rfl
  dsimp only [u]
  push_cast
  ring

theorem certificate (hs : s ∈ Icc (1/8:ℝ) 1) :
    ∃ (t : M) (u : Point), t.Has u s ∧ test t := by
  have use_cell {i : ℕ} (h : test (segment 8 i)) (hl : (i:ℝ) ≤ 8*s) (hr : 8*s ≤ i+1) :
      ∃ (t : M) (u : Point), t.Has u s ∧ test t := by
    obtain ⟨u,hu⟩ := segment_mem hl hr
    exact ⟨_,u,hu,h⟩
  obtain ⟨hl,hr⟩ := hs
  rcases le_total (8*s) 2 with h|h
  · exact use_cell step1 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (8*s) 3 with h|h
  · exact use_cell step2 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (8*s) 4 with h|h
  · exact use_cell step3 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (8*s) 5 with h|h
  · exact use_cell step4 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (8*s) 6 with h|h
  · exact use_cell step5 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (8*s) 7 with h|h
  · exact use_cell step6 (by norm_num; linarith) (by norm_num; linarith)
  exact use_cell step7 (by norm_num; linarith) (by norm_num; linarith)

def h (s : ℝ) := √(8-7*s)
def amp (s : ℝ) (i : Fin 16) := h s * reference i s
def rad (s : ℝ) (i : Fin 16) :=
  h s * s * ((1-s*(7/8))*deriv (reference i) s - (7/16)*reference i s) +
    if i = 0 then 1 else 0
def ang (s : ℝ) (i : Fin 16) := amp s i + if i = 1 then 1/16 else 0

theorem models (ht : t.Has u s) (hs : s ≤ 1) (i : Fin 16) :
    (ampM t i.val).Has u (amp s i) ∧ (radM t i.val).Has u (rad s i) ∧
      (angM t i.val).Has u (ang s i) := by
  have he : (gainM t).Has u (h s) := by
    have hb := ((unit_has u).times 8).sub (ht.times_left 7)
    norm_num at hb
    exact hb.sqrt 4 (by linarith)
  obtain ⟨hc,hd,_⟩ := reference_rep ht i
  have h1 := ratio_has u 7 (show 0 < 8 by decide)
  have h2 := ratio_has u 7 (show 0 < 16 by decide)
  have h3 := ratio_has u 1 (show 0 < 16 by decide)
  norm_num at h1 h2 h3
  refine ⟨he.mul hc, ((he.mul ht).mul
    ((((unit_has u).sub (ht.mul h1)).mul hd).sub (h2.mul hc))).add ?_,
    (he.mul hc).add ?_⟩
  · simp only [show (i.val = 0) = (i = 0) by simp]
    split
    · exact unit_has u
    exact nil_has u
  simp only [show (i.val = 1) = (i = 1) by simp [Fin.ext_iff]]
  split
  · exact h3
  exact nil_has u

theorem sums (hs : s ∈ Icc (1/8:ℝ) 1) :
    (∑ i, |amp s i|) ≤ 59/10 ∧ (∑ i, |rad s i|) ≤ 50/100 ∧
    (∑ i, |ang s i| * (4*(i.val:ℝ)^2)) ≤ 30/100 := by
  obtain ⟨t,u,ht,hc⟩ := certificate hs
  obtain ⟨ha,hr,hz⟩ := of_decide_eq_true hc
  have hh := models ht hs.2
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using
      bound_sum ha (by decide) (g := fun i => |amp s i|) (fun i => (hh i).1.abs)
  · simpa only [Nat.cast_ofNat] using
      bound_sum hr (by decide) (g := fun i => |rad s i|) (fun i => (hh i).2.1.abs)
  · have e := bound_sum hz (by decide) (g := fun i => |ang s i| * (4*(i.val:ℝ)^2))
      (fun i => by
        rw [mul_right_comm]
        push_cast
        exact mul_le_mul_of_nonneg_right (hh i).2.2.abs (by positivity))
    simpa only [Nat.cast_ofNat] using e

def G (s x : ℝ) :=
  h s * s * ((1-s*(7/8))*polyR reference s x - (7/16)*poly reference s x)
def Z (s x : ℝ) := h s * polyX reference s x * 2

theorem bounds (hs : s ∈ Icc (1/8:ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |h s * poly reference s x| ≤ 59/10 ∧ |G s x + 1| ≤ 50/100 ∧
    |Z s x + 1/4| ≤ 30/100 := by
  obtain ⟨ha,hr,hz⟩ := sums hs
  refine ⟨?_,?_,?_⟩
  · have hv := (modes (amp s) hx).trans ha
    simpa only [amp,poly,mul_sum,mul_assoc] using hv
  · have he : G s x + 1 = ∑ i, rad s i * wave i.val x := by
      simp only [rad,add_mul,sum_add_distrib,ite_mul,zero_mul,one_mul,sum_ite_eq',
        Fin.val_zero]
      have hw : wave 0 x = 1 := by simp [wave,cheb]
      rw [hw]
      congr 1
      simp only [G,poly,polyR,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    exact (modes (rad s) hx).trans hr
  · have he : Z s x + 1/4 = ∑ i, ang s i * deriv (wave i.val) x * 2 := by
      have hw : wave 1 = fun z => 2*z-1 := by ext; simp [wave,cheb]
      have hd : deriv (wave 1) x = 2 := by
        rw [hw]
        exact (((hasDerivAt_id' x).const_mul 2).sub_const 1).deriv.trans (mul_one _)
      simp only [ang,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',
        show (1:Fin 16).val = 1 from rfl,hd]
      rw [show (1:ℝ)/16*2*2=1/4 by norm_num]
      congr 1
      simp only [amp,Z,polyX,mul_sum,sum_mul,mul_assoc]
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans hz)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (wave_d i.val hx) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)

end Submission.Lib.CliffordMiddleWindow
