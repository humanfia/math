import Submission.Lib.CliffordJetWindow.Rows
import Submission.Lib.CliffordJetWindow.Cover

/-! # Uniform bounds on differences of radial coefficients -/
open Submission.Lib.CliffordPacked
open Set Finset
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJetWindow

def q (s : ℝ) := 1 + s * (3/2)
def rate (s : ℝ) := (1-s)*q s * (q s + s*(1-s)*3)⁻¹
def num (s : ℝ) := 5/4 * (q s * q s)
def gain (s : ℝ) := num s * (1-s+s*num s)⁻¹
def w (s : ℝ) := s * gain s

def trial (i : Fin 16) := series (CliffordJetTable.B i) (2^44)
def reference (i : Fin 16) := series (outer i) 1000000000
def vErr (s : ℝ) (i : Fin 16) :=
  trial i s - √(gain s)*reference i (w s)
def dErr (s : ℝ) (i : Fin 16) :=
  rate s * (trial i s + s * deriv (trial i) s * 2) -
    √(gain s) * (1-w s) * (reference i (w s) + w s * deriv (reference i) (w s) * 2)

variable {s : ℝ} {u : Point} {t : M}

theorem q_ge (hs : s ∈ Icc (0:ℝ) 1) : 1 ≤ q s := by
  delta q
  linarith [hs.1]

theorem num_ge (hs : s ∈ Icc (0:ℝ) 1) : 1 ≤ num s := by
  delta num
  nlinarith [q_ge hs]

theorem den_ge (hs : s ∈ Icc (0:ℝ) 1) : 1 ≤ 1-s+s*num s := by
  nlinarith [hs.1,num_ge hs]

theorem gain_pos (hs : s ∈ Icc (0:ℝ) 1) : 0 < gain s :=
  mul_pos (zero_lt_one.trans_le (num_ge hs)) (inv_pos.mpr (zero_lt_one.trans_le (den_ge hs)))

theorem rate_mem (hs : s ∈ Icc (0:ℝ) 1) : rate s ∈ Icc (0:ℝ) 1 := by
  have h := zero_lt_one.trans_le (q_ge hs)
  have h₁ := hs.1
  have h₂ := sub_nonneg.mpr hs.2
  delta rate
  rw [← div_eq_mul_inv]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [mul_nonneg hs.1 h₂,mul_nonneg hs.1 h.le]

theorem inv_one {v : M} {x : ℝ} (hv : v.Has u x) (hx : 1 ≤ x) :
    (v.inv 4 1).Has u x⁻¹ := by
  apply hv.inv 4 (by decide)
  simpa using (show (1:ℝ) ≤ K by norm_num [K]).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg K) hx)

theorem q_has (ht : t.Has u s) :
    (unit.add (t.mul (ratio 3 2))).Has u (q s) := by
  have h := ratio_has u 3 (show 0 < 2 by decide)
  norm_num at h
  exact (unit_has u).add (ht.mul h)

theorem speed_has (ht : t.Has u s) (hs : s ∈ Icc (0:ℝ) 1) :
    (speed t).Has u (rate s) := by
  have h := (unit_has u).sub ht
  have h₁ := (ht.mul h).times 3
  norm_num only [Nat.cast_ofNat] at h₁
  exact (h.mul (q_has ht)).mul (inv_one ((q_has ht).add h₁)
    (by linarith [q_ge hs, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]))

theorem factor_has (ht : t.Has u s) (hs : s ∈ Icc (0:ℝ) 1) :
    (factor t).Has u (gain s) := by
  have h := ratio_has u 5 (show 0 < 4 by decide)
  norm_num at h
  have hn := h.mul ((q_has ht).mul (q_has ht))
  exact hn.mul (inv_one (((unit_has u).sub ht).add (ht.mul hn)) (den_ge hs))

theorem trial_rep (ht : t.Has u s) (i : Fin 16) :
    (trialRow t i.val).Rep u (trial i) s := by
  rw [trialRow, Fin.ofNat_val_eq_self]
  exact row_rep _ (by decide) (by decide) ht

theorem reference_rep (ht : t.Has u s) (i : Fin 16) :
    (centerRow t i.val).Rep u (reference i) s := by
  rw [centerRow, Fin.ofNat_val_eq_self]
  exact row_rep _ (by decide) (by decide) ht

theorem error_has (ht : t.Has u s) (hs : s ∈ Icc (0:ℝ) 1) (i : Fin 16) :
    (error t i.val).v.Has u (vErr s i) ∧ (error t i.val).d.Has u (dErr s i) := by
  have hg := factor_has ht hs
  have hm := hg.sqrt 4 (gain_pos hs).le
  have hw := ht.mul hg
  have hb := trial_rep ht i
  have hc := reference_rep hw i
  have h₁ := (ht.mul hb.2.1).times 2
  have h₂ := (hw.mul hc.2.1).times 2
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  exact ⟨hb.1.sub (hm.mul hc.1),
    ((speed_has ht hs).mul (hb.1.add h₁)).sub
      ((hm.mul ((unit_has u).sub hw)).mul (hc.1.add h₂))⟩

theorem accum_succ {α : Type} (a : α → α → α) (z : α) (F : ℕ → α) (n : ℕ) :
    accumulate a z F (n+1) = a (accumulate a z F n) (F n) := rfl

theorem accum_zero {α : Type} (a : α → α → α) (z : α) (F : ℕ → α) :
    accumulate a z F 0 = z := rfl

theorem aggregate {A : ℕ → M} {F : ℕ → ℝ} {n : ℕ}
    (hA : ∀ i < n, (A i).Has u (F i)) :
    (accumulate Model.add nilM A n).Has u (∑ i ∈ range n, F i) := by
  induction n with
  | zero =>
    rw [range_zero,sum_empty,accum_zero]
    exact nil_has u
  | succ n ih =>
    rw [sum_range_succ,accum_succ]
    exact (ih (fun i hi => hA i (by omega))).add (hA n (by omega))

theorem edge_le (ht : t.Has u s) :
    |s * ((∑ i, trial i s) * (∑ i, trial i s))| * K ≤ edgeCap t := by
  let F (i : ℕ) := trial (Fin.ofNat 16 i) s
  have H : (accumulate Model.add nilM (fun i => (trialRow t i).v) 16).Has u
      (∑ i ∈ range 16, F i) := by
    refine aggregate fun i hi => ?_
    have h := (trial_rep ht (Fin.ofNat 16 i)).1
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt hi] at h
    exact h
  rw [← Fin.sum_univ_eq_sum_range F] at H
  simp only [F,Fin.ofNat_val_eq_self] at H
  exact (ht.mul (H.mul H)).abs

theorem total_eq (f : ℕ → ℕ) : total f = ∑ i : Fin 16, f i.val := by
  have h (n) : accumulate Nat.add 0 f n = ∑ i ∈ range n, f i := by
    induction n with
    | zero => rw [range_zero,sum_empty]; rfl
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      rfl
  rw [total,h,Fin.sum_univ_eq_sum_range]

theorem bound_sum {f : ℕ → ℕ} {g : Fin 16 → ℝ} {a b : ℕ}
    (hc : total f * b ≤ a*K) (hb : 0 < b)
    (h : ∀ i, g i * K ≤ f i.val) : ∑ i, g i ≤ (a:ℝ) / b := by
  have hd : (0:ℝ) < b := by exact_mod_cast hb
  apply le_of_mul_le_mul_right _ Model.K_pos
  rw [Finset.sum_mul,div_mul_eq_mul_div]
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [le_div_iff₀ hd]
  rw [total_eq] at hc
  exact_mod_cast hc

theorem uniform (hs : s ∈ Icc (0:ℝ) 1) :
    (∑ i, |vErr s i|) ≤ 8 / 10^6 ∧ (∑ i, |dErr s i|) ≤ 94 / 10^6 ∧
    (∑ i, |vErr s i| * (4*(i.val:ℝ)^2)) ≤ 94 / 10^6 ∧
    s * (∑ i, trial i s)^2 ≤ 985/1000 := by
  obtain ⟨t,u,ht,hc⟩ := cover hs
  obtain ⟨hv,hd,hz,he⟩ := of_decide_eq_true hc
  have h := error_has ht hs
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat,Nat.cast_pow] using
      bound_sum hv (by decide) (g := fun i => |vErr s i|) (fun i => (h i).1.abs)
  · simpa only [Nat.cast_ofNat,Nat.cast_pow] using
      bound_sum hd (by decide) (g := fun i => |dErr s i|) (fun i => (h i).2.abs)
  · have e := bound_sum hz (by decide) (g := fun i => |vErr s i| * (4*(i.val:ℝ)^2))
        (fun i => by
          rw [mul_right_comm]
          push_cast
          exact mul_le_mul_of_nonneg_right (h i).1.abs (by positivity))
    simpa only [Nat.cast_ofNat,Nat.cast_pow] using e
  · have he' : (edgeCap t:ℝ)*1000 ≤ 985*K := by exact_mod_cast he
    apply le_of_mul_le_mul_right _ Model.K_pos
    rw [sq]
    apply (mul_le_mul_of_nonneg_right (le_abs_self _) Model.K_pos.le).trans
    exact (edge_le ht).trans (by linarith only [he'])

end Submission.Lib.CliffordJetWindow
