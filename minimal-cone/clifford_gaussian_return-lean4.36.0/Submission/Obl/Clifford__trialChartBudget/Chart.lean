import Submission.Obl.Clifford__trialChartBudget.Radial

/-! Compose the radial estimates and take row sums in the max norm. -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordTrialChart (K X w range_band w_pos K_pos)
open Submission.Lib.CliffordHeightOrder
open Submission.Lib.CliffordHeightOrder.Order (Major)
open Submission.Lib.CliffordHeightOrder.Lift
noncomputable section

namespace Submission.Obl.Clifford__trialChartBudget

theorem row_bound (a b d : ℝ) :
    ‖a • E11 + b • E21 + d • E22‖ ≤ max ‖a‖ (‖b‖+‖d‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
  intro u
  have he : (a • E11 + b • E21 + d • E22) u = (a*u.1, b*u.1+d*u.2) := by
    change (a • (u.1,(0:ℝ)) + b • ((0:ℝ),u.1) + d • ((0:ℝ),u.2)) = _
    ext <;> simp
  rw [he, Prod.norm_def, max_mul_of_nonneg _ _ (norm_nonneg u)]
  apply max_le_max
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _)
  · refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _))

theorem matrix_bound {p : Plane} {n : ℕ} {a b d : ℝ}
    (hA : ContDiffAt ℝ ∞ A p) (hB : ContDiffAt ℝ ∞ B p) (hD : ContDiffAt ℝ ∞ D p)
    (ha : ‖iteratedFDeriv ℝ n A p‖ ≤ a) (hb : ‖iteratedFDeriv ℝ n B p‖ ≤ b)
    (hd : ‖iteratedFDeriv ℝ n D p‖ ≤ d) :
    ‖iteratedFDeriv ℝ n Y p‖ ≤ max a (b+d) := by
  let S := fun E : EndPlane => (ContinuousLinearMap.id ℝ ℝ).smulRight E
  have e : Y = S E11 ∘ A + S E21 ∘ B + S E22 ∘ D := rfl
  have h₁ := (S E11).contDiff.contDiffAt.comp p hA
  have h₂ := (S E21).contDiff.contDiffAt.comp p hB
  have h₃ := (S E22).contDiff.contDiffAt.comp p hD
  have hh : ContDiffAt ℝ ∞ (S E11 ∘ A + S E21 ∘ B) p := h₁.add h₂
  rw [e, iteratedFDeriv_add_apply (hh.of_le (by simp)) (h₃.of_le (by simp)),
    iteratedFDeriv_add_apply (h₁.of_le (by simp)) (h₂.of_le (by simp)),
    (S E11).iteratedFDeriv_comp_left hA (by simp),
    (S E21).iteratedFDeriv_comp_left hB (by simp),
    (S E22).iteratedFDeriv_comp_left hD (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left ((norm_nonneg _).trans ha))
  intro m
  refine (row_bound (iteratedFDeriv ℝ n A p m) (iteratedFDeriv ℝ n B p m)
    (iteratedFDeriv ℝ n D p m)).trans ?_
  have hm : 0 ≤ ∏ i, ‖m i‖ := by positivity
  rw [max_mul_of_nonneg _ _ hm, add_mul]
  apply max_le_max
  · exact ((iteratedFDeriv ℝ n A p).le_opNorm m).trans (mul_le_mul_of_nonneg_right ha hm)
  · exact add_le_add
      (((iteratedFDeriv ℝ n B p).le_opNorm m).trans (mul_le_mul_of_nonneg_right hb hm))
      (((iteratedFDeriv ℝ n D p).le_opNorm m).trans (mul_le_mul_of_nonneg_right hd hm))

theorem K_eq {s : ℝ} (hs : s ∈ wide) : K s = N s / (5 * v s ^ 2) := by
  have h := v_pos hs
  change s + 32*(1-s)/(5*v s^2) = _
  field_simp
  unfold N v
  ring

def radialA (s : ℝ) := K s ^ 2 / J s
def radialC (s : ℝ) := k' s * K s / J s

namespace Cell
variable {l u : ℚ} {p : Plane} (h : Cell l u p)
include h

theorem nearby : ∀ᶠ s in 𝓝 p.1, s ∈ wide ∧ w s ≠ 0 := by
  have hw : ContinuousAt w p.1 := by unfold w; fun_prop
  exact Filter.Eventually.and (isOpen_Ioo.mem_nhds (narrow (range_band h.hb)))
    (hw.eventually_ne (w_pos h.hb).ne')

theorem Kbound : Scalar (kv l u) K p.1 := by
  refine ((h.Nbound.mul (h.Ubound.mul h.Ubound)).div 5 5 (by norm_num)
    (by norm_num)).congr ?_
  filter_upwards [h.nearby] with s hs
  simp only [K_eq hs.1, Pi.inv_apply]
  ring

theorem factor_bound : Major 9 (vals (rv l u)) Order.factor p := by
  have hs : Scalar (rv l u) (fun s => √(K s)) p.1 := by
    refine (((root_bound h.N16 h.Nbound).mul h.Ubound).div (√5) (11/5)
      (by norm_num) ?_).congr ?_
    · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    filter_upwards [h.nearby] with s hs
    have hv := v_pos hs.1
    simp only [K_eq hs.1, Pi.inv_apply]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hv.le]
    ring
  exact hs.fst

theorem Abound : Scalar (av l u) radialA p.1 := by
  refine (((h.Nbound.mul h.Nbound).mul (h.Ubound.mul h.Wbound)).div
    160 160 (by norm_num) (by norm_num)).congr ?_
  filter_upwards [h.nearby] with s hs
  have hw := hs.2
  have hv := v_pos hs.1
  simp only [radialA, K_eq hs.1, J_eq hs.1, Pi.inv_apply]
  field_simp
  ring

theorem Cbound : Scalar (cv l u) radialC p.1 := by
  refine ((h.Hbound.mul (h.Kbound.mul h.Wbound)).div
    (-32) 32 (by norm_num) (by norm_num)).congr ?_
  filter_upwards [h.nearby] with s hs
  have hw := hs.2
  have hv := v_pos hs.1
  simp only [radialC, H, J_eq hs.1, k', Pi.inv_apply]
  field_simp
  ring

theorem snd_bound : |p.2| ≤ (zq u : ℝ) := by
  unfold zq
  push_cast
  linarith [h.hb.1,h.hu]

theorem q_bound : |(X p).2| ≤ (qv l u : ℝ) := by
  have hv := v_pos (narrow (range_band h.hb))
  have hd : 0 < (lower l u : ℝ) := by
    have ht : (16:ℝ) ≤ lower l u := by exact_mod_cast h.tests.2.2.1
    linarith
  have hz := (abs_nonneg _).trans h.snd_bound
  change |p.2 / K p.1| ≤ _
  rw [abs_div, abs_of_pos (K_pos h.hb), K_eq (narrow (range_band h.hb)), div_div_eq_mul_div]
  unfold qv
  push_cast
  rw [mul_comm 5 (zq u : ℝ), mul_assoc]
  exact div_le_div₀ (by positivity) (mul_le_mul h.snd_bound
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le h.vhigh 2) (by norm_num))
    (by positivity) hz) hd h.Nlow

theorem Ybound : Major 8 (vals (yv l u)) Y p := by
  have he : B = fun t : Plane => t.2 * radialC t.1 := by
    funext t
    unfold B radialC
    ring
  have hc : ContDiffAt ℝ ∞ (fun t : Plane => radialC t.1) p :=
    h.Cbound.smooth.comp p contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ B p := he.symm ▸ contDiffAt_snd.mul hc
  have hb : Major 9 (vals (bv l u)) B p := by
    have ez : vals (cubic (zq u) 1 0 0) = Order.linear (zq u) := by
      funext n
      rcases n with _|_|_|_|n <;> simp [vals, cubic, Order.linear]
    rw [bv, conv_eq, ez, he]
    exact Major.mul contDiffAt_snd hc (Order.snd_major h.snd_bound) h.Cbound.fst
  intro n hn
  simp only [vals, yv, Rat.cast_max, Rat.cast_add]
  exact matrix_bound (h.Abound.smooth.comp p contDiffAt_fst) hs
    (h.Kbound.smooth.comp p contDiffAt_fst)
    (h.Abound.fst n (by omega)) (hb n (by omega)) (h.Kbound.fst n (by omega))

end Cell
end Submission.Obl.Clifford__trialChartBudget
