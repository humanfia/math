import Submission.P2M.Context_3a652819e7994ef79d4c8f1ad1d7405a
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphic_dilation_quotient_limit
import Mathlib.Tactic
                                                                            
                     

open Filter Topology Set
open Geometry.Equichordal

private theorem scale_tendsto (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun z : ℂ => c * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : ContinuousAt (fun z : ℂ => c * z) 0 := by fun_prop
    simpa only [mul_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_ne_zero hc hz

theorem _root_.P2M_Sol_8c15b668ca4744fdb0c7ed6b9360c0e7.solution (μ b : ℝ) (hμ : μ ∈ Ioo 0 1) (hb : 0 < b)
    (x w d : ℂ → ℂ) (n : ℕ) (hn : 0 < n)
    (hw : MeromorphicAt w 0)
    (horder : meromorphicOrderAt w 0 = (n : WithTop ℤ))
    (hdir : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ^ 2 * (1 + w z ^ 2) = 1)
    (hshift : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x ((μ : ℂ) * z) = -x z + d z)
    (hcross : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (x ((μ : ℂ) * z) - (b : ℂ)) * w ((μ : ℂ) * z) =
      (x ((μ : ℂ) * z) + (b : ℂ)) * w z) :
    μ ^ n = (1 - 2 * b) / (1 + 2 * b) ∧
      Tendsto x (𝓝[≠] (0 : ℂ)) (𝓝 (-1 / 2)) ∧
      Tendsto d (𝓝[≠] (0 : ℂ)) (𝓝 (-1)) := by
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.1.ne'
  let r : ℝ := μ ^ n
  have hrpos : 0 < r := pow_pos hμ.1 _
  have hrlt : r < 1 := pow_lt_one₀ hμ.1.le hμ.2 hn.ne'
  have hr1 : (r : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hrlt.ne
  let l : ℝ := b * (r + 1) / (r - 1)
  have hlneg : l < 0 := div_neg_of_pos_of_neg (mul_pos hb (by linarith)) (by linarith)
  let q : ℂ → ℂ := fun z => w ((μ : ℂ) * z) / w z
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 (r : ℂ)) := by
    simpa only [q, r, Complex.ofReal_pow, zpow_natCast] using
      meromorphic_dilation_quotient_limit w (μ : ℂ) hμc (n : ℤ) hw horder
  have hwne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), w z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hw).mp (by rw [horder]; simp)
  have hqne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), q z - 1 ≠ 0 :=
    (hq.sub tendsto_const_nhds).eventually_ne hr1
  have hform : (fun z => x ((μ : ℂ) * z)) =ᶠ[𝓝[≠] 0]
      (fun z => (b : ℂ) * (q z + 1) / (q z - 1)) := by
    filter_upwards [hcross, hwne, hqne] with z hz hwz hqz
    apply (eq_div_iff hqz).mpr
    have hquot : q z * w z = w ((μ : ℂ) * z) := div_mul_cancel₀ _ hwz
    apply (mul_right_cancel₀ hwz)
    linear_combination hz + (x ((μ : ℂ) * z) - (b : ℂ)) * hquot
  have hxscaled : Tendsto (fun z => x ((μ : ℂ) * z)) (𝓝[≠] 0) (𝓝 (l : ℂ)) := by
    have ht : Tendsto (fun z => (b : ℂ) * (q z + 1) / (q z - 1)) (𝓝[≠] 0)
        (𝓝 ((b : ℂ) * ((r : ℂ) + 1) / ((r : ℂ) - 1))) :=
      (tendsto_const_nhds.mul (hq.add tendsto_const_nhds)).div
        (hq.sub tendsto_const_nhds) hr1
    simpa only [l, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_one] using (ht.congr' (Filter.EventuallyEq.symm hform))
  have hx : Tendsto x (𝓝[≠] 0) (𝓝 (l : ℂ)) := by
    have ht := hxscaled.comp (scale_tendsto (μ : ℂ)⁻¹ (inv_ne_zero hμc))
    simpa only [Function.comp_def, ← mul_assoc, mul_inv_cancel₀ hμc, one_mul] using ht
  have hd : Tendsto d (𝓝[≠] 0) (𝓝 ((2 * l : ℝ) : ℂ)) := by
    have heq : d =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => x ((μ : ℂ) * z) + x z) := by
      filter_upwards [hshift] with z hz
      linear_combination -hz
    have ht := (hxscaled.add hx).congr' heq.symm
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, two_mul,
      Complex.ofReal_add] using ht
  have hwT : Tendsto w (𝓝[≠] 0) (𝓝 (0 : ℂ)) :=
    tendsto_zero_of_meromorphicOrderAt_pos (by rw [horder]; exact_mod_cast hn)
  have hv : ((2 * l : ℝ) : ℂ) ^ 2 = 1 := by
    have ht : Tendsto (fun z => d z ^ 2 * (1 + w z ^ 2)) (𝓝[≠] 0)
        (𝓝 (((2 * l : ℝ) : ℂ) ^ 2 * (1 + (0 : ℂ) ^ 2))) :=
      (hd.pow 2).mul (tendsto_const_nhds.add (hwT.pow 2))
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_one] using
      tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hdir))
  have hsq : (2 * l) ^ 2 = 1 := by exact_mod_cast hv
  have hl : l = -1 / 2 := by nlinarith
  have hformula : l * (r - 1) = b * (r + 1) := div_mul_cancel₀ _ (sub_ne_zero.mpr hrlt.ne)
  have hmult : r = (1 - 2 * b) / (1 + 2 * b) := by
    apply (eq_div_iff (by linarith : 1 + 2 * b ≠ 0)).mpr
    rw [hl] at hformula
    nlinarith
  exact ⟨hmult,
    by simpa only [hl, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] using hx,
    by convert hd using 1 <;> rw [hl] <;> norm_num⟩

