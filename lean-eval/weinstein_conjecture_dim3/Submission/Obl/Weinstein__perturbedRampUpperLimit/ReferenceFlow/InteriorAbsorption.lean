-- Adapted from this LOT tree, o058/x0145 at 978f5b8, InteriorAbsorption.lean.
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Absorption of a local graph radius at a weighted maximum -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorAbsorption

open Set Metric Real Filter Topology

/-- An estimate with a loss of one inverse power of the interval length
and a small positive power multiplying the larger norm implies an interior
bound independent of that norm. -/
theorem center_bound {K A α : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hα : 0 < α) :
    ∃ U : ℝ, ∀ u : ℝ → ℝ, Continuous u → (∀ t, 1 ≤ u t) →
      (∀ t h R : ℝ, 0 < h → h ≤ 1 → 1 ≤ R →
        (∀ s, |s-t| ≤ h → |s| ≤ 1 ∧ u s ≤ R) →
        u t ≤ A*(1+h⁻¹)+K*R*h^α) → u 0 ≤ U := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : Tendsto (fun n => (2*K)*(δ n)^α) atTop (𝓝 0) := by
    simpa using (hδ.rpow_const_nhds_zero hα).const_mul (2*K)
  obtain ⟨n,hn,hc⟩ := ((hδ.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).and
    (hsmall.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  let c := δ n
  have hc0 : 0 < c := by dsimp [c,δ]; positivity
  refine ⟨2*A*(1+c⁻¹),?_⟩
  intro u hu hu1 improve
  let w t := (1-|t|)*u t
  have hw : Continuous w := (continuous_const.sub continuous_id.abs).mul hu
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hw.continuousOn
  let d := 1-|t|
  have center : u 0 ≤ d*u t := by simpa only [w,abs_zero,sub_zero,one_mul,d] using (isMaxOn_iff.mp hmax 0 h0)
  have hd : 0 < d := pos_of_mul_pos_left ((zero_lt_one.trans_le (hu1 0)).trans_le center) (zero_le_one.trans (hu1 t))
  have hd1 : d ≤ 1 := by dsimp [d]; linarith [abs_nonneg t]
  let h := c*d
  have hh : 0 < h := mul_pos hc0 hd
  have hhalf : h ≤ d/2 := by
    have z : c ≤ 1/2 := hn.le
    dsimp only [h]
    linarith only [mul_le_mul_of_nonneg_right z hd.le]
  have hhc : h ≤ c := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd1 hc0.le
  have inner (s : ℝ) (hs : |s-t| ≤ h) : |s| ≤ 1 ∧ u s ≤ 2*u t := by
    have hdist := abs_sub_abs_le_abs_sub s t
    have far : d/2 ≤ 1-|s| := by dsimp only [d] at *; linarith only [hdist,hhalf,hs]
    have hs1 : |s| ≤ 1 := by linarith only [far,hd]
    have hsmax := isMaxOn_iff.mp hmax s (abs_le.mp hs1)
    change (1-|s|)*u s ≤ d*u t at hsmax
    refine ⟨hs1,?_⟩
    have hbound := (mul_le_mul_of_nonneg_right far (zero_le_one.trans (hu1 s))).trans hsmax
    apply le_of_mul_le_mul_left (a := d) _ hd
    linarith only [hbound]
  have estimate := improve t h (2*u t) hh (by linarith only [hhalf,hd1]) (by linarith only [hu1 t]) inner
  have powbd := Real.rpow_le_rpow hh.le hhc hα.le
  have coef : 2*K*h^α ≤ 1/2 := (mul_le_mul_of_nonneg_left powbd (by positivity : 0 ≤ 2*K)).trans hc.le
  have gain := mul_le_mul_of_nonneg_right coef (zero_le_one.trans (hu1 t))
  have ut : u t ≤ 2*A*(1+h⁻¹) := by linarith only [estimate,gain]
  have cancel : d*h⁻¹ = c⁻¹ := by dsimp [h]; field_simp
  apply center.trans
  calc
    _ ≤ d*(2*A*(1+h⁻¹)) := mul_le_mul_of_nonneg_left ut hd.le
    _ = 2*A*(d+c⁻¹) := by rw [← cancel]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hd1 le_rfl) (by positivity)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorAbsorption
