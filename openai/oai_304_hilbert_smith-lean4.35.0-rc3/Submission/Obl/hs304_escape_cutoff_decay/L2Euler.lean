import Submission.Obl.hs304_escape_cutoff_decay.VariationalEuler
import Submission.Obl.hs304_escape_cutoff_decay.VariationalPositivePart

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Nonnegative probability densities in a real `L²` space. -/
def probabilityDensities : Set (Lp ℝ 2 μ) :=
  {u | (∀ᵐ x ∂μ, 0 ≤ u x) ∧ ∫ x, u x ∂μ = 1}

theorem probabilityDensities_convex : Convex ℝ (probabilityDensities μ) := by
  intro u hu v hv a b ha hb hab
  have hcoe : ⇑(a • u + b • v) =ᵐ[μ] fun x => a * u x + b * v x := by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,
      Lp.coeFn_smul b v] with x hx hax hbx
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      hx.trans (congrArg₂ (· + ·) hax hbx)
  constructor
  · filter_upwards [hcoe, hu.1, hv.1] with x hx hux hvx
    rw [hx]
    exact add_nonneg (mul_nonneg ha hux) (mul_nonneg hb hvx)
  · calc
      (∫ x, (a • u + b • v) x ∂μ) = ∫ x, a * u x + b * v x ∂μ :=
        integral_congr_ae hcoe
      _ = a * (∫ x, u x ∂μ) + b * (∫ x, v x ∂μ) := by
        rw [integral_add ((Lp.memLp u).integrable (by norm_num) |>.const_mul a)
          ((Lp.memLp v).integrable (by norm_num) |>.const_mul b),
          integral_const_mul, integral_const_mul]
      _ = 1 := by rw [hu.2, hv.2]; linarith

theorem L2_integral_continuous : Continuous (fun u : Lp ℝ 2 μ => ∫ x, u x ∂μ) := by
  let e : Lp ℝ 2 μ := Lp.const 2 μ 1
  have heq : (fun u : Lp ℝ 2 μ => ∫ x, u x ∂μ) =
      (fun u => ⟪e, u⟫_ℝ) := by
    funext u
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := 2) μ (1 : ℝ)] with x hx
    change u x = inner ℝ (e x) (u x)
    simp only [Real.inner_apply]
    change (Lp.const 2 μ 1) x = 1 at hx
    simp only [e, hx, one_mul]
  rw [heq]
  exact (innerSL ℝ e).continuous

theorem probabilityDensities_isClosed : IsClosed (probabilityDensities μ) := by
  have heq : probabilityDensities μ =
      {u : Lp ℝ 2 μ | 0 ≤ u} ∩ {u | ∫ x, u x ∂μ = 1} := by
    ext u
    simp only [probabilityDensities, mem_ofPred_eq, mem_inter_iff]
    exact and_congr (Lp.coeFn_nonneg u) Iff.rfl
  rw [heq]
  exact isClosed_Ici.inter (isClosed_eq (L2_integral_continuous μ) continuous_const)

omit [IsFiniteMeasure μ] in
lemma L2_inner_sub_smul_integral (w v u : Lp ℝ 2 μ) (lam : ℝ) :
    ⟪w, v - lam • u⟫_ℝ = ∫ x, w x * (v x - lam * u x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v (lam • u), Lp.coeFn_smul lam u] with x hx hux
  simp only [Real.inner_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx hux ⊢
  rw [hx, hux]

/-- A quadratic maximizer on the `L²` probability simplex satisfies the
positive-part equation, with threshold equal to its maximum energy. -/
theorem L2_kernelEnergy_positive_part
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ x y : Lp ℝ 2 μ, ⟪x, T y⟫_ℝ = ⟪T x, y⟫_ℝ)
    (lam : ℝ) (hlam : 0 < lam) (u : Lp ℝ 2 μ)
    (hu : u ∈ probabilityDensities μ)
    (hmax : ∀ w ∈ probabilityDensities μ, kernelEnergy T lam w ≤ kernelEnergy T lam u) :
    ∀ᵐ x ∂μ, u x = max ((T u) x - kernelEnergy T lam u) 0 / lam := by
  have hvar := kernelEnergy_first_variation T hT lam (probabilityDensities μ)
    (probabilityDensities_convex μ) hu hmax
  apply positive_part_of_probability_variation μ u (T u) (Lp.memLp u) (Lp.memLp (T u))
    hu.1 hu.2 lam (kernelEnergy T lam u) hlam
  · rw [← L2_inner_sub_smul_integral]
    simp only [inner_sub_right, real_inner_smul_right, kernelEnergy]
  · intro w hw hwpos hwmass
    let wL : Lp ℝ 2 μ := hw.toLp w
    have hwcoe : ⇑wL =ᵐ[μ] w := hw.coeFn_toLp
    have hwL : wL ∈ probabilityDensities μ := by
      constructor
      · filter_upwards [hwcoe, hwpos] with x hx hpos
        rwa [hx]
      · exact (integral_congr_ae hwcoe).trans hwmass
    have hh := hvar wL hwL
    rw [L2_inner_sub_smul_integral] at hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards [hwcoe] with x hx
    rw [hx]

end Submission.Obl.hs304_escape_cutoff_decay
