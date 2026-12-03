import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.Packing

/-!
Restricted inputs and velocity caps. A restricted input `|f| ≤ 1_F` with `F` of
finite measure is square integrable with `‖f‖₂² ≤ |F|`. A family of windows whose
supports lie in a measurable set `N` only sees the input restricted to `N`, so any
bound of the form `K |F|` improves to `K |F ∩ N|`. For an oriented rectangle of
half-widths `α, β` the set `N` has measure at most `4 α β`.
-/

namespace Submission.Obl.br3_restricted_root_packet_bounds

open MeasureTheory
open scoped ENNReal

theorem norm_le_indicator_norm {f : Plane → ℂ} {F : Set Plane}
    (hb : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) (v : Plane) :
    ‖f v‖ ≤ ‖F.indicator (fun _ => (1 : ℝ)) v‖ :=
  (hb v).trans (Real.le_norm_self _)

/-- A restricted input is square integrable. -/
theorem memLp_two_of_restricted {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    {F : Set Plane} (hF : MeasurableSet F) (hFt : volume F ≠ ⊤)
    (hb : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) : MemLp f 2 volume :=
  MemLp.of_le (memLp_indicator_const 2 hF (1 : ℝ) (Or.inr hFt)) hf
    (Filter.Eventually.of_forall (norm_le_indicator_norm hb))

/-- `‖f‖₂ ≤ |F|^(1/2)` for a restricted input. -/
theorem eLpNorm_two_le_of_restricted {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    {F : Set Plane} (hF : MeasurableSet F)
    (hb : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) :
    eLpNorm f 2 volume ≤ volume F ^ ((1 : ℝ) / 2) := by
  have h := eLpNorm_mono_real (p := 2) hf hb
  rw [eLpNorm_indicator_const hF.nullMeasurableSet (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at h
  simpa using h

/-- `‖f‖₂² ≤ |F|` for a restricted input, in real numbers. -/
theorem eLpNorm_two_toReal_sq_le {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    {F : Set Plane} (hF : MeasurableSet F) (hFt : volume F ≠ ⊤)
    (hb : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) :
    (eLpNorm f 2 volume).toReal ^ 2 ≤ (volume F).toReal := by
  have h1 := eLpNorm_two_le_of_restricted hf hF hb
  have h2 : (eLpNorm f 2 volume).toReal ≤ (volume F).toReal ^ ((1 : ℝ) / 2) := by
    rw [ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hFt) h1
  have h3 : ((volume F).toReal ^ ((1 : ℝ) / 2)) ^ 2 = (volume F).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  calc
    _ ≤ ((volume F).toReal ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
    _ = _ := h3

/-- Localization of a mass bound: windows supported in `N` only see `F ∩ N`. -/
theorem mass_le_of_localized {n : ℕ} (W : Fin n → Plane → ℂ) {ρ K : ℝ}
    (hcore : ∀ F : Set Plane, MeasurableSet F → volume F ≠ ⊤ → ∀ f : Plane → ℂ,
      MemLp f 2 volume → (∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) →
      ∑ i, (ρ⁻¹ * ‖∫ v, W i v * f v‖) ^ 2 ≤ K * (volume F).toReal)
    {N : Set Plane} (hN : MeasurableSet N) (hNt : volume N ≠ ⊤)
    (hWN : ∀ i v, v ∉ N → W i v = 0)
    {F : Set Plane} (hF : MeasurableSet F)
    {f : Plane → ℂ} (hf : MemLp f 2 volume)
    (hb : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) (hK : 0 ≤ K) :
    ∑ i, (ρ⁻¹ * ‖∫ v, W i v * f v‖) ^ 2 ≤ K * (volume N).toReal := by
  have hint (i : Fin n) : ∫ v, W i v * f v = ∫ v, W i v * N.indicator f v := by
    congr 1
    funext v
    by_cases hv : v ∈ N
    · rw [Set.indicator_of_mem hv]
    · rw [hWN i v hv, zero_mul, zero_mul]
  have hb' : ∀ v, ‖N.indicator f v‖ ≤ (F ∩ N).indicator (fun _ => (1 : ℝ)) v := by
    intro v
    by_cases hv : v ∈ N
    · rw [Set.indicator_of_mem hv]
      by_cases hvF : v ∈ F
      · rw [Set.indicator_of_mem (show v ∈ F ∩ N from ⟨hvF, hv⟩)]
        simpa [Set.indicator_of_mem hvF] using hb v
      · rw [Set.indicator_of_notMem (fun h => hvF h.1)]
        simpa [Set.indicator_of_notMem hvF] using hb v
    · rw [Set.indicator_of_notMem hv, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) v
  have hFN : volume (F ∩ N) ≠ ⊤ := ne_top_of_le_ne_top hNt (measure_mono Set.inter_subset_right)
  have h := hcore (F ∩ N) (hF.inter hN) hFN (N.indicator f) (hf.indicator hN) hb'
  simp only [← hint] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact ENNReal.toReal_mono hNt (measure_mono Set.inter_subset_right)

/-- The `δ`-enlargement of an oriented rectangle, as the set of points whose
rotated coordinates are bounded. -/
def capSet (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane) (α β : ℝ) : Set Plane :=
  {v | |(U (v - z)) 0| ≤ α ∧ |(U (v - z)) 1| ≤ β}

theorem isClosed_capSet (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane) (α β : ℝ) :
    IsClosed (capSet U z α β) := by
  have hc (k : Fin 2) : Continuous fun v : Plane => |(U (v - z)) k| :=
    ((PiLp.continuous_apply 2 _ k).comp (U.continuous.comp
      (continuous_id.sub continuous_const))).abs
  exact (isClosed_le (hc 0) continuous_const).inter (isClosed_le (hc 1) continuous_const)

theorem measurableSet_capSet (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane) (α β : ℝ) :
    MeasurableSet (capSet U z α β) :=
  (isClosed_capSet U z α β).measurableSet

theorem volume_capSet (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane) (α β : ℝ) :
    volume (capSet U z α β) = ENNReal.ofReal (2 * α) * ENNReal.ofReal (2 * β) := by
  let c : Fin 2 → ℝ := ![α, β]
  let T : Plane → (Fin 2 → ℝ) := fun v => WithLp.ofLp (U.toLinearIsometryEquiv rfl (v - z))
  have hT : MeasurePreserving T volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 2)).comp
      ((LinearIsometryEquiv.measurePreserving (U.toLinearIsometryEquiv rfl)).comp
        (measurePreserving_sub_right volume z))
  have hpre : capSet U z α β = T ⁻¹' Set.Icc (-c) c := by
    ext v
    simp only [capSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, T, c,
      LinearIsometry.coe_toLinearIsometryEquiv, Pi.le_def, Pi.neg_apply, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, abs_le]
    tauto
  rw [hpre, hT.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi,
    Fin.prod_univ_two]
  simp only [c, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]
  congr 2 <;> ring

/-- Windows of radius `δ` around centers in a rectangle of half-widths `α, β` are
supported in its `δ`-enlargement. -/
theorem mem_capSet_of_near {U : Plane →ₗᵢ[ℝ] Plane} {z V v : Plane} {α β δ : ℝ}
    (hV : |(U (V - z)) 0| ≤ α ∧ |(U (V - z)) 1| ≤ β) (hv : ‖v - V‖ ≤ δ) :
    v ∈ capSet U z (α + δ) (β + δ) := by
  have hsplit : U (v - z) = U (v - V) + U (V - z) := by
    rw [← map_add]
    congr 1
    abel
  have hcoord (k : Fin 2) : |(U (v - V)) k| ≤ δ := by
    have h1 := PiLp.norm_apply_le (U (v - V)) k
    rw [LinearIsometry.norm_map, Real.norm_eq_abs] at h1
    exact h1.trans hv
  constructor
  · rw [hsplit, PiLp.add_apply]
    calc
      _ ≤ |(U (v - V)) 0| + |(U (V - z)) 0| := abs_add_le _ _
      _ ≤ δ + α := add_le_add (hcoord 0) hV.1
      _ = α + δ := add_comm _ _
  · rw [hsplit, PiLp.add_apply]
    calc
      _ ≤ |(U (v - V)) 1| + |(U (V - z)) 1| := abs_add_le _ _
      _ ≤ δ + β := add_le_add (hcoord 1) hV.2
      _ = β + δ := add_comm _ _

end Submission.Obl.br3_restricted_root_packet_bounds
