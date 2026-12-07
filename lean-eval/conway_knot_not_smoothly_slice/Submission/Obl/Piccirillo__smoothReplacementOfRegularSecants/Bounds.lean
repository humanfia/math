import Submission.Lib.PantsSmoothing

namespace Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants

open Function Set Metric Filter
open LeanEval.KnotTheory Submission.Lib.KirbyPants Submission.Lib.PantsSmoothing
open scoped Topology ContDiff

noncomputable section

/-- Full rank throughout a compact segment of operators gives uniform, two-sided
bounds on every possible chord, including chords on the interface. -/
theorem slope_bounds {A B : RealPlane →L[ℝ] R3}
    (hi : ∀ T ∈ segment ℝ A B, Injective T) :
    ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧ ∀ d : RealPlane, ∀ u ∈ segment ℝ (A d) (B d),
      m * ‖d‖ ≤ ‖u‖ ∧ ‖u‖ ≤ M * ‖d‖ := by
  have sc : IsCompact (segment ℝ A B) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  let U := segment ℝ A B ×ˢ sphere (0 : RealPlane) 1
  have hU : IsCompact U := sc.prod (isCompact_sphere ..)
  have hn : U.Nonempty := (show (segment ℝ A B).Nonempty from ⟨A,left_mem_segment ..⟩).prod
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
  let v (p : (RealPlane →L[ℝ] R3) × RealPlane) := ‖p.1 p.2‖
  obtain ⟨p,hp,hmin⟩ := hU.exists_isMinOn hn (show Continuous v from
    (continuous_fst.clm_apply continuous_snd).norm).continuousOn
  have pm : 0 < v p := by
    apply norm_pos_iff.mpr
    intro he
    have hz := hi p.1 hp.1 (he.trans (map_zero p.1).symm)
    have hq := hp.2
    simp [hz] at hq
  obtain ⟨M,hM⟩ := sc.isBounded.exists_norm_le
  refine ⟨v p,M,pm,(norm_nonneg A).trans (hM _ (left_mem_segment ..)),?_⟩
  intro d u hu
  let ev := (ContinuousLinearMap.apply ℝ R3 d).toLinearMap.toAffineMap
  change u ∈ segment ℝ (ev A) (ev B) at hu
  rw [← image_segment] at hu
  obtain ⟨T,hT,rfl⟩ := hu
  change v p * ‖d‖ ≤ ‖T d‖ ∧ ‖T d‖ ≤ M * ‖d‖
  refine ⟨?_, (T.le_opNorm d).trans (mul_le_mul_of_nonneg_right (hM _ hT) (norm_nonneg _))⟩
  by_cases hd : d = 0
  · simp [hd]
  have hdz := norm_pos_iff.mpr hd
  have q : (‖d‖⁻¹ : ℝ) • d ∈ sphere (0 : RealPlane) 1 := by
    simp [norm_smul, hdz.ne']
  have low := hmin (a := (T, (‖d‖⁻¹ : ℝ) • d)) ⟨hT,q⟩
  change v p ≤ ‖T ((‖d‖⁻¹ : ℝ) • d)‖ at low
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hdz),
    ← div_eq_inv_mul] at low
  exact (le_div_iff₀ hdz).mp low

/-- A local lower chord bound survives the directional derivative limit. -/
theorem injective_derivative_of_chords {g : RealPlane → R3} {p : RealPlane}
    (hd : DifferentiableAt ℝ g p) {m : ℝ} (hm : 0 < m)
    (hl : ∀ᶠ y in 𝓝 p, m * ‖y-p‖ ≤ ‖g y - g p‖) :
    Injective (fderiv ℝ g p) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d he
  have tend : Tendsto (fun t : ℝ => p + t⁻¹ • d) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add
      (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.smul (tendsto_const_nhds (x := d)))
  have hh : m * ‖d‖ ≤ ‖(fderiv ℝ g p) d‖ := by
    apply ge_of_tendsto (hd.hasFDerivAt.lim_real d).norm
    filter_upwards [tend.eventually hl, eventually_gt_atTop (0:ℝ)] with t ht htpos
    have h := mul_le_mul_of_nonneg_left ht htpos.le
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
      abs_of_pos (inv_pos.mpr htpos)] at h ⊢
    convert h using 1
    field_simp
  change (fderiv ℝ g p) d = 0 at he
  rw [he,norm_zero] at hh
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hm)

end
end Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants
