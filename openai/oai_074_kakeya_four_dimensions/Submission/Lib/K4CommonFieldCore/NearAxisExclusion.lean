/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/NearAxisExclusion.lean. -/
import Submission.Lib.K4CommonFieldCore.WholeStatePalette

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open scoped ENNReal Classical

theorem whole_state_near_control_cap {Ω Q : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (μ : Measure Ω) (state : SimpleFunc Ω Q) (vel : SimpleFunc Ω ℤ)
    (control : Ω → ℝ) (π : Measure ℝ) (keep : Q → Prop) (K : ℝ≥0∞)
    {δ : ℝ} (hδ : 0 < δ) (hvel : ∀ p, vel p=⌊control p/δ⌋)
    (hcap : ∀ q j, μ {p | state p=q ∧ vel p=j} ≤ K*μ {p | state p=q}*π {v | ⌊v/δ⌋=j})
    (x r : ℝ) :
    (μ.restrict {p | keep (state p)}) {p | |control p-x| ≤ r} ≤
      K*(μ.restrict {p | keep (state p)}) univ*
        π (Icc (x-(r+2*δ)) (x+(r+2*δ))) := by
  let F : Finset ℤ := vel.range.filter (fun j : ℤ => |δ*(j : ℝ)-x| ≤ r+δ)
  have hsub : {p | |control p-x| ≤ r} ⊆ vel ⁻¹' (F : Set ℤ) := by
    intro p hp
    change |control p-x| ≤ r at hp
    refine Finset.mem_filter.mpr ⟨vel.mem_range_self p,?_⟩
    have hround : |control p-δ*(vel p : ℝ)| ≤ δ := by
      rw [hvel,mul_comm δ,abs_of_nonneg (Int.sub_floor_div_mul_nonneg (control p) hδ)]
      exact (Int.sub_floor_div_mul_lt (control p) hδ).le
    calc _ ≤ |δ*(vel p : ℝ)-control p|+|control p-x| := abs_sub_le _ _ _
      _ ≤ r+δ := by rw [abs_sub_comm (δ*(vel p : ℝ)) (control p)]; linarith
  have hpalette := floor_palette_center_cap π hδ F x (fun j hj => (Finset.mem_filter.mp hj).2)
  have hsum : (∑ j ∈ F, π {v | ⌊v/δ⌋=j}) ≤ π (Icc (x-(r+2*δ)) (x+(r+2*δ))) := by
    convert hpalette using 1
    congr 2 <;> ring
  exact (measure_mono hsub).trans ((whole_state_bin_set_cap μ state vel keep K
    (fun j => π {v | ⌊v/δ⌋=j}) hcap F).trans (mul_le_mul' le_rfl hsum))

/-- Two small original-palette neighborhoods can be excluded from any
whole-state selection while retaining half of its ORIGINAL mass. -/
theorem whole_state_two_axis_exclusion {Ω Q : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (μ : Measure Ω) [IsFiniteMeasure μ] (state : SimpleFunc Ω Q) (vel : SimpleFunc Ω ℤ)
    (control : Ω → ℝ) (π : Measure ℝ) (keep : Q → Prop)
    (G : Set Ω) (hGm : MeasurableSet G) (hGμ : μ.restrict G=μ)
    {δ r x₀ x₁ K B m : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hm : 0 < m)
    (hvel : ∀ p, vel p=⌊control p/δ⌋)
    (hcap : ∀ q j, μ {p | state p=q ∧ vel p=j} ≤
      ENNReal.ofReal K*μ {p | state p=q}*π {v | ⌊v/δ⌋=j})
    (hthin₀ : π (Icc (x₀-(r+2*δ)) (x₀+(r+2*δ))) ≤ ENNReal.ofReal B)
    (hthin₁ : π (Icc (x₁-(r+2*δ)) (x₁+(r+2*δ))) ≤ ENNReal.ofReal B)
    (hsmall : 4*K*B ≤ 1) (hmass : ENNReal.ofReal m ≤ μ {p | keep (state p)}) :
    ENNReal.ofReal (m/2) ≤ μ {p | keep (state p) ∧ p ∈ G ∧
      r < |control p-x₀| ∧ r < |control p-x₁|} := by
  let σ := μ.restrict {p | keep (state p)}
  let A₀ := {p | |control p-x₀| ≤ r}
  let A₁ := {p | |control p-x₁| ≤ r}
  let T := {p | r < |control p-x₀| ∧ r < |control p-x₁|}
  have hbad (x : ℝ) (hx : π (Icc (x-(r+2*δ)) (x+(r+2*δ))) ≤ ENNReal.ofReal B) :
      σ {p | |control p-x| ≤ r} ≤ ENNReal.ofReal (K*B)*σ univ := by
    calc _ ≤ ENNReal.ofReal K*σ univ*π (Icc (x-(r+2*δ)) (x+(r+2*δ))) :=
          whole_state_near_control_cap μ state vel control π keep (ENNReal.ofReal K) hδ hvel hcap x r
      _ ≤ ENNReal.ofReal K*σ univ*ENNReal.ofReal B := mul_le_mul' le_rfl hx
      _ = _ := by rw [ENNReal.ofReal_mul hK]; ring
  have hbad₀ : σ.real A₀ ≤ K*B*σ.real univ := by
    have h := ENNReal.toReal_mono (by finiteness) (hbad x₀ hthin₀)
    simpa only [A₀,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hK hB)] using h
  have hbad₁ : σ.real A₁ ≤ K*B*σ.real univ := by
    have h := ENNReal.toReal_mono (by finiteness) (hbad x₁ hthin₁)
    simpa only [A₁,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hK hB)] using h
  have hcover : (univ : Set Ω) ⊆ (T ∪ A₀) ∪ A₁ := by
    intro p _
    by_cases h₀ : r < |control p-x₀|
    · by_cases h₁ : r < |control p-x₁|
      · exact Or.inl (Or.inl ⟨h₀,h₁⟩)
      · exact Or.inr (le_of_not_gt h₁)
    · exact Or.inl (Or.inr (le_of_not_gt h₀))
  have hcoverMass : σ.real univ ≤ σ.real T+σ.real A₀+σ.real A₁ :=
    (measureReal_mono hcover).trans ((measureReal_union_le (μ := σ) (T ∪ A₀) A₁).trans
      (add_le_add (measureReal_union_le (μ := σ) T A₀) le_rfl))
  have hhalf : σ.real univ/2 ≤ σ.real T := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ σ.real univ from ENNReal.toReal_nonneg)]
  have hσmass : m ≤ σ.real univ := by
    have hh : ENNReal.ofReal m ≤ σ univ := by simpa only [σ,Measure.restrict_apply_univ] using hmass
    have h := ENNReal.toReal_mono (measure_ne_top σ univ) hh
    simpa only [measureReal_def,ENNReal.toReal_ofReal hm.le] using h
  have hfloor : ENNReal.ofReal (m/2) ≤ σ T := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top σ T)).mpr
    rw [← measureReal_def]
    linarith
  have hkeepAE : ∀ᵐ p ∂σ, keep (state p) := by
    exact ae_restrict_mem (state.measurableSet_preimage {q | keep q})
  have hGAE : ∀ᵐ p ∂σ, p ∈ G := by
    have h : ∀ᵐ p ∂μ, p ∈ G := by rw [← hGμ]; exact ae_restrict_mem hGm
    exact h.filter_mono (ae_mono Measure.restrict_le_self)
  have heq : σ T = σ {p | keep (state p) ∧ p ∈ G ∧
      r < |control p-x₀| ∧ r < |control p-x₁|} := by
    apply measure_congr
    filter_upwards [hkeepAE,hGAE] with p hp hGp
    simp only [T,mem_ofPred_eq,hp,hGp,true_and]
  exact hfloor.trans (heq.le.trans (Measure.restrict_le_self _))

end Submission.Lib.K4CommonFieldCore
