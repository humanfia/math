import Submission.Obl.Configuration__poweredAngularComparison.Slices

/-! Stokes comparison of the endpoint integrals, after removing the Cartesian cutoff. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter MeasureTheory
open Submission.Lib CubicalGraphStokes GraphCutoffFlux TetrahedronIntegral
open scoped Topology ContDiff

noncomputable section

theorem point_time (t : ℝ) (v : Fin 5) (x : Coords 18) :
    point 3 v (faceMap 0 t x) = point 2 v x := by
  cases v using Fin.cases with
  | zero => simp
  | succ i => ext d; exact congrFun (ratios_time t x) (finProdFinEquiv (i,d))

theorem cutoff_time (t : ℝ) (l : ℕ) (x : Coords 18) :
    cutoff 3 l (faceMap 0 t x) = cutoff 2 l x := by
  simp only [cutoff,scale,chord,point_time]

theorem ae_regular (m : ℕ) : ∀ᵐ x : Coords (m+16), regular m x := by
  filter_upwards [ae_generic (m+16)] with x hx
  intro e he
  have he' := congrArg (fun a : E ↦ a 0) (sub_eq_zero.mp he)
  exact source_ne_target (.inl e) ((axis_injective hx.2 hx.1 0) (a₁ := target (.inl e)) (a₂ := source (.inl e)) he').symm

theorem cutoff_limit (f : Coords 18 → ℝ) (hf : IntegrableOn f (domain 2)) :
    Tendsto (fun l ↦ ∫ x in domain 2, cutoff 2 l x * f x) atTop (𝓝 (∫ x in domain 2, f x)) := by
  apply (integral_cutoffs_tendsto (Finset.univ : Finset Scale) (fun j x ↦ Real.log (scale 2 j x))
    (fun j _ ↦ (Real.measurable_log.comp (continuous_scale 2 j).measurable).aestronglyMeasurable) hf).congr
  intro l
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := domain 2) (ae_regular 2)] with x hx
  simp only [cutoff,cutoffFactor,scale_pos hx,ite_true]

private theorem window_tail (a b : ℝ) :
    (Fin.append (fun _ : Fin 3 ↦ a) (fun _ : Fin 16 ↦ b)) ∘ (0 : Fin 19).succAbove =
      Fin.append (fun _ : Fin 2 ↦ a) (fun _ : Fin 16 ↦ b) := by
  funext j
  cases j using Fin.addCases (m := 2) (n := 16) with
  | left i =>
    rw [Function.comp_apply,Fin.zero_succAbove, show (i.castAdd 16).succ = i.succ.castAdd 16 by rfl]
    simp
  | right j =>
    rw [Function.comp_apply,Fin.zero_succAbove, show (j.natAdd 2).succ = j.natAdd 3 by apply Fin.ext; simp; omega]
    simp

theorem end_faceIntegral (A : Field) (l : ℕ) (t : ℝ) :
    faceIntegral (lowerWindow 3 l) (upperWindow 3 l) (cutoffField A l) 0 t =
      ∫ x in domain 2, cutoff 2 l x * traceValue A t x := by
  unfold faceIntegral
  rw [show lowerWindow 3 l ∘ (0 : Fin 19).succAbove = lowerWindow 2 l from window_tail ..,
      show upperWindow 3 l ∘ (0 : Fin 19).succAbove = upperWindow 2 l from window_tail ..]
  change (∫ x in Icc _ _, (cutoffField A l (faceMap 0 t x)) ((0 : Fin 19).removeNth coordinateFrame)) = _
  simp only [cutoffField,ContinuousAlternatingMap.smul_apply, smul_eq_mul,cutoff_time]
  have hb : openBox (lowerWindow 2 l) (upperWindow 2 l) =ᵐ[volume] Icc (lowerWindow 2 l) (upperWindow 2 l) :=
    Measure.univ_pi_Ioo_ae_eq_Icc
  rw [← setIntegral_congr_set hb]
  apply Eq.symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_domain 2).measurableSet
    (s := openBox (lowerWindow 2 l) (upperWindow 2 l)) (fun _ hx ↦ (window_open.mp hx).1)
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, bound l ≤ |ratios 2 x i| := by simpa [window_open,hx.1] using hx.2
  rw [cutoff_zero_far l ((lt_add_one _).trans_le hi), zero_mul]

def zeroSides (A : Field) : Prop := ∀ x ∈ closedDomain 3, regular 3 x →
    ∀ i : Fin 19, (i = 1 ∨ i = 2) → (x i = 0 ∨ x i = 1) → normalCoefficients A i x = 0

private theorem side_faceIntegral (A : Field) (hs : zeroSides A) (l : ℕ) (i : Fin 19) (hi : i ≠ 0)
    (c : ℝ) (hc : c = lowerWindow 3 l i ∨ c = upperWindow 3 l i) :
    faceIntegral (lowerWindow 3 l) (upperWindow 3 l) (cutoffField A l) i c = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  let x := faceMap i c y
  have hx' : x i = c := Fin.insertNth_apply_same ..
  have hc' : c ∈ Icc (lowerWindow 3 l i) (upperWindow 3 l i) := by
    rcases hc with rfl | rfl
    · exact ⟨le_rfl,window_le 3 l i⟩
    · exact ⟨window_le 3 l i,le_rfl⟩
  have hx : x ∈ Icc (lowerWindow 3 l) (upperWindow 3 l) :=
    ⟨Fin.le_insertNth_iff.mpr ⟨hc'.1, hy.1⟩,Fin.insertNth_le_iff.mpr ⟨hc'.2,hy.2⟩⟩
  change (cutoffField A l x) (i.removeNth coordinateFrame) = 0
  rw [cutoffField, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  by_cases hr : regular 3 x
  · rcases lt_or_ge i.val 3 with hi' | hi'
    · have hij : i = 1 ∨ i = 2 := by omega
      have hside : x i = 0 ∨ x i = 1 := by
        rw [hx']
        have hl : lowerWindow 3 l i = 0 := Fin.append_left _ _ (⟨i.val,hi'⟩ : Fin 3)
        have hu : upperWindow 3 l i = 1 := Fin.append_left _ _ (⟨i.val,hi'⟩ : Fin 3)
        simpa only [hl,hu] using hc
      have hz := hs x (window_closed.mp hx).1 hr i hij hside
      exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num)))
    · let k : Fin 16 := ⟨i.val - 3, by omega⟩
      have hik : k.natAdd 3 = i := by apply Fin.ext; dsimp [k]; omega
      have hk : |ratios 3 x k| = bound l := by
        rw [ratios,hik,hx']
        rcases hc with rfl | rfl <;> rw [← hik] <;> simp [lowerWindow,upperWindow,(bound_pos l).le]
      rw [cutoff_zero_far (i := k) l (by rw [hk]; exact lt_add_one _),zero_mul]
  · rw [(cutoff_zero_near l hr).eq_of_nhds,Pi.zero_apply,zero_mul]

theorem weighted_stokes {A : Field} (hA : GoodField A) (hside : zeroSides A) (l : ℕ) :
    (∫ x in domain 2, cutoff 2 l x * traceValue A 1 x) -
      (∫ x in domain 2, cutoff 2 l x * traceValue A 0 x) = ∫ x in domain 3, error A l x := by
  have hs := box_stokes (lowerWindow 3 l) (upperWindow 3 l) (window_le 3 l) (cutoffField A l)
    (fun _ hx ↦ (weighted_regular hA l (window_closed.mp hx).1).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (weighted_regular hA l (domain_subset_closedDomain 3 (window_open.mp hx).1)).differentiableAt one_ne_zero)
    ((integrableOn_error hA l).mono_set fun _ hx ↦ (window_open.mp hx).1)
  rw [Finset.sum_eq_single 0] at hs
  · simp only [Fin.val_zero,pow_zero,one_mul] at hs
    rw [end_faceIntegral,end_faceIntegral] at hs
    change _ - _ = ∫ x in openBox _ _, error A l x at hs
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_domain 3).measurableSet
      (s := openBox (lowerWindow 3 l) (upperWindow 3 l)) (fun _ hx ↦ (window_open.mp hx).1)
      (fun x hx ↦ error_outside_window A l hx.1 hx.2)]
    exact hs
  · intro i _ hi
    rw [side_faceIntegral A hside l i hi _ (Or.inr rfl),side_faceIntegral A hside l i hi _ (Or.inl rfl),sub_self,mul_zero]
  · simp

theorem end_integrals_eq {A : Field} (hA : GoodField A) (hside : zeroSides A)
    (hchart : ∀ O, ∃ B, chartConditions O A B) :
    (∫ x in domain 2, traceValue A 1 x) = ∫ x in domain 2, traceValue A 0 x := by
  have h1 := cutoff_limit _ (integrableOn_traceValue hA hchart (right_mem_Icc.mpr zero_le_one))
  have h0 := cutoff_limit _ (integrableOn_traceValue hA hchart (left_mem_Icc.mpr zero_le_one))
  have hlim := (h1.sub h0).congr (weighted_stokes hA hside)
  have he : Tendsto (fun l ↦ ∫ x in domain 3, error A l x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _)
    simpa only [Real.norm_eq_abs] using error_limit hA hchart
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim he)

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
