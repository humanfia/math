import Submission.Obl.Surgery__cutTorusClutchingPeriod.Cover
import Submission.Obl.Surgery__cutTorusClutchingPeriod.GraphChart

/- Adapted from this LOT tree, o020, x0089 at f23bbde, CoverIntegral.lean. -/

/-!
# Multiplicity of the tetrahedron period under a time cover

Open-left, closed-right time intervals split the total configuration space
into disjoint measurable sheets. On each sheet the positive Jacobian occurs
once in the six-edge density and once in change of variables.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.TimeCover

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Lib.TetrahedronDegree
open Submission.Obl.Configuration__tetrahedronSignedAreaFormula
open Function Set MeasureTheory
open scoped ContDiff

noncomputable section

def timeBase (c k : ℝ) (q : Base) : Base := (q.1, c*q.2-k)

private def linearTime (c : ℝ) : Base →L[ℝ] Base :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ ℝ)

def totalTime (c k : ℝ) : Total → Total := onBase (timeBase c k)

theorem totalTime_coords (c k : ℝ) (z : Total) :
    parameter (totalTime c k z) = timeBase c k (parameter z) ∧ vertex (totalTime c k z) = vertex z :=
  ⟨parameter_blocks_symm _, vertex_blocks_symm _⟩

private theorem smooth_timeBase (c k : ℝ) : ContDiff ℝ ∞ (timeBase c k) := by
  unfold timeBase
  fun_prop

theorem smooth_totalTime (c k : ℝ) : ContDiff ℝ ∞ (totalTime c k) :=
  smooth_onBase (smooth_timeBase c k)

theorem det_totalTime (c k : ℝ) (z : Total) : (fderiv ℝ (totalTime c k) z).det = c := by
  rw [totalTime, det_onBase ((smooth_timeBase c k).differentiable (by simp) _)]
  have he : timeBase c k = fun q ↦ linearTime c q - (0,k) := by
    funext q
    change (q.1, c*q.2-k) = (q.1-0,c*q.2-k)
    simp
  rw [he, ((linearTime c).hasFDerivAt.sub_const _).fderiv]
  change LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) = c
  simp [LinearMap.det_prodMap]

private theorem smooth_edge (i : Fin 6) : ContDiff ℝ ∞ (edgeProjection i) := by
  unfold edgeProjection parameter vertex
  fun_prop

theorem density_sheet (T : CutTorus) (n : ℕ) (k : ℤ) {z : Total} (hz : Injective (vertex z)) :
    density (timeCover T n).form z = (n : ℝ) * density T.form (totalTime n k z) := by
  let f := totalTime (n : ℝ) k
  conv_rhs => lhs; rw [← det_totalTime (n : ℝ) (k : ℝ) z]
  apply density_of_edge_pullbacks
  intro i
  let e := edgeProjection i
  let g : PairChart → PairChart := onTime (n : ℝ) k
  have he : g ∘ e = e ∘ f := by
    funext w
    simp [e,f,g,onTime,timeBase,edgeProjection,(totalTime_coords (n : ℝ) k w).1,(totalTime_coords (n : ℝ) k w).2]
  have hn : (e z).2.1 ≠ (e z).2.2 := hz.ne (by fin_cases i <;> decide)
  change pull e (interior (coverForm T n)) z = pull f (pull e (interior T.form)) z
  calc
    _ = pull e (pull g (interior T.form)) z := pull_eq_at _ (cover_interior T n k hn)
    _ = _ := pull_commute _ he ((smooth_edge i).differentiable (by simp) _)
      ((smooth_onTime _ _).differentiable (by simp) _) ((smooth_totalTime _ _).differentiable (by simp) _)
      ((smooth_edge i).differentiable (by simp) _)

/-- The usual domain with the lower time face removed. -/
def fundamental : Set Total := configurations ∩ {z | 0 < (parameter z).2}

private theorem measurable_fundamental : MeasurableSet fundamental :=
  TetrahedronLocalization.measurableSet_configurations.inter <|
    measurableSet_lt measurable_const (continuous_snd.comp (continuous_fst.comp configBlocks.continuous)).measurable

private theorem ae_fundamental : configurations =ᵐ[volume] fundamental := by
  filter_upwards [configurations_ae_interior] with z hz
  exact ⟨fun h ↦ ⟨h,((hz.mp h).1.2.1)⟩, fun h ↦ h.1⟩

private def sheet (n i : ℕ) : Set Total := totalTime n i ⁻¹' fundamental

private def segment (n m : ℕ) : Set Total :=
  {z | (parameter z).1 ∈ Icc 0 1 ∧ (n : ℝ)*(parameter z).2 ∈ Ioc 0 (m : ℝ) ∧ Injective (vertex z)}

private theorem measurable_sheet (n i : ℕ) : MeasurableSet (sheet n i) :=
  measurable_fundamental.preimage (smooth_totalTime _ _).continuous.measurable

private theorem mem_sheet {n i : ℕ} {z : Total} :
    z ∈ sheet n i ↔ (parameter z).1 ∈ Icc 0 1 ∧ (n : ℝ)*(parameter z).2 ∈ Ioc (i : ℝ) (i+1) ∧
      Injective (vertex z) := by
  change ((parameter (totalTime n i z) ∈ square ∧ Injective (vertex (totalTime n i z))) ∧
    0 < (parameter (totalTime n i z)).2) ↔ _
  rw [(totalTime_coords n i z).1,(totalTime_coords n i z).2]
  simp only [timeBase,square,mem_prod,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hs,_,hb⟩,hv⟩,ha⟩
    exact ⟨hs,⟨by linarith,by linarith⟩,hv⟩
  · rintro ⟨hs,⟨ha,hb⟩,hv⟩
    exact ⟨⟨⟨hs,by linarith,by linarith⟩,hv⟩,by linarith⟩

private theorem totalTime_bijective {c : ℝ} (hc : c ≠ 0) (k : ℝ) : Bijective (totalTime c k) := by
  let inverse : Total → Total := onBase (fun q ↦ (q.1,(q.2+k)/c))
  have hinv : LeftInverse inverse (totalTime c k) := by
    intro z
    apply configBlocks.injective
    refine Prod.ext ?_ ?_
    · change parameter (configBlocks.symm _) = _
      rw [parameter_blocks_symm, (totalTime_coords c k z).1]
      change ((parameter z).1, (c*(parameter z).2-k+k)/c) = parameter z
      simp [hc]
    · change vertex (configBlocks.symm _) = _
      rw [vertex_blocks_symm, (totalTime_coords c k z).2]
      rfl
  have hright : RightInverse inverse (totalTime c k) := by
    intro z
    apply configBlocks.injective
    apply Prod.ext
    · change parameter (totalTime _ _ _) = _
      rw [(totalTime_coords c k _).1]
      change timeBase c k (parameter (configBlocks.symm _)) = parameter z
      rw [parameter_blocks_symm]
      apply Prod.ext
      · rfl
      change c * (((parameter z).2 + k) / c) - k = (parameter z).2
      field_simp
      ring
    · change vertex (totalTime _ _ _) = _
      rw [(totalTime_coords c k _).2]
      exact vertex_blocks_symm _
  exact ⟨hinv.injective,hright.surjective⟩

private theorem sheet_calculus (T : CutTorus) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (IntegrableOn (density T.form) fundamental ↔ IntegrableOn (density (timeCover T n).form) (sheet n i)) ∧
    (∫ z in sheet n i, density (timeCover T n).form z) = ∫ z in fundamental, density T.form z := by
  let f := totalTime (n : ℝ) (i : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := totalTime_bijective hn'.ne' (i : ℝ)
  have himg : f '' sheet n i = fundamental := image_preimage_eq _ hb.surjective
  have hd (z) (_ : z ∈ sheet n i) : HasFDerivWithinAt f (fderiv ℝ f z) (sheet n i) z :=
    ((smooth_totalTime _ _).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
  have he (z) (hz : z ∈ sheet n i) :
      |(fderiv ℝ f z).det| • density T.form (f z) = density (timeCover T n).form z := by
    change |(fderiv ℝ (totalTime _ _) z).det| • _ = _
    rw [det_totalTime, abs_of_pos hn',smul_eq_mul]
    simpa [f] using (density_sheet T n (i : ℤ) (mem_sheet.mp hz).2.2).symm
  have hm := measurable_sheet n i
  rw [← himg]
  constructor
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd hb.injective.injOn]
    exact ⟨fun h ↦ h.congr_fun he hm, fun h ↦ h.congr_fun (fun z hz ↦ (he z hz).symm) hm⟩
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hb.injective.injOn]
    exact setIntegral_congr_fun hm (fun z hz ↦ (he z hz).symm)

private theorem segment_zero (n : ℕ) : segment n 0 = ∅ := by
  ext z
  simp [segment]

private theorem segment_succ (n i : ℕ) : segment n (i+1) = segment n i ∪ sheet n i := by
  ext z
  change _ ↔ _ ∨ _
  rw [mem_sheet]
  simp only [segment,mem_ofPred_eq,mem_Ioc,Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨hs,⟨ha,hb⟩,hv⟩
    by_cases h : (n : ℝ)*(parameter z).2 ≤ i
    · exact Or.inl ⟨hs,⟨ha,h⟩,hv⟩
    · exact Or.inr ⟨hs,⟨lt_of_not_ge h,hb⟩,hv⟩
  · rintro (⟨hs,⟨ha,hb⟩,hv⟩ | ⟨hs,⟨ha,hb⟩,hv⟩)
    · exact ⟨hs,⟨ha,by linarith⟩,hv⟩
    · exact ⟨hs,⟨lt_of_le_of_lt (Nat.cast_nonneg i) ha,hb⟩,hv⟩

private theorem disjoint_sheet (n i : ℕ) : Disjoint (segment n i) (sheet n i) := by
  apply disjoint_left.mpr
  intro z haz hbz
  exact ((mem_sheet.mp hbz).2.1.1).not_ge haz.2.1.2

private theorem segment_full {n : ℕ} (hn : 0 < n) : segment n n = fundamental := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  ext z
  change ((parameter z).1 ∈ Icc 0 1 ∧ _ ∈ Ioc 0 (n : ℝ) ∧ Injective (vertex z)) ↔
    ((parameter z ∈ square ∧ Injective (vertex z)) ∧ 0 < (parameter z).2)
  have hu : (n : ℝ)*(parameter z).2 ≤ n ↔ (parameter z).2 ≤ 1 := by
    simpa only [mul_one] using (mul_le_mul_iff_right₀ hpos : (n : ℝ)*(parameter z).2 ≤ n*1 ↔ (parameter z).2 ≤ 1)
  have hl : 0 < (n : ℝ)*(parameter z).2 ↔ 0 < (parameter z).2 := by
    exact mul_pos_iff_of_pos_left hpos
  simp only [mem_Ioc,hu,hl,square,mem_prod,mem_Icc]
  tauto

/-- The finite time covering multiplies the period by its degree. This also
covers the zero-by-convention value of a nonintegrable scalar density. -/
theorem period_cover (T : CutTorus) {n : ℕ} (hn : 0 < n) :
    period (timeCover T n) = (n : ℝ) * period T := by
  unfold period
  simp only [setIntegral_congr_set ae_fundamental]
  by_cases hi : IntegrableOn (density T.form) fundamental
  · have H (i : ℕ) : IntegrableOn (density (timeCover T n).form) (segment n i) ∧
        (∫ z in segment n i, density (timeCover T n).form z) =
          (i : ℝ) * ∫ z in fundamental, density T.form z := by
      induction i with
      | zero => simp [segment_zero]
      | succ i ih =>
        obtain ⟨hI,hv⟩ := sheet_calculus T hn i
        rw [segment_succ]
        refine ⟨ih.1.union (hI.mp hi),?_⟩
        rw [setIntegral_union (disjoint_sheet n i) (measurable_sheet n i) ih.1 (hI.mp hi),ih.2,hv]
        push_cast
        ring
    simpa only [segment_full hn] using (H n).2
  · have hni : ¬ IntegrableOn (density (timeCover T n).form) fundamental := by
      intro hc
      apply hi
      apply (sheet_calculus T hn 0).1.mpr
      refine hc.mono_set ?_
      rw [← segment_full hn]
      intro z hz
      obtain ⟨hs,hu,hv⟩ := mem_sheet.mp hz
      exact ⟨hs,⟨by simpa using hu.1, hu.2.trans (by exact_mod_cast (show 0+1 ≤ n by omega))⟩,hv⟩
    rw [integral_undef hni,integral_undef hi,mul_zero]

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.TimeCover
