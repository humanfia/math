import Submission.Lib.SectorCutoffIntegration

/-!
# Cutoff error on part of a sector chart

The extension and its radial-face estimates live on a whole coordinate box.
The inverse-radius chart agrees with the original cylinder on a smaller set.
The absolute integral on that set is bounded by the sum of the single-factor
flux integrals on the full box.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

open Set Filter MeasureTheory
open scoped Topology ContDiff
open Submission.Lib.GraphCutoffFlux Submission.Lib.SectorCutoffIntegration Submission.Lib.CubicalGraphStokes

noncomputable section
variable {n : ℕ}

private theorem partial_product_flux_tendsto {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (S : ι → Finset (Fin n)) {a b : Coord n}
    (ha : ∀ j ∈ T, ∀ i ∈ S j, a i = 0) (g : ι → Coord n → ℝ)
    (hg : ∀ j ∈ T, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (g j) x)
    {β : Fin n → Coord n → ℝ} (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (Icc a b))
    (hface : ∀ j ∈ T, ∀ i ∈ S j, ∀ x ∈ Icc a b, x i = 0 → β i x = 0)
    {s : Set (Coord n)} (hs : MeasurableSet s) (hsub : s ⊆ openBox a b) :
    Tendsto (fun m : ℕ ↦ ∫ x in s, |normalFlux (fun y ↦ ∏ j ∈ T, logCut m (S j) (g j) y) β x|) atTop (𝓝 0) := by
  let F (m : ℕ) (j : ι) (x : Coord n) := |normalFlux (logCut m (S j) (g j)) β x|
  have hF j (hj : j ∈ T) := integrable_logCut_flux_and_limit (S j) (ha j hj) (hg j hj) hβ (hface j hj)
  have hi (m : ℕ) : IntegrableOn (fun x ↦ ∑ j ∈ T, F m j x) (openBox a b) :=
    integrable_finsetSum T (fun j hj ↦ (hF j hj).1 m)
  have hlim : Tendsto (fun m ↦ ∑ j ∈ T, ∫ x in openBox a b, F m j x) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum T (fun j hj ↦ (hF j hj).2)
  apply squeeze_zero (fun _ ↦ integral_nonneg (fun _ ↦ abs_nonneg _)) _ hlim
  intro m
  rw [← integral_finsetSum T (fun j hj ↦ (hF j hj).1 m)]
  apply le_trans _ (setIntegral_mono_set (hi m)
    (Eventually.of_forall fun x ↦ Finset.sum_nonneg (fun j _ ↦ abs_nonneg _)) (Eventually.of_forall hsub))
  apply integral_mono_of_nonneg (Eventually.of_forall fun x ↦ abs_nonneg _) ((hi m).mono_set hsub)
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  have hbox := hsub hx
  have hcc : x ∈ Icc a b := ⟨fun i ↦ (hbox i trivial).1.le, fun i ↦ (hbox i trivial).2.le⟩
  have hd (j : ι) (hj : j ∈ T) : DifferentiableAt ℝ (logCut m (S j) (g j)) x := by
    have hh : ContDiffAt ℝ 1 (sectorLog (S j) (g j)) x :=
      (hg j hj x hcc).add (ContDiffAt.sum fun i hi ↦
        (Real.contDiffAt_log.mpr (show 0 < x i from ha j hj i hi ▸ (hbox i trivial).1).ne').comp x
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt))
    exact (Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.add hh)).differentiableAt one_ne_zero
  rw [normalFlux_finsetProd T _ β hd]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ <;> intro l _
  · exact abs_nonneg _
  · exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).le.trans (Real.smoothTransition.le_one _)

private theorem cutoff_error_at_point {Φ : Coord (n+1) → Coord (n+1)}
    {A B : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    {χ ψ : Coord (n+1) → ℝ} {x : Coord (n+1)} (hΦ : ContDiffAt ℝ ∞ Φ x)
    (hA : DifferentiableAt ℝ A (Φ x)) (hχ : DifferentiableAt ℝ χ (Φ x))
    (hclosed : extDeriv A (Φ x) = 0) (hB : B x = pullForm Φ A x)
    (hψ : fderiv ℝ ψ x = fderiv ℝ (χ ∘ Φ) x) :
    pullForm Φ (extDeriv (fun y ↦ χ y • A y)) x coordinateFrame = normalFlux ψ (normalCoefficients B) x := by
  let P := Coord (n+1)
  have hcomp := ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM
    (𝕜 := ℝ) (ι := Fin n) (G := ℝ) (univ : Set (P →L[ℝ] P))
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ Φ) x := hΦ.fderiv_right (by simp)
  have hp : DifferentiableAt ℝ (pullForm Φ A) x :=
    ((hcomp.contDiff (n := ∞)).contDiffAt.differentiableAt (by simp) |>.comp x (hD.differentiableAt (by simp))).clm_apply
      (hA.comp x (hΦ.differentiableAt (by simp)))
  have he := cutoff_error_pullback hΦ hA hχ hclosed (B := pullForm Φ A) Filter.EventuallyEq.rfl hp
    (ψ := χ ∘ Φ) Filter.EventuallyEq.rfl
  exact he.trans (by simp only [normalFlux, normalCoefficients, hψ, hB])

/-- Change variables only on the measurable portion of an injective chart
where the extended form and the differential of the cutoff match the original
data. Bounds for the radial faces of the enclosing box imply convergence. -/
theorem cutoff_error_on_subimage {ι : Type*} [DecidableEq ι] (T : Finset ι) (S : ι → Finset (Fin (n+1)))
    {a b : Coord (n+1)} (ha : ∀ j ∈ T, ∀ i ∈ S j, a i = 0)
    (g : ι → Coord (n+1) → ℝ) (hg : ∀ j ∈ T, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (g j) x)
    {s : Set (Coord (n+1))} (hs : MeasurableSet s) (hsub : s ⊆ openBox a b)
    (Φ : Coord (n+1) → Coord (n+1)) (hΦ : ∀ x ∈ s, ContDiffAt ℝ ∞ Φ x) (hinj : InjOn Φ s)
    {A B : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    (hA : ∀ x ∈ s, DifferentiableAt ℝ A (Φ x) ∧ extDeriv A (Φ x) = 0)
    (hB : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 B x) (heB : EqOn B (pullForm Φ A) s)
    (hface : ∀ j ∈ T, ∀ i ∈ S j, ∀ x ∈ Icc a b, x i = 0 → normalCoefficients B i x = 0)
    (χ : ℕ → Coord (n+1) → ℝ) (hχ : ∀ m x, x ∈ s → DifferentiableAt ℝ (χ m) (Φ x))
    (heχ : ∀ m x, x ∈ s → fderiv ℝ (fun y ↦ ∏ j ∈ T, logCut m (S j) (g j) y) x = fderiv ℝ (χ m ∘ Φ) x) :
    Tendsto (fun m ↦ ∫ y in Φ '' s, |extDeriv (fun z ↦ χ m z • A z) y coordinateFrame|) atTop (𝓝 0) := by
  have hc (i : Fin (n+1)) : ContDiffOn ℝ 1 (normalCoefficients B i) (Icc a b) :=
    contDiffOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).contDiff.comp_contDiffOn
      (fun x hx ↦ (hB x hx).contDiffWithinAt))
  apply (partial_product_flux_tendsto T S ha g hg hc hface hs hsub).congr
  intro m
  rw [integral_abs_image Φ hs (fun x hx ↦ (hΦ x hx).differentiableAt (by simp)) hinj]
  apply setIntegral_congr_fun hs
  exact fun x hx ↦ congrArg abs (cutoff_error_at_point (hΦ x hx) (hA x hx).1 (hχ m x hx)
    (hA x hx).2 (heB hx) (heχ m x hx)).symm

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
