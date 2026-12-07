-- Adapted from this LOT tree, o008/x0023 at cdadef8, HessianEnergy.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianCommutator

/-! # Energy estimates for the extended monopole Hessian -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.ReebFlow Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_finite)
open ContactSpinConnection
open Set MeasureTheory
open scoped Manifold ContDiff

private abbrev coeffMap : Variation →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.fst ℝ _ _
private abbrev spinMap : Variation →L[ℝ] Spinor :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
private abbrev gaugeMap : Variation →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Physical scalar product on variations. -/
def pair : Variation →L[ℝ] Variation →L[ℝ] ℝ :=
  let p := ContinuousLinearMap.mul ℝ ℝ
  (∑ i : Fin 3, p.bilinearComp ((ContinuousLinearMap.proj i).comp coeffMap)
    ((ContinuousLinearMap.proj i).comp coeffMap)) +
  spinPair.bilinearComp spinMap spinMap + p.bilinearComp gaugeMap gaugeMap

theorem pair_value (v w : Variation) : pair v w = variationPair v w := by
  simp [pair, variationPair, spinPair_value, coeffMap, spinMap, gaugeMap]

theorem pair_comm (v w : Variation) : pair v w = pair w v := by
  simp only [pair_value, variationPair, ← spinPair_value, spinPair_comm v.2.1 w.2.1,
    mul_comm (v.2.2) (w.2.2)]
  simp_rw [mul_comm (v.1 _) (w.1 _)]

theorem pair_nonneg (v : Variation) : 0 ≤ pair v v := by
  rw [pair_value, variationPair, ← spinPair_value]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (spinPair_nonneg _))
    (mul_self_nonneg _)

theorem norm_sq_le_pair (v : Variation) : ‖v‖^2 ≤ pair v v := by
  rw [pair_value]
  exact norm_sq_le_variationPair v

theorem pair_eq_zero (v : Variation) : pair v v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hn := (norm_sq_le_pair v).trans_eq h
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (hn.antisymm (sq_nonneg _)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The first-order operator at a zero spinor and a prescribed connection. -/
def diagonal (f : Frame I M) (B : M → Fin 3 → ℝ) (v : M → Variation) (x : M) : Variation :=
  (fun j => f.curl (fun y => (v y).1) x j - f.deriv j (fun y => (v y).2.2) x,
   f.dirac B (fun y => (v y).2.1) x, f.divergence (fun y => (v y).1) x)

omit [IsManifold I ∞ M] in
private theorem coord_smooth {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => (v x).1 j) :=
  (((ContinuousLinearMap.proj j).comp coeffMap : Variation →L[ℝ] ℝ).contDiff.contMDiff).comp hv

omit [IsManifold I ∞ M] in
private theorem spin_smooth {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => (v x).2.1) := spinMap.contDiff.contMDiff.comp hv

omit [IsManifold I ∞ M] in
private theorem gauge_smooth {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => (v x).2.2) := gaugeMap.contDiff.contMDiff.comp hv

variable [FiniteDimensional ℝ E]

theorem smooth_curl_coefficients (f : Frame I M) {b : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => f.curl b x j) := by
  rw [← components_oneFormOfComponents f b hb]
  exact ChartAxes.smooth_curl f _ j

theorem diagonal_smooth (f : Frame I M) {B : M → Fin 3 → ℝ}
    (hB : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => B x j)) {v : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) : ContMDiff I 𝓘(ℝ,Variation) ∞ (diagonal f B v) := by
  apply ContMDiff.prodMk_space
  · apply contMDiff_pi_module_iff.mpr
    intro j
    exact (smooth_curl_coefficients f (coord_smooth hv) j).sub (frame_deriv_smooth f (gauge_smooth hv) j)
  · exact (dirac_smooth f hB (spin_smooth hv)).prodMk_space (smooth_frame_divergence f (coord_smooth hv))


theorem pair_bound (v w : Variation) : |pair v w| ≤ ‖pair‖ * ‖v‖ * ‖w‖ :=
  ((pair v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (pair.le_opNorm v) (norm_nonneg _))

/-- Exact bound of the normalized spin coupling in the physical quadratic form. -/
theorem mass_pair_bound {s : Spinor} (hs : realPair s s = 1) (v : Variation) :
    |pair v (hessianPotential 0 s v)| ≤ pair v v := by
  let w := hessianPotential 0 s v
  have hw : pair w w = pair v v := by
    simp only [w, pair_value, hessian_spinor_mass_pair, hs, one_mul]
  have h₁ := pair_nonneg (v+w)
  have h₂ := pair_nonneg (v-w)
  simp only [map_add, map_sub, add_apply, sub_apply, pair_comm w v, hw] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem potential_smooth : ContDiff ℝ ∞ (fun p : ((Fin 3 → ℝ) × Spinor) × Variation =>
    hessianPotential p.1.1 p.1.2 p.2) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (cliff j) := by
    rw [show cliff j = fun s => cliffL j s from funext fun s => (cliffL_apply j s).symm]
    exact ((cliffL j).restrictScalars ℝ).contDiff
  have hp : ContDiff ℝ ∞ (fun p : Spinor × Spinor => realPair p.1 p.2) := by
    simp only [← spinPair_value]
    exact spinPair.isBoundedBilinearMap.contDiff
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hcj : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hco : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  unfold hessianPotential realPair
  fun_prop

theorem potential_rescale_add (b : Fin 3 → ℝ) (s : Spinor) (v : Variation) (t k : ℝ) :
    t • hessianPotential b (k • s) v =
      t • hessianPotential b 0 v + (t*k) • hessianPotential 0 s v := by
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianPotential, realPair, cliff, Complex.add_re, Complex.mul_re,
      Complex.mul_im, smul_eq_mul] <;> ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;>
        norm_num [hessianPotential, Fin.sum_univ_three, realPair, cliff, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
    · norm_num [hessianPotential,realPair,Complex.add_re,Complex.mul_re,Complex.mul_im,smul_eq_mul]
      ring

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [FiniteDimensional ℝ E] in
theorem hessian_split (r : ℝ) (u : Configuration I M) (t : ℝ) (v : M → Variation) (x : M) :
    hessian g r u t v x =
      diagonal g.frame (fun _ _ => 0) v x +
      t • hessianPotential (g.frame.components u.potential x) 0 (v x) +
      (t*Real.sqrt (2*r)) • hessianPotential 0 (u.spinor x) (v x) := by
  rw [hessian_affine_path, potential_rescale_add]
  have hzero : hessian g r u 0 v x = diagonal g.frame (fun _ _ => 0) v x := by
    have hcl (j : Fin 3) : cliff j 0 = 0 := (cliffL_apply j 0).symm.trans ((cliffL j).map_zero)
    simp [hessian, diagonal, hcl, realPair]
  rw [hzero, add_assoc]

omit [MeasurableSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem potential_on_fields {b : M → Fin 3 → ℝ} {s : M → Spinor} {v : M → Variation}
    (hb : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ b) (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s)
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => hessianPotential (b x) (s x) (v x)) := by
  let F (p : ((Fin 3 → ℝ) × Spinor) × Variation) := hessianPotential p.1.1 p.1.2 p.2
  have hF : ContMDiff 𝓘(ℝ,((Fin 3 → ℝ) × Spinor) × Variation) 𝓘(ℝ,Variation) ∞ F :=
    potential_smooth.contMDiff
  let G (x : M) := ((b x,s x),v x)
  have hG : ContMDiff I 𝓘(ℝ,((Fin 3 → ℝ) × Spinor) × Variation) ∞ G := (hb.prodMk_space hs).prodMk_space hv
  change ContMDiff I 𝓘(ℝ,Variation) ∞ (F ∘ G)
  exact hF.comp hG

theorem hessian_smooth {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r t : ℝ) {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (hessian g r u t v) := by
  have hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (g.frame.components u.potential) :=
    contMDiff_pi_module_iff.mpr fun j => contMDiff_oneForm_apply u.potential (g.frame.vec j)
  have scale {w : M → Variation} (k : ℝ) (hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w) :
      ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => k • w x) :=
    (k • ContinuousLinearMap.id ℝ Variation).contDiff.contMDiff.comp hw
  have A₀ : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun _ : M => (0 : Spinor)) := contMDiff_const
  have B₀ : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (fun _ : M => (0 : Fin 3 → ℝ)) := contMDiff_const
  rw [funext (hessian_split g r u t v)]
  apply ContMDiff.add
  · apply ContMDiff.add (diagonal_smooth g.frame (fun _ => contMDiff_const) hv)
    exact scale t (potential_on_fields hb A₀ hv)
  · exact scale _ (potential_on_fields B₀ hu hv)

omit [MeasurableSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mass_smooth {s : M → Spinor} {v : M → Variation} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s)
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => hessianPotential 0 (s x) (v x)) := by
  have B₀ : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (fun _ : M => (0 : Fin 3 → ℝ)) := contMDiff_const
  exact potential_on_fields B₀ hs hv

end Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy
