import Mathlib
import Submission.Lib.TetrahedronIntegral

/-!
# Averages of pullbacks of three-forms

The integration variable ranges over a fixed compact ball. Only derivatives
in the other variable enter the differential form.
-/

namespace Submission.Obl.Configuration__existsClutchingPropagator

open Submission.Lib.TetrahedronIntegral MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem smoothTube {f : X × E → F} {x : X} {K : Set E} (hK : IsCompact K)
    (hs : ∀ a ∈ K, ContDiffAt ℝ ∞ f (x,a)) (n : ℕ) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ n f (U ×ˢ K) := by
  let S := {z | ContDiffAt ℝ n f z}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz ↦
    (show ContDiffAt ℝ n f z from hz).eventually (by simp)
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ := generalized_tube_lemma
    (s := {x}) isCompact_singleton hK hS (by
      rintro ⟨y,a⟩ ⟨hy,ha⟩
      obtain rfl : y = x := hy
      exact (contDiffAt_infty.mp (hs a ha)) n)
  exact ⟨U,hU,hx rfl,fun z hz ↦ (show ContDiffAt ℝ n f z from
    hUV ⟨hz.1,hV hz.2⟩).contDiffWithinAt⟩

theorem smoothAt_ballIntegral {f : X × E → F} {x : X} (R : ℝ)
    (hs : ∀ a ∈ closedBall 0 R, ContDiffAt ℝ ∞ f (x,a)) :
    ContDiffAt ℝ ∞ (fun y ↦ ∫ a in closedBall 0 R, f (y,a)) x := by
  apply contDiffAt_infty.mpr
  intro n
  have hK := isCompact_closedBall (0 : E) R
  obtain ⟨U,hU,hx,hf⟩ := smoothTube hK hs n
  exact ((ContDiffOn.parametric_integral (f := fun y a ↦ f (y,a)) hU hK
    Subset.rfl (by simpa [Function.uncurry_def] using hf) hK.measure_lt_top.ne) x hx).contDiffAt (hU.mem_nhds hx)

set_option backward.isDefEq.respectTransparency false in
theorem closed_ballIntegral {f : X × E → X [⋀^Fin 3]→L[ℝ] ℝ} {x : X} (R : ℝ)
    (hs : ∀ a ∈ closedBall 0 R, ContDiffAt ℝ ∞ f (x,a))
    (hd : ∀ a ∈ closedBall 0 R, extDeriv (fun y ↦ f (y,a)) x = 0) :
    extDeriv (fun y ↦ ∫ a in closedBall 0 R, f (y,a)) x = 0 := by
  have hK := isCompact_closedBall (0 : E) R
  obtain ⟨U,hU,hx,hf⟩ := smoothTube hK hs 1
  have h := hasFDerivAt_integral_of_contDiffOn (f := fun y a ↦ f (y,a))
    (μ := volume) (hU.mem_nhds hx) hK hK.measure_lt_top.ne Subset.rfl (by simpa [Function.uncurry_def] using hf)
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 3) ℝ X ℝ
  change L (fderiv ℝ _ x) = 0
  rw [h.fderiv]
  refine (L.integral_comp_comm (𝕜 := ℝ) (Fₗ := X [⋀^Fin 4]→L[ℝ] ℝ) (φ := fun a : E ↦ fderiv ℝ (fun y ↦ f (y,a)) x)
    (μ := volume.restrict (closedBall 0 R)) ?_).symm.trans ?_
  · apply ContinuousOn.integrableOn_compact hK
    have hfu : ContDiffOn ℝ 1 (Function.uncurry fun y a ↦ f (y,a)) (U ×ˢ closedBall 0 R) := by
      simpa [Function.uncurry_def] using hf
    exact (hfu.fderiv_left hU (n := 0)).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun a ha ↦ ⟨hx,ha⟩)
  · apply setIntegral_eq_zero_of_forall_eq_zero
    exact hd

def kernelBump : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩

def kernel : E → ℝ := kernelBump.normed volume

theorem smooth_kernel : ContDiff ℝ ∞ kernel := kernelBump.contDiff_normed

theorem kernel_zero {a : E} (ha : 2 ≤ ‖a‖) : kernel a = 0 := by
  apply Function.notMem_support.mp
  rw [show Function.support kernel = ball 0 2 from kernelBump.support_normed_eq]
  simpa using ha

/-- Weighted average of forms. -/
def average (f : E → ThreeForm X) : ThreeForm X :=
  fun x ↦ ∫ a in closedBall (0 : E) 2, kernel a • f a x

theorem average_eq_integral (f : E → ThreeForm X) (x : X) :
    average f x = ∫ a, kernel a • f a x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  have h : 2 < ‖a‖ := by simpa using ha
  rw [kernel_zero h.le, zero_smul]

theorem average_at_const {f : E → ThreeForm X} {x : X} {v : X [⋀^Fin 3]→L[ℝ] ℝ}
    (hf : ∀ a, f a x = v) : average f x = v := by
  rw [average_eq_integral]
  simp_rw [hf]
  exact kernelBump.integral_normed_smul volume v

theorem smooth_compForm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Z → Y [⋀^Fin 3]→L[ℝ] ℝ} {A : Z → X →L[ℝ] Y} {z : Z}
    (hg : ContDiffAt ℝ ∞ g z) (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun w ↦ (g w).compContinuousLinearMap (A w)) z := by
  have h : ContDiff ℝ ∞
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) :
       (X →L[ℝ] Y) → (Y [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (X [⋀^Fin 3]→L[ℝ] ℝ)) :=
    contDiffOn_univ.mp (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (h.comp_contDiffAt z hA).clm_apply hg

theorem smoothAt_partialPull {f : X × E → Y} {η : ThreeForm Y} {x : X} {a : E}
    (hf : ContDiffAt ℝ ∞ f (x,a)) (hη : ContDiffAt ℝ ∞ η (f (x,a))) :
    ContDiffAt ℝ ∞ (fun z : X × E ↦ pull (fun y ↦ f (y,z.2)) η z.1) (x,a) := by
  have hD : ContDiffAt ℝ ∞ (fun z : X × E ↦ fderiv ℝ (fun y ↦ f (y,z.2)) z.1) (x,a) := by
    refine ContDiffAt.fderiv (n := ∞) (f := fun (z : X × E) y ↦ f (y,z.2)) ?_ contDiffAt_fst (by simp)
    exact hf.comp ((x,a),x) (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  exact smooth_compForm (hη.comp (x,a) hf) hD

theorem smoothAt_averagePull {f : X × E → Y} {η : ThreeForm Y} {x : X}
    (hf : ∀ a : E, ContDiffAt ℝ ∞ f (x,a))
    (hη : ∀ a : E, ContDiffAt ℝ ∞ η (f (x,a))) :
    ContDiffAt ℝ ∞ (average fun a ↦ pull (fun y ↦ f (y,a)) η) x := by
  apply smoothAt_ballIntegral (f := fun z : X × E ↦ kernel z.2 • pull (fun y ↦ f (y,z.2)) η z.1) 2
  exact fun a _ ↦ (smooth_kernel.comp contDiff_snd).contDiffAt.smul (smoothAt_partialPull (hf a) (hη a))

theorem closed_averagePull {f : X × E → Y} {η : ThreeForm Y} {x : X}
    (hf : ∀ a : E, ContDiffAt ℝ ∞ f (x,a))
    (hη : ∀ a : E, ContDiffAt ℝ ∞ η (f (x,a)))
    (hd : ∀ a : E, extDeriv η (f (x,a)) = 0) :
    extDeriv (average fun a ↦ pull (fun y ↦ f (y,a)) η) x = 0 := by
  apply closed_ballIntegral (f := fun z : X × E ↦ kernel z.2 • pull (fun y ↦ f (y,z.2)) η z.1) 2
  · exact fun a _ ↦ (smooth_kernel.comp contDiff_snd).contDiffAt.smul (smoothAt_partialPull (hf a) (hη a))
  · intro a _
    change extDeriv (fun y ↦ kernel a • pull (fun w ↦ f (w,a)) η y) x = 0
    refine (extDeriv_fun_smul (x := x) (kernel a) (pull (fun w ↦ f (w,a)) η)).trans ?_
    change _ • extDeriv (fun y ↦ (η (f (y,a))).compContinuousLinearMap _) x = 0
    rw [extDeriv_pullback (f := fun w ↦ f (w,a)) (r := ∞) ((hη a).differentiableAt (by simp))
      ((hf a).comp x (contDiffAt_id.prodMk contDiffAt_const)) (by simp), hd]
    ext v
    exact mul_zero _

end
end Submission.Obl.Configuration__existsClutchingPropagator
