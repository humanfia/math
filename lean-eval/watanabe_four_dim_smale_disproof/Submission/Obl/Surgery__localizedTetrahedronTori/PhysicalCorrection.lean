import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalPolar
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive
import Submission.Obl.Configuration__existsClutchingPropagator

/-! Exact corrections on the input of the actual four-site map. The
pullback formula retains all parameter components, both at a seam and
on a labelled chamber in different switch coordinates. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
open PairMapPolar PhysicalSurgerySystem Set Filter Topology Function
open Submission.Lib TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__existsClutchingPropagator (pull_add pull_eq_of_value)
open scoped ContDiff

noncomputable section

abbrev Potential := Prism.Form PairChart 2
variable {S : PhysicalSurgerySystem.System} (F : Selection S) (a b : Bool) (A : Potential)

def corrected := patched (F.physicalPair a b) (extDeriv A)

theorem interior_corrected {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    interior (F.corrected a b A) z = pull (gap (F.physicalPair a b)) DiskAngular.normalizedAngular z + extDeriv A z :=
  interior_patched (F.smooth_physicalPair a b) (fun _ _ ↦ rfl) (fun w hw ↦ F.physical_distinct a b w.1 hw) _ hn

theorem smooth_corrected {z : PolarChart} (hu : z.2.2.2 ≠ 0) (hA : ContDiffAt ℝ ∞ A (down z)) :
    ContDiffAt ℝ ∞ (F.corrected a b A) z :=
  smooth_patched (F.smooth_physicalPair a b) _ (vector_nonzero (F.smooth_physicalPair a b) (fun _ _ ↦ rfl)
    (fun w hw ↦ F.physical_distinct a b w.1 hw) (F.frame_bijective a b _ _).1 hu)
    (IntervalPrimitive.smooth_d hA)

private theorem derivative_zero {A : Potential} {z : PairChart} (h : A =ᶠ[𝓝 z] 0) : extDeriv A z = 0 := by
  rw [h.extDeriv_eq]
  simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]

theorem collision_corrected {z : PairChart} (hu : z.2.2 ≠ 0) (hA : A =ᶠ[𝓝 (z.1,z.2.1,z.2.1)] 0) :
    pull boundary (F.corrected a b A) z = pull (fun w : PairChart ↦ F.frame a b (w.1,w.2.1) w.2.2)
      DiskAngular.normalizedAngular z :=
  collision_patched (F.smooth_physicalPair a b) _ hu (F.frame_bijective a b ..).1 (derivative_zero hA)

theorem closed_corrected {z : PairChart} (hn : z.2.1 ≠ z.2.2) (hA : ContDiffAt ℝ ∞ A z) :
    extDeriv (interior (F.corrected a b A)) z = 0 := by
  have h : interior (F.corrected a b A) =ᶠ[𝓝 z] interior (F.form a b) + extDeriv A := by
    filter_upwards [(isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).mem_nhds hn]
      with w hw
    rw [Pi.add_apply,F.interior_corrected a b A hw,F.interior_form a b hw]
  have hs : ContDiffAt ℝ ∞ (interior (F.form a b)) z :=
    smooth_pullAt (smooth_coordinates hn) (F.smooth_form a b
      (show NormedSpace.normalize (z.2.2 - z.2.1) ≠ 0 from (NormedSpace.normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hn.symm)))
  rw [h.extDeriv_eq,extDeriv_add (hs.differentiableAt (by simp))
    ((IntervalPrimitive.smooth_d hA).differentiableAt (by simp)),F.closed_form a b hn,
    extDeriv_extDeriv_apply hA (by simp),add_zero]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem corrected_trace {u : Y → PairChart} {y : Y} (hu : ContDiffAt ℝ ∞ u y)
    (hn : (u y).2.1 ≠ (u y).2.2) (hA : ContDiffAt ℝ ∞ A (u y)) :
    pull u (interior (F.corrected a b A)) y =
      pull (gap (F.physicalPair a b) ∘ u) DiskAngular.normalizedAngular y + extDeriv (Prism.pull u A) y := by
  have h := F.interior_corrected a b A hn
  have hu' := hu.differentiableAt (by simp)
  have hg := (smooth_gap (F.smooth_physicalPair a b)).differentiable (by simp) (u y)
  rw [pull_eq_of_value u (β := fun w ↦ pull (gap (F.physicalPair a b)) DiskAngular.normalizedAngular w + extDeriv A w) h,
    pull_add,Prism.extDeriv_pull hu hA,chain hu' hg]
  rfl

/-- Two switches, or the two sides of a monodromy, may use different
parametrizations. Equality of their actual pair maps and potential
traces gives equality of the corrected full three-form traces. -/
theorem compare_corrected {G : Selection S} {c d : Bool} (B : Potential)
    {u v : Y → PairChart} {y : Y} (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y)
    (hn : (u y).2.1 ≠ (u y).2.2) (hn' : (v y).2.1 ≠ (v y).2.2)
    (hA : ContDiffAt ℝ ∞ A (u y)) (hB : ContDiffAt ℝ ∞ B (v y))
    (hp : F.physicalPair a b ∘ u =ᶠ[𝓝 y] G.physicalPair c d ∘ v)
    (he : Prism.pull u A =ᶠ[𝓝 y] Prism.pull v B) :
    pull u (interior (F.corrected a b A)) y = pull v (interior (G.corrected c d B)) y := by
  have hg : gap (F.physicalPair a b) ∘ u =ᶠ[𝓝 y] gap (G.physicalPair c d) ∘ v := by
    filter_upwards [hp] with w hw using congrArg (fun p : E × E ↦ p.2-p.1) hw
  exact (F.corrected_trace a b A hu hn hA).trans ((congrArg₂ (· + ·)
    (map_germ hg DiskAngular.normalizedAngular) he.extDeriv_eq).trans
    (G.corrected_trace c d B hv hn' hB).symm)

theorem symmetric_corrected {z : PairChart} (hn : z.2.1 ≠ z.2.2)
    (hA : ContDiff ℝ ∞ A) (he : Prism.pull swap A = A) :
    pull swap (interior (F.corrected a b A)) z = interior (F.corrected a b A) z := by
  have hs : ContDiff ℝ ∞ swap := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  have ht := F.corrected_trace a b A (u := swap) hs.contDiffAt hn.symm hA.contDiffAt
  have hu : pull (gap (F.physicalPair a b) ∘ swap) DiskAngular.normalizedAngular z = interior (F.form a b) z := by
    rw [← chain (hs.differentiable (by simp) z) ((smooth_gap (F.smooth_physicalPair a b)).differentiable (by simp) _),
      ← pull_eq_of_value swap (F.interior_form a b (z := swap z) hn.symm),F.symmetric_form a b hn]
  rw [ht,he,hu,F.interior_form a b hn,F.interior_corrected a b A hn]

theorem exterior_corrected {r : ℝ} (hA : ∀ z : PairChart, r < max ‖z.2.1‖ ‖z.2.2‖ → A =ᶠ[𝓝 z] 0) :
    ∃ R > (1:ℝ), ∀ z : PairChart, z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
    interior (F.corrected a b A) z = pull (FramedTorusCharts.chord (F.farField a b)) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,h⟩ := F.exterior_form a b
  refine ⟨max R r,hR.trans_le (le_max_left ..),fun z hn ho ↦ ?_⟩
  rw [F.interior_corrected a b A hn,derivative_zero (hA _ ((le_max_right ..).trans_lt ho)),add_zero,
    ← F.interior_form a b hn,h z hn ((le_max_left ..).trans_lt ho)]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
