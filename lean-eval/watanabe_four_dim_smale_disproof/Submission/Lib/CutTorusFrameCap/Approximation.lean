import Mathlib
import Submission.Lib.MeridianLinks.SmoothMeridianWord

/-! Smooth approximation on a cylinder preserving prescribed zero values.
Adapted from: here:o003
-/

open scoped Manifold ContDiff
open Topology
open Submission.Lib.MeridianLinks.PlaneMeridians
open private descend descend_lap from Submission.Lib.MeridianLinks.SmoothMeridianWord
namespace Submission.Lib.CutTorusFrameCap

noncomputable section

private def windingPoint (t : ℝ) : Circle := AddCircle.homeomorphCircle (T:=1) one_ne_zero (t : AddCircle (1 : ℝ))
private theorem smooth_windingPoint : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ windingPoint := by
  rw [show windingPoint = fun t : ℝ ↦ Circle.exp (2 * Real.pi / 1 * t) from
    funext fun t ↦ (AddCircle.homeomorphCircle_apply _ _).trans (AddCircle.toCircle_apply_mk _)]
  exact contMDiff_circleExp.comp (contMDiff_const.mul contMDiff_id)
private theorem periodic_windingPoint : Function.Periodic windingPoint 1 := by
  intro t
  simp [windingPoint]
open scoped unitInterval
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Approximate a continuous cylinder field by a smooth periodic field while preserving its zero set. -/
theorem approximate_periodic {F : I × (I × E) → V} (hc : Continuous F)
    (hF : ∀ s x, F (s,0,x) = 0 ∧ F (s,1,x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (ℝ × ℝ) × E → V, ContDiff ℝ ∞ f ∧
      (∀ s x, Function.Periodic (fun t ↦ f ((s,t),x)) 1) ∧
      (∀ (s t : I) x, dist (f ((s,t),x)) (F (s,t,x)) < ε) ∧
      ∀ (s t : I) x, F (s,t,x) = 0 → f ((s,t),x) = 0 := by
  let γ : Path (0 : C(I × E,V)) 0 := {
    toFun t := ⟨fun z ↦ F (z.1,t,z.2), hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
    continuous_toFun := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact hc.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
    source' := ContinuousMap.ext fun z ↦ (hF _ _).1
    target' := ContinuousMap.ext fun z ↦ (hF _ _).2 }
  let Z := ℝ × (Circle × E)
  let J := (𝓘(ℝ,ℝ)).prod ((𝓡 1).prod (𝓘(ℝ,E)))
  let A (z : Z) := descend γ z.2.1 (Set.projIcc 0 1 zero_le_one z.1,z.2.2)
  have hA : Continuous A := continuous_eval.comp
    (((descend γ).continuous.comp continuous_snd.fst).prodMk
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd.snd))
  obtain ⟨g,hg,hs⟩ := hA.exists_contMDiff_approx J ⊤
    (continuous_const (y := ε)) (fun _ ↦ hε)
  let Q (z : (ℝ×ℝ)×E) : Z := (z.1.1, windingPoint z.1.2, z.2)
  have hQ : ContMDiff 𝓘(ℝ,(ℝ×ℝ)×E) J ∞ Q :=
    (contDiff_fst.comp contDiff_fst).contMDiff.prodMk
      ((smooth_windingPoint.comp (contDiff_snd.comp contDiff_fst).contMDiff).prodMk contDiff_snd.contMDiff)
  have hval (s t : I) (x : E) : A (Q ((s,t),x)) = F (s,t,x) := by
    change descend γ (lap t) (Set.projIcc _ _ _ s, x) = _
    rw [descend_lap, Set.projIcc_val]
    rfl
  refine ⟨g ∘ Q, (g.contMDiff.comp hQ).contDiff, ?_, ?_, ?_⟩
  · intro s x t
    exact congrArg (fun c ↦ g (s,c,x)) (periodic_windingPoint t)
  · intro s t x
    change dist (g (Q ((s,t),x))) (F (s,t,x)) < ε
    rw [← hval s t x]
    exact hg _
  · intro s t x h
    exact not_not.mp (fun hne ↦ hs hne ((hval s t x).trans h))
end

end Submission.Lib.CutTorusFrameCap
