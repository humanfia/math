import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.CoordinateSegment

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateLength

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Competitor

noncomputable def mapLinear {U : Set E} {V : Set F} {x y : E}
    (C : Competitor U x y) (e : E ≃L[ℝ] F) (he : MapsTo e U V) :
    Competitor V (e x) (e y) where
  curve t := e (C.curve t)
  a := C.a
  b := C.b
  ordered := C.ordered
  smooth := e.contDiff.comp_contDiffOn C.smooth
  image := fun _ ht => he (C.image ht)
  initial := congrArg e C.initial
  terminal := congrArg e C.terminal

theorem length_mapLinear {U : Set E} {V : Set F} {x y : E}
    (C : Competitor U x y) (e : E ≃L[ℝ] F) (he : MapsTo e U V)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (k : F → F →L[ℝ] F →L[ℝ] ℝ)
    (hmetric : ∀ z ∈ U, ∀ v, k (e z) (e v) (e v) = g z v v) :
    (C.mapLinear e he).length k = C.length g := by
  apply intervalIntegral.integral_congr_Ioo_of_le C.ordered
  intro t ht
  have hd : DifferentiableAt ℝ C.curve t :=
    (C.smooth.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
  have hder : deriv (fun r => e (C.curve r)) t = e (deriv C.curve t) :=
    (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  change Real.sqrt (k (e (C.curve t)) (deriv (fun r => e (C.curve r)) t)
    (deriv (fun r => e (C.curve r)) t)) = _
  rw [hder, hmetric (C.curve t) (C.image ⟨ht.1.le, ht.2.le⟩)]

end Competitor

/-- Linear changes of coordinates preserve the defining length comparisons of segments. -/
theorem IsSegment.mapLinear {U : Set E} {V : Set F} {γ : ℝ → E} {L : ℝ}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {k : F → F →L[ℝ] F →L[ℝ] ℝ}
    (H : IsSegment g U γ L) (e : E ≃L[ℝ] F)
    (he : MapsTo e U V) (he' : MapsTo e.symm V U)
    (hmetric : ∀ z ∈ U, ∀ v, k (e z) (e v) (e v) = g z v v) :
    IsSegment k V (fun t => e (γ t)) L := by
  constructor
  · exact e.continuous.comp_continuousOn H.continuous
  · intro s t hs hst ht C
    let D : Competitor U (γ s) (γ t) :=
      { C.mapLinear e.symm he' with
        initial := by simp only [Competitor.mapLinear, C.initial,
          ContinuousLinearEquiv.symm_apply_apply]
        terminal := by simp only [Competitor.mapLinear, C.terminal,
          ContinuousLinearEquiv.symm_apply_apply] }
    have hD : D.length g = C.length k := by
      apply C.length_mapLinear e.symm he' k g
      intro z hz v
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (hmetric (e.symm z) (he' hz) (e.symm v)).symm
    rw [← hD]
    exact H.lower s t hs hst ht D
  · intro s t hs hst ht δ hδ
    obtain ⟨C, hC⟩ := H.upper s t hs hst ht δ hδ
    refine ⟨C.mapLinear e he, ?_⟩
    rw [C.length_mapLinear e he g k hmetric]
    exact hC

end CoordinateLength
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
