import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.NormalCrossingChart

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function
open scoped Topology ContDiff
variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_kernel_splitting, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SubmersionChart.lean:13-43, lib 73afa41051ce.
/-- Complete a surjection by a continuous projection to its kernel. -/
theorem exists_kernel_splitting (L : H →L[ℝ] F) (hL : Surjective L) :
    ∃ (p : H →L[ℝ] L.ker) (B : H ≃L[ℝ] (L.ker × F)),
      ∀ v, B v = (p v, L v) := by
  obtain ⟨r, hr⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hrv (v : F) : L (r v) = v := congrArg (fun T : F →L[ℝ] F => T v) hr
  let p₀ : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - r.comp L
  have hp₀ (v : H) : p₀ v ∈ L.ker := by
    change L (v - r (L v)) = 0
    rw [map_sub, hrv, sub_self]
  let p : H →L[ℝ] L.ker := p₀.codRestrict L.ker hp₀
  have hinj : Injective (p.prod L) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hLv : L v = 0 := congrArg Prod.snd hv
    have hpv : (p v : H) = 0 := congrArg (fun v : L.ker × F => (v.1 : H)) hv
    simpa [p, p₀, hLv] using hpv
  have hsurj : Surjective (p.prod L) := by
    rintro ⟨k, v⟩
    refine ⟨(k : H) + r v, ?_⟩
    have hLk : L (k : H) = 0 := k.property
    have hval : L ((k : H) + r v) = v := by rw [map_add, hLk, hrv, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (k : H) + r v - r (L ((k : H) + r v)) = k
      rw [hval]
      abel
    · exact hval
  let B := ContinuousLinearEquiv.ofBijective (p.prod L)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨p, B, fun _ => rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_submersion_chart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SubmersionChart.lean:45-65, lib 73afa41051ce.
/-- An inverse-function chart makes a submersion the second coordinate. -/
theorem exists_submersion_chart {f : H → F} {W : Set H} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W) {a : H} (ha : a ∈ W)
    (hsub : Surjective (fderiv ℝ f a)) :
    ∃ (p : H →L[ℝ] (fderiv ℝ f a).ker)
      (e : OpenPartialHomeomorph H ((fderiv ℝ f a).ker × F)),
      a ∈ e.source ∧ e.source ⊆ W ∧ (∀ x, e x = (p x - p a, f x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨p, B, hB⟩ := exists_kernel_splitting (fderiv ℝ f a) hsub
  have hBc : (B : H →L[ℝ] ((fderiv ℝ f a).ker × F)) = p.prod (fderiv ℝ f a) :=
    ContinuousLinearMap.ext hB
  let G : H → ((fderiv ℝ f a).ker × F) := fun x => (p x - p a, f x)
  have hG : ContDiffOn ℝ ∞ G W := (p.contDiff.sub contDiff_const).contDiffOn.prodMk hf
  have hfd : HasFDerivAt f (fderiv ℝ f a) a :=
    ((hf a ha).differentiableWithinAt (by simp)).differentiableAt (hW.mem_nhds ha)
      |>.hasFDerivAt
  have hGd : HasFDerivAt G (B : H →L[ℝ] ((fderiv ℝ f a).ker × F)) a := by
    rw [hBc]
    exact (p.hasFDerivAt.sub_const (p a)).prodMk hfd
  obtain ⟨e, hae, heW, he, hes, hei⟩ := exists_smooth_chart_of_contDiffOn hW hG ha hGd
  exact ⟨p, e, hae, heW, he, hes, hei⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
