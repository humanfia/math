import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.CrossingAssembly
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.DiskSign
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.JointInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingImages
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingSheet
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.NormalCrossingChart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairNeighborhood
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairSubmersion

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter Module
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d e : C(Disk, Y)} {S : FiniteNormalSystem q ρ d} {z₀ w₀ z w : Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairNeighborhood.crossingAt, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairEndpoint.lean:17-124, lib 73afa41051ce.
theorem PairNeighborhood.crossingAt {requireEssential : Bool} (R : PairNeighborhood S z₀ w₀)
    (h₀ : d z₀ = d w₀) (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (hd : GoodImmersion q ρ d requireEssential) (he : GoodImmersion q ρ e requireEssential)
    {a : S.Parameter} (hraw : ∀ v, e v = S.perturb a v)
    (ha : a ∈ R.V) (hbad : a ∉ R.sard.B)
    (hp : (z, w) ∈ R.N) (hne : z ≠ w) (heq : e z = e w) : CrossingAt q ρ e z w := by
  let M₁ := R.sard.motion.first
  let M₂ := R.sard.motion.second
  have hap := R.parameter_mem a ha
  have hsource := R.source_mem hp
  have hdomains : (a, e z) ∈ M₁.J.domain ∩ M₂.J.domain := by
    rw [hraw]
    exact R.domain_mem a ha (z, w) hp
  have hdom₂ : (a, e w) ∈ M₂.J.domain := heq ▸ hdomains.2
  have hx : (a, q (e z)) ∈ R.sard.W := by
    rw [hraw]
    exact R.sard_mem a ha (z, w) hp
  let W : Set E := {x | (a, x) ∈ R.sard.W}
  have hW : IsOpen W := R.sard.open_W.preimage (continuous_const.prodMk continuous_id)
  let u₁ : E → ℝ := fun x => M₁.normal (a, x)
  let u₂ : E → ℝ := fun x => M₂.normal (a, x)
  have hu₁ : ContDiffOn ℝ ∞ u₁ W := M₁.contDiffOn_normal.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => (R.sard.subset_W hy).1)
  have hu₂ : ContDiffOn ℝ ∞ u₂ W := M₂.contDiffOn_normal.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => (R.sard.subset_W hy).2)
  have h₁ : u₁ (q (e z)) = 0 := M₁.normal_eq_zero hraw hap.1 hsource.1 hdomains.1
  have h₂ : u₂ (q (e z)) = 0 := by
    rw [heq]
    exact M₂.normal_eq_zero hraw hap.2 hsource.2 hdom₂
  have hD₁ := ((hu₁.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hD₂ := ((hu₂.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  by_cases hz : ‖(z : ℂ)‖ = 1
  · have hρz := (he.2.1 z).mpr hz
    have hw : ‖(w : ℂ)‖ = 1 := (he.2.1 w).mp (heq ▸ hρz)
    have hz₀ : ‖(z₀ : ℂ)‖ = 1 := R.sard.level_kind.resolve_right
      (fun h => h (a, q (e z)) hx hρz)
    have hw₀ : ‖(w₀ : ℂ)‖ = 1 := (hd.2.1 w₀).mp (h₀ ▸ (hd.2.1 z₀).mpr hz₀)
    obtain ⟨s, hs, hside⟩ := exists_disk_side hq.continuous hρ.continuous hd.2.1
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hB₀ : R.sard.motion.boundary (a, q (e z)) = 0 :=
      Prod.ext (Prod.ext hρz h₂) h₁
    have hsub := R.sard.regular_boundary a hbad (q (e z)) hx hB₀
    let L : E →L[ℝ] ((ℝ × ℝ) × ℝ) :=
      ((fderiv ℝ ρ (q (e z))).prod (fderiv ℝ u₂ (q (e z)))).prod (fderiv ℝ u₁ (q (e z)))
    have hDL : fderiv ℝ (fun y => R.sard.motion.boundary (a, y)) (q (e z)) = L :=
      (((hρ.differentiable (by simp) (q (e z))).hasFDerivAt.prodMk hD₂).prodMk hD₁).fderiv
    rw [hDL] at hsub
    have hLinj : Injective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
        (by simp [E, Module.finrank_prod])).mpr hsub
    have htr : Injective (fun v : E =>
        (fderiv ℝ ρ (q (e z)) v, fderiv ℝ u₂ (q (e z)) v, fderiv ℝ u₁ (q (e z)) v)) := by
      intro v t h
      apply hLinj
      change ((fderiv ℝ ρ (q (e z)) v, fderiv ℝ u₂ (q (e z)) v), fderiv ℝ u₁ (q (e z)) v) =
        ((fderiv ℝ ρ (q (e z)) t, fderiv ℝ u₂ (q (e z)) t), fderiv ℝ u₁ (q (e z)) t)
      exact Prod.ext (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h))
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)
    obtain ⟨φ, hxφ, hφW, hcenter, hφ, hφs, hcoords⟩ :=
      exists_normalCrossingChart_boundary hW hu₁ hu₂ hρ hx h₁ h₂ hρz hsne htr
    have him₁ := M₁.boundary_image_germ hraw hap.1 hq.continuous hρ hreg hd.2.1
      hz₀ hsource.1 hz hs hside hdomains.1
    have him₂ := M₂.boundary_image_germ hraw hap.2 hq.continuous hρ hreg hd.2.1
      hw₀ hsource.2 hw hs hside hdom₂
    rw [← heq] at him₂
    obtain ⟨B, hBsub, hB, hzB⟩ := mem_nhds_iff.mp (him₁.and him₂)
    apply crossingAt_of_chart hq he.1 hne heq M₁.C.open_U M₂.C.open_U hsource.1 hsource.2
      R.sard.motion.disjoint (M₁.injective_on hraw hap.1) (M₂.injective_on hraw hap.2)
      ⟨hφ, hφs⟩ hxφ hcenter hB hzB
    · intro hi
      exact False.elim (hi.ne hz)
    · intro _ y hy hyφ
      have hc := hcoords (q y) hyφ
      rw [hc.1, hc.2.1, hc.2.2]
      refine ⟨(hBsub hy).1, (hBsub hy).2, ?_⟩
      simp [hsne]
  · have hzi : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property) hz
    have hwi : ‖(w : ℂ)‖ < 1 := by
      apply lt_of_le_of_ne (by simpa only [Metric.mem_closedBall, dist_zero_right] using w.property)
      intro hw
      exact hz ((he.2.1 z).mp (heq.symm ▸ (he.2.1 w).mpr hw))
    have hP₀ : R.sard.motion.plane (a, q (e z)) = 0 := Prod.ext h₂ h₁
    have hsub := R.sard.regular_plane a hbad (q (e z)) hx hP₀
    have hDP : fderiv ℝ (fun y => R.sard.motion.plane (a, y)) (q (e z)) =
        (fderiv ℝ u₂ (q (e z))).prod (fderiv ℝ u₁ (q (e z))) := (hD₂.prodMk hD₁).fderiv
    rw [hDP] at hsub
    have htr : Surjective (fun v : E => (fderiv ℝ u₁ (q (e z)) v, fderiv ℝ u₂ (q (e z)) v)) := by
      rintro ⟨r, t⟩
      obtain ⟨v, hv⟩ := hsub (t, r)
      exact ⟨v, Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)⟩
    obtain ⟨φ, hxφ, hφW, hcenter, hφ, hφs, hcoords⟩ :=
      exists_normalCrossingChart hW hu₁ hu₂ hx h₁ h₂ htr
    have him₁ := M₁.interior_image_germ hraw hap.1 hq.continuous hd.2.1 hsource.1 hzi hdomains.1
    have him₂ := M₂.interior_image_germ hraw hap.2 hq.continuous hd.2.1 hsource.2 hwi hdom₂
    rw [← heq] at him₂
    obtain ⟨B, hBsub, hB, hzB⟩ := mem_nhds_iff.mp (him₁.and him₂)
    apply crossingAt_of_chart hq he.1 hne heq M₁.C.open_U M₂.C.open_U hsource.1 hsource.2
      R.sard.motion.disjoint (M₁.injective_on hraw hap.1) (M₂.injective_on hraw hap.2)
      ⟨hφ, hφs⟩ hxφ hcenter hB hzB
    · intro _ y hy hyφ
      have hc := hcoords (q y) hyφ
      rw [hc.1, hc.2]
      exact hBsub hy
    · intro hb
      exact False.elim (hz hb)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
