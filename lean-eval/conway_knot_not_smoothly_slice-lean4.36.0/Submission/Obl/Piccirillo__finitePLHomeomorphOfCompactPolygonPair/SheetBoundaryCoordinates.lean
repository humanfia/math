import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PlaneLevelCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SheetHeightCoordinates

open Set Function Filter Metric Topology LeanEval.KnotTheory
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section
namespace DiskSheetChart

variable {S : Set R3} (D : DiskSheetChart S)

/-- The orientation of a given smooth boundary level can be read from the
side occupied by the interior of the disk. -/
theorem boundary_factor {x : R3} (hx : x ∈ D.chart.source) (xs : x ∈ S)
    (half : D.allowed = {z | z.re ≤ 0}) {ρ : R3 → ℝ} (sρ : ContDiff ℝ ∞ ρ)
    (reg : fderiv ℝ ρ x ≠ 0) (boundary : ρ x = 0) (side : ∀ y ∈ S, ρ y ≤ 0)
    (level : ∀ y ∈ D.chart.source, ρ y = 0 ↔ (D.chart y).1.re = 0) :
    ∃ k : ℝ, 0 < k ∧ (∀ w : ℂ × ℝ, fderiv ℝ (ρ ∘ D.chart.symm) (D.chart x) w = w.1.re * k) ∧
      ∀ᶠ y in 𝓝 x, ρ y ≤ 0 ↔ (D.chart y).1.re ≤ 0 := by
  let c := D.chart x
  let a := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let v : ℂ × ℝ := (1,0)
  let F := ρ ∘ D.chart.symm
  have tx : c ∈ D.chart.target := D.chart.map_source hx
  have ac : a c = 0 := (level x hx).mp boundary
  have av : a v = 1 := rfl
  have unit : ‖v‖ = 1 := by simp [v,Prod.norm_def]
  have sF : ContDiffAt ℝ ∞ F c := sρ.contDiffAt.comp _ (D.backward.contDiffAt (D.chart.open_target.mem_nhds tx))
  have regF := D.pulled_nonzero hx ((sρ.differentiable (by simp)) x) reg
  have zero : ∀ᶠ u in 𝓝 c, a u = 0 → F u = 0 := by
    filter_upwards [D.chart.open_target.mem_nhds tx] with u hu az
    apply (level _ (D.chart.map_target hu)).mpr
    rwa [D.chart.right_inv hu]
  obtain ⟨nz,sign⟩ := sign_of_coordinate_level a ac av unit sF regF zero
  let k := fderiv ℝ F c v
  let path (t : ℝ) := c - t • v
  have pa (t) : a (path t) = -t := by simp [path,ac,av]
  have pz (t) : (path t).2 = 0 := by
    have hz := ((D.member x hx).mp xs).1
    change c.2 - t * 0 = 0
    simpa [c] using hz
  have pt : Tendsto path (𝓝 0) (𝓝 c) := by
    have h : Continuous path := continuous_const.sub (continuous_id.smul continuous_const)
    simpa [ContinuousAt,path] using h.continuousAt (x := 0)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), path t ∈ D.chart.target ∧ (F (path t) ≤ 0 ↔ a (path t)*k ≤ 0) :=
    pt ((show ∀ᶠ u in 𝓝 c, u ∈ D.chart.target from D.chart.open_target.mem_nhds tx).and sign)
  have positiveTime : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,htT,tsign⟩ := (positiveTime.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have disk : D.chart.symm (path t) ∈ S := by
    apply (D.member _ (D.chart.map_target htT)).mpr
    rw [D.chart.right_inv htT,half]
    exact ⟨pz t, show a (path t) ≤ 0 from (pa t).trans_le (neg_nonpos.mpr (le_of_lt ht))⟩
  have le := tsign.mp (side _ disk)
  rw [pa] at le
  have pos : 0 < k := lt_of_not_ge fun h => (not_lt_of_ge le)
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) (lt_of_le_of_ne h nz))
  refine ⟨k,pos,differential_on_coordinate_plane a ac av (sF.differentiableAt (by simp)) zero,?_⟩
  filter_upwards [D.chart.open_source.mem_nhds hx,D.chart.continuousAt hx sign] with y hy h
  change ρ y ≤ 0 ↔ a (D.chart y) ≤ 0
  change ρ (D.chart.symm (D.chart y)) ≤ 0 ↔ a (D.chart y) * k ≤ 0 at h
  rw [D.chart.left_inv hy] at h
  exact h.trans ⟨fun hb => le_of_not_gt fun hp => (not_lt_of_ge hb) (mul_pos hp pos),
    fun hb => mul_nonpos_of_nonpos_of_nonneg hb pos.le⟩

end DiskSheetChart
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
