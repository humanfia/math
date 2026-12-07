-- Adapted from this LOT tree, o058/x0147 at 8dc74d5, RelativeCut.lean.
-- The two isolating-band lemmas are adapted from this LOT tree, o028/x0135, EndpointCluster.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.SpectralPaths

/-! The half-open positive window can only lose the modes in the limiting kernel. -/

noncomputable section

namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Set Metric Module Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem isolating_width {A : V →ₗ[ℝ] V} (b : Resolution A) (hA : A.IsSymmetric) :
    ∃ w > (0:ℝ), w ≤ 1 ∧ ∀ e, e ≠ 0 → |e| ≤ w → Gap A e := by
  let S := ((fun i => |b.value i|) '' {i | |b.value i| ≤ 1}) \ {0}
  have hf : S.Finite := ((b.finite 1).image _).sdiff
  have hn : Sᶜ ∈ 𝓝 (0:ℝ) := hf.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hn
  let w := min (1:ℝ) (δ/2)
  have hw : 0 < w := lt_min zero_lt_one (half_pos hδ)
  refine ⟨w,hw,min_le_left ..,?_⟩
  intro e he hsmall
  apply b.gap_of_value_ne hA
  intro i hi
  have h₁ : |e| ∈ S := ⟨⟨i,(congrArg abs hi).le.trans (hsmall.trans (min_le_left ..)), congrArg abs hi⟩,abs_ne_zero.mpr he⟩
  have hδ' := hsmall.trans (min_le_right 1 (δ/2))
  exact hsub (by rw [mem_ball,Real.dist_eq,sub_zero,abs_abs]; linarith) h₁

theorem isolated_band_eq_ker {A : V →ₗ[ℝ] V} {w : ℝ}
    (hg : ∀ e, e ≠ 0 → |e| ≤ w → Gap A e) {J : Set ℝ} (hz : 0 ∈ J)
    (hJ : ∀ e ∈ J, |e| ≤ w) : band A J = LinearMap.ker A := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨e,he,hv⟩
    by_cases h : e = 0
    · simpa [h] using hv
    · rw [hg e h (hJ e he) v hv]
      exact Submodule.zero_mem _
  · intro v hv
    exact Submodule.subset_span ⟨0,hz,by simpa using (LinearMap.mem_ker.mp hv)⟩

/-- A gap persists under sufficiently small perturbations relative to the
graph norm on the common smooth domain. -/
theorem gap_stable_graph {A : V →ₗ[ℝ] V} (b : Resolution A) (hA : A.IsSymmetric)
    {e : ℝ} (hg : Gap A e) : ∃ δ > (0:ℝ), ∀ B : V →ₗ[ℝ] V,
      (∀ v, ‖B v - A v‖ ≤ δ * (‖v‖ + ‖A v‖)) → Gap B e := by
  obtain ⟨η,hη,lower⟩ := b.gap_lower hA hg
  let δ := min (1/2 : ℝ) (η/(4*(1+|e|)))
  have hpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have half : δ ≤ 1/2 := min_le_left .. 
  have small : δ * (1+|e|) ≤ η/4 := by
    have := (le_div_iff₀ (show 0 < 4*(1+|e|) by positivity)).mp
      (min_le_right (1/2:ℝ) (η/(4*(1+|e|))))
    dsimp only [δ]
    linarith
  refine ⟨δ,hpos,?_⟩
  intro B hd v hv
  by_contra hn
  let D := ‖A v - e • v‖
  have av : ‖A v‖ ≤ D + |e| * ‖v‖ := by
    simpa only [sub_add_cancel,norm_smul,Real.norm_eq_abs,D] using norm_add_le (A v-e•v) (e•v)
  have upper := hd v
  rw [hv,norm_sub_rev] at upper
  change D ≤ δ * (‖v‖+‖A v‖) at upper
  have s₁ := mul_le_mul_of_nonneg_left av hpos.le
  have s₂ := mul_le_mul_of_nonneg_right half (show 0 ≤ D from norm_nonneg _)
  have s₃ := mul_le_mul_of_nonneg_right small (norm_nonneg v)
  have lo : η * ‖v‖ ≤ D := lower v
  nlinarith only [lo,upper,s₁,s₂,s₃,mul_pos hη (norm_pos_iff.mpr hn)]

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
