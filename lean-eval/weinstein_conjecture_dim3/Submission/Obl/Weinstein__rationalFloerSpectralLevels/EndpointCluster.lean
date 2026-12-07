import Submission.Obl.Weinstein__hessianSpectralWindows.SpectralPaths

/-! The half-open positive window can only lose the modes in the limiting kernel. -/

noncomputable section

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Set Metric Module Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem isolating_width {A : V →ₗ[ℝ] V} (b : Resolution A) (hA : A.IsSymmetric) :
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

private theorem isolated_band_eq_ker {A : V →ₗ[ℝ] V} {w : ℝ}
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

/-- An isolating pair of symmetric gaps persists under small bounded changes.
The entire nearby cluster has the limiting kernel dimension. Its nonnegative
part can therefore shrink by at most that dimension. -/
theorem endpoint_window_control {A : V →ₗ[ℝ] V} (b : Resolution A) (hA : A.IsSymmetric) :
    ∃ w δ : ℝ, 0 < w ∧ w ≤ 1 ∧ 0 < δ ∧
      band A (Ico 0 w) = LinearMap.ker A ∧
      finrank ℝ (LinearMap.ker A) ≤ finrank ℝ (band A (Ico 0 1)) ∧
      ∀ (A' : V →ₗ[ℝ] V), A'.IsSymmetric → Resolution A' →
        (∀ v, ‖A' v-A v‖ ≤ δ*‖v‖) →
        Gap A' w ∧ Gap A' (-w) ∧ finrank ℝ (band A' (Ico 0 w)) ≤ finrank ℝ (LinearMap.ker A) := by
  obtain ⟨w,hw,hw₁,hiso⟩ := isolating_width b hA
  have hp := hiso w hw.ne' (abs_of_pos hw).le
  have hn := hiso (-w) (neg_ne_zero.mpr hw.ne') (by rw [abs_neg,abs_of_pos hw])
  have hb (e : ℝ) (he : e ∈ Ico (-w) w) : |e| ≤ w := abs_le.mpr ⟨he.1,he.2.le⟩
  have hc := isolated_band_eq_ker hiso (J := Ico (-w) w) ⟨by linarith,hw⟩ hb
  have hc' := isolated_band_eq_ker hiso (J := Ico 0 w) ⟨le_rfl,hw⟩
    (fun e he => (abs_of_nonneg he.1).trans_le he.2.le)
  obtain ⟨δ,hδ,hp'⟩ := b.gap_stable hA hp
  obtain ⟨η,hη,hn'⟩ := b.gap_stable hA hn
  obtain ⟨τ,hτ,hrank⟩ := b.rank_stable hA (show -w < w by linarith) hn hp
  let d := min δ (min η τ)
  have mono_band (A' : V →ₗ[ℝ] V) {J K : Set ℝ} (h : J ⊆ K) : band A' J ≤ band A' K := by
    apply Submodule.span_mono
    exact fun _ ⟨e,he,hv⟩ => ⟨e,h he,hv⟩
  let := b.finite_band hA (J := Ico 0 1) (fun e he => (abs_of_nonneg he.1).trans_le he.2.le)
  refine ⟨w,d,hw,hw₁,lt_min hδ (lt_min hη hτ),hc',?_,?_⟩
  · rw [← hc']
    exact Submodule.finrank_mono (mono_band A (Ico_subset_Ico_right hw₁))
  · intro A' hA' b' hdiff
    have diff (x : ℝ) (hx : d ≤ x) (v : V) := (hdiff v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hsame := hrank A' hA' b' (diff τ ((min_le_right ..).trans (min_le_right ..)))
    rw [hc] at hsame
    let := b'.finite_band hA' hb
    refine ⟨hp' A' w (diff δ (min_le_left ..)) (by simpa using hδ.le),
      hn' A' (-w) (diff η ((min_le_right ..).trans (min_le_left ..))) (by simpa using hη.le),?_⟩
    rw [hsame]
    exact Submodule.finrank_mono (mono_band A' (Ico_subset_Ico_left (by linarith)))

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
