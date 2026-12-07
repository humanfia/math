import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Defs

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-!
# One-sided averaged limits of functions of bounded variation

A function `g` of bounded variation on a set `S` of full measure in `[a, b]` has averaged
one-sided limits at every interior point `x`. We write `g = p - q` with `p`, `q` monotone on `S`;
a monotone function on `S` has one-sided limits at `x` along `S`, and since `S` has full measure
these limits control the averages of `|g - ℓ|` over `(x, x + r)` and `(x - r, x)`.
No measurability of `g` is needed: the integral bounds hold without integrability.
-/

/-- If `|g - ℓ|` is eventually (as `r → 0⁺`) bounded by any `η > 0` almost everywhere on the
interval between `u r` and `v r = u r + r`, then its averages over these intervals tend to `0`. -/
private theorem tendsto_avg_of_ae_bound {g : ℝ → ℝ} {ℓ : ℝ} (u v : ℝ → ℝ)
    (huv : ∀ r, v r - u r = r)
    (h : ∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᵐ s, s ∈ uIoc (u r) (v r) → |g s - ℓ| ≤ η) :
    Tendsto (fun r => (1 / r) * ∫ s in u r..v r, |g s - ℓ|) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := u r) (b := v r)
    (C := ε / 2) (f := fun s => |g s - ℓ|) (by
      filter_upwards [hr] with s hs hsI
      simpa [Real.norm_eq_abs] using hs hsI)
  rw [huv, abs_of_pos hr0, Real.norm_eq_abs] at hI
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.2 hr0)]
  calc _ ≤ 1 / r * (ε / 2 * r) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- A set of full measure in `[a, b]` meets every nonempty open subinterval. -/
private theorem exists_mem_Ioo_of_null {S : Set ℝ} {a b u v : ℝ}
    (hnull : volume (Icc a b \ S) = 0) (hau : a ≤ u) (hvb : v ≤ b) (huv : u < v) :
    ∃ s ∈ S, u < s ∧ s < v := by
  by_contra h
  push Not at h
  have hsub : Ioo u v ⊆ Icc a b \ S := fun s hs =>
    ⟨⟨hau.trans hs.1.le, hs.2.le.trans hvb⟩, fun hsS => (h s hsS hs.1).not_gt hs.2⟩
  have h0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- Almost every point of `[a, b]` lies in a set of full measure in `[a, b]`. -/
private theorem ae_mem_of_null {S : Set ℝ} {a b : ℝ} (hnull : volume (Icc a b \ S) = 0) :
    ∀ᵐ s ∂volume, s ∈ Icc a b → s ∈ S := by
  rw [ae_iff]
  exact measure_mono_null (fun s hs => not_imp.1 hs) hnull

/-- A function monotone on `S` and bounded below there near `x` (by a point `c ≤ x` of `S`) has
a limit at `x` from the right along `S`. -/
private theorem tendsto_right_of_monotoneOn {p : ℝ → ℝ} {S : Set ℝ} {x c : ℝ}
    (hp : MonotoneOn p S) (hc : c ∈ S) (hcx : c ≤ x) : ∃ ℓ, Tendsto p (𝓝[S ∩ Ioi x] x) (𝓝 ℓ) := by
  rcases (S ∩ Ioi x).eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  have hbdd : BddBelow (p '' (S ∩ Ioi x)) := by
    refine ⟨p c, ?_⟩
    rintro _ ⟨s, ⟨hsS, hxs⟩, rfl⟩
    exact hp hc hsS (hcx.trans (le_of_lt hxs))
  refine ⟨sInf (p '' (S ∩ Ioi x)), tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact hl.trans_le (csInf_le hbdd (mem_image_of_mem _ hs))
  · obtain ⟨_, ⟨z, ⟨hzS, hxz⟩, rfl⟩, hzm⟩ := exists_lt_of_csInf_lt (h.image p) hm
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxz)] with s hs hsz
    exact (hp hs.1 hzS (le_of_lt hsz)).trans_lt hzm

/-- A function monotone on `S` and bounded above there near `x` (by a point `c ≥ x` of `S`) has
a limit at `x` from the left along `S`. -/
private theorem tendsto_left_of_monotoneOn {p : ℝ → ℝ} {S : Set ℝ} {x c : ℝ}
    (hp : MonotoneOn p S) (hc : c ∈ S) (hxc : x ≤ c) : ∃ ℓ, Tendsto p (𝓝[S ∩ Iio x] x) (𝓝 ℓ) := by
  rcases (S ∩ Iio x).eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  have hbdd : BddAbove (p '' (S ∩ Iio x)) := by
    refine ⟨p c, ?_⟩
    rintro _ ⟨s, ⟨hsS, hsx⟩, rfl⟩
    exact hp hsS hc ((le_of_lt hsx).trans hxc)
  refine ⟨sSup (p '' (S ∩ Iio x)), tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩⟩
  · obtain ⟨_, ⟨z, ⟨hzS, hzx⟩, rfl⟩, hlz⟩ := exists_lt_of_lt_csSup (h.image p) hl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hzx)] with s hs hzs
    exact hlz.trans_le (hp hzS hs.1 (le_of_lt hzs))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (le_csSup hbdd (mem_image_of_mem _ hs)).trans_lt hm

/-- A limit from the right along a set of full measure gives an averaged right limit. -/
private theorem rightLim_of_tendsto {g : ℝ → ℝ} {S : Set ℝ} {a b x ℓ : ℝ}
    (hnull : volume (Icc a b \ S) = 0) (hx : x ∈ Ioo a b)
    (hg : Tendsto g (𝓝[S ∩ Ioi x] x) (𝓝 ℓ)) : RightLim g x ℓ := by
  refine tendsto_avg_of_ae_bound (fun _ => x) (fun r => x + r) (fun r => by ring) fun η hη => ?_
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hg.eventually (Metric.closedBall_mem_nhds ℓ hη)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.2 hx.2))] with r hr
  have hr1 : r < δ := hr.2.trans_le (min_le_left _ _)
  have hr2 : r < b - x := hr.2.trans_le (min_le_right _ _)
  filter_upwards [ae_mem_of_null hnull] with s hs hsI
  rw [uIoc_of_le (by linarith [hr.1] : x ≤ x + r)] at hsI
  have hsS : s ∈ S := hs ⟨by linarith [hx.1, hsI.1], by linarith [hsI.2]⟩
  have hd : dist s x < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hsI.1])]
    linarith [hsI.2]
  have h2 := hδg hd ⟨hsS, hsI.1⟩
  rwa [Real.dist_eq] at h2

/-- A limit from the left along a set of full measure gives an averaged left limit. -/
private theorem leftLim_of_tendsto {g : ℝ → ℝ} {S : Set ℝ} {a b x ℓ : ℝ}
    (hnull : volume (Icc a b \ S) = 0) (hx : x ∈ Ioo a b)
    (hg : Tendsto g (𝓝[S ∩ Iio x] x) (𝓝 ℓ)) : LeftLim g x ℓ := by
  refine tendsto_avg_of_ae_bound (fun r => x - r) (fun _ => x) (fun r => by ring) fun η hη => ?_
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hg.eventually (Metric.closedBall_mem_nhds ℓ hη)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.2 hx.1))] with r hr
  have hr1 : r < δ := hr.2.trans_le (min_le_left _ _)
  have hr2 : r < x - a := hr.2.trans_le (min_le_right _ _)
  filter_upwards [ae_mem_of_null hnull, compl_mem_ae_iff.2 (measure_singleton x)]
    with s hs hsx hsI
  rw [uIoc_of_le (by linarith [hr.1] : x - r ≤ x)] at hsI
  have hsx' : s < x := lt_of_le_of_ne hsI.2 hsx
  have hsS : s ∈ S := hs ⟨by linarith [hsI.1], by linarith [hx.2]⟩
  have hd : dist s x < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [hsI.1]
  have h2 := hδg hd ⟨hsS, hsx'⟩
  rwa [Real.dist_eq] at h2

/-- A function of bounded variation on a set of full measure in `[a, b]` has an averaged right
limit at every interior point. (The hypothesis `hS` is not needed.) -/
theorem exists_rightLim_of_bv {g : ℝ → ℝ} {S : Set ℝ} {a b x : ℝ}
    (hS : S ⊆ Icc a b) (hnull : volume (Icc a b \ S) = 0) (hbv : eVariationOn g S ≠ ∞)
    (hx : x ∈ Ioo a b) : ∃ ℓ, RightLim g x ℓ := by
  obtain ⟨p, q, hp, hq, rfl⟩ :=
    (BoundedVariationOn.locallyBoundedVariationOn hbv).exists_monotoneOn_sub_monotoneOn
  obtain ⟨c, hcS, -, hcx⟩ := exists_mem_Ioo_of_null hnull le_rfl hx.2.le hx.1
  obtain ⟨ℓp, hℓp⟩ := tendsto_right_of_monotoneOn hp hcS hcx.le
  obtain ⟨ℓq, hℓq⟩ := tendsto_right_of_monotoneOn hq hcS hcx.le
  exact ⟨ℓp - ℓq, rightLim_of_tendsto hnull hx (hℓp.sub hℓq)⟩

/-- A function of bounded variation on a set of full measure in `[a, b]` has an averaged left
limit at every interior point. (The hypothesis `hS` is not needed.) -/
theorem exists_leftLim_of_bv {g : ℝ → ℝ} {S : Set ℝ} {a b x : ℝ}
    (hS : S ⊆ Icc a b) (hnull : volume (Icc a b \ S) = 0) (hbv : eVariationOn g S ≠ ∞)
    (hx : x ∈ Ioo a b) : ∃ ℓ, LeftLim g x ℓ := by
  obtain ⟨p, q, hp, hq, rfl⟩ :=
    (BoundedVariationOn.locallyBoundedVariationOn hbv).exists_monotoneOn_sub_monotoneOn
  obtain ⟨c, hcS, hxc, -⟩ := exists_mem_Ioo_of_null hnull hx.1.le le_rfl hx.2
  obtain ⟨ℓp, hℓp⟩ := tendsto_left_of_monotoneOn hp hcS hxc.le
  obtain ⟨ℓq, hℓq⟩ := tendsto_left_of_monotoneOn hq hcS hxc.le
  exact ⟨ℓp - ℓq, leftLim_of_tendsto hnull hx (hℓp.sub hℓq)⟩

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
