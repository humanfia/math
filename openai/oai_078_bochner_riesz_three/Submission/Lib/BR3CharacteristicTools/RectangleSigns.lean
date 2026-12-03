/-
Adapted from: here:o079
Characteristic cone geometry, smooth slice identities, and common-sequence tools.
Written by session x0290 from the supplied Section 6 argument and Mathlib.
-/

import Submission.Lib.BR3CharacteristicTools.Smooth
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Submission.Lib.BR3CharacteristicTools

open Set Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bound on positive increments gives the same bound on a directional
Fréchet derivative at an interior point. -/
theorem fderiv_bounds_of_increment_bounds {S : Set V} {f : V → ℝ} {x v : V} {d : ℝ}
    (hS : S ∈ 𝓝 x) (hf : DifferentiableAt ℝ f x)
    (hinc : ∀ t : ℝ, 0 ≤ t → x + t • v ∈ S →
      0 ≤ f (x + t • v) - f x ∧ f (x + t • v) - f x ≤ d * t) :
    0 ≤ fderiv ℝ f x v ∧ fderiv ℝ f x v ≤ d := by
  have hmap : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ => (f (x + t • v) - f x) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ (f (x + t • v) - f x) / t ∧ (f (x + t • v) - f x) / t ≤ d := by
    filter_upwards [hmap hS, self_mem_nhdsWithin] with t hmem ht
    obtain ⟨hlo, hhi⟩ := hinc t ht.le hmem
    exact ⟨div_nonneg hlo ht.le, (div_le_iff₀ ht).mpr hhi⟩
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hslope (hb.mono fun _ h => h.1),
    le_of_tendsto hslope (hb.mono fun _ h => h.2)⟩

/-- A nonpositive rectangle difference says that increasing another
coordinate can only decrease a partial derivative. -/
theorem fderiv_le_of_nonpositive_rectangles {S : Set V} {f : V → ℝ} {x v w : V}
    {s : ℝ} (_hs : 0 ≤ s) (hx : S ∈ 𝓝 x) (hy : S ∈ 𝓝 (x + s • w))
    (hfx : DifferentiableAt ℝ f x) (hfy : DifferentiableAt ℝ f (x + s • w))
    (hrect : ∀ t : ℝ, 0 ≤ t → x + t • v ∈ S → x + s • w + t • v ∈ S →
      f (x + t • v + s • w) - f (x + t • v) - f (x + s • w) + f x ≤ 0) :
    fderiv ℝ f (x + s • w) v ≤ fderiv ℝ f x v := by
  have hmap (z : V) : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hxlim : Tendsto (fun t : ℝ => (f (x + t • v) - f x) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hfx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hylim : Tendsto (fun t : ℝ => (f (x + s • w + t • v) - f (x + s • w)) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ f (x + s • w) v)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hfy.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto hylim hxlim
  filter_upwards [hmap x hx, hmap (x + s • w) hy, self_mem_nhdsWithin]
    with t hxt hyt ht
  apply div_le_div_of_nonneg_right _ ht.le
  have hr := hrect t ht.le hxt hyt
  have heq : x + s • w + t • v = x + t • v + s • w := by abel
  rw [heq]
  linarith

/-- Rectangle signs imply the sign of the smooth mixed derivative. The
hypothesis is local, so no condition outside the depth domain is needed. -/
theorem mixed_fderiv_nonpos_of_rectangles {S : Set V} {f : V → ℝ} {x v w : V}
    (hx : x ∈ interior S) (hf : Differentiable ℝ f)
    (hdf : DifferentiableAt ℝ (fun z => fderiv ℝ f z v) x)
    (hrect : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      x + t • v ∈ S → x + s • w ∈ S → x + t • v + s • w ∈ S →
      f (x + t • v + s • w) - f (x + t • v) - f (x + s • w) + f x ≤ 0) :
    fderiv ℝ (fun z => fderiv ℝ f z v) x w ≤ 0 := by
  have hmap : Tendsto (fun s : ℝ => x + s • w) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x + s • w) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun s : ℝ =>
      (fderiv ℝ f (x + s • w) v - fderiv ℝ f x v) / s)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fun z => fderiv ℝ f z v) x w)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hdf.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right
  apply le_of_tendsto hslope
  filter_upwards [hmap (isOpen_interior.mem_nhds hx), self_mem_nhdsWithin]
    with s hys hs
  apply div_nonpos_of_nonpos_of_nonneg _ hs.le
  apply sub_nonpos.mpr
  apply fderiv_le_of_nonpositive_rectangles hs.le
    (mem_interior_iff_mem_nhds.mp hx) (mem_interior_iff_mem_nhds.mp hys) (hf x) (hf _)
  intro t ht hxt hyt
  apply hrect t s ht hs.le hxt (interior_subset hys)
  have heq : x + t • v + s • w = x + s • w + t • v := by abel
  rwa [heq]

variable {n : ℕ}

/-- The frozen coordinate increment hypothesis controls all smooth
coordinate partials at interior points of its domain. -/
theorem coordinateDerivative_bounds {S : Set (Fin (n + 1) → ℝ)}
    {f : (Fin (n + 1) → ℝ) → ℝ} {d : Fin (n + 1) → ℝ}
    (hinc : ∀ z α t, z ∈ S → 0 ≤ t → z + t • Pi.single α 1 ∈ S →
      0 ≤ f (z + t • Pi.single α 1) - f z ∧
        f (z + t • Pi.single α 1) - f z ≤ d α * t)
    {z : Fin (n + 1) → ℝ} (hz : z ∈ interior S) (hf : DifferentiableAt ℝ f z)
    (α : Fin (n + 1)) :
    0 ≤ coordinateDerivative f α z ∧ coordinateDerivative f α z ≤ d α :=
  fderiv_bounds_of_increment_bounds (mem_interior_iff_mem_nhds.mp hz) hf
    (fun t ht hzt => hinc z α t (interior_subset hz) ht hzt)

/-- The frozen mixed rectangle hypothesis gives the ambient off-diagonal
mixed signs for any C² profile on the interior of the depth domain. -/
theorem mixedDerivative_nonpos {S : Set (Fin (n + 1) → ℝ)}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hrect : ∀ (z : Fin (n + 1) → ℝ) (α β : Fin (n + 1)) (t s : ℝ), α ≠ β → 0 ≤ t → 0 ≤ s → z ∈ S →
      z + t • Pi.single α 1 ∈ S → z + s • Pi.single β 1 ∈ S →
      z + t • Pi.single α 1 + s • Pi.single β 1 ∈ S →
      f (z + t • Pi.single α 1 + s • Pi.single β 1) - f (z + t • Pi.single α 1) -
        f (z + s • Pi.single β 1) + f z ≤ 0)
    {z : Fin (n + 1) → ℝ} (hz : z ∈ interior S) {α β : Fin (n + 1)} (hαβ : α ≠ β) :
    mixedDerivative f α β z ≤ 0 := by
  apply mixed_fderiv_nonpos_of_rectangles hz (hf.differentiable (by norm_num))
    ((contDiff_coordinateDerivative hf α).differentiable (by norm_num) z)
  intro t s ht hs hzt hzs hzts
  exact hrect z α β t s hαβ ht hs (interior_subset hz) hzt hzs hzts

end Submission.Lib.BR3CharacteristicTools
