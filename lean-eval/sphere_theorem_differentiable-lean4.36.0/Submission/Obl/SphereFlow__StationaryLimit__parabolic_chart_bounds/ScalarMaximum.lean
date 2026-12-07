import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Maximum
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.JetProduct
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Calculus

/-! Spatial and time maximum conditions for the scalar coordinate operator. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

/-- The compact time argument also works after any initial time and with any
positive waiting time of length at most one. -/
theorem uniform_bernstein_after {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {u : ℝ → X → ℝ} {η : X → ℝ}
    {A B c τ δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : ∀ x ∈ K, 0 ≤ η x ∧ η x ≤ 1)
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Ioi τ ×ˢ K))
    (hevol : ∀ t : ℝ, τ < t → ∀ x ∈ K, IsMaxOn (u t) K x → 0 < u t x →
      ∃ v, HasDerivAt (fun s => u s x) v t ∧
        η x * v ≤ A + B * u t x - c * (u t x) ^ 2) :
    ∃ R : ℝ, ∀ t : ℝ, τ + δ ≤ t → ∀ x ∈ K, u t x ≤ R := by
  refine ⟨2 * max 1 ((A + (B + 1) + 1) / c) / δ, ?_⟩
  intro t ht x hx
  have htime : ∀ s ∈ Icc (t - δ / 2) t, τ < s := by
    intro s hs
    linarith [hs.1]
  have hcont : ContinuousOn (fun p : ℝ × X => u p.1 p.2)
      (Icc (t - δ / 2) t ×ˢ K) := hu.mono fun p hp => ⟨htime p.1 hp.1, hp.2⟩
  have h := compact_bernstein_smoothing hK (a := t - δ / 2) (b := t)
    (by linarith) hA hB hc hη hcont
    (fun s hs y hy hm hp => hevol s (htime s ⟨hs.1.le, hs.2⟩) y hy hm hp)
    t ⟨by linarith, le_rfl⟩ x hx
  apply (le_div_iff₀ hδ).mpr
  nlinarith only [h]

/-- Constant-direction second derivatives agree with evaluations of the
second Frechet derivative. -/
theorem pd_pd_eq_fderiv {f : R2 → ℝ} {z : R2} (hf : ContDiffAt ℝ ∞ f z) (v w : R2) :
    pd v (pd w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change (fderiv ℝ (fun y => fderiv ℝ f y w) z) v = _
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

/-- The second derivative in each direction is nonpositive at a local maximum. -/
theorem pd_pd_self_nonpos {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω)
    (hm : IsLocalMax f z) (v : R2) : pd v (pd v f) z ≤ 0 := by
  let line : ℝ → R2 := fun t => z + t • v
  let F := fun t : ℝ => f (line t)
  have hl (t : ℝ) : HasDerivAt line v t := by
    convert! ((hasDerivAt_id t).smul_const v).const_add z using 1 <;> simp [line]
  have hl0 : line 0 = z := by simp [line]
  have hlc : ContinuousAt line 0 := (hl 0).continuousAt
  have hfz := hf.contDiffAt (hΩ.mem_nhds hz)
  have hd : HasDerivAt F (fderiv ℝ f z v) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f z) (line 0) := by
      rw [hl0]
      exact hfz.differentiableAt (by simp) |>.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hl 0)
  have hdv : DifferentiableAt ℝ (pd v f) z :=
    (pd_contDiffAt hfz v).differentiableAt (by simp)
  have hd2 : HasDerivAt (fun t => pd v f (line t)) (pd v (pd v f) z) 0 := by
    have hfd : HasFDerivAt (pd v f) (fderiv ℝ (pd v f) z) (line 0) := by
      rw [hl0]
      exact hdv.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hl 0)
  have he : deriv F =ᶠ[𝓝 (0 : ℝ)] fun t => pd v f (line t) := by
    have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ Ω := by
      apply hlc.preimage_mem_nhds
      simpa only [hl0] using hΩ.mem_nhds hz
    filter_upwards [hnhds] with t ht
    exact ((hf.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
      |>.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hmax : IsLocalMax F 0 := by
    have h := hlc.tendsto.eventually (show ∀ᶠ y in 𝓝 (line 0), f y ≤ f (line 0) by
      rw [hl0]; exact hm)
    exact h
  have hnonpos := Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.deriv_deriv_nonpos_of_isLocalMax
    hmax hd.continuousAt
  rw [he.deriv_eq, hd2.deriv] at hnonpos
  exact hnonpos

/-- Expanding a constant-direction Hessian in the two-coordinate basis. -/
theorem hessian_basis_sum {f : R2 → ℝ} {z : R2} (hf : ContDiffAt ℝ ∞ f z) (v w : R2) :
    pd v (pd w f) z = ∑ i, ∑ j, v i * w j * pd (eb i) (pd (eb j) f) z := by
  have hv : v = ∑ i : Fin 2, v i • eb i := by
    ext i
    fin_cases i <;> simp [eb, Fin.sum_univ_two]
  have hw : w = ∑ i : Fin 2, w i • eb i := by
    ext i
    fin_cases i <;> simp [eb, Fin.sum_univ_two]
  simp only [pd_pd_eq_fderiv hf]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A sum-of-squares principal symbol satisfies the spatial maximum condition. -/
theorem principalL_nonpos_of_squares {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω) (hm : IsLocalMax f z)
    (a : Fin 2 → Fin 2 → R2 → ℝ) (v w : R2)
    (ha : ∀ i j, a i j z = v i * v j + w i * w j) : principalL a f z ≤ 0 := by
  have he : principalL a f z = pd v (pd v f) z + pd w (pd w f) z := by
    rw [hessian_basis_sum (hf.contDiffAt (hΩ.mem_nhds hz)),
      hessian_basis_sum (hf.contDiffAt (hΩ.mem_nhds hz))]
    simp only [principalL, ha, add_mul, Finset.sum_add_distrib]
  rw [he]
  exact add_nonpos (pd_pd_self_nonpos hΩ hf hz hm v) (pd_pd_self_nonpos hΩ hf hz hm w)

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
