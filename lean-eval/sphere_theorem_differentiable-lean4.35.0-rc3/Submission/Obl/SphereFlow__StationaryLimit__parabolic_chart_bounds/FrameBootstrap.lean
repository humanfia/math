import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.InteriorBootstrap
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Ellipticity

/-! The higher-order estimate in the frame formulation of the scalar equation. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

theorem fderiv_basis_sum (f : R2 → ℝ) (z v : R2) :
    fderiv ℝ f z v = ∑ i, v i * pd (eb i) f z := by
  have hv : v = ∑ i : Fin 2, v i • eb i := by
    ext i
    fin_cases i <;> simp [eb, Fin.sum_univ_two]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, pd]

theorem frame_Qf_eq {f : R2 → ℝ} {z : R2} (hf : ContDiffAt ℝ ∞ f z)
    (A₁ A₂ b : R2 → R2) (K : R2 → ℝ) :
    Qf (fun i j y => (A₁ y) i * (A₁ y) j + (A₂ y) i * (A₂ y) j)
      (fun i y => (b y) i) K f z =
      fderiv ℝ (fderiv ℝ f) z (A₁ z) (A₁ z) +
        fderiv ℝ (fderiv ℝ f) z (A₂ z) (A₂ z) + fderiv ℝ f z (b z) - K z := by
  rw [← pd_pd_eq_fderiv hf, ← pd_pd_eq_fderiv hf,
    hessian_basis_sum hf, hessian_basis_sum hf, fderiv_basis_sum f z (b z)]
  simp only [Qf, add_mul, Finset.sum_add_distrib]

/-- A first derivative bound for the frame equation supplies every derivative
on one smaller ball, uniformly from time one onward. -/
theorem frame_interior_jets_of_first_bound {Ω : Set R2} (hΩ : IsOpen Ω)
    (A₁ A₂ b : R2 → R2) (K : R2 → ℝ)
    (hA₁ : ContDiffOn ℝ ∞ A₁ Ω) (hA₂ : ContDiffOn ℝ ∞ A₂ Ω)
    (hb : ContDiffOn ℝ ∞ b Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (hlin : ∀ z ∈ Ω, LinearIndependent ℝ ![A₁ z, A₂ z])
    (k : ℝ) (f : ℝ → R2 → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => f p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ω))
    (hbound : ∃ C : ℝ, ∀ t > 0, ∀ z ∈ Ω, |f t z| ≤ C)
    (hfirst : ∃ C : ℝ, ∀ t : ℝ, 1 / 2 ≤ t → ∀ z ∈ Ω, ‖fderiv ℝ (f t) z‖ ≤ C)
    (hflow : ∀ t > 0, ∀ z ∈ Ω,
      deriv (fun s => f s z) t = k + Real.exp (-2 * f t z) *
        (fderiv ℝ (fderiv ℝ (f t)) z (A₁ z) (A₁ z) +
          fderiv ℝ (fderiv ℝ (f t)) z (A₂ z) (A₂ z) + fderiv ℝ (f t) z (b z) - K z)) :
    ∀ z₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z₀ r ⊆ Ω ∧
      ∀ m : ℕ, ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ z ∈ Metric.ball z₀ r,
        ‖iteratedFDeriv ℝ m (f t) z‖ ≤ B := by
  intro z₀ hz₀
  obtain ⟨R, hR, hRΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz₀)
  obtain ⟨μ, hμ, hell⟩ := compact_frame_ellipticity (isCompact_closedBall z₀ R)
    (hA₁.continuousOn.mono hRΩ) (hA₂.continuousOn.mono hRΩ)
    (fun z hz => hlin z (hRΩ hz))
  let a : Fin 2 → Fin 2 → R2 → ℝ :=
    fun i j y => (A₁ y) i * (A₁ y) j + (A₂ y) i * (A₂ y) j
  let b' : Fin 2 → R2 → ℝ := fun i y => (b y) i
  have hcoef : CoefOK Ω a b' K := by
    have hs (A : R2 → R2) (hA : ContDiffOn ℝ ∞ A Ω) (i : Fin 2) :
        ContDiffOn ℝ ∞ (fun z => (A z) i) Ω :=
      ContDiffOn.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i) hA
    exact ⟨fun i j => ((hs A₁ hA₁ i).mul (hs A₁ hA₁ j)).add
      ((hs A₂ hA₂ i).mul (hs A₂ hA₂ j)), fun i => hs b hb i, hK⟩
  obtain ⟨C₀, hC₀⟩ := hbound
  obtain ⟨C₁, hC₁⟩ := hfirst
  let L := max 0 (max C₀ C₁)
  have hL : 0 ≤ L := le_max_left _ _
  have hC₀L : C₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁L : C₁ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hlow : ∀ t > (1 / 2 : ℝ), ∀ z ∈ Metric.closedBall z₀ R, ∀ j ≤ 1, nD j (f t) z ≤ L := by
    intro t ht z hz j hj
    interval_cases j
    · rw [nD_zero]
      exact (hC₀ t (by linarith) z (hRΩ hz)).trans hC₀L
    · simpa only [nD, norm_iteratedFDeriv_one] using (hC₁ t ht.le z (hRΩ hz)).trans hC₁L
  have hfs : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => f p.1 p.2) (Ioi (1 / 2 : ℝ) ×ˢ Ω) :=
    hf.mono (fun p hp => ⟨by have ht : (1 / 2 : ℝ) < p.1 := hp.1; change 0 < p.1; linarith, hp.2⟩)
  have hflow' : ∀ t > (1 / 2 : ℝ), ∀ z ∈ Ω,
      deriv (fun s => f s z) t = Ff k a b' K (f t) z := by
    intro t ht z hz
    have hft : ContDiffOn ℝ ∞ (f t) Ω := hf.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨show (0 : ℝ) < t from by linarith, hy⟩)
    rw [Ff, frame_Qf_eq (hft.contDiffAt (hΩ.mem_nhds hz))]
    exact hflow t (by linarith) z hz
  refine ⟨R / 2, half_pos hR, (Metric.closedBall_subset_closedBall (by linarith)).trans hRΩ, ?_⟩
  intro m
  obtain ⟨B, _, hB⟩ := all_interior_jets_of_first_jet hΩ hRΩ hcoef
    (fun z _ => ⟨A₁ z, A₂ z, fun _ _ => rfl⟩) hμ hL hell hfs hflow' hlow
    m (R / 2) (half_pos hR) (by linarith) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨B, ?_⟩
  intro t ht z hz
  exact hB t (by norm_num; exact ht) z (Metric.ball_subset_closedBall hz) m le_rfl

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
